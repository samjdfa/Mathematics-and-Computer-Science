import SmoothEntropyRelease.FiberSAT

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

private theorem execute_append_store (a b : List BinaryGate) (s : List F₂) :
    (executeGates (a++b) s).1=(executeGates b (executeGates a s).1).1 := by
  induction a generalizing s with
  | nil => rfl
  | cons g a ih => exact ih ((gateStep s g).1::s)

private theorem take_gate_succ {A : Type*} (gs : List A) (i : Fin gs.length) :
    gs.take (i.val+1)=gs.take i.val++[gs.get i] := by
  induction gs with
  | nil => exact Fin.elim0 i
  | cons a gs ih =>
    exact Fin.cases rfl (fun j => congrArg (List.cons a) (ih j)) i

def GateSampler.storeAfter {N m : ℕ} (C : GateSampler N m) (s : BitStrings N) (t : ℕ) :=
  (executeGates (C.gates.take t) (List.ofFn s)).1

theorem GateSampler.storeAfter_succ {N m : ℕ} (C : GateSampler N m) (s : BitStrings N)
    (t : Fin C.gates.length) :
    C.storeAfter s (t.val+1)=
      (gateStep (C.storeAfter s t.val) (C.gates.get t)).1::C.storeAfter s t.val := by
  rw [storeAfter,take_gate_succ,execute_append_store]
  rfl

theorem wireStore_zero {N i j G : ℕ} (a : Fin j) :
    wireStore (N := N) (i := i) (G := G) a 0=List.ofFn (fun k => FiberWire.seed a k) := by
  simp [wireStore]

theorem wireStore_succ {N i j G : ℕ} (a : Fin j) (t : Fin G) :
    wireStore (N := N) (i := i) a t.succ=FiberWire.gate a t::wireStore a t.castSucc := by
  unfold wireStore
  simp only [Fin.val_succ,Fin.val_castSucc,List.ofFn_succ',List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.cons_append]
  rfl

abbrev QueryWire (q : FiberQuery) := FiberWire q.N q.i q.j q.sampler.gates.length

def gateConsistent (q : FiberQuery) (s : SatAssignment (QueryWire q)) := ∀ a t,
  s (.gate a t)=(gateStep ((wireStore a t.castSucc).map s) (q.sampler.gates.get t)).1

theorem model_store (q : FiberQuery) (s : SatAssignment (QueryWire q)) (h : gateConsistent q s)
    (a : Fin q.j) (t : Fin (q.sampler.gates.length+1)) :
    (wireStore a t).map s=q.sampler.storeAfter (fun k => s (.seed a k)) t.val := by
  refine Fin.induction ?_ (fun i ih => ?_) t
  · simp [wireStore_zero,GateSampler.storeAfter,executeGates,List.map_ofFn]
  · rw [wireStore_succ,List.map_cons,h,ih,Fin.val_succ,GateSampler.storeAfter_succ]

def parityPrefix {N i : ℕ} (A : AffineSeed N i) (u : Fin i) (w : BitStrings N) (t : Fin (N+1)) : F₂ :=
  A.2 u + ∑ k : Fin t.val,
    A.1 u (k.castLE (by have := t.isLt; omega)) * w (k.castLE (by have := t.isLt; omega))

theorem parityPrefix_succ {N i : ℕ} (A : AffineSeed N i) (u : Fin i) (w : BitStrings N) (k : Fin N) :
    parityPrefix A u w k.succ=parityPrefix A u w k.castSucc+A.1 u k*w k := by
  simp [parityPrefix,Fin.sum_univ_castSucc,add_assoc]

theorem parityPrefix_last {N i : ℕ} (A : AffineSeed N i) (u : Fin i) (w : BitStrings N) :
    parityPrefix A u w (Fin.last N)=affineHash A w u := by
  simp [parityPrefix,affineHash,add_comm]

def FiberQuery.assignment (q : FiberQuery) (w : Fin q.j → BitStrings q.N) : SatAssignment (QueryWire q)
  | .seed a k => w a k
  | .gate a t => (gateStep (q.sampler.storeAfter (w a) t.val) (q.sampler.gates.get t)).1
  | .parity a u k => parityPrefix q.hash u (w a) k
  | .difference a b k => w a k+w b k

theorem assignment_store (q : FiberQuery) (w : Fin q.j → BitStrings q.N) (a : Fin q.j)
    (t : Fin (q.sampler.gates.length+1)) :
    (wireStore a t).map (q.assignment w)=q.sampler.storeAfter (w a) t.val := by
  refine Fin.induction ?_ (fun k ih => ?_) t
  · simp [wireStore_zero,GateSampler.storeAfter,executeGates,List.map_ofFn,FiberQuery.assignment]
  · rw [wireStore_succ,List.map_cons,ih,Fin.val_succ,GateSampler.storeAfter_succ]
    rfl

private theorem final_store_read (q : FiberQuery) (w : BitStrings q.N) (k : Fin q.m) :
    (readWire (q.sampler.storeAfter w q.sampler.gates.length) (q.sampler.output k)).1=
      q.sampler.result w k := by simp [GateSampler.storeAfter,GateSampler.result]

private theorem bit_sum_one (a b : F₂) : a+b=1 ↔ a≠b := by revert a b; decide

theorem FiberQuery.formula_spec (q : FiberQuery) (s : SatAssignment (QueryWire q)) :
    cnfTrue s q.formula ↔ ∀ a,
      (∀ t, s (.gate a t)=(gateStep ((wireStore a t.castSucc).map s) (q.sampler.gates.get t)).1) ∧
      (∀ k, (readWire ((wireStore a (Fin.last q.sampler.gates.length)).map s) (q.sampler.output k)).1=q.label k) ∧
      (∀ u, s (.parity a u 0)=q.hash.2 u ∧ s (.parity a u (Fin.last q.N))=0 ∧ ∀ k : Fin q.N,
        s (.parity a u k.succ)=s (.parity a u k.castSucc)+q.hash.1 u k*s (.seed a k)) ∧
      (∀ b, a≠b → (∃ k, s (.difference a b k)=1) ∧
        ∀ k, s (.difference a b k)=s (.seed a k)+s (.seed b k)) := by
  have app (x y : List (BitClause (QueryWire q))) :
      cnfTrue s (x++y) ↔ cnfTrue s x ∧ cnfTrue s y := by simp [cnfTrue]
  have flat {n : ℕ} (f : Fin n → List (BitClause (QueryWire q))) :
      cnfTrue s ((List.finRange n).flatMap f) ↔ ∀ k, cnfTrue s (f k) := by simp [cnfTrue]
  have guard (a b : Fin q.j) :
      cnfTrue s (if a=b then [] else unequalClauses a b) ↔ (a≠b → cnfTrue s (unequalClauses a b)) := by
    by_cases h : a=b <;> simp [h,cnfTrue]
  simp only [formula,flat,app,emitGate_spec,wireEquals_spec,store_wire_read,parityClauses_spec,
    guard,unequalClauses_spec,and_assoc]

theorem FiberQuery.satisfiable_iff (q : FiberQuery) : (∃ s, cnfTrue s q.formula) ↔ q.yes := by
  rw [FiberQuery.yes,fiber_threshold_machine_iff]
  constructor
  · rintro ⟨s,hs⟩
    have H := (q.formula_spec s).mp hs
    let w (a : Fin q.j) (k : Fin q.N) := s (.seed a k)
    have hg : gateConsistent q s := fun a => (H a).1
    refine ⟨w,(checkTuple_spec _ _ _ _).mpr ⟨?_,?_⟩⟩
    · intro a b he
      by_contra h
      obtain ⟨⟨k,hv⟩,hd⟩ := (H a).2.2.2 b h
      exact ((bit_sum_one _ _).mp ((hd k).symm.trans hv)) (congrFun he k)
    · intro a
      constructor
      · funext k
        have ho := (H a).2.1 k
        rwa [model_store q s hg,final_store_read] at ho
      · funext u
        obtain ⟨h₀,h₁,hstep⟩ := (H a).2.2.1 u
        have hp (t : Fin (q.N+1)) : s (.parity a u t)=parityPrefix q.hash u (w a) t := by
          refine Fin.induction ?_ (fun k ih => ?_) t
          · simpa [parityPrefix] using h₀
          · rw [hstep,ih,parityPrefix_succ]; rfl
        rw [←parityPrefix_last,←hp]
        exact h₁
  · rintro ⟨w,hw⟩
    obtain ⟨hinj,hv⟩ := (checkTuple_spec _ _ _ _).mp hw
    refine ⟨q.assignment w,(q.formula_spec _).mpr ?_⟩
    intro a
    refine ⟨fun t => ?_,fun k => ?_,fun u => ?_,fun b hne => ?_⟩
    · rw [assignment_store]; rfl
    · rw [assignment_store,final_store_read]; exact congrFun (hv a).1 k
    · refine ⟨by simp [assignment,parityPrefix],?_,fun k => parityPrefix_succ _ _ _ _⟩
      rw [assignment,parityPrefix_last]
      exact congrFun (hv a).2 u
    · have h : w a≠w b := fun he => hne (hinj he)
      obtain ⟨k,hk⟩ : ∃ k, w a k≠w b k := by
        by_contra! hh; exact h (funext hh)
      exact ⟨⟨k,(bit_sum_one _ _).mpr hk⟩,fun _ => rfl⟩

end SmoothEntropyRelease
