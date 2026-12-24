import Mathlib.Data.Matroid.Closure
import Mathlib.Tactic.Tauto

/-! The rank-three argument of §4, separated from the endpoint/replacement lemma
of §3. Every geometric property below is proved for rank-three matroids in
the companion file. -/
namespace BasisExchange.P1.Triples
open Set

variable {E : Type}

/-- The basis triples in each of two rank-three systems. The fork rule
is ordinary basis exchange for triples with a fixed common element. -/
structure Geometry (E : Type) where
  T : Bool → E → E → E → Prop
  swap : ∀ s a b c, T s a b c ↔ T s b a c
  cycle : ∀ s a b c, T s a b c ↔ T s b c a
  distinct : ∀ s a b c, T s a b c → a ≠ b ∧ a ≠ c ∧ b ≠ c
  fork : ∀ s i a b c d, T s i a b → T s i c d →
    T s i a c ∨ T s i a d

namespace Geometry
set_option maxHeartbeats 4000000
variable (D : Geometry E)
def G (a b c : E) : Prop := D.T false a b c ∧ D.T true a b c
theorem flip (s : Bool) (a b c : E) : D.T s a b c ↔ D.T s a c b := by
  rw [D.swap s a b c, D.cycle s b a c]

theorem Gswap (a b c : E) : D.G a b c ↔ D.G b a c := by
  unfold G; rw [D.swap false, D.swap true]
theorem Gflip (a b c : E) : D.G a b c ↔ D.G a c b := by
  unfold G; rw [flip D false, flip D true]
theorem Gcycle (a b c : E) : D.G a b c ↔ D.G b c a := by
  unfold G; rw [D.cycle false, D.cycle true]
theorem side {a b c : E} (h : D.G a b c) (s : Bool) : D.T s a b c := by
  cases s
  · exact h.1
  · exact h.2

/-- Two nonloops in the contraction by i with the same parallel class
have identical partners. -/
def Parallel (s : Bool) (i u v : E) : Prop :=
  ∀ t, D.T s i u t ↔ D.T s i v t

theorem parallel_of_dependent {s : Bool} {i u v a b : E}
    (hu : D.T s i u a) (hv : D.T s i v b) (h : ¬ D.T s i u v) :
    D.Parallel s i u v := by
  intro t
  have hn : ¬ D.T s i v u := fun h' => h ((flip D s i v u).1 h')
  constructor
  · intro ht
    exact (D.fork s i v b u t hv ht).resolve_left hn
  · intro ht
    exact (D.fork s i u a v t hu ht).resolve_left h

theorem parallel_trans {s : Bool} {i u v w : E}
    (h : D.Parallel s i u v) (k : D.Parallel s i v w) : D.Parallel s i u w :=
  fun t => (h t).trans (k t)
theorem parallel_symm {s : Bool} {i u v : E}
    (h : D.Parallel s i u v) : D.Parallel s i v u := fun t => (h t).symm

theorem parallel_not_basis {s : Bool} {i u v : E}
    (h : D.Parallel s i u v) : ¬ D.T s i u v := by
  intro hv
  exact (D.distinct s i v v ((h v).1 hv)).2.2 rfl

/-- Crossing parallel classes when none of the four mixed pairs is common. -/
theorem crossing {i y z b c : E}
    (hyz : D.G i y z) (hbc : D.G i b c)
    (hyb : ¬ D.G i y b) (hyc : ¬ D.G i y c)
    (hzb : ¬ D.G i z b) (hzc : ¬ D.G i z c) :
    (D.Parallel false i y b ∧ D.Parallel true i z b ∧
     D.Parallel false i z c ∧ D.Parallel true i y c) ∨
    (D.Parallel true i y b ∧ D.Parallel false i z b ∧
     D.Parallel true i z c ∧ D.Parallel false i y c) := by
  have f₁ := D.fork false i y z b c hyz.1 hbc.1
  have f₂ := D.fork true i y z b c hyz.2 hbc.2
  have f₃ := D.fork false i b c y z hbc.1 hyz.1
  have f₄ := D.fork true i b c y z hbc.2 hyz.2
  have f₅ := D.fork false i c b y z ((flip D false i b c).1 hbc.1) hyz.1
  have f₆ := D.fork true i c b y z ((flip D true i b c).1 hbc.2) hyz.2
  have f₇ := D.fork false i z y b c ((flip D false i y z).1 hyz.1) hbc.1
  have f₈ := D.fork true i z y b c ((flip D true i y z).1 hyz.2) hbc.2
  rw [flip D false i b y, flip D false i b z] at f₃
  rw [flip D true i b y, flip D true i b z] at f₄
  rw [flip D false i c y, flip D false i c z] at f₅
  rw [flip D true i c y, flip D true i c z] at f₆
  unfold G at hyb hyc hzb hzc
  have hd :
      (¬ D.T false i y b ∧ ¬ D.T true i z b ∧
       ¬ D.T false i z c ∧ ¬ D.T true i y c) ∨
      (¬ D.T true i y b ∧ ¬ D.T false i z b ∧
       ¬ D.T true i z c ∧ ¬ D.T false i y c) := by tauto
  have zf := (flip D false i y z).1 hyz.1
  have zt := (flip D true i y z).1 hyz.2
  have cf := (flip D false i b c).1 hbc.1
  have ct := (flip D true i b c).1 hbc.2
  rcases hd with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact Or.inl ⟨parallel_of_dependent D hyz.1 hbc.1 h₁,
      parallel_of_dependent D zt hbc.2 h₂,
      parallel_of_dependent D zf cf h₃,
      parallel_of_dependent D hyz.2 ct h₄⟩
  · exact Or.inr ⟨parallel_of_dependent D hyz.2 hbc.2 h₁,
      parallel_of_dependent D zf hbc.1 h₂,
      parallel_of_dependent D zt ct h₃,
      parallel_of_dependent D hyz.1 cf h₄⟩

/-- Fresh second partners lie in the same class in both contractions. -/
theorem fresh_parallel {i y z b c d : E}
    (hyz : D.G i y z) (hbc : D.G i b c)
    (hyb : ¬ D.G i y b) (hyc : ¬ D.G i y c)
    (hzb : ¬ D.G i z b) (hzc : ¬ D.G i z c)
    (hyd : D.G i y d) (hdb : ¬ D.G i d b) (hdc : ¬ D.G i d c) :
    ∀ s, D.Parallel s i z d := by
  have aux : ∀ s t : Bool, D.Parallel s i y b → D.Parallel t i z b →
      D.Parallel s i z c → D.Parallel t i y c → D.T s i y d →
      D.T t i y d → ¬ (D.T s i d b ∧ D.T t i d b) →
      ¬ (D.T s i d c ∧ D.T t i d c) →
      D.Parallel s i z d ∧ D.Parallel t i z d := by
    intro s t pb qb pc qc hd₁ hd₂ nb nc
    have hb₁ : D.T s i d b := (flip D s i b d).1 ((pb d).1 hd₁)
    have hc₂ : D.T t i d c := (flip D t i c d).1 ((qc d).1 hd₂)
    have nb₂ : ¬ D.T t i z d := by
      intro h; exact nb ⟨hb₁,(flip D t i b d).1 ((qb d).1 h)⟩
    have nc₁ : ¬ D.T s i z d := by
      intro h; exact nc ⟨(flip D s i c d).1 ((pc d).1 h),hc₂⟩
    exact ⟨parallel_of_dependent D ((flip D s i y z).1 (side D hyz s))
      ((flip D s i y d).1 hd₁) nc₁,
      parallel_of_dependent D ((flip D t i y z).1 (side D hyz t))
      ((flip D t i y d).1 hd₂) nb₂⟩
  rcases crossing D hyz hbc hyb hyc hzb hzc with ⟨p,q,r,t⟩ | ⟨p,q,r,t⟩
  · have h := aux false true p q r t hyd.1 hyd.2 hdb hdc
    intro s; cases s <;> first | exact h.1 | exact h.2
  · have h := aux true false p q r t hyd.2 hyd.1
      (fun h => hdb ⟨h.2,h.1⟩) (fun h => hdc ⟨h.2,h.1⟩)
    intro s; cases s <;> first | exact h.1 | exact h.2

/-- Original triples are any enumeration of X, with all labels distinct. -/
def Order (X : Set E) (x y z : E) : Prop :=
  X = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
theorem Order.swap {X : Set E} {x y z : E} (h : Order X x y z) : Order X y x z := by
  rcases h with ⟨rfl,h₁,h₂,h₃⟩
  exact ⟨by rw [Set.insert_comm],h₁.symm,h₃,h₂⟩
theorem Order.cycle {X : Set E} {x y z : E} (h : Order X x y z) : Order X y z x := by
  rcases h with ⟨rfl,h₁,h₂,h₃⟩
  refine ⟨?_,h₃,h₁.symm,h₂.symm⟩
  ext t; simp; tauto
theorem Order.flip {X : Set E} {x y z : E} (h : Order X x y z) : Order X x z y :=
  h.cycle.cycle.swap

def Support (X : Set E) (s : Bool) (i : E) : Set E :=
  {x | ∃ y z, Order X x y z ∧ D.T s i y z}
def First (X B : Set E) (i : E) : Prop :=
  i ∈ B ∧ ∃ x y z, Order X x y z ∧ D.G i y z
def Final (B : Set E) (i : E) : Prop :=
  i ∈ B ∧ ∃ b c, b ∈ B ∧ c ∈ B ∧ D.G i b c

/-- An admissible three-trade path, with original labels removed in order
and fresh labels incoming. Distinctness follows from the basis triples. -/
def Serial (X B : Set E) : Prop :=
  ∃ x y z i d e, Order X x y z ∧ i ∈ B ∧ d ∈ B ∧ e ∈ B ∧
    D.G i y z ∧ D.G i d z ∧ D.G i d e

theorem mem_support {X : Set E} {s : Bool} {i x y z : E}
    (h : Order X x y z) : x ∈ D.Support X s i ↔ D.T s i y z := by
  constructor
  · rintro ⟨u,v,hu,ht⟩
    rcases h with ⟨h,hxy,hxz,hyz⟩
    rcases hu with ⟨hu,hxu,hxv,huv⟩
    have eu : u = y ∨ u = z := by
      have hh : u ∈ X := by rw [hu]; simp
      rw [h] at hh
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      tauto
    have ev : v = y ∨ v = z := by
      have hh : v ∈ X := by rw [hu]; simp
      rw [h] at hh
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      tauto
    rcases eu with rfl | rfl <;> rcases ev with rfl | rfl
    · contradiction
    · exact ht
    · exact (flip D s i _ _).1 ht
    · contradiction
  · intro ht
    exact ⟨y,z,h,ht⟩

/-- Ordinary symmetric exchange at any common basis: every held label
has an outside partner in the designated ground. -/
def Exchange (X B : Set E) : Prop :=
  ∀ a b c, D.G a b c → a ∈ X ∪ B → b ∈ X ∪ B → c ∈ X ∪ B →
    ∃ d ∈ X ∪ B, d ≠ a ∧ D.G d b c

/-- §3's replacement property, preserving one support. -/
def Replacement (X B : Set E) : Prop :=
  ∀ d, D.First X B d → ∃ i, D.First X B i ∧ D.Final B i ∧
    ∃ s, D.Support X s d = D.Support X s i


theorem Order.mem₁ {X : Set E} {x y z : E} (h : Order X x y z) : x ∈ X := by rw [h.1]; simp
theorem Order.mem₂ {X : Set E} {x y z : E} (h : Order X x y z) : y ∈ X := h.swap.mem₁
theorem Order.mem₃ {X : Set E} {x y z : E} (h : Order X x y z) : z ∈ X := h.cycle.cycle.mem₁

theorem Order.mem_cases {X : Set E} {x y z t : E} (h : Order X x y z) :
    t ∈ X ↔ t = x ∨ t = y ∨ t = z := by rw [h.1]; simp

variable {X B : Set E}

private theorem mixed_forbidden (fail : ¬ D.Serial X B) {x y z i b c : E}
    (ho : Order X x y z) (hi : i ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hbc : D.G i b c) :
    ¬ D.G i y z ∨
    (¬ D.G i y b ∧ ¬ D.G i y c ∧ ¬ D.G i z b ∧ ¬ D.G i z c) := by
  by_cases h : D.G i y z
  · right
    refine ⟨?_,?_,?_,?_⟩
    · intro k; exact fail ⟨x,z,y,i,b,c,ho.flip,hi,hb,hc,(Gflip D i y z).1 h,(Gflip D i y b).1 k,hbc⟩
    · intro k; exact fail ⟨x,z,y,i,c,b,ho.flip,hi,hc,hb,(Gflip D i y z).1 h,(Gflip D i y c).1 k,(Gflip D i b c).1 hbc⟩
    · intro k; exact fail ⟨x,y,z,i,b,c,ho,hi,hb,hc,h,(Gflip D i z b).1 k,hbc⟩
    · intro k; exact fail ⟨x,y,z,i,c,b,ho,hi,hc,hb,h,(Gflip D i z c).1 k,(Gflip D i b c).1 hbc⟩
  · exact Or.inl h

private theorem fresh_class (fail : ¬ D.Serial X B) {x y z i b c d : E}
    (ho : Order X x y z) (hi : i ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (h : D.G i y z) (hbc : D.G i b c) (hyd : D.G i y d) :
    ∀ s, D.Parallel s i z d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mixed_forbidden D fail ho hi hb hc hbc).resolve_left (by simpa using h)
  apply fresh_parallel D h hbc h₁ h₂ h₃ h₄ hyd
  · intro k; exact fail ⟨x,z,y,i,d,b,ho.flip,hi,hd,hb,(Gflip D i y z).1 h,(Gflip D i y d).1 hyd,k⟩
  · intro k; exact fail ⟨x,z,y,i,d,c,ho.flip,hi,hd,hc,(Gflip D i y z).1 h,(Gflip D i y d).1 hyd,k⟩

private theorem not_two_fresh (fail : ¬ D.Serial X B) {x y z i b c : E}
    (ho : Order X x y z) (hi : i ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (h : D.G i y z) (hbc : D.G i b c) :
    ¬ (∃ d ∈ B, D.G i y d) ∨ ¬ (∃ e ∈ B, D.G i z e) := by
  by_contra hn
  push_neg at hn
  obtain ⟨⟨d,hd,hyd⟩,⟨e,he,hze⟩⟩ := hn
  have p := fresh_class D fail ho hi hb hc hd h hbc hyd
  have q := fresh_class D fail ho.flip hi hb hc he ((Gflip D i y z).1 h) hbc hze
  have hh : D.G i d e := by
    constructor
    all_goals
      first
      | exact (p false e).1 ((flip D false i e z).1 ((q false z).1 h.1))
      | exact (p true e).1 ((flip D true i e z).1 ((q true z).1 h.2))
  exact fail ⟨x,z,y,i,d,e,ho.flip,hi,hd,he,(Gflip D i y z).1 h,(Gflip D i y d).1 hyd,hh⟩

private theorem second_start (ex : D.Exchange X B) {x y z i : E}
    (ho : Order X x y z) (hi : i ∈ B) (h : D.G i y z)
    (nf : ¬ ∃ e ∈ B, D.G i z e) : D.G i x z := by
  obtain ⟨d,hd,nd,hdG⟩ := ex y i z ((Gswap D i y z).1 h) (Or.inl ho.mem₂) (Or.inr hi) (Or.inl ho.mem₃)
  have k := (Gswap D d i z).1 hdG
  have hdX : d ∈ X := hd.resolve_right (fun hdB => nf ⟨d,hdB,(Gflip D i d z).1 k⟩)
  rcases ho.mem_cases.mp hdX with rfl | rfl | rfl
  · exact k
  · exact (nd rfl).elim
  · exact ((D.distinct false _ _ _ hdG.1).2.1 rfl).elim

private theorem same_class (fail : ¬ D.Serial X B) {x y z i b c : E}
    (ho : Order X x y z) (hi : i ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (h : D.G i y z) (k : D.G i x z) (hbc : D.G i b c) :
    ∀ s, D.Parallel s i x y := by
  obtain ⟨hyb,hyc,hzb,hzc⟩ := (mixed_forbidden D fail ho hi hb hc hbc).resolve_left (by simpa using h)
  obtain ⟨hxb,hxc,_,_⟩ := (mixed_forbidden D fail ho.swap hi hb hc hbc).resolve_left (by simpa using k)
  rcases crossing D h hbc hyb hyc hzb hzc with ⟨p,q,r,t⟩ | ⟨p,q,r,t⟩ <;>
    rcases crossing D k hbc hxb hxc hzb hzc with ⟨p',q',r',t'⟩ | ⟨p',q',r',t'⟩
  · intro s; cases s
    · exact parallel_trans D p' (parallel_symm D p)
    · exact parallel_trans D t' (parallel_symm D t)
  · exact (parallel_not_basis D (parallel_trans D p (parallel_symm D q')) h.1).elim
  · exact (parallel_not_basis D (parallel_trans D p (parallel_symm D q')) h.2).elim
  · intro s; cases s
    · exact parallel_trans D t' (parallel_symm D t)
    · exact parallel_trans D p' (parallel_symm D p)

/-- If no serial triple exchange exists, every first-and-final partner
has both supports equal to the same two-element subset. -/
theorem first_final_two (ex : D.Exchange X B) (fail : ¬ D.Serial X B) {i : E}
    (hi : D.First X B i) (hf : D.Final B i) :
    ∃ x y z, Order X x y z ∧ D.G i y z ∧ D.G i x z ∧
      (∀ s, ¬ D.T s i x y) ∧ (∀ s, D.Support X s i = {x,y}) := by
  obtain ⟨hiB,x,y,z,ho,h⟩ := hi
  obtain ⟨_,b,c,hb,hc,hbc⟩ := hf
  have aux : ∀ x y z, Order X x y z → D.G i y z →
      (¬ ∃ e ∈ B, D.G i z e) →
      ∃ x y z, Order X x y z ∧ D.G i y z ∧ D.G i x z ∧
        (∀ s, ¬ D.T s i x y) ∧ (∀ s, D.Support X s i = {x,y}) := by
    intro x y z ho h nf
    have k := second_start D ex ho hiB h nf
    have hn : ∀ s, ¬ D.T s i x y := fun s => parallel_not_basis D (same_class D fail ho hiB hb hc h k hbc s)
    refine ⟨x,y,z,ho,h,k,hn,?_⟩
    intro s
    ext a
    constructor
    · rintro ⟨u,v,hao,ht⟩
      rcases ho.mem_cases.mp hao.mem₁ with rfl | rfl | rfl
      · simp
      · simp
      · exact (hn s ((D.mem_support ho.cycle.cycle).1 ⟨u,v,hao,ht⟩)).elim
    · intro ha
      simp only [mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact (D.mem_support ho).2 (side D h s)
      · exact (D.mem_support ho.swap).2 (side D k s)
  rcases not_two_fresh D fail ho hiB hb hc h hbc with nf | nf
  · exact aux x z y ho.flip ((Gflip D i y z).1 h) nf
  · exact aux x y z ho h nf



theorem G_of_order {a b c x y z : E} (h : Order X a b c) (k : Order X x y z)
    (hg : D.G a b c) : D.G x y z := by
  have hx := h.mem_cases.mp k.mem₁
  have hy := h.mem_cases.mp k.mem₂
  have hz := h.mem_cases.mp k.mem₃
  obtain ⟨_,hxy,hxz,hyz⟩ := k
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  all_goals try contradiction
  all_goals first
    | exact hg
    | exact (Gflip D _ _ _).1 hg
    | exact (Gswap D _ _ _).1 hg
    | exact (Gcycle D _ _ _).1 hg
    | exact (Gcycle D _ _ _).2 hg
    | exact (Gflip D _ _ _).1 ((Gswap D _ _ _).1 hg)
    | exact (Gswap D _ _ _).1 ((Gflip D _ _ _).1 hg)
    | exact (Gswap D _ _ _).1 ((Gcycle D _ _ _).1 hg)

private theorem third_partner {x y z i d : E}
    (hyz : D.G i y z) (hxy : ∀ s, ¬ D.T s i x y) (hdxy : D.G d x y) :
    D.G i y d := by
  have aux : ∀ s, D.T s i y d := by
    intro s
    have h₁ := (D.swap s i y z).1 (side D hyz s)
    have hd : D.T s y x d := (D.swap s x y d).1 ((D.cycle s d x y).1 (side D hdxy s))
    have no : ¬ D.T s y i x := fun k => hxy s ((flip D s i y x).1 ((D.swap s y i x).1 k))
    exact (D.swap s y i d).1 ((D.fork s y i z x d h₁ hd).resolve_left no)
  exact ⟨aux false, aux true⟩

private theorem third_support (s : Bool) {x y z i d : E}
    (hyz : D.G i y z) (hxz : D.G i x z) (p : D.Parallel s i z d) :
    D.T s d x z ↔ D.T s d y z := by
  have no : ¬ D.T s z d i := fun k =>
    parallel_not_basis D p ((D.cycle s i z d).2 k)
  have ex₁ : D.T s z i x := (D.cycle s z i x).2 (side D hxz s)
  have ex₂ : D.T s z i y := (D.cycle s z i y).2 (side D hyz s)
  constructor
  · intro h
    have h' : D.T s z d x := (D.cycle s z d x).2 h
    exact (D.cycle s z d y).1 ((D.fork s z d x i y h' ex₂).resolve_left no)
  · intro h
    have h' : D.T s z d y := (D.cycle s z d y).2 h
    exact (D.cycle s z d x).1 ((D.fork s z d y i x h' ex₁).resolve_left no)

private theorem support_shape {x y z d : E} {s : Bool} (ho : Order X x y z)
    (hz : D.T s d x y) (he : D.T s d x z ↔ D.T s d y z) :
    D.Support X s d = {z} ∨ D.Support X s d = X := by
  classical
  by_cases h : D.T s d x z
  · right
    ext a
    constructor
    · rintro ⟨u,v,k,_⟩; exact k.mem₁
    · intro ha
      rcases ho.mem_cases.mp ha with rfl | rfl | rfl
      · exact (D.mem_support ho).2 (he.1 h)
      · exact (D.mem_support ho.swap).2 h
      · exact (D.mem_support ho.cycle.cycle).2 hz
  · left
    ext a
    constructor
    · rintro ⟨u,v,k,ht⟩
      rcases ho.mem_cases.mp k.mem₁ with rfl | rfl | rfl
      · exact False.elim (h (he.2 ((D.mem_support ho).1 ⟨u,v,k,ht⟩)))
      · exact False.elim (h ((D.mem_support ho.swap).1 ⟨u,v,k,ht⟩))
      · simp
    · intro ha
      have ha' : a = z := ha
      subst a
      exact (D.mem_support ho.cycle.cycle).2 hz

/-- §4, assuming support-preserving replacement and ordinary symmetric exchange.
The proof is independent of representability and finiteness. -/
theorem serial_of_replacement (ex : D.Exchange X B) (rep : D.Replacement X B)
    {a b c : E} (ho₀ : Order X a b c) (hX : D.G a b c) :
    D.Serial X B := by
  by_contra fail
  have first_at : ∀ a b c, Order X a b c → D.G a b c →
      ∃ d ∈ B, D.G d b c := by
    intro a b c hh h
    obtain ⟨d,hd,nd,hg⟩ := ex a b c h (Or.inl hh.mem₁) (Or.inl hh.mem₂) (Or.inl hh.mem₃)
    refine ⟨d,hd.resolve_left ?_,hg⟩
    intro hdx
    rcases hh.mem_cases.mp hdx with rfl | rfl | rfl
    · exact nd rfl
    · exact (D.distinct false _ _ _ hg.1).1 rfl
    · exact (D.distinct false _ _ _ hg.1).2.1 rfl
  obtain ⟨f,hf,hfG⟩ := first_at a b c ho₀ hX
  obtain ⟨i,hi,hif,s,hs⟩ := rep f ⟨hf,a,b,c,ho₀,hfG⟩
  obtain ⟨x,y,z,ho,hyz,hxz,hxy,support⟩ := first_final_two D ex fail hi hif
  obtain ⟨d,hd,hdxy⟩ := first_at z x y ho.cycle.cycle (G_of_order D ho₀ ho.cycle.cycle hX)
  have hiyd := third_partner D hyz hxy hdxy
  obtain ⟨hiB,b₁,c₁,hb₁,hc₁,hbc⟩ := hif
  have p := fresh_class D fail ho hiB hb₁ hc₁ hd hyz hbc hiyd
  obtain ⟨j,hj,hjf,t,ht⟩ := rep d ⟨hd,z,x,y,ho.cycle.cycle,hdxy⟩
  obtain ⟨u,v,w,how,_,_,_,hjS⟩ := first_final_two D ex fail hj hjf
  rw [hjS t] at ht
  rcases support_shape D ho (side D hdxy t) (third_support D t hyz hxz (p t)) with h | h
  · rw [h] at ht
    have hu : u ∈ ({z} : Set E) := by rw [ht]; simp
    have hv : v ∈ ({z} : Set E) := by rw [ht]; simp
    exact how.2.1 (hu.trans hv.symm)
  · rw [h] at ht
    have hw := how.mem₃
    rw [ht] at hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    exact hw.elim (fun h => how.2.2.1 h.symm) (fun h => how.2.2.2 h.symm)

end Geometry
end BasisExchange.P1.Triples
