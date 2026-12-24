import MMS.Discard
import MMS.Intervals
/-!
# Local certificates for the copy lower bound

At a missed threshold, a nonnegative price on each item bounds the
number of retained triples. Each bundle is allowed to request at most
one crossing, charged to a physical good in that bundle. All hypotheses
of Local are about the original goods, partitions, or a single bundle.
-/
namespace MMS
open Trees
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Request := Option (Bool × ℕ × ℕ × Good)

def Leaves {d : ℕ} (P : Trees.Pair d) (s : Bool) := if s then P.T else P.U
def BaseRadix {d : ℕ} (P : Trees.Pair d) := radix P.h P.T P.U
def Covers {d : ℕ} (P : Trees.Pair d) (s : Bool) (x : Trace) (o : Request) :=
  ∃ k r g, o = some (s,k,r,g) ∧ k < P.h ∧
    Cross P.h (BaseRadix P) k r (point P.h (BaseRadix P) x)

def requestSet (req : Bundle → Request) (a : Allocation) (s : Bool) (k : ℕ) :
    Finset ℕ :=
  a.toFinset.biUnion fun b =>
    match req b with
    | none => ∅
    | some (t,l,r,_) => if t = s ∧ l = k then {r} else ∅

theorem req_mem {req : Bundle → Request} {a : Allocation} {s : Bool} {k r : ℕ} :
    r ∈ requestSet req a s k ↔
      ∃ b ∈ a, ∃ g, req b = some (s,k,r,g) := by
  unfold requestSet
  rw [Finset.mem_biUnion]
  simp only [List.mem_toFinset]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  cases h : req b with
  | none => simp
  | some z =>
    obtain ⟨t,l,v,g⟩ := z
    by_cases he : t = s ∧ l = k
    · simp [he,he.1,he.2,eq_comm]
    · simp [he]
      tauto

def Budgeted (q : Quota) (h : ℕ) (req : Bundle → Request) (a : Allocation)
    (tokens : ℕ → Finset Good) : Prop :=
  (∀ k < h, (tokens k).card ≤ q k) ∧
  ∀ b ∈ a, ∀ s k r g, req b = some (s,k,r,g) → g ∈ b ∧ g ∈ tokens k

theorem one_use (a : Allocation) (ha : (flatten a).Nodup)
    (b c : Bundle) (hb : b ∈ a) (hc : c ∈ a) (g : Good)
    (hg : g ∈ b) (hg' : g ∈ c) : b = c := by
  induction a with
  | nil => simp at hb
  | cons x xs ih =>
    rw [flatten, List.nodup_append] at ha
    have hex : ∀ y ∈ xs, g ∈ y → g ∈ flatten xs := by
      intro y hy h
      rw [flat_std]
      exact List.mem_flatten.mpr ⟨y,hy,h⟩
    rcases List.mem_cons.mp hb with rfl|hbt <;>
      rcases List.mem_cons.mp hc with rfl|hct
    · rfl
    · exact False.elim (ha.2.2 hg (hex c hct hg'))
    · exact False.elim (ha.2.2 hg' (hex b hbt hg))
    · exact ih ha.2.1 hbt hct

theorem request_budget {req : Bundle → Request} {a : Allocation} {h : ℕ}
    {q : Quota} {tokens : ℕ → Finset Good}
    (hb : Budgeted q h req a tokens) (ha : (flatten a).Nodup) :
    Shared h q (requestSet req a true) (requestSet req a false) := by
  intro k hk
  let S := fun s => (tokens k).filter fun g =>
    ∃ b ∈ a, ∃ r, req b = some (s,k,r,g)
  have size : ∀ s, (requestSet req a s k).card ≤ (S s).card := by
    intro s
    let U := requestSet req a s k
    have hw : ∀ r, r ∈ U → ∃ g ∈ S s, ∃ b ∈ a, req b = some (s,k,r,g) := by
      intro r hr
      obtain ⟨b,hmem,g,he⟩ := req_mem.mp hr
      exact ⟨g,Finset.mem_filter.mpr ⟨(hb.2 b hmem s k r g he).2,b,hmem,r,he⟩,b,hmem,he⟩
    let f := fun r => if hr : r ∈ U then Classical.choose (hw r hr) else 0
    have hf : ∀ r ∈ U, f r ∈ S s ∧ ∃ b ∈ a, req b = some (s,k,r,f r) := by
      intro r hr
      simp only [f,dif_pos hr]
      exact Classical.choose_spec (hw r hr)
    apply Finset.card_le_card_of_injOn f (fun r hr => (hf r hr).1)
    intro r hr v hv he
    obtain ⟨b,hb',hbe⟩ := (hf r hr).2
    obtain ⟨c,hc,hce⟩ := (hf v hv).2
    rw [he] at hbe
    have heq := one_use a ha b c hb' hc (f v)
      (hb.2 _ hb' _ _ _ _ hbe).1 (hb.2 _ hc _ _ _ _ hce).1
    subst c
    rw [hbe] at hce
    simpa using hce
  have hd : Disjoint (S true) (S false) := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨b,hmem,r,he⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨c,hmem',v,he'⟩ := (Finset.mem_filter.mp hg').2
    have heq := one_use a ha b c hmem hmem' g
      (hb.2 _ hmem _ _ _ _ he).1 (hb.2 _ hmem' _ _ _ _ he').1
    subst c
    rw [he] at he'
    simp at he'
  apply (Nat.add_le_add (size true) (size false)).trans
  rw [← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (hb.1 k hk)

theorem request_missed {d : ℕ} (P : Trees.Pair d) (req : Bundle → Request)
    (a : Allocation) (tokens : ℕ → Finset Good)
    (hb : Budgeted P.q P.h req a tokens) (ha : (flatten a).Nodup) :
    ∃ s, ∃ x ∈ Leaves P s, ∀ b ∈ a, ¬ Covers P s x (req b) := by
  have hm := missed_threshold P _ _ (request_budget hb ha)
  have gen : ∀ s, Missed P.h (BaseRadix P) (Leaves P s) (requestSet req a s) →
      ∃ x ∈ Leaves P s, ∀ b ∈ a, ¬ Covers P s x (req b) := by
    rintro s ⟨x,hx,hmiss⟩
    refine ⟨x,hx,?_⟩
    rintro b hmem ⟨k,r,g,he,hk,hc⟩
    exact hmiss k hk r (req_mem.mpr ⟨b,hmem,g,he⟩) hc
  rcases hm with hm|hm
  · exact ⟨true,gen true hm⟩
  · exact ⟨false,gen false hm⟩

def cap (s i : Bool) : ℤ := if s = i then 0 else 1

structure Local {d : ℕ} (P : Trees.Pair d) (n R a b : ℕ) where
  scale : ℤ
  v : Bool → Valuation
  label : Valuation
  price : Bool → Trace → Valuation
  req : Bundle → Request
  tokens : ℕ → Finset Good
  positive : 0 < scale
  close : ∀ i, CloseToThird (v i) (3*n) a b scale
  triples : ∀ i, ExactTriples n (3*n) (v i) scale
  labels : ∀ g < 3*n, 0 ≤ label g ∧ label g ≤ 16
  total : worth label (List.range (3*n)) = 19*(n:ℤ)
  shape : ∀ i t, validBundle (3*n) t = true → scale ≤ worth (v i) t → Shape label t
  supply : ∀ k < P.h, (tokens k).card ≤ P.q k
  uses : ∀ t, validBundle (3*n) t = true → Proper label t →
    ∀ s k r g, req t = some (s,k,r,g) → g ∈ t ∧ g ∈ tokens k
  nonneg : ∀ s, ∀ x ∈ Leaves P s, ∀ g < 3*n, 0 ≤ price s x g
  mass : ∀ s, ∀ x ∈ Leaves P s, worth (price s x) (List.range (3*n)) =
    3*(R:ℤ)*n - 3*(R:ℤ)*d
  charge : ∀ s, ∀ x ∈ Leaves P s, ∀ i t, validBundle (3*n) t = true →
    Proper label t → scale ≤ worth (v i) t → ¬ Covers P s x (req t) →
      3*(R:ℤ) - cap s i ≤ worth (price s x) t

theorem all_iff (v : Valuation) (a : Allocation) (t : ℤ) :
    allAtLeast v t a = true ↔ ∀ b ∈ a, t ≤ worth v b := by
  induction a with
  | nil => simp [allAtLeast]
  | cons x xs ih => simp only [allAtLeast, Bool.and_eq_true, decide_eq_true_eq, ih,
      List.forall_mem_cons]

theorem repeated_eq (t : ℤ) (n : ℕ) : repeated t n = t*n := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated, ih, Nat.cast_succ]
    ring

theorem exact_mms {n m : ℕ} {v : Valuation} {s : ℤ}
    (hn : 0 < n) (he : ExactTriples n m v s) : IsMMS n m v s := by
  obtain ⟨p,hp,he⟩ := he
  have hh : ∀ b ∈ p, worth v b = s := by
    intro b hb
    exact (of_decide_eq_true (List.all_eq_true.mp he b hb)).2
  apply mms_from_average v n m s hn _ p hp
  · exact (all_iff _ _ _).mpr (fun b hb => (hh b hb).ge)
  · rw [← worth_perm v hp.2, ← total_eq_flatten, ← hp.1]
    clear he hp
    induction p with
    | nil => rfl
    | cons b p ih =>
      rw [totalWorth, List.length_cons, repeated, hh b (by simp)]
      exact congrArg (s+·) (ih (fun x hx => hh x (by simp [hx])))

theorem charges {d n R a b : ℕ} {P : Trees.Pair d} (C : Local P n R a b)
    (s : Bool) (x : Trace) (hx : x ∈ Leaves P s) (i : Bool) (p : Allocation)
    (hv : ∀ t ∈ p, validBundle (3*n) t = true)
    (hp : ∀ t ∈ p, Proper C.label t)
    (hh : ∀ t ∈ p, C.scale ≤ worth (C.v i) t)
    (hm : ∀ t ∈ p, ¬ Covers P s x (C.req t)) :
    (3*(R:ℤ)-cap s i)*p.length ≤ worth (C.price s x) (flatten p) := by
  rw [← repeated_eq, ← total_eq_flatten]
  apply allAtLeast_total
  exact (all_iff _ _ _).mpr fun t ht =>
    C.charge s x hx i t (hv t ht) (hp t ht) (hh t ht) (hm t ht)

theorem charge_arithmetic (n R d c t u v : ℕ) (s : Bool)
    (hn : n = 5*(R*d)+t) (hu : u ≤ n/2) (hv : v ≤ n-n/2)
    (hl : n ≤ (u+v)+37*c)
    (hc : (3*(R:ℤ)-cap s true)*u + (3*(R:ℤ)-cap s false)*v ≤
      3*(R:ℤ)*n-3*(R:ℤ)*d) :
    (R:ℤ)*((d:ℤ)-222*c) ≤ (t:ℤ)+1 := by
  have ht : 2*(cap s true*(u:ℤ)+cap s false*(v:ℤ)) ≤ (n:ℤ)+1 := by
    cases s <;> simp [cap] <;> omega
  have hm := Int.mul_le_mul_of_nonneg_left
    (show (n:ℤ) ≤ (u:ℤ)+v+37*c by omega) (show (0:ℤ) ≤ R by omega)
  have he : (n:ℤ) = 5*((R:ℤ)*d)+t := by exact_mod_cast hn
  linarith

theorem allocation_budget {d n R a b : ℕ} {P : Trees.Pair d} (C : Local P n R a b)
    (t : ℕ) (hn : n = 5*(R*d)+t)
    (p q : Allocation)
    (h : MeetsBoth (n/2) (n-n/2) (3*n) (C.v true) (C.v false) C.scale p q) :
    (R:ℤ)*((d:ℤ)-222*copyCost (3*n) (p++q)) ≤ (t:ℤ)+1 := by
  obtain ⟨hp,hq,hv,hp',hq'⟩ := h
  have vld := List.all_eq_true.mp hv
  have hlen : (p++q).length = n := by rw [List.length_append,hp,hq]; omega
  have shape : ∀ z ∈ p++q, Shape C.label z := by
    intro z hz
    have vz := vld z hz
    rcases List.mem_append.mp hz with h1|h2
    · exact C.shape true z vz ((all_iff _ _ _).mp hp' z h1)
    · exact C.shape false z vz ((all_iff _ _ _).mp hq' z h2)
  obtain ⟨r,hs,hd,hproper,hl⟩ := retain C.label n _ hlen hv C.labels C.total shape
  obtain ⟨u,v,rfl,hu,hv'⟩ := List.sublist_append_iff.mp hs
  have vu := fun z hz => vld z (List.mem_append_left q (hu.subset hz))
  have vv := fun z hz => vld z (List.mem_append_right p (hv'.subset hz))
  have hbudget : Budgeted P.q P.h C.req (u++v) C.tokens :=
    ⟨C.supply,fun z hz => C.uses z (vld z (hs.subset hz)) (hproper z hz)⟩
  obtain ⟨s,x,hx,hm⟩ := request_missed P _ _ _ hbudget hd
  have h1 := charges C s x hx true u vu
    (fun t ht => hproper t (List.mem_append_left v ht))
    (fun t ht => (all_iff _ _ _).mp hp' t (hu.subset ht))
    (fun t ht => hm t (List.mem_append_left v ht))
  have h2 := charges C s x hx false v vv
    (fun t ht => hproper t (List.mem_append_right u ht))
    (fun t ht => (all_iff _ _ _).mp hq' t (hv'.subset ht))
    (fun t ht => hm t (List.mem_append_right u ht))
  have hlst := worth_nodup (C.price s x) (3*n) _ (C.nonneg s x hx) hd
    (fun g hg => flat_valid hv g ((flat_sub hs).subset hg))
  rw [flat_app, worth_append, C.mass s x hx] at hlst
  rw [List.length_append] at hl
  exact charge_arithmetic n R d _ t u.length v.length s hn
    (hu.length_le.trans hp.le) (hv'.length_le.trans hq.le) hl
    ((add_le_add h1 h2).trans hlst)

def Realization : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    let P := extract (show 1 ≤ d by omega) (build (2*d-1))
    ∀ R e a b : ℕ, 0 < a → 0 < b → stars P+e+1 < R →
      slots P.h P.q ≤ R*d → Nonempty (Local P (5*(R*d)+(stars P+e)) R a b)

/-- The exact target follows from the original-goods
construction. No assumption about all allocations occurs in Realization. -/
theorem main_of_realization (make : Realization) : MainTheoremTarget := by
  intro n L a b hL hlog ha hb
  let d := (L-2)/2
  obtain ⟨hd,hd',hlt⟩ := choose_d L hL
  let P := extract (show 1 ≤ d by unfold d; omega) (build (2*d-1))
  have hT : threshold d (stars P) (slots P.h P.q) < n :=
    (threshold_tower hd).trans_lt (hlog.2 _ hlt)
  obtain ⟨R,e,hn,hr,hp⟩ := params n d _ _ hd hT.le
  have hnpos : 0 < n := by omega
  obtain ⟨C⟩ : Nonempty (Local P n R a b) := by
    rw [hn]
    exact make d hd R e a b ha hb hr hp
  refine ⟨C.scale,C.v true,C.v false,C.positive,C.close true,C.close false,
    C.triples true,C.triples false,exact_mms hnpos (C.triples true),
    exact_mms hnpos (C.triples false),?_⟩
  intro u v h
  have hbudget := allocation_budget C (stars P+e) hn u v h
  have hfin := budget_elimination _ _ _ _ (by omega) (by omega) hbudget
  exact final_constant L d _ hd' (by omega)

end
end MMS
