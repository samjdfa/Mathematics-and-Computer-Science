import MMS.Requests
/-!
# Realization of the lower bound on the physical goods

Number the entries of the first schedule consecutively. Equal items
can have different numbers. Both schedules can now be realized on
this same inventory. A token is an actual numbered intermediate good.
-/
namespace MMS
open Trees List
open scoped Classical
noncomputable section

def tokens (I : Good → Item) (n k : ℕ) :=
  ((List.range (3*n)).filter (fun g => decide (I g = .boost (.mid k)))).toFinset

theorem coin_count (I : Good → Item) (k : ℕ) (ids : List Good) :
    (((ids.filter (fun g => decide (I g = .boost (.mid k)))).length : ℕ) : ℤ)
       = tot (ids.map I) (Item.coin k) := by
  induction ids with
  | nil => simp
  | cons x xs ih =>
    have h : Item.coin k (I x) = if I x = .boost (.mid k) then 1 else 0 := by
      cases I x with
      | boost g => cases g <;> simp [Item.coin]
      | _ => simp [Item.coin]
    rw [map_cons,tot_cons,h,← ih]
    by_cases he : I x = .boost (.mid k) <;> simp [he,add_comm]

def readGood (xs : List Item) (i : Good) := xs[i]?.getD .w
theorem read_all (xs : List Item) (m : ℕ) (h : xs.length = m) :
    (List.range m).map (readGood xs) = xs := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  rw [List.getElem_map,List.getElem_range]
  simp [readGood,List.getElem?_eq_getElem h2]

theorem schedule_totals (A : Frame) (i : Bool) (p : List (List Item))
    (h : ∀ l ∈ p, Precise A i l) :
    p.flatten.length = 3*p.length ∧ tot p.flatten Item.lab = 19*(p.length:ℤ) ∧
    ∀ g ∈ p.flatten, Item.valid A g := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨hx,h1,_,hv⟩,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨ha,hb,hc⟩ := ih hs
    rw [List.flatten_cons,length_append,tot_append,hx,ha,h1,hb,length_cons]
    refine ⟨by omega,by omega,?_⟩
    intro g hg
    exact (List.mem_append.mp hg).elim (hv g) (hc g)

theorem request_choice (A : Frame) (I : Good → Item) (n : ℕ)
    (ok : ∀ t : Bundle, validBundle (3*n) t = true → ∀ g ∈ t.map I, g.valid A) :
    ∃ req : Bundle → Request, ∀ l, validBundle (3*n) l = true →
      Proper (fun g => (I g).lab) l → Bill A I l (req l) := by
  refine Classical.axiomOfChoice (r := fun l o => validBundle (3*n) l = true →
    Proper (fun g => (I g).lab) l → Bill A I l o) ?_
  intro l
  by_cases h : validBundle (3*n) l = true ∧ Proper (fun g => (I g).lab) l
  · obtain ⟨o,ho⟩ := make_request A I l (ok l h.1) h.2
    exact ⟨o,fun _ _ => ho⟩
  · exact ⟨none,fun hv hp => False.elim (h ⟨hv,hp⟩)⟩

set_option maxHeartbeats 1000000 in
theorem realize_books {d : ℕ} (P : Trees.Pair d) (R e a b : ℕ) (ha : 0 < a) (hr : 0 < R) :
    Nonempty (Local P (5*(R*d)+(stars P+e)) R a b) := by
  let A := frame P R hr
  let n := 5*(R*d)+(stars P+e)
  have ht : Tree A.h P.T := P.first
  have hu : Tree A.h P.U := P.second
  obtain ⟨hb,hb'⟩ : Bounded A.h A.B P.T ∧ Bounded A.h A.B P.U := radix_ok P.h P.T P.U
  obtain ⟨L⟩ := make_plan A hb P.red e
  obtain ⟨K⟩ := make_plan A hb' P.blue 0
  have hlen : ∀ i, (book L K i).length = n := by
    intro i
    rw [book,List.length_append,List.length_append,side_len L ht,side_len K hu,length_replicate]
    change 2*(R*d)+d*(1+P.T.card)+slots P.h P.q+e +
      (2*(R*d)+d*(1+P.U.card)+slots P.h P.q+0)+ R*d = n
    unfold n stars
    ring
  let xs := (book L K true).flatten
  obtain ⟨hsize,hlabs,hgood⟩ := schedule_totals A true _ (book_exact L K hb hb' true)
  rw [hlen] at hsize hlabs
  let I := readGood xs
  have hall : (List.range (3*n)).map I = xs := read_all xs _ hsize
  have okI : ∀ g < 3*n, Item.valid A (I g) := by
    intro g hg
    apply hgood
    change I g ∈ xs
    rw [← hall]
    exact mem_map.mpr ⟨g,mem_range.mpr hg,rfl⟩
  have okT : ∀ t : Bundle, validBundle (3*n) t = true → ∀ g ∈ t.map I, Item.valid A g := by
    intro t ht g hg
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hg
    exact okI j ((valid_mem ht).2 j hj)
  have pointFact : ∀ s, ∀ x ∈ Leaves P s, point A.h A.B x < A.M ∧
      point A.h A.B x ∈ points A (if s then P.T else P.U) := by
    intro s x hx
    have bb : Bounded A.h A.B (Leaves P s) := by
      cases s
      · exact hb'
      · exact hb
    exact ⟨by simpa [Frame.M,addr,width] using (point_in bb hx (Nat.zero_le A.h)).2,
      Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨req,req_ok⟩ := request_choice A I n okT
  refine ⟨{
    scale := unit A b
    v := fun i g => value A b i (I g)
    label := fun g => (I g).lab
    price := fun s x g => Item.price A s (point A.h A.B x) (I g)
    req := req
    tokens := tokens I n
    positive := by unfold unit; have := cenPos A b; omega
    close := fun i g hg => tolerance A b a ha i _ (okI g hg)
    triples := ?_
    labels := fun g _ => lab_range (I g)
    total := ?_
    shape := fun i t hv h => shape_of_value A b I i t (okT t hv) h
    supply := ?_
    uses := ?_
    nonneg := fun s x _ g hg => price_nonneg A s _ _ (okI g hg)
    mass := ?_
    charge := ?_ }⟩
  · intro i
    exact exact_partition A b I i (book L K i) (hlen i)
      (by rw [hall]; exact same_book L K ht hu i) (book_exact L K hb hb' i)
  · rw [worth_tot I _ Item.lab,hall]
    exact hlabs
  · intro k hk
    have hc := coin_count I k (range (3*n))
    rw [hall] at hc
    rw [book_coin L K ht hu k hk] at hc
    apply (List.toFinset_card_le _).trans
    exact le_of_eq (Int.ofNat_inj.mp hc)
  · intro t hv hp s k r g hreq
    obtain ⟨hg,he⟩ := (req_ok t hv hp).1 s k r g hreq
    exact ⟨hg,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem_range.mpr ((valid_mem hv).2 g hg),decide_eq_true he⟩)⟩
  · intro s x hx
    rw [worth_tot I _ (Item.price A s _),hall]
    have hh := book_mass L K ht hu s _ (pointFact s x hx).1 (pointFact s x hx).2
    rw [hlen] at hh
    exact hh
  · intro s x hx i t hv hp hval hno
    rw [worth_tot I t (value A b i)] at hval
    rw [worth_tot I t (Item.price A s _)]
    have htest := (triple_test A b i (t.map I) (by rw [length_map,hp.1]) (okT t hv) hval).2
      (by rw [← worth_tot]; exact hp.2)
    exact (req_ok t hv hp).2 s _ (pointFact s x hx).1 i htest hno

theorem realization : Realization := by
  intro d hd P R e a b ha _ hr _
  exact realize_books P R e a b ha (by omega)

/-- The main lower bound with the original project statement. -/
theorem main : MainTheoremTarget := main_of_realization realization

end
end MMS
