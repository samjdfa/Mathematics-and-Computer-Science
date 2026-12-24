import MMS.BookStocks

namespace MMS

open Trees

/-- The three manuscript counts give the literal 222 budget on the
numbered book, using a common family of labelled retained triples. -/
theorem realized_retained_budget {d R e n t c : ℕ}
    (P : Trees.Pair d) (hR : 0 < R)
    (L : Plan (frame P R hR) P.T P.q d e) (K : Plan (frame P R hR) P.U P.q d 0)
    (I : Good → Item) (hBook : (List.range (3*n)).map I = (book L K true).flatten)
    (hLength : (book L K true).length = n) (hPop : n = 5*(R*d)+t)
    (p : Allocation) (roles : ∀ i : Fin p.length, Roles I (p.get i))
    (group : Fin p.length → Bool)
    (hValid : validAllocation (3*n) p = true) (hDis : (flatten p).Nodup)
    (hItems : ∀ i g, g ∈ p.get i → (I g).valid (frame P R hR))
    (hScore : ∀ i, 0 ≤ tot ((p.get i).map I) (Item.score (frame P R hR) (group i)))
    (hRetain : n ≤ p.length+37*c)
    (hCap : ∀ s, 2*((Finset.univ : Finset (Fin p.length)).filter (fun i => group i=s)).card ≤ n+1) :
    (R:ℤ)*((d:ℤ)-222*c) ≤ t+1 := by
  classical
  let A := frame P R hR
  let loss (s : Bool) := ((missingHigh I p roles (3*n)).filter (fun g => HighSide s (I g))).card
  let w := ((missingHigh I p roles (3*n)).filter (fun g => HighW (I g))).card
  have ht : Tree A.h P.T := P.first
  have hu : Tree A.h P.U := P.second
  have hHi : (originalHigh I (3*n)).card = n := by
    rw [book_high_stock L K I hBook,hLength]
  have hLoss : loss true + loss false + w ≤ 37*c :=
    high_missing_budget I p roles _ _ c hValid hDis hHi hRetain
  obtain ⟨k,x,hx,hMiss⟩ := retained_requests_missed I p roles P hR hValid hDis
    (fun l hl => (book_mid_stock L K ht hu I hBook l hl).le)
  let u := point P.h (BaseRadix P) x
  obtain ⟨hT,hU⟩ : Bounded A.h A.B P.T ∧ Bounded A.h A.B P.U := radix_ok P.h P.T P.U
  have hbd : Bounded A.h A.B (Leaves P k) := by cases k; exact hU; exact hT
  have hul : u < A.M := by
    simpa [u,A,frame,Frame.M,addr,width] using (point_in hbd hx (Nat.zero_le A.h)).2
  have hPoint : u ∈ points A (if k then P.T else P.U) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hb := fixed_side_best I p roles group A (3*n) d k u hul hValid hDis hItems hScore hMiss
    (book_best_stock L K ht hu I hBook) (book_tree_stock L K ht hu I hBook k u hul.le hPoint).ge
  let s := !k
  have hPrefix (j : ℕ) (hj : j < R) :
      d-(loss s+loss k) ≤ (countedZ I p roles group s j).card ∧
      d-(loss s+loss k) ≤ (countedY I p roles group s j).card := by
    obtain ⟨hFirst,hSecond⟩ := book_index_stocks L K ht hu I hBook s j hj
    exact actual_two_prefix_counts I p roles group A (3*n) d s j hj hValid hDis
      hItems hScore (loss s) (loss k) le_rfl hb
      (book_plus_stock L K ht hu I hBook s j hj) hFirst.ge hSecond.ge
  let q₀ := loss s+loss k
  have hq : q₀+w ≤ 37*c := by cases k <;> simp [q₀,s] <;> omega
  let N := ((Finset.univ : Finset (Fin p.length)).filter (fun i => group i=s)).card
  let U := R*(d-q₀)
  have hThree : U+U+(U-w) ≤ N :=
    three_retained_counts I p roles group A (3*n) R d (loss s) (loss k) s (R*d) rfl
      hValid hDis hScore (fun j hj => (hPrefix j hj).1) (fun j hj => (hPrefix j hj).2)
      (book_preferred_stock L K ht hu I hBook s) (book_W_stock L K I hBook)
  by_cases hqd : q₀ ≤ d
  · have he : (U:ℤ) = (R:ℤ)*d-(R:ℤ)*q₀ := by dsimp [U]; push_cast [Nat.cast_sub hqd]; ring
    have hww : (R:ℤ)*d-(R:ℤ)*q₀-w ≤ ((U-w:ℕ):ℤ) := by rw [← he]; omega
    have hCap' : 2*(N:ℤ) ≤ 5*((R:ℤ)*d)+t+1 := by
      have hc : 2*N ≤ n+1 := hCap s
      rw [hPop] at hc
      exact_mod_cast hc
    exact necessary_budget R d t c q₀ w U U (U-w:ℕ) N (by omega) (by positivity)
      (by exact_mod_cast hq) he.ge he.ge hww (by exact_mod_cast hThree) hCap'
  · have hNeg : (d:ℤ)-222*c ≤ 0 := by omega
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hNeg).trans (by positivity)

end MMS
