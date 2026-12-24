import MMS.LiteralBudget

namespace MMS

open Trees List

private def retainedGroup (u v : Allocation) (i : Fin (u++v).length) : Bool :=
  decide (i.val < u.length)

private theorem retained_group_capacity (u v : Allocation) (s : Bool) :
    ((Finset.univ : Finset (Fin (u++v).length)).filter (fun i => retainedGroup u v i=s)).card ≤
      if s then u.length else v.length := by
  classical
  cases s
  · let S := (Finset.univ : Finset (Fin (u++v).length)).filter (fun i => retainedGroup u v i=false)
    let f (i : S) : Fin v.length := ⟨i.val.val-u.length,by
      have hi := i.val.isLt
      rw [List.length_append] at hi
      omega⟩
    have hf : Function.Injective f := by
      intro i j he
      have hi : u.length ≤ i.val.val := by
        simpa [retainedGroup] using (Finset.mem_filter.mp i.property).2
      have hj : u.length ≤ j.val.val := by
        simpa [retainedGroup] using (Finset.mem_filter.mp j.property).2
      have he' := congrArg Fin.val he
      change i.val.val-u.length = j.val.val-u.length at he'
      exact Subtype.ext (Fin.ext (by omega))
    simpa [S] using Fintype.card_le_of_injective f hf
  · let S := (Finset.univ : Finset (Fin (u++v).length)).filter (fun i => retainedGroup u v i=true)
    let f (i : S) : Fin u.length :=
      ⟨i.val.val,by simpa [retainedGroup] using (Finset.mem_filter.mp i.property).2⟩
    have hf : Function.Injective f := fun i j he => Subtype.ext (Fin.ext (congrArg Fin.val he))
    simpa [S] using Fintype.card_le_of_injective f hf

/-- Derive the literal copy inequality directly from an allocation
of the two realized valuations. Retention remembers each recipient's
group, and all charging uses the original numbered goods. -/
theorem realized_copy_budget {d R e n t : ℕ}
    (P : Trees.Pair d) (hR : 0 < R)
    (L : Plan (frame P R hR) P.T P.q d e) (K : Plan (frame P R hR) P.U P.q d 0)
    (hT : Bounded P.h (BaseRadix P) P.T) (hU : Bounded P.h (BaseRadix P) P.U)
    (I : Good → Item) (hBook : (List.range (3*n)).map I = (book L K true).flatten)
    (hLen : (book L K true).length = n) (hPop : n = 5*(R*d)+t)
    (b : ℕ) (p q : Allocation)
    (h : MeetsBoth (n/2) (n-n/2) (3*n)
      (fun g => value (frame P R hR) b true (I g))
      (fun g => value (frame P R hR) b false (I g))
      (unit (frame P R hR) b) p q) :
    (R:ℤ)*((d:ℤ)-222*copyCost (3*n) (p++q)) ≤ t+1 := by
  classical
  let A := frame P R hR
  let lab := fun g => (I g).lab
  let val := fun i g => value A b i (I g)
  obtain ⟨hp,hq,hValid,hpV,hqV⟩ := h
  obtain ⟨_,hLab,hItems⟩ := schedule_totals A true _ (book_exact L K hT hU true)
  have hLabel : worth lab (List.range (3*n)) = 19*(n:ℤ) := by
    rw [worth_tot I _ Item.lab,hBook,hLab,hLen]
  have hOK (l : Bundle) (hl : validBundle (3*n) l = true) :
      ∀ x ∈ l.map I, x.valid A := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    apply hItems
    rw [← hBook]
    exact List.mem_map.mpr ⟨g,List.mem_range.mpr ((valid_mem hl).2 g hg),rfl⟩
  have hShape : ∀ l ∈ p++q, Shape lab l := by
    intro l hl
    have hOK' := hOK l (List.all_eq_true.mp hValid _ hl)
    rcases List.mem_append.mp hl with hh | hh
    · exact shape_of_value A b I true l hOK' ((all_iff _ _ _).mp hpV l hh)
    · exact shape_of_value A b I false l hOK' ((all_iff _ _ _).mp hqV l hh)
  have hCount : (p++q).length = n := by rw [List.length_append,hp,hq]; omega
  obtain ⟨r,hsub,hNodup,hProper,hRetain⟩ := retain lab n (p++q) hCount hValid
    (fun g _ => lab_range (I g)) hLabel hShape
  obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp hsub
  have hVal : validAllocation (3*n) (u++v) = true :=
    List.all_eq_true.mpr (fun l hl => List.all_eq_true.mp hValid _ (hsub.subset hl))
  let roles (i : Fin (u++v).length) : Roles I ((u++v).get i) := Classical.choice (by
    have hh := hProper _ (List.get_mem (u++v) i)
    have hLab := hh.2
    rw [worth_tot I _ Item.lab] at hLab
    exact roles_of_label19 I _ hh.1 hLab)
  have hScores (i : Fin (u++v).length) :
      0 ≤ tot (((u++v).get i).map I) (Item.score A (retainedGroup u v i)) := by
    let l := (u++v).get i
    have hh := hProper l (List.get_mem _ i)
    have hItem := hOK l (List.all_eq_true.mp hVal _ (List.get_mem _ i))
    have hWorth : unit A b ≤ worth (val (retainedGroup u v i)) l := by
      by_cases hi : i.val < u.length
      · have hl : l ∈ u := by
          rw [l,List.get_append_left hi]
          exact List.get_mem _ _
        simpa [retainedGroup,hi,val] using (all_iff _ _ _).mp hpV l (hu.subset hl)
      · have hl : l ∈ v := by
          rw [l,List.get_append_right (by omega)]
          exact List.get_mem _ _
        simpa [retainedGroup,hi,val] using (all_iff _ _ _).mp hqV l (hv.subset hl)
    rw [worth_tot] at hWorth
    have h19 := hh.2
    rw [worth_tot I _ Item.lab] at h19
    exact (triple_test A b _ _ (by rw [List.length_map,hh.1]) hItem hWorth).2 h19
  have hCapacity (s : Bool) :
      2*((Finset.univ : Finset (Fin (u++v).length)).filter
        (fun i => retainedGroup u v i=s)).card ≤ n+1 := by
    have hc := retained_group_capacity u v s
    have hl := hu.length_le
    have hr := hv.length_le
    cases s <;> simp [hp,hq] at hc hl hr <;> omega
  exact realized_retained_budget P hR L K I hBook hLen hPop (u++v) roles (retainedGroup u v)
    hVal hNodup (fun i g hg => hOK _ (List.all_eq_true.mp hVal _ (List.get_mem _ i)) _
      (List.mem_map.mpr ⟨g,hg,rfl⟩)) hScores hRetain hCapacity

/-- The main theorem with the manuscript's three-count proof of the
copy lower bound on the physically numbered book. -/
theorem main_literal : MainTheoremTarget := by
  intro n L a b hL hlog ha hb
  let d := (L-2)/2
  obtain ⟨hd,hd',hlt⟩ := choose_d L hL
  let P := extract (show 1 ≤ d by unfold d; omega) (build (2*d-1))
  have hThreshold : threshold d (stars P) (slots P.h P.q) < n :=
    (threshold_tower hd).trans_lt (hlog.2 _ hlt)
  obtain ⟨R,e,hPop,hR,hSlots⟩ := params n d _ _ hd hThreshold.le
  have hR' : 0 < R := by omega
  let A := frame P R hR'
  have hT : Tree A.h P.T := P.first
  have hU : Tree A.h P.U := P.second
  obtain ⟨hBT,hBU⟩ : Bounded A.h A.B P.T ∧ Bounded A.h A.B P.U := radix_ok P.h P.T P.U
  obtain ⟨T⟩ := make_plan A hBT P.red e
  obtain ⟨U⟩ := make_plan A hBU P.blue 0
  have hLen (s : Bool) : (book T U s).length = n := by
    rw [book,List.length_append,List.length_append,side_len T hT,side_len U hU,List.length_replicate]
    change 2*(R*d)+d*(1+P.T.card)+slots P.h P.q+e +
      (2*(R*d)+d*(1+P.U.card)+slots P.h P.q+0)+R*d = n
    rw [hPop]
    unfold stars
    ring
  let xs := (book T U true).flatten
  let I := readGood xs
  obtain ⟨hSize,_,hItem⟩ := schedule_totals A true _ (book_exact T U hBT hBU true)
  rw [hLen] at hSize
  have hBook : (List.range (3*n)).map I = xs := read_all xs _ hSize
  have hExact (s : Bool) : ExactTriples n (3*n) (fun g => value A b s (I g)) (unit A b) :=
    exact_partition A b I s (book T U s) (hLen s)
      (by rw [hBook]; exact same_book T U hT hU s) (book_exact T U hBT hBU s)
  have hClose (s : Bool) : CloseToThird (fun g => value A b s (I g)) (3*n) a b (unit A b) := by
    intro g hg
    apply tolerance A b a ha s
    apply hItem
    rw [← hBook]
    exact List.mem_map.mpr ⟨g,List.mem_range.mpr hg,rfl⟩
  have hn : 0 < n := by omega
  refine ⟨unit A b,fun g => value A b true (I g),fun g => value A b false (I g),
    by unfold unit; have := cenPos A b; omega,hClose true,hClose false,
    hExact true,hExact false,exact_mms hn (hExact true),exact_mms hn (hExact false),?_⟩
  intro p q h
  have hBudget := realized_copy_budget P hR' T U hBT hBU I hBook (hLen true) hPop b p q h
  have hCopies := budget_elimination _ _ _ _ (by omega) (by omega) hBudget
  exact final_constant L d _ hd' (by omega)

end MMS
