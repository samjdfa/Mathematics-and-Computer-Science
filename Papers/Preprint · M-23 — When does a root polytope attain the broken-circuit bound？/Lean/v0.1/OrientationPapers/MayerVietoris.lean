import OrientationPapers.ResolutionAssembly
import OrientationPapers.RelativeLink

namespace Papers.StressChase

private theorem coordinateMap_add {A B : CoordinateChain} (F : Map A.asChain B.asChain)
    (n : ℕ) (a b : A.basis n → Int) :
    F.toFun n (fun i => a i+b i)=fun i => F.toFun n a i+F.toFun n b i := by
  have h := F.sub n a (A.asChain.sub n (A.asChain.zero n) b)
  have neg := F.sub n (A.asChain.zero n) b
  rw [F.zero] at neg
  change F.toFun n (fun i => a i-(0-b i))=fun i => F.toFun n a i-F.toFun n (fun j => 0-b j) i at h
  change F.toFun n (fun j => 0-b j)=(fun i => 0-F.toFun n b i) at neg
  rw [neg] at h
  simpa only [Int.zero_sub,Int.sub_neg] using h

/-- A cycle in the middle can be lifted from the right, corrected
by an image from the left, and made into an actual middle
boundary. This is the remaining short-exact-sequence chase. -/
theorem coordinate_exact_middle {A B C : CoordinateChain}
    (seq : ShortExact A.asChain B.asChain C.asChain) (n : ℕ)
    (left : ExactAt A.asChain n) (right : ExactAt C.asChain n) :
    ExactAt B.asChain n := by
  have solve (b : B.basis n → Int) (c : C.basis (n+1) → Int)
      (hc : C.boundary n c=seq.project.toFun n b)
      (closed : ∀ a : A.basis n → Int, seq.inject.toFun n a=
        (fun i => b i-B.boundary n (Classical.choose (seq.onto (n+1) c)) i) →
        ∃ a' : A.basis (n+1) → Int, A.boundary n a'=a) :
      ∃ y, B.boundary n y=b := by
    classical
    let lift := Classical.choose (seq.onto (n+1) c)
    have lifteq : seq.project.toFun (n+1) lift=c := Classical.choose_spec (seq.onto (n+1) c)
    let corrected := B.asChain.sub n b (B.asChain.d n lift)
    have disappears : seq.project.toFun n corrected=C.asChain.zero n := by
      rw [corrected,seq.project.sub,← seq.project.comm,lifteq,hc,C.asChain.sub_self]
    obtain ⟨a,ha⟩ := (seq.kernel n corrected).mp disappears
    obtain ⟨pre,hpre⟩ := closed a ha
    refine ⟨fun i => seq.inject.toFun (n+1) pre i+lift i,?_⟩
    rw [B.add]
    have h : B.boundary n (seq.inject.toFun (n+1) pre) = seq.inject.toFun n a := by
      rw [show B.boundary n (seq.inject.toFun (n+1) pre) = seq.inject.toFun n (A.boundary n pre)
        from seq.inject.comm n pre,hpre]
    rw [h,ha]
    funext i
    change b i-B.boundary n lift i+B.boundary n lift i=b i
    omega
  cases n with
  | zero =>
    intro b
    obtain ⟨c,hc⟩ := right (seq.project.toFun 0 b)
    exact solve b c hc (fun a _ => left a)
  | succ n =>
    intro b closed
    have cclosed : C.boundary n (seq.project.toFun (n+1) b)=fun _ => 0 := by
      change C.asChain.d n (seq.project.toFun (n+1) b)=C.asChain.zero n
      rw [seq.project.comm,closed,seq.project.zero]
    obtain ⟨c,hc⟩ := right _ cclosed
    apply solve b c hc
    intro a repr
    apply left a
    apply seq.inj n
    change seq.inject.toFun n (A.boundary n a)=seq.inject.toFun n (A.asChain.zero n)
    rw [seq.inject.zero,← seq.inject.comm]
    change B.boundary n (seq.inject.toFun (n+1) a)=(fun _ => 0)
    rw [repr,B.sub,B.sq]
    exact funext fun j => by simpa using congrFun closed j

/-- The shelling induction glues a Cohen–Macaulay piece to the
accumulated complex along a codimension-one Cohen–Macaulay
intersection. The augmented Mayer–Vietoris calculation also
covers an empty intersection at the lowest rank. -/
theorem shelling_glue_exact {intersection disjoint union : CoordinateChain}
    (glue : ShortExact intersection.asChain disjoint.asChain union.asChain) (d : ℕ)
    (pieces : ∀ j<d, ExactAt disjoint.asChain j)
    (attaching : ∀ j, j+1<d → ExactAt intersection.asChain j) :
    ∀ j<d, ExactAt union.asChain j :=
  relative_link_vanishes glue d pieces attaching

end Papers.StressChase
