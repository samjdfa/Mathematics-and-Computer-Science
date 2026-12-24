import MMS.Base
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
set_option warningAsError true
namespace MMS
-- Safe total lookup for the explicitly generated examples.
def lookup (default : Int) : List Int → Nat → Int
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, k+1 => lookup default xs k


-- Local certificate for the 58-agent lower example. These are dual
-- weights, not the agents' valuations. The two choices correspond to
-- which side is forbidden to use the uniquely best D good.
structure CertRow where
  score1 : Int
  score2 : Int
  weight1 : Int
  weight2 : Int
  best : Bool

def CertRow.score (r : CertRow) (group1 : Bool) : Int :=
  if group1 then r.score1 else r.score2

def CertRow.weight (r : CertRow) (side1 : Bool) : Int :=
  if side1 then r.weight1 else r.weight2

def localCertificate (side1 group1 : Bool) (a b c : CertRow) : Prop :=
  0 ≤ a.score group1 + b.score group1 + c.score group1 →
  a.weight side1 + b.weight side1 + c.weight side1 ≤
    (if side1 = group1 then 1 else 0)

instance (s i : Bool) (a b c : CertRow) :
    Decidable (localCertificate s i a b c) := by
  unfold localCertificate
  infer_instance

def checkForm (side1 group1 : Bool) (A B C : List CertRow) : Bool :=
  A.all fun a => B.all fun b => C.all fun c =>
    decide (localCertificate side1 group1 a b c)

theorem all_sound {α : Type} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) (x : α) (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
      have hh : f a = true ∧ as.all f = true := by
        simpa [List.all] using h
      simp only [List.mem_cons] at hx
      rcases hx with he | hm
      · subst x
        exact hh.1
      · exact ih hh.2 hm

theorem checkForm_sound (s i : Bool) (A B C : List CertRow)
    (h : checkForm s i A B C = true)
    (a b c : CertRow) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    localCertificate s i a b c := by
  have h1 := all_sound (fun a => B.all fun b => C.all fun c =>
      decide (localCertificate s i a b c)) A h a ha
  have h2 := all_sound (fun b => C.all fun c =>
      decide (localCertificate s i a b c)) B h1 b hb
  have h3 := all_sound (fun c =>
      decide (localCertificate s i a b c)) C h2 c hc
  exact of_decide_eq_true h3

def allAtMost (v : Valuation) (t : Int) : Allocation → Bool
  | [] => true
  | b :: bs => decide (worth v b ≤ t) && allAtMost v t bs

theorem allAtMost_total (v : Valuation) (t : Int) (p : Allocation)
    (h : allAtMost v t p = true) :
    totalWorth v p ≤ repeated t p.length := by
  induction p with
  | nil => simp [repeated, totalWorth]
  | cons b bs ih =>
      have hh : worth v b ≤ t ∧ allAtMost v t bs = true := by
        simpa [allAtMost] using h
      have hrest := ih hh.2
      have hhead := hh.1
      simp only [List.length_cons, repeated, totalWorth]
      omega

theorem total_append (v : Valuation) (p q : Allocation) :
    totalWorth v (p ++ q) = totalWorth v p + totalWorth v q := by
  induction p with
  | nil => simp [totalWorth]
  | cons b bs ih => simp [totalWorth, ih, Int.add_assoc]

-- If individual dual inequalities hold, a partition cannot have more
-- total weight than the sum of the group caps.
theorem dual_obstruction (w : Valuation) (m : Nat) (p q : Allocation)
    (cap1 cap2 : Int)
    (hp : List.Perm (flatten (p ++ q)) (List.range m))
    (h1 : allAtMost w cap1 p = true)
    (h2 : allAtMost w cap2 q = true)
    (ht : repeated cap1 p.length + repeated cap2 q.length <
           worth w (List.range m)) : False := by
  have hleft := allAtMost_total w cap1 p h1
  have hright := allAtMost_total w cap2 q h2
  have heq := worth_perm w hp
  rw [← total_eq_flatten, total_append] at heq
  omega

namespace Nine

def unit : Int := 444000

def values1 : List Int := [182046, 182640, 183150, 173760, 142071, 140970, 141480, 141450, 128790, 128760, 168720, 168729, 169470, 164910, 155391, 154290, 154770, 154650, 124410, 124320, 190830, 120990, 119883, 119880, 119880, 119880, 119880]

def v1 : Valuation := lookup 0 values1

def values2 : List Int := [182040, 182049, 182790, 173790, 142071, 140970, 141450, 141330, 128850, 128760, 168726, 169320, 169830, 164880, 155391, 154290, 154800, 154770, 124350, 124320, 190830, 120990, 119883, 119880, 119880, 119880, 119880]

def v2 : Valuation := lookup 0 values2

def pi1 : Allocation := [[0, 4, 22], [1, 6, 23], [2, 5, 24], [3, 7, 8], [10, 15, 21], [11, 14, 25], [12, 17, 26], [13, 16, 19], [20, 9, 18]]

def pi2 : Allocation := [[0, 5, 21], [1, 4, 23], [2, 7, 24], [3, 6, 9], [10, 14, 22], [11, 16, 25], [12, 15, 26], [13, 17, 18], [20, 19, 8]]

def allocation1 : Allocation := [[0, 5, 21], [1, 4, 23], [2, 7, 24], [3, 6, 9]]

def allocation2 : Allocation := [[10, 14, 22], [11, 16, 25], [12, 15, 26], [13, 17, 18], [20, 19, 8]]

theorem partition1 : IsPartition 9 27 pi1 :=
  partition_of_check 9 27 pi1 (by decide) (by decide)

theorem exact1 : (pi1.all fun b => decide (b.length = 3 ∧ worth v1 b = unit)) = true := by decide

theorem average1 : worth v1 (List.range 27) = repeated unit 9 := by decide

theorem mms1 : IsMMS 9 27 v1 unit :=
  mms_from_average v1 9 27 unit (by decide) average1 pi1 partition1 (by decide)

theorem positive1 : (values1.all fun v => decide (0 < v ∧ 2*v < unit)) = true := by decide

theorem partition2 : IsPartition 9 27 pi2 :=
  partition_of_check 9 27 pi2 (by decide) (by decide)

theorem exact2 : (pi2.all fun b => decide (b.length = 3 ∧ worth v2 b = unit)) = true := by decide

theorem average2 : worth v2 (List.range 27) = repeated unit 9 := by decide

theorem mms2 : IsMMS 9 27 v2 unit :=
  mms_from_average v2 9 27 unit (by decide) average2 pi2 partition2 (by decide)

theorem positive2 : (values2.all fun v => decide (0 < v ∧ 2*v < unit)) = true := by decide

theorem fair : MeetsBoth 4 5 27 v1 v2 unit allocation1 allocation2 := by
  unfold MeetsBoth
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem copies : copyCost 27 (allocation1 ++ allocation2) = 0 := by decide

end Nine



namespace FiftyEight

def unit : Int := 1200000

def values1 : List Int := [492003, 492006, 492024, 492600, 492810, 493020, 493230, 493440, 493650, 493860, 494070, 494280, 494490, 495000, 468600, 468810, 469020, 469230, 469440, 469650, 469860, 470070, 470280, 470490, 383991, 383976, 383970, 381000, 383400, 383190, 382980, 382770, 382560, 382350, 382140, 381930, 381720, 381510, 383370, 383160, 382950, 382740, 382530, 382320, 382110, 381900, 381690, 381480, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 348030, 348000, 456000, 456009, 456024, 456030, 456750, 456960, 457170, 457380, 457590, 457800, 458010, 458220, 458430, 458640, 444630, 444840, 445050, 445260, 445470, 445680, 445890, 446100, 446310, 446520, 419991, 419976, 419970, 417000, 419370, 419160, 418950, 418740, 418530, 418320, 418110, 417900, 417690, 417480, 419250, 419040, 418830, 418620, 418410, 418200, 417990, 417780, 417570, 417360, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 336090, 336000, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 327000, 324027, 324003, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000]

def v1 : Valuation := lookup 0 values1

def values2 : List Int := [492000, 492009, 492024, 492030, 492750, 492960, 493170, 493380, 493590, 493800, 494010, 494220, 494430, 494640, 468630, 468840, 469050, 469260, 469470, 469680, 469890, 470100, 470310, 470520, 383991, 383976, 383970, 381000, 383370, 383160, 382950, 382740, 382530, 382320, 382110, 381900, 381690, 381480, 383250, 383040, 382830, 382620, 382410, 382200, 381990, 381780, 381570, 381360, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 348090, 348000, 456003, 456006, 456024, 456600, 456810, 457020, 457230, 457440, 457650, 457860, 458070, 458280, 458490, 459000, 444600, 444810, 445020, 445230, 445440, 445650, 445860, 446070, 446280, 446490, 419991, 419976, 419970, 417000, 419400, 419190, 418980, 418770, 418560, 418350, 418140, 417930, 417720, 417510, 419370, 419160, 418950, 418740, 418530, 418320, 418110, 417900, 417690, 417480, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 336030, 336000, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 515910, 327000, 324027, 324003, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000, 324000]

def v2 : Valuation := lookup 0 values2

def pi1 : Allocation := [[0, 26, 147], [1, 24, 148], [2, 25, 149], [3, 28, 150], [4, 29, 151], [5, 30, 152], [6, 31, 153], [7, 32, 154], [8, 33, 155], [9, 34, 156], [10, 35, 157], [11, 36, 158], [12, 37, 159], [13, 27, 160], [14, 38, 48], [15, 39, 50], [16, 40, 52], [17, 41, 54], [18, 42, 56], [19, 43, 58], [20, 44, 60], [21, 45, 62], [22, 46, 64], [23, 47, 66], [68, 95, 146], [69, 92, 161], [70, 93, 162], [71, 94, 163], [72, 106, 164], [73, 107, 165], [74, 108, 166], [75, 109, 167], [76, 110, 168], [77, 111, 169], [78, 112, 170], [79, 113, 171], [80, 114, 172], [81, 115, 173], [82, 96, 117], [83, 97, 119], [84, 98, 121], [85, 99, 123], [86, 100, 125], [87, 101, 127], [88, 102, 129], [89, 103, 131], [90, 104, 133], [91, 105, 135], [136, 49, 116], [137, 51, 118], [138, 53, 120], [139, 55, 122], [140, 57, 124], [141, 59, 126], [142, 61, 128], [143, 63, 130], [144, 65, 132], [145, 67, 134]]

def pi2 : Allocation := [[0, 27, 146], [1, 24, 149], [2, 25, 150], [3, 26, 151], [4, 38, 152], [5, 39, 153], [6, 40, 154], [7, 41, 155], [8, 42, 156], [9, 43, 157], [10, 44, 158], [11, 45, 159], [12, 46, 160], [13, 47, 161], [14, 28, 49], [15, 29, 51], [16, 30, 53], [17, 31, 55], [18, 32, 57], [19, 33, 59], [20, 34, 61], [21, 35, 63], [22, 36, 65], [23, 37, 67], [68, 94, 147], [69, 92, 148], [70, 93, 162], [71, 96, 163], [72, 97, 164], [73, 98, 165], [74, 99, 166], [75, 100, 167], [76, 101, 168], [77, 102, 169], [78, 103, 170], [79, 104, 171], [80, 105, 172], [81, 95, 173], [82, 106, 116], [83, 107, 118], [84, 108, 120], [85, 109, 122], [86, 110, 124], [87, 111, 126], [88, 112, 128], [89, 113, 130], [90, 114, 132], [91, 115, 134], [136, 117, 48], [137, 119, 50], [138, 121, 52], [139, 123, 54], [140, 125, 56], [141, 127, 58], [142, 129, 60], [143, 131, 62], [144, 133, 64], [145, 135, 66]]

def allocation1 : Allocation := [[68, 95, 146], [69, 92, 160], [70, 93, 161], [71, 94, 162], [72, 106, 163], [73, 107, 164], [74, 108, 165], [75, 109, 166], [76, 110, 167], [77, 111, 168], [78, 112, 169], [79, 113, 170], [80, 114, 171], [81, 115, 172], [82, 96, 117], [83, 97, 119], [84, 98, 121], [85, 99, 123], [86, 100, 125], [87, 101, 127], [88, 102, 129], [89, 103, 131], [90, 104, 133], [91, 105, 135], [136, 48, 116], [137, 50, 118], [138, 52, 120], [139, 54, 122], [140, 56, 124]]

def allocation2 : Allocation := [[0, 27, 146], [1, 24, 147], [2, 25, 148], [3, 26, 149], [4, 38, 150], [5, 39, 151], [6, 40, 152], [7, 41, 153], [8, 42, 154], [9, 43, 155], [10, 44, 156], [11, 45, 157], [12, 46, 158], [13, 47, 159], [14, 28, 49], [15, 29, 51], [16, 30, 53], [17, 31, 55], [18, 32, 57], [19, 33, 59], [20, 34, 61], [21, 35, 63], [22, 36, 65], [23, 37, 67], [141, 58, 126], [142, 60, 128], [143, 62, 130], [144, 64, 132], [145, 66, 134]]

theorem partition1 : IsPartition 58 174 pi1 :=
  partition_of_check 58 174 pi1 (by decide) (by decide)

theorem exact1 : (pi1.all fun b => decide (b.length = 3 ∧ worth v1 b = unit)) = true := by decide

theorem average1 : worth v1 (List.range 174) = repeated unit 58 := by decide

theorem mms1 : IsMMS 58 174 v1 unit :=
  mms_from_average v1 58 174 unit (by decide) average1 pi1 partition1 (by decide)

theorem positive1 : (values1.all fun v => decide (0 < v ∧ 2*v < unit)) = true := by decide

theorem partition2 : IsPartition 58 174 pi2 :=
  partition_of_check 58 174 pi2 (by decide) (by decide)

theorem exact2 : (pi2.all fun b => decide (b.length = 3 ∧ worth v2 b = unit)) = true := by decide

theorem average2 : worth v2 (List.range 174) = repeated unit 58 := by decide

theorem mms2 : IsMMS 58 174 v2 unit :=
  mms_from_average v2 58 174 unit (by decide) average2 pi2 partition2 (by decide)

theorem positive2 : (values2.all fun v => decide (0 < v ∧ 2*v < unit)) = true := by decide

theorem fair : MeetsBoth 29 29 174 v1 v2 unit allocation1 allocation2 := by
  unfold MeetsBoth
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem copies : copyCost 174 (allocation1 ++ allocation2) = 1 := by decide

end FiftyEight



namespace FiftyEightDual

def d : List CertRow := [⟨0, 0, 0, 0, false⟩, ⟨1, 1, 0, 0, false⟩, ⟨9, 9, 0, 0, false⟩, ⟨1000, 1000, 0, 0, true⟩]

def p2 : List CertRow := [⟨0, 0, 0, 0, false⟩, ⟨30, 10, 0, -1, false⟩]

def p1 : List CertRow := [⟨0, 0, 0, 0, false⟩, ⟨10, 30, -1, 0, false⟩]

def x1 : List CertRow := [⟨-1000, -1000, 42, 0, false⟩, ⟨-840, -880, 40, 0, false⟩, ⟨-830, -840, 38, 0, false⟩, ⟨-770, -810, 36, 0, false⟩, ⟨-760, -770, 34, 0, false⟩, ⟨-700, -740, 32, 0, false⟩, ⟨-690, -700, 30, 0, false⟩, ⟨-630, -670, 28, 0, false⟩, ⟨-620, -630, 26, 0, false⟩, ⟨-560, -600, 24, 0, false⟩, ⟨-550, -560, 22, 0, false⟩, ⟨-490, -530, 20, 0, false⟩, ⟨-480, -490, 18, 0, false⟩, ⟨-420, -460, 16, 0, false⟩, ⟨-410, -420, 14, 0, false⟩, ⟨-350, -390, 12, 0, false⟩, ⟨-340, -350, 10, 0, false⟩, ⟨-280, -320, 8, 0, false⟩, ⟨-270, -280, 6, 0, false⟩, ⟨-210, -250, 4, 0, false⟩, ⟨-200, -210, 2, 0, false⟩, ⟨-10, -10, 0, 0, false⟩, ⟨-8, -8, 0, 0, false⟩, ⟨-3, -3, 0, 0, false⟩]

def x2 : List CertRow := [⟨-1000, -1000, 0, 42, false⟩, ⟨-880, -840, 0, 40, false⟩, ⟨-840, -830, 0, 38, false⟩, ⟨-810, -770, 0, 36, false⟩, ⟨-770, -760, 0, 34, false⟩, ⟨-740, -700, 0, 32, false⟩, ⟨-700, -690, 0, 30, false⟩, ⟨-670, -630, 0, 28, false⟩, ⟨-630, -620, 0, 26, false⟩, ⟨-600, -560, 0, 24, false⟩, ⟨-560, -550, 0, 22, false⟩, ⟨-530, -490, 0, 20, false⟩, ⟨-490, -480, 0, 18, false⟩, ⟨-460, -420, 0, 16, false⟩, ⟨-420, -410, 0, 14, false⟩, ⟨-390, -350, 0, 12, false⟩, ⟨-350, -340, 0, 10, false⟩, ⟨-320, -280, 0, 8, false⟩, ⟨-280, -270, 0, 6, false⟩, ⟨-250, -210, 0, 4, false⟩, ⟨-210, -200, 0, 2, false⟩, ⟨-10, -10, 0, 0, false⟩, ⟨-8, -8, 0, 0, false⟩, ⟨-3, -3, 0, 0, false⟩]

def y2 : List CertRow := [⟨210, 200, 0, -2, false⟩, ⟨280, 270, 0, -6, false⟩, ⟨350, 340, 0, -10, false⟩, ⟨420, 410, 0, -14, false⟩, ⟨490, 480, 0, -18, false⟩, ⟨560, 550, 0, -22, false⟩, ⟨630, 620, 0, -26, false⟩, ⟨700, 690, 0, -30, false⟩, ⟨770, 760, 0, -34, false⟩, ⟨840, 830, 0, -38, false⟩]

def z2 : List CertRow := [⟨0, 1, 0, 0, false⟩, ⟨3, 2, 0, 0, false⟩, ⟨8, 8, 0, 0, false⟩, ⟨10, 200, 0, -1, false⟩, ⟨250, 270, 0, -5, false⟩, ⟨320, 340, 0, -9, false⟩, ⟨390, 410, 0, -13, false⟩, ⟨460, 480, 0, -17, false⟩, ⟨530, 550, 0, -21, false⟩, ⟨600, 620, 0, -25, false⟩, ⟨670, 690, 0, -29, false⟩, ⟨740, 760, 0, -33, false⟩, ⟨810, 830, 0, -37, false⟩, ⟨880, 1000, 0, -42, false⟩]

def y1 : List CertRow := [⟨200, 210, -2, 0, false⟩, ⟨270, 280, -6, 0, false⟩, ⟨340, 350, -10, 0, false⟩, ⟨410, 420, -14, 0, false⟩, ⟨480, 490, -18, 0, false⟩, ⟨550, 560, -22, 0, false⟩, ⟨620, 630, -26, 0, false⟩, ⟨690, 700, -30, 0, false⟩, ⟨760, 770, -34, 0, false⟩, ⟨830, 840, -38, 0, false⟩]

def z1 : List CertRow := [⟨1, 0, 0, 0, false⟩, ⟨2, 3, 0, 0, false⟩, ⟨8, 8, 0, 0, false⟩, ⟨200, 10, -1, 0, false⟩, ⟨270, 250, -5, 0, false⟩, ⟨340, 320, -9, 0, false⟩, ⟨410, 390, -13, 0, false⟩, ⟨480, 460, -17, 0, false⟩, ⟨550, 530, -21, 0, false⟩, ⟨620, 600, -25, 0, false⟩, ⟨690, 670, -29, 0, false⟩, ⟨760, 740, -33, 0, false⟩, ⟨830, 810, -37, 0, false⟩, ⟨1000, 880, -42, 0, false⟩]

def ww : List CertRow := [⟨-30, -30, 1, 1, false⟩]

def weights1 : List Int := [0, 0, 0, -1, -5, -9, -13, -17, -21, -25, -29, -33, -37, -42, -2, -6, -10, -14, -18, -22, -26, -30, -34, -38, 0, 0, 0, 42, 2, 6, 10, 14, 18, 22, 26, 30, 34, 38, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem weight1_total : worth (lookup 0 weights1) (List.range 174) = 30 := by decide

theorem check_1_1_z1 : checkForm true true z1 x1 (d.filter fun r => !r.best) = true := by decide

theorem check_1_2_z1 : checkForm true false z1 x1 (d.filter fun r => !r.best) = true := by decide

theorem check_1_1_z2 : checkForm true true z2 x2 d = true := by decide

theorem check_1_2_z2 : checkForm true false z2 x2 d = true := by decide

theorem check_1_1_y1 : checkForm true true y1 x1 p1 = true := by decide

theorem check_1_2_y1 : checkForm true false y1 x1 p1 = true := by decide

theorem check_1_1_y2 : checkForm true true y2 x2 p2 = true := by decide

theorem check_1_2_y2 : checkForm true false y2 x2 p2 = true := by decide

theorem check_1_1_ww : checkForm true true ww p1 p2 = true := by decide

theorem check_1_2_ww : checkForm true false ww p1 p2 = true := by decide

def weights2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -5, -9, -13, -17, -21, -25, -29, -33, -37, -42, -2, -6, -10, -14, -18, -22, -26, -30, -34, -38, 0, 0, 0, 42, 2, 6, 10, 14, 18, 22, 26, 30, 34, 38, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem weight2_total : worth (lookup 0 weights2) (List.range 174) = 30 := by decide

theorem check_2_1_z1 : checkForm false true z1 x1 d = true := by decide

theorem check_2_2_z1 : checkForm false false z1 x1 d = true := by decide

theorem check_2_1_z2 : checkForm false true z2 x2 (d.filter fun r => !r.best) = true := by decide

theorem check_2_2_z2 : checkForm false false z2 x2 (d.filter fun r => !r.best) = true := by decide

theorem check_2_1_y1 : checkForm false true y1 x1 p1 = true := by decide

theorem check_2_2_y1 : checkForm false false y1 x1 p1 = true := by decide

theorem check_2_1_y2 : checkForm false true y2 x2 p2 = true := by decide

theorem check_2_2_y2 : checkForm false false y2 x2 p2 = true := by decide

theorem check_2_1_ww : checkForm false true ww p1 p2 = true := by decide

theorem check_2_2_ww : checkForm false false ww p1 p2 = true := by decide

end FiftyEightDual

-- The exact lower-bound claim for the published 58-agent data.
-- See Finite.minimum in MMS.Lower58 for the proof.
def FiftyEightLowerTarget : Prop :=
  ∀ a1 a2 : Allocation,
    MeetsBoth 29 29 174 FiftyEight.v1 FiftyEight.v2 FiftyEight.unit a1 a2 →
    1 ≤ copyCost 174 (a1 ++ a2)


end MMS
