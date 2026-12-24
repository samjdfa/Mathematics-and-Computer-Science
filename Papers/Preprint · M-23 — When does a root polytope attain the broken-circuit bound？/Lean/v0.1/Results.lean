import OrientationPapers

open Papers
/-- Computations display sample values. The general theorems are checked
by building the library, independently of this program. -/
def main : IO Unit := do
  IO.println s!"Bridge | signed square F(1-x) at x=0,1,2: {[0,1,2].map fun x => Bridge.F Bridge.square (1-x)}"
  IO.println s!"Root | K(2,3) acyclic peak: {Poles.vector 3 0 2}"
  IO.println s!"Root | unrestricted maxima: {Poles.vector 3 1 2}, {Poles.vector 3 1 3}"
  IO.println s!"Root | Appendix A, row 01/12: {Squares.printed 1 3}"
  IO.println s!"Root | Appendix A, row 01/22: {Squares.printed 1 4}"
  IO.println s!"Root | K(2,4) winning counts = {[(Poles.words 4).countP (Poles.oneWay 1), (Poles.words 4).countP (Poles.twoWay 1), (Poles.words 4).countP (Poles.twoWay 0)]}"
  IO.println s!"Root | two squares, path length 2, volumes = {[true,false].map fun g => Squares.volume 2 (Squares.peak g 2)}"
