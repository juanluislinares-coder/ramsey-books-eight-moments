import Std
-- Enumerate unoriented simple cycles directly, retaining chords.
def edge (s : List Nat) (a b : Nat) : Bool := (b+13-a)%13 ∈ s
def key4 (a b c d : Nat) : Nat :=
  let y := fun i => (i+13-a)%13
  169 * min (y b) (y d) + 13 * y c + max (y b) (y d)
def report (s : List Nat) : IO Unit := do
  let mut ts := 0
  let mut qs := 0
  let mut reps := #[]
  let e := edge s
  for a in [:13] do
    for b in [:13] do
      if a<b && e a b then
        for c in [:13] do
          if a<c && e b c then
            if b<c && e c a then ts := ts+1
            for d in [:13] do
              if b<d && e c d && e d a then
                qs := qs+1
                let k := min (min (key4 a b c d) (key4 b c d a))
                             (min (key4 c d a b) (key4 d a b c))
                if !(reps.contains k) then reps := reps.push k
  IO.println s!"triangles={ts}, quadrangles={qs}, orbits={reps.size}"
  IO.println (reps.qsort (· < ·) |>.map fun k => [0,k/169,(k/13)%13,k%13])
  unless qs == 13*reps.size && ts == 26 do throw (IO.userError "count mismatch")
#eval report [2,5,6,7,8,11]
#eval report [3,4,5,8,9,10]
