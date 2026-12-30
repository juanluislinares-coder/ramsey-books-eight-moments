import Std
def bits (q : List Nat) (d : Nat) : Nat := if d ∈ q then 1 else 0
def a26 (b : Bool) (i j : Nat) : Nat :=
 let d := (j+13-i%13)%13
 let n := [2,5,6,7,8,11]
 if i<13 && j<13 then bits [1,3,4,9,10,12] d
 else if i≥13 && j≥13 then bits n d
 else bits (if b then [0,1,2,4,6,7] else n) (if i<13 then d else (13-d)%13)
def tabla (b : Bool) : IO Unit := do
 let mut A := a26 b
 for k in [1:5] do
   let mut xs : Array Nat := #[]
   for i in [0,13] do
    for j in [0,13] do
      let mut n := 0
      for d in [:13] do
        if A i (j+d) ≥ 10000 then throw (IO.userError "overflow")
        n := n+A i (j+d)*10000^d
      xs := xs.push n
   IO.println s!"| {b}, {k} => ({xs[0]!}, {xs[1]!}, {xs[2]!}, {xs[3]!})"
   let t := ((List.range 26).map fun i => ((List.range 26).map fun j =>
       ((List.range 26).map fun r => A i r * a26 b r j).sum).toArray).toArray
   A := fun i j => t[i]![j]!
#eval tabla false
#eval tabla true
