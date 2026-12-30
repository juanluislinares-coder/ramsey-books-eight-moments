import Std
-- Recuento directo sobre los 26 vértices, sin usar las correlaciones de las filas.
def ady (y : List Nat) (i j : Nat) : Int :=
  let d := (j+13-i%13)%13
  let q := [1,3,4,9,10,12]
  if i<13 && j<13 then if d ∈ q then 1 else 0
  else if i≥13 && j≥13 then if d≠0 && d ∉ q then 1 else 0
  else if (if i<13 then d else (13-d)%13) ∈ y then 1 else 0
abbrev Tabla := Array (Array Int)
def haz (f : Nat → Nat → Int) : Tabla :=
  ((List.range 26).map fun i => ((List.range 26).map (f i)).toArray).toArray
def mulT (a b : Tabla) : Tabla :=
  haz fun i j => ((List.range 26).map fun k => a[i]![k]! * b[k]![j]!).sum

def control26 (y : List Nat) : IO Unit := do
  let a := haz (ady y)
  let a2 := mulT a a
  let mut b := a
  let mut t : Array Int := #[]
  let mut red : Int := 0
  let mut blue : Int := 0
  let mut e : Int := 0
  for i in [:26] do
    if a[i]![i]! != 0 || a[i]!.toList.sum != 12 ||
       (a[i]!.toList.take 13).sum != 6 then throw (IO.userError "grado")
    for j in [:26] do
      if a[i]![j]! != a[j]![i]! then throw (IO.userError "simetría")
      if i != j then
        let z := a2[i]![j]! + a[i]![j]!
        e := e + (z-6)*(z-5)
        if a[i]![j]! == 1 then red := max red a2[i]![j]!
        else
          let cb := ((List.range 26).filter fun k =>
            i != k && j != k && a[i]![k]! == 0 && a[j]![k]! == 0).length
          blue := max blue (Int.ofNat cb)
  for _ in [:10] do
    t := t.push (((List.range 26).map fun i => b[i]![i]!).sum)
    b := mulT a b
  let d := haz fun i j => (if i==j then 12 else 6) - a2[i]![j]! - a[i]![j]!
  let d2 := mulT d d
  let w := haz fun i j => d2[i]![j]!+d[i]![j]!-(if i==j then 3 else 0)
  let w2 := mulT w w
  let dw := mulT d w2
  let tr := fun (r : Tabla) => ((List.range 26).map fun i => r[i]![i]!).sum
  IO.println s!"Y={y}, red={red}, blue={blue}, E={e}, trW²={tr w2}, H={6*tr w2-tr dw}"
  IO.println s!"T={t}"
#eval control26 [2,5,6,7,8,11]
#eval control26 [1,2,3,5,6,9]
#eval control26 [0,1,2,4,6,7]
