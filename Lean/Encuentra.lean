import Std
def dif (s : List Nat) (d : Nat) := (s.filter fun x => (x+d)%13 ∈ s).length
def sim (x : List Nat) := x ++ x.map fun i => 13-i
def fila (s : List Nat) := (List.range 6).map fun j => dif s (j+1)
def mira (n : Nat) := (List.range n).map fun i => i+1
def explora : IO Unit := do
 let l := (mira 6)
 for i in l do
  for j in l do
   for k in l do
    if i<j && j<k then
     let a:=sim [i,j,k]
     for b in List.range 4096 do
      let s:= (mira 12).filter fun t => b.testBit (t-1)
      if s.length=5 then
       let y:=0::s
       let u:= l.map fun d => dif a d + dif y d + (if d ∈ a then 1 else 0)
       if u.all (fun x => x==5 || x==6) then
         let z:=sim <| l.filter fun d => u[d-1]! == 5
         if ((z.map (dif z)).sum == 12) && !(l.all (fun d => dif z d + (if d ∈ z then 1 else 0) == 3)) then
           IO.println s!"A={a}, Y={y}, U={z}, CA={fila a}, CY={fila y}, CU={fila z}"
           return
#eval explora
