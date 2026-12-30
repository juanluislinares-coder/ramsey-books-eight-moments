import Frontera
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Matrix Huella
set_option maxHeartbeats 8000000
def bits (q : List Nat) (d : Nat) : Nat := if d ∈ q then 1 else 0
def a26 (b : Bool) (i j : Nat) : Nat :=
 let d := (j+13-i%13)%13
 let n := [2,5,6,7,8,11]
 if i<13 && j<13 then bits [1,3,4,9,10,12] d
 else if i≥13 && j≥13 then bits n d
 else bits (if b then [0,1,2,4,6,7] else n) (if i<13 then d else (13-d)%13)

-- Each number packs 13 entries of the first row of a circulant block.
def filas : Bool → ℕ → ℕ × ℕ × ℕ × ℕ
| false, 1 => (1000000010001000000000000000000010001000000010000, 100000000000100010001000100000000000100000000, 100000000000100010001000100000000000100000000, 100000000000100010001000100000000000100000000)
| false, 2 => (5000500050005000500050005000500050005000500050012, 6000500060006000500050005000500060006000500060006, 6000500060006000500050005000500060006000500060006, 6000400060006000400040004000400060006000400060012)
| false, 3 => (70006400700070006400640064006400700070006400700060, 63007100630063007100710071007100630063007100630060, 63007100630063007100710071007100630063007100630060, 63007200630063007200720072007200630063007200630054)
| false, 4 => (794079307940794079307930793079307940794079307940846, 804078908040804078907890789078908040804078908040810, 804078908040804078907890789078908040804078908040810, 807077808070807077807780778077808070807077808070858)
| true, 1 => (1000000010001000000000000000000010001000000010000, 10001000000010000000100010001, 1000100000001000000010001000000000000000000000001, 100000000000100010001000100000000000100000000)
| true, 2 => (5000600040004000500060006000500040004000600050012, 6000600060006000600050005000600050006000500050005, 5000500060005000600050005000600060006000600060005, 6000500050005000400050005000400050005000500060012)
| true, 3 => (70006400730071006400620062006400710073006400700056, 63006200610062006400710071006300700063007100710072, 71007100630070006300710071006400620061006200630072, 63006900630065007200710071007200650063006900630058)
| true, 4 => (795080407750780079408090809079407800775080407950854, 804080608080806080207890789080407910804078907890787, 789078908040791080407890789080208060808080608040787, 808079507940791077907920792077907910794079508080850)
| _, _ => (0,0,0,0)

def cifra (b : Bool) (k i j : ℕ) : ℕ :=
 let z := filas b k
 let t := if i<13 then (if j<13 then z.1 else z.2.1)
          else (if j<13 then z.2.2.1 else z.2.2.2)
 (t / (10000^((j+13-i%13)%13))) % 10000

abbrev J26 := Fin 26
def G (b : Bool) : M J26 := Matrix.of fun i j => (a26 b i.val j.val:ℤ)
def C26 (b : Bool) (k : ℕ) : M J26 := Matrix.of fun i j => (cifra b k i.val j.val:ℤ)
def celda (b : Bool) (k l i j : ℕ) : ℕ := acc 26 fun r => cifra b k i r * cifra b l r j
def cuenta (b : Bool) (k l : ℕ) := acc 26 fun i => celda b k l i i

theorem simple26 (b : Bool) : Simple (G b) := by
  have f : ∀ t : Bool, ∀ i j : J26,
      (a26 t i.val j.val=0 ∨ a26 t i.val j.val=1) ∧
      a26 t i.val j.val=a26 t j.val i.val ∧ a26 t i.val i.val=0 := by decide +kernel
  constructor
  · intro i j
    rcases (f b i j).1 with q|q <;> simp [G,q]
  · intro i j;exact congrArg (Nat.cast (R:=ℤ)) (f b i j).2.1
  · intro i;simp only [G,of_apply,(f b i i).2.2,Nat.cast_zero]

lemma inicial26 (b : Bool) : G b=C26 b 1 := by
  have e : ∀ t : Bool, ∀ i j : J26,a26 t i.val j.val=cifra t 1 i.val j.val := by decide +kernel
  ext i j;exact congrArg (Nat.cast (R:=ℤ)) (e b i j)

lemma producto26 (b : Bool) (k l : ℕ) (i j : J26) :
    (C26 b k*C26 b l) i j=(celda b k l i.val j.val:ℤ) := by
  rw [mul_apply,celda,←accZ];simp [C26]

lemma certificado : ∀ b : Bool, ∀ k : Fin 3, ∀ i j : J26,
    celda b (k.val+1) 1 i.val j.val=cifra b (k.val+2) i.val j.val := by decide +kernel

lemma potencias (b : Bool) (k : ℕ) (hk : k<4) : G b^(k+1)=C26 b (k+1) := by
  induction k with
  | zero => simpa using inicial26 b
  | succ k ih =>
    rw [pow_succ,ih (by omega),inicial26]
    ext i j
    rw [producto26]
    exact congrArg (Nat.cast (R:=ℤ)) (certificado b ⟨k,by omega⟩ i j)

lemma trazas26 (b : Bool) (k l : ℕ) (hk : k<4) (hl : l<4) :
    (G b^(k+1+(l+1))).trace=(cuenta b (k+1) (l+1):ℤ) := by
  rw [pow_add,potencias b k hk,potencias b l hl,trace,cuenta,←accZ]
  exact sum_congr rfl fun i _ => producto26 b _ _ i i


end
end Libro.Ocho

#print axioms Libro.Ocho.certificado
#print axioms Libro.Ocho.trazas26
