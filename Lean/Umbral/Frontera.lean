import Ciclos
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Libro.Huella Matrix
set_option maxHeartbeats 5000000
def acc : ℕ → (ℕ → ℕ) → ℕ
| 0, _ => 0
| k+1, f => acc k f + f k

lemma accZ (n : ℕ) (f : ℕ → ℕ) : (∑ i : Fin n, (f i.val:ℤ)) = (acc n f:ℤ) := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,acc,Nat.cast_add]

def grupo (b : Bool) (i : ℕ) :=
  if b then (if i=7 then 8 else if i=8 then 7 else if i=9 then 10 else if i=10 then 9 else i)%6
  else i%6

def arista (b : Bool) (i j : ℕ) : ℕ :=
  if i=j then 0 else if (i+1)%18=j ∨ (j+1)%18=i ∨ grupo b i=grupo b j then 1 else 0

def F18 (b : Bool) : M (Fin 18) := Matrix.of fun i j => (arista b i.val j.val:ℤ)
def comunes (b : Bool) (i j : ℕ) := acc 18 fun k => arista b i k * arista b k j
def t18 (b : Bool) := acc 18 fun i => acc 18 fun j => comunes b i j * arista b j i
def q18 (b : Bool) := acc 18 fun i => acc 18 fun j =>
    if i=j then 0 else comunes b i j*(comunes b i j-1)

lemma simple18 (b : Bool) : Simple (F18 b) := by
  constructor
  · intro i j; simp only [F18,of_apply,arista]; split_ifs <;> simp
  · intro i j
    simp only [F18,of_apply,arista,eq_comm (a:=j.val) (b:=i.val),
      eq_comm (a:=grupo b j.val) (b:=grupo b i.val)]
    split_ifs <;> first | rfl | tauto
  · intro i; simp [F18,arista]

lemma reg18 (b : Bool) : Reg 4 (F18 b) := by
  intro i
  have v : ∀ t : Bool, ∀ j : Fin 18, acc 18 (arista t j.val)=4 := by decide +kernel
  change (∑ j : Fin 18,(arista b i.val j.val:ℤ))=4
  rw [accZ,v];rfl

lemma caminos (b : Bool) (i j : Fin 18) :
    (F18 b*F18 b) i j = (comunes b i.val j.val:ℤ) := by
  rw [mul_apply,comunes,←accZ]
  simp [F18]

lemma mulNat (k : ℕ) : (k:ℤ)*((k:ℤ)-1)=((k*(k-1):ℕ):ℤ) := by
  cases k <;> simp

lemma tr18 (b : Bool) : seisT (F18 b)=(t18 b:ℤ) := by
  unfold seisT t18
  rw [←accZ]
  refine sum_congr rfl fun i _ => ?_
  rw [←accZ]
  simp only [caminos]
  simp only [F18,of_apply,Nat.cast_mul]

lemma cuadr18 (b : Bool) : ochoQ (F18 b)=(q18 b:ℤ) := by
  unfold ochoQ q18
  rw [←accZ]
  refine sum_congr rfl fun i _ => ?_
  rw [←accZ]
  refine sum_congr rfl fun j _ => ?_
  by_cases w : i=j
  · subst j; simp
  · have ne : i.val≠j.val := fun z => w (Fin.ext z)
    simp only [if_neg w,if_neg ne,caminos,mulNat]

theorem limites :
    (∀ b, Simple (F18 b) ∧ Reg 4 (F18 b) ∧ seisT (F18 b)=36) ∧
    ochoQ (F18 false)=144 ∧ ochoQ (F18 true)=96 := by
  have t : ∀ b : Bool,t18 b=36 := by decide +kernel
  have q : q18 false=144 ∧ q18 true=96 := by decide +kernel
  refine ⟨fun b => ⟨simple18 b,reg18 b,?_⟩,?_,?_⟩
  · rw [tr18,t];rfl
  · rw [cuadr18,q.1];rfl
  · rw [cuadr18,q.2];rfl


end
end Libro.Ocho

#print axioms Libro.Ocho.limites
