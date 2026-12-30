import Frontera
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Prisma
open Huella Matrix

def extremos (i : ℕ) : ℕ × ℕ :=
 if i<6 then (i,(i+1)%6)
 else if i<12 then (i,6+(i+1)%6)
 else (i-12,i-6)

def arista (i j : ℕ) : ℕ :=
 let a := extremos i
 let b := extremos j
 if i=j then 0 else if a.1=b.1 ∨ a.1=b.2 ∨ a.2=b.1 ∨ a.2=b.2 then 1 else 0

def F18 : M (Fin 18) := Matrix.of fun i j => (arista i.val j.val:ℤ)
def comunes (i j : ℕ) := acc 18 fun k => arista i k * arista k j
def t18 := acc 18 fun i => acc 18 fun j => comunes i j * arista j i
def q18 := acc 18 fun i => acc 18 fun j =>
    if i=j then 0 else comunes i j*(comunes i j-1)

lemma simpleP : Simple F18 := by
  have h : ∀ i j : Fin 18, (arista i.val j.val=0 ∨ arista i.val j.val=1) ∧
      arista i.val j.val=arista j.val i.val ∧ arista i.val i.val=0 := by decide +kernel
  constructor
  · intro i j
    rcases (h i j).1 with q|q <;> simp [F18,q]
  · intro i j;exact congrArg (Nat.cast (R:=ℤ)) (h i j).2.1
  · intro i;simp only [F18,of_apply,(h i i).2.2,Nat.cast_zero]

lemma regP : Reg 4 F18 := by
  intro i
  have v : ∀ j : Fin 18, acc 18 (arista j.val)=4 := by decide +kernel
  change (∑ j : Fin 18,(arista i.val j.val:ℤ))=4
  rw [accZ,v];rfl

lemma caminos (i j : Fin 18) :
    (F18*F18) i j = (comunes i.val j.val:ℤ) := by
  rw [mul_apply,comunes,←accZ]
  simp [F18]

lemma tr18 : seisT (F18)=(t18:ℤ) := by
  unfold seisT t18
  rw [←accZ]
  refine sum_congr rfl fun i _ => ?_
  rw [←accZ]
  simp only [caminos]
  simp only [F18,of_apply,Nat.cast_mul]

lemma cuadr18 : ochoQ (F18)=(q18:ℤ) := by
  unfold ochoQ q18
  rw [←accZ]
  refine sum_congr rfl fun i _ => ?_
  rw [←accZ]
  refine sum_congr rfl fun j _ => ?_
  by_cases w : i=j
  · subst j; simp
  · have ne : i.val≠j.val := fun z => w (Fin.ext z)
    simp only [if_neg w,if_neg ne,caminos,mulNat]

theorem contraejemplo : Simple F18 ∧ Reg 4 F18 ∧ seisT F18=72 ∧ ochoQ F18=48 ∧
    ochoQ F18 + 2*seisT F18 < 8*(4*2+1)*2^2*(2-1) := by
  have t : t18=72 := by decide +kernel
  have q : q18=48 := by decide +kernel
  refine ⟨simpleP,regP,?_⟩
  rw [tr18,cuadr18,t,q]
  norm_num
end Prisma

end
end Libro.Ocho

#print axioms Libro.Ocho.Prisma.contraejemplo
