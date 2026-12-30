import Entera
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Libro.Ocho
open Huella Finset Matrix
noncomputable section
set_option maxHeartbeats 1700000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℤ}

def ajuste (h r : ℤ) : ℚ :=
  let e := 4*h^2 % (r-1)
  (((h^2*(r-(4*h+1))^2+r*e*(r-1-e) : ℤ) : ℚ)) / ((r-1 : ℤ) : ℚ)

def nivel (h : ℤ) (A : M ι) : Prop :=
  let d := 4*h^2 / ((Fintype.card ι:ℤ)-1)
  ∀ i j, i ≠ j → Z A i j=d ∨ Z A i j=d+1

def cuentaBloque (A : M ι) : ℤ := ochoQ A + 2*seisT A

lemma porBloque (s : Simple A) (g : Reg (2*h) A) (r : 1 < Fintype.card ι) :
    let b : ℚ := cuentaBloque A + 5*(h:ℚ)^2*Fintype.card ι - ((h:ℚ)*(4*h+1))^2
    ajuste h (Fintype.card ι) ≤ b ∧ (b=ajuste h (Fintype.card ι) ↔ nivel h A) := by
  let n : ℤ := Fintype.card ι
  let d := 4*h^2 / (n-1)
  have q : 4*h^2=(n-1)*d+4*h^2%(n-1) := (Int.mul_ediv_add_emod _ _).symm
  have pos : (0:ℚ)<((n-1:ℤ):ℚ) := by exact_mod_cast (show 0<n-1 by unfold n; omega)
  have a : ajuste h n=(pisoCiclos n h d:ℚ)+5*(h:ℚ)^2*n-((h:ℚ)*(4*h+1))^2 := by
    unfold ajuste
    dsimp only
    rw [div_eq_iff pos.ne', mul_comm _ (((n-1:ℤ):ℚ))]
    exact_mod_cast (mejoraRedondeo n h d _ q).symm
  obtain ⟨c,e⟩ := cotaEntera s g d
  dsimp only
  change ajuste h n ≤ (cuentaBloque A:ℚ)+5*(h:ℚ)^2*n-((h:ℚ)*(4*h+1))^2 ∧
    ((cuentaBloque A:ℚ)+5*(h:ℚ)^2*n-((h:ℚ)*(4*h+1))^2=ajuste h n ↔ nivel h A)
  rw [a,sub_le_sub_iff_right,add_le_add_iff_right,sub_left_inj,add_left_inj]
  constructor
  · exact_mod_cast c
  · rw [Int.cast_inj];exact e

variable {κ : Type} [Fintype κ] {V : κ → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Equation (6), including attainment, for the list of regular components.
The two counts in cuentaBloque use a marked starting point and direction. -/
theorem componentes (A : ∀ i, M (V i)) (s : ∀ i, Simple (A i))
    (g : ∀ i, Reg (2*h) (A i)) (r : ∀ i, 1 < Fintype.card (V i))
    (ord : ∑ i, (Fintype.card (V i):ℤ) = 2*(4*h+1)) :
    let B := (∑ i, (cuentaBloque (A i):ℚ))-4*(4*(h:ℚ)+1)*(2*h)*h*(h-1)
    let L := ((Fintype.card κ:ℚ)-2)*((h:ℚ)*(4*h+1))^2 +
       ∑ i, ajuste h (Fintype.card (V i))
    L ≤ B ∧ (B=L ↔ ∀ i, nivel h (A i)) := by
  let f (i : κ) := ajuste h (Fintype.card (V i))
  let t (i : κ) := (cuentaBloque (A i):ℚ) + 5*(h:ℚ)^2*Fintype.card (V i) - ((h:ℚ)*(4*h+1))^2
  have aux (i : κ) : f i ≤ t i ∧ (t i=f i ↔ nivel h (A i)) :=
    porBloque (s i) (g i) (r i)
  have mono (i : κ) (_ : i ∈ univ) : f i ≤ t i := (aux i).1
  have eq : (∑ i, t i)=(∑ i, f i) ↔ ∀ i, nivel h (A i) := by
    rw [eq_comm,Finset.sum_eq_sum_iff_of_le mono]
    simp only [mem_univ,true_implies]
    exact forall_congr' fun i => eq_comm.trans (aux i).2
  have size : ∑ i, (Fintype.card (V i):ℚ) = 2*(4*(h:ℚ)+1) := by exact_mod_cast ord
  have et : (∑ i, t i)=(∑ i, (cuentaBloque (A i):ℚ))-4*(4*(h:ℚ)+1)*(2*h)*h*(h-1) -
     ((Fintype.card κ:ℚ)-2)*((h:ℚ)*(4*h+1))^2 := by
    simp only [t,sum_sub_distrib,sum_add_distrib,←mul_sum,size,sum_const,card_univ,nsmul_eq_mul]
    ring
  have m := sum_le_sum mono
  rw [et] at eq m
  dsimp only
  exact ⟨by rw [add_comm];exact le_sub_iff_add_le.mp m,
    by rw [sub_eq_iff_eq_add,add_comm (∑ i, f i)] at eq; exact eq⟩

end
end Libro.Ocho
#print axioms Libro.Ocho.porBloque
#print axioms Libro.Ocho.componentes
