import BaseLibros
import Mathlib.LinearAlgebra.Matrix.Trace
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev M (ι : Type) := Matrix ι ι ℤ
structure Simple (A : M ι) : Prop where
  bin : ∀ i j, A i j=0 ∨ A i j=1
  sim : ∀ i j, A i j=A j i
  diag : ∀ i, A i i=0

def grado (A : M ι) (i : ι) : ℤ := ∑ j, A i j
def Z (A : M ι) : M ι := A*A+A
def F (m : ℤ) (z : ℤ) : ℤ := (z-m)*(z-m+1)
def falta (m : ℤ) (A : M ι) (i j : ι) := if i=j then 0 else F m (Z A i j)
def coste (m : ℤ) (A : M ι) : ℤ :=
  (A^4).trace + 2*(A^3).trace + (1-8*m^2)*(A^2).trace +
  (Fintype.card ι:ℤ)*m*(8*m^2+((Fintype.card ι:ℤ)-1)*(m-1))
def Exacto (m : ℤ) (A : M ι) : Prop :=
  (∀ i, grado A i=2*m) ∧ ∀ i j, i≠j → Z A i j=m ∨ Z A i j=m-1

variable {A : M ι}
omit [DecidableEq ι] in
lemma Simple.diagonal (g : Simple A) (i : ι) : Z A i i=grado A i := by
  rw [Z,add_apply,g.diag,add_zero,mul_apply,grado]
  refine sum_congr rfl fun j _ => ?_
  rw [g.sim j i]
  rcases g.bin i j with h|h <;> simp [h]

lemma Simple.dos (g : Simple A) : (A^2).trace = ∑ i, grado A i := by
  rw [sq,trace]
  refine sum_congr rfl fun i _ => ?_
  simpa [Z,g.diag,Matrix.diag] using g.diagonal i

omit [DecidableEq ι] in
lemma Simple.simZ (g : Simple A) (i j : ι) : Z A i j=Z A j i := by
  rw [Z,add_apply,add_apply,g.sim i j,mul_apply,mul_apply]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [g.sim k j,g.sim k i,mul_comm]

omit [DecidableEq ι] in
lemma Simple.sumaZ (g : Simple A) :
    (∑ i,∑ j,Z A i j)=(∑ i,grado A i^2)+∑ i,grado A i := by
  simp only [Z,add_apply,mul_apply,sum_add_distrib]
  apply congrArg (· + ∑ i, grado A i)
  calc
    _ = ∑ i, ∑ k, A i k * grado A k := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp [grado,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_mul,sq]
      congr 1
      exact sum_congr rfl fun i _ => g.sim i k

lemma Simple.sumaZ2 (g : Simple A) :
    (∑ i,∑ j,(Z A i j)^2)=(A^4).trace+2*(A^3).trace+(A^2).trace := by
  have h : Z A * Z A = A^4 + A^3 + A^3 + A^2 := by
    simp only [Z,add_mul,mul_add,pow_succ,pow_zero,one_mul,mul_assoc]
    abel
  calc
    _ = (Z A * Z A).trace := by
      rw [trace]
      refine sum_congr rfl fun i _ => ?_
      change _ = (Z A * Z A) i i
      rw [mul_apply]
      exact sum_congr rfl fun j _ => by rw [g.simZ j i,sq]
    _ = _ := by rw [h,trace_add,trace_add,trace_add]; ring

omit [DecidableEq ι] in
lemma sumaF (m : ℤ) (B : M ι) :
    (∑ i, ∑ j, F m (B i j)) = (∑ i,∑ j,(B i j)^2) +
    (1-2*m)*(∑ i,∑ j,B i j)+(Fintype.card ι:ℤ)^2*m*(m-1) := by
  have e (z : ℤ) : F m z=z^2+(1-2*m)*z+m*(m-1) := by unfold F; ring
  simp only [e,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem balance (m : ℤ) (g : Simple A) :
    coste m A = 2*m*(∑ i,(grado A i-2*m)^2) + ∑ i,∑ j,falta m A i j := by
  have e (i j : ι) : falta m A i j = F m (Z A i j) -
      (if i=j then F m (grado A i) else 0) := by
    by_cases h : i=j
    · subst j; simp [falta,g.diagonal]
    · simp [falta,h]
  have v (z : ℤ) : (z-2*m)^2=z^2-4*m*z+4*m^2 := by ring
  have w (z : ℤ) : F m z=z^2+(1-2*m)*z+m*(m-1) := by unfold F; ring
  simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  rw [sumaF,g.sumaZ,g.sumaZ2,coste,g.dos]
  simp only [v,w,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma entera (m z : ℤ) : 0 ≤ F m z := by
  rcases le_or_gt m z with h|h
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma faltaPos (m : ℤ) (A : M ι) (i j : ι) : 0 ≤ falta m A i j := by
  unfold falta
  split
  · exact le_rfl
  · exact entera _ _

theorem cota (m : ℤ) (g : Simple A) :
    2*m*(∑ i,(grado A i-2*m)^2) ≤ coste m A := by
  rw [balance m g]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ => faltaPos m A i j)

theorem caracteriza {m : ℤ} (pos : 0<m) (g : Simple A) :
    coste m A=0 ↔ Exacto m A := by
  rw [balance m g]
  have u (i : ι) (_ : i ∈ univ) : 0 ≤ ∑ j,falta m A i j :=
    sum_nonneg fun j _ => faltaPos m A i j
  have d (i : ι) (_ : i ∈ univ) : 0 ≤ (grado A i-2*m)^2 := sq_nonneg _
  constructor
  · intro h
    have a := sum_nonneg u
    have b := sum_nonneg d
    have c := mul_nonneg (show 0 ≤ 2*m by omega) b
    have e : 2*m*(∑ i,(grado A i-2*m)^2)=0 := by omega
    have t := (mul_eq_zero.mp e).resolve_left (by omega)
    have f : (∑ i,∑ j,falta m A i j)=0 := by omega
    constructor
    · intro i
      have v := (sum_eq_zero_iff_of_nonneg d).mp t i (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp v)
    · intro i j n
      have y := (sum_eq_zero_iff_of_nonneg u).mp f i (mem_univ _)
      have z := (sum_eq_zero_iff_of_nonneg (fun k _ => faltaPos m A i k)).mp y j (mem_univ _)
      rw [falta,if_neg n,F,mul_eq_zero] at z
      omega
  · intro v
    have z (i j : ι) : falta m A i j=0 := by
      by_cases e : i=j
      · simp [falta,e]
      rcases v.2 i j e with a|a <;> simp [falta,a,F]
    simp [v.1,z]

end Libro.Huella
#print axioms Libro.Huella.balance
#print axioms Libro.Huella.caracteriza
#print axioms Libro.Huella.cota
