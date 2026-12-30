import Particion
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {A B : M ι} {h : ℤ}
def norma (v : ι → ℤ) : ℤ := ∑ i,v i^2
def rangoDos (v : ι → ℤ) : M ι := Matrix.of fun i j =>
  norma v + (Fintype.card ι:ℤ)*v i*v j

omit [DecidableEq ι] in
lemma normaPos {v : ι → ℤ} (nz : v≠0) : 0<norma v := by
  have p (i : ι) (_ : i ∈ univ) : 0≤v i^2 := sq_nonneg _
  have e := sum_nonneg p
  apply lt_of_le_of_ne e
  intro q
  exact nz (funext fun i => sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg p).mp q.symm i (mem_univ i)))

omit [DecidableEq ι] in
lemma contrato {v : ι → ℤ} {c : ℤ} (r : Reg c A) (e : A *ᵥ v=c • v) :
    (∑ i,∑ j,A i j*rangoDos v i j)=2*c*Fintype.card ι*norma v := by
  have b (i : ι) : (∑ j,A i j*rangoDos v i j)=
      c*norma v+(Fintype.card ι:ℤ)*c*(v i)^2 := by
    have w : (∑ j,A i j*v j)=c*v i := congrFun e i
    have z (j : ι) : A i j*rangoDos v i j =
        A i j*norma v+((Fintype.card ι:ℤ)*v i)*(A i j*v j) := by
      rw [rangoDos,of_apply];ring
    simp only [z,sum_add_distrib,←sum_mul,←mul_sum,show (∑ j,A i j)=c from r i,w]
    ring
  simp only [b,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  unfold norma
  ring

omit [DecidableEq ι] in
lemma actuaRango {v : ι → ℤ} (z : (∑ i,v i)=0) :
    Reg ((Fintype.card ι:ℤ)*norma v) (rangoDos v) ∧
    rangoDos v *ᵥ v=((Fintype.card ι:ℤ)*norma v) • v := by
  constructor
  · intro i
    simp only [grado,rangoDos,of_apply,sum_add_distrib,←mul_sum,z,mul_zero,add_zero,
      sum_const,card_univ,nsmul_eq_mul]
  · ext i
    have w (j : ι) : rangoDos v i j*v j=norma v*v j+
        ((Fintype.card ι:ℤ)*v i)*v j^2 := by rw [rangoDos,of_apply];ring
    change (∑ j,rangoDos v i j*v j)=(Fintype.card ι:ℤ)*norma v*v i
    simp only [w,sum_add_distrib,←mul_sum,z,mul_zero,zero_add]
    unfold norma;ring

omit [DecidableEq ι] in
lemma residual {v : ι → ℤ} {c : ℤ} (z : (∑ i,v i)=0)
    (r : Reg c A) (e : A *ᵥ v=c • v) (s : ∀ i j,A i j=A j i) :
    (∑ i,∑ j,((Fintype.card ι:ℤ)*norma v*A i j-c*rangoDos v i j)^2) =
    ((Fintype.card ι:ℤ)*norma v)^2*((A*A).trace-2*c^2) := by
  have f : (∑ i,∑ j,A i j^2)=(A*A).trace := by
    rw [trace]
    refine sum_congr rfl fun i _ => ?_
    change _ = (A*A) i i
    rw [mul_apply]
    exact sum_congr rfl fun j _ => by rw [s j i,sq]
  let a := (Fintype.card ι:ℤ)*norma v
  have k (x y : ℤ) : (a*x-c*y)^2 = a^2*x^2-2*a*c*(x*y)+c^2*(y*y) := by ring
  change (∑ i,∑ j,(a*A i j-c*rangoDos v i j)^2) = a^2*((A*A).trace-2*c^2)
  obtain ⟨u,t⟩ := actuaRango z
  simp only [k,sum_add_distrib,sum_sub_distrib,←mul_sum,f,contrato r e,contrato u t]
  unfold a;ring

lemma eigen (s : Simple A) (r : Reg (4*h) A) (p : 0<h)
    {v : ι → ℤ} (e : A *ᵥ v=0) :
    (∑ i,v i)=0 ∧ W h (D (2*h) A) *ᵥ v=(h*(4*h+1)) • v := by
  have w : uno ι *ᵥ v=0 := by
    have a : (uno ι*A) *ᵥ v=0 := by rw [← mulVec_mulVec,e,mulVec_zero]
    rw [r.izquierda s,smul_mulVec] at a
    exact (smul_eq_zero.mp a).resolve_left (by omega)
  constructor
  · cases isEmpty_or_nonempty ι with
    | inl x => simp
    | inr x =>
      obtain ⟨i⟩ := x
      simpa [uno,mulVec,dotProduct] using congrFun w i
  · have d : D (2*h) A *ᵥ v=(2*h) • v := by
      rw [D,sub_mulVec,smul_mulVec,add_mulVec,one_mulVec,w,add_zero,Z,add_mulVec,
          ←mulVec_mulVec,e,mulVec_zero,add_zero,sub_zero]
    rw [W,sub_mulVec,smul_mulVec,one_mulVec,Z,add_mulVec,←mulVec_mulVec,d,mulVec_smul,d,
        smul_smul,←add_smul,←sub_smul]
    congr 1
    ring
end Libro.Huella
#print axioms Libro.Huella.residual
