import Defecto
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {A B : M ι} {h : ℤ}

def W (h : ℤ) (A : M ι) := Z A - h • (1 : M ι)
def energia (h : ℤ) (A : M ι) := 2*h*(W h A*W h A).trace-(W h A*A*W h A).trace
def liso (h : ℤ) (A : M ι) : Prop := ∀ i j,A i j=1 → W h A i=W h A j
lemma wap (h : ℤ) (A : M ι) (i j : ι) :
    W h A i j=Z A i j-h*(if i=j then 1 else 0) := by
  simp only [W,sub_apply,smul_apply,smul_eq_mul,one_apply]

lemma simW (h : ℤ) (s : Simple A) (i j : ι) : W h A i j=W h A j i := by
  simp only [wap,s.simZ i j,eq_comm (a:=j)]

lemma trW (h : ℤ) (A : M ι) (j : ℕ) (B : M ι) :
    (A^j*W h A*B).trace = (A^(j+2)*B).trace+(A^(j+1)*B).trace-h*(A^j*B).trace := by
  rw [W,Z,mul_sub,Matrix.mul_smul,mul_one,mul_add,←mul_assoc,sub_mul,
    Matrix.smul_mul,add_mul,trace_sub,trace_smul,trace_add,smul_eq_mul,
    pow_succ _ (j+1),pow_succ _ j]

lemma trDosW (h : ℤ) (A : M ι) (j : ℕ) :
    (A^j*W h A).trace = (A^(j+2)).trace+(A^(j+1)).trace-h*(A^j).trace := by
  simpa only [mul_one] using trW h A j 1

lemma energiaIgual (h : ℤ) (r : ∀ i : ℕ,i≤5 → (A^i).trace=(B^i).trace) :
    energia h A=energia h B := by
  have f (j : ℕ) (n : j≤1) :
      (A^j*W h A*W h A).trace=(B^j*W h B*W h B).trace := by
    rw [trW,trW,trDosW,trDosW,trDosW,trDosW,trDosW,trDosW]
    simp only [r _ (show j+2+2≤5 by omega),r _ (show j+2+1≤5 by omega),
        r _ (show j+2≤5 by omega),
        r _ (show j+1≤5 by omega),r j (by omega)]
  have a := f 0 (by omega)
  have b := f 1 (by omega)
  simp only [pow_zero,one_mul] at a
  simp only [pow_one] at b
  rw [energia,energia,a,trace_mul_cycle (W h A),trace_mul_cycle (W h B)]
  rw [trace_mul_cycle,trace_mul_cycle (W h B) (W h B),b]

lemma energiaSuma (s : Simple A) (r : Reg (2*h) A) :
    2*energia h A=∑ i,∑ j,A i j*(∑ t,(W h A i t-W h A j t)^2) := by
  let P := W h A
  have aux (i j : ι) : (∑ t,(P i t-P j t)^2) =
      (P*P) i i+(P*P) j j-2*(P*P) i j := by
    rw [mul_apply,mul_apply,mul_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold P
    rw [simW h s t i,simW h s t j];ring
  have a : (∑ i,∑ j,A i j*(P*P) i i)=2*h*(P*P).trace := by
    rw [trace,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_mul,show (∑ j,A i j)=2*h from r i]
    rfl
  have b : (∑ i,∑ j,A i j*(P*P) j j)=2*h*(P*P).trace := by
    rw [sum_comm,←a]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [s.sim]
  have c : (∑ i,∑ j,A i j*(2*(P*P) i j))=2*(P*A*P).trace := by
    rw [trace_mul_cycle,trace,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = 2*((P*P*A) i i)
    rw [mul_apply,mul_sum]
    exact sum_congr rfl fun j _ => by rw [s.sim i j];ring
  change _ = ∑ i,∑ j,A i j*(∑ t,(P i t-P j t)^2)
  simp only [aux,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,a,b,c]
  unfold energia P
  ring

theorem criterioDos (s : Simple A) (r : Reg (2*h) A) :
    energia h A=0 ↔ liso h A := by
  have en := energiaSuma s r
  have nn (i j : ι) : 0≤A i j*(∑ t,(W h A i t-W h A j t)^2) :=
    mul_nonneg (by rcases s.bin i j with l|l <;> omega) (sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro e i j a
    rw [e,mul_zero,eq_comm] at en
    have u := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun l _ => nn k l)).mp en i (mem_univ _)
    have v := (sum_eq_zero_iff_of_nonneg (fun l _ => nn i l)).mp u j (mem_univ _)
    rw [a,one_mul] at v
    funext t
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp v t (mem_univ _)))
  · intro v
    have z : (∑ i,∑ j,A i j*(∑ t,(W h A i t-W h A j t)^2))=0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      rcases s.bin i j with y|y
      · rw [y,zero_mul]
      · simp [v i j y]
    omega
end Libro.Huella
#print axioms Libro.Huella.energiaIgual
#print axioms Libro.Huella.criterioDos
