import Balance
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def uno (ι : Type) : M ι := Matrix.of fun _ _ => 1
def D (m : ℤ) (A : M ι) : M ι := m • (1 + uno ι) - Z A
def Reg (m : ℤ) (A : M ι) := ∀ i, grado A i=m
variable {A B : M ι} {m : ℤ}

lemma defAp (m : ℤ) (A : M ι) (i j : ι) :
    D m A i j=m*((if i=j then 1 else 0)+1)-Z A i j := by
  simp only [D,sub_apply,smul_apply,smul_eq_mul,add_apply,one_apply,uno,of_apply]

omit [DecidableEq ι] in
lemma Reg.Zgrado (e : Reg m A) (i : ι) : grado (Z A) i=m^2+m := by
  simp only [grado,Z,add_apply,mul_apply,sum_add_distrib]
  rw [sum_comm]
  have v (j : ι) : (∑ k,A j k)=m := e j
  simp only [← mul_sum,v,← sum_mul,sq]

theorem deficit (s : Simple A) (e : Exacto m A)
    (ord : (Fintype.card ι:ℤ)=4*m+2) : Simple (D m A) ∧ Reg m (D m A) := by
  have d (i : ι) : D m A i i=0 := by rw [defAp,s.diagonal,e.1,if_pos rfl];ring
  refine ⟨⟨?_,?_,d⟩,?_⟩
  · intro i j
    by_cases n : i=j
    · exact .inl (n ▸ d i)
    rw [defAp,if_neg n]
    rcases e.2 i j n with z|z <;> simp [z]
  · intro i j
    simp only [defAp,s.simZ i j,eq_comm (a:=j)]
  · intro i
    have k := Reg.Zgrado (show Reg (2*m) A from e.1) i
    unfold grado at k ⊢
    simp only [defAp,sum_sub_distrib,k,← mul_sum,sum_add_distrib,sum_ite_eq,
      mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,ord]
    ring

omit [DecidableEq ι] in
lemma Reg.derecha (r : Reg m A) : A*uno ι=m • uno ι := by
  ext i j
  simpa [uno,mul_apply,smul_apply,grado] using r i

omit [DecidableEq ι] in
lemma Reg.izquierda (r : Reg m A) (s : Simple A) : uno ι*A=m • uno ι := by
  ext i j
  simp only [uno,mul_apply,of_apply,one_mul,smul_apply,smul_eq_mul,mul_one]
  simpa only [grado,s.sim j] using r j

lemma Reg.derPot (r : Reg m A) (k : ℕ) : A^k*uno ι=m^k • uno ι := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_assoc,r.derecha,Matrix.mul_smul,ih,smul_smul,pow_succ']

lemma Reg.izqPot (r : Reg m A) (s : Simple A) (k : ℕ) : uno ι*A^k=m^k • uno ι := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mul_assoc,ih,Matrix.smul_mul,r.izquierda s,smul_smul,pow_succ]

lemma paso (a : Reg (2*m) A) (d : Reg m (D m A)) (s : Simple (D m A)) (i j : ℕ) :
    (A^i*D m A^(j+1)).trace =
    m*(A^i*D m A^j).trace + m*((2*m)^i*m^j)*(uno ι).trace -
      ((A^(i+2)*D m A^j).trace+(A^(i+1)*D m A^j).trace) := by
  rw [pow_succ' (D m A) j,← mul_assoc]
  have y : A^i*D m A = m • (A^i + (2*m)^i • uno ι) - (A^(i+2)+A^(i+1)) := by
    rw [D,mul_sub,Matrix.mul_smul,mul_add,mul_one,a.derPot,Z,mul_add,←mul_assoc,
        pow_succ _ (i+1),pow_succ _ i]
  rw [y,sub_mul,Matrix.smul_mul,add_mul,Matrix.smul_mul,d.izqPot s,add_mul,
    trace_sub,trace_smul,trace_add,trace_smul,trace_smul,trace_add]
  simp only [smul_eq_mul]
  ring

theorem levanta (a : Simple A) (b : Simple B) (e : Exacto m A) (f : Exacto m B)
    (ord : (Fintype.card ι:ℤ)=4*m+2) {k : ℕ}
    (same : ∀ t : ℕ,t≤k → (A^t).trace=(B^t).trace) (i j : ℕ) (l : i+2*j≤k) :
    (A^i*D m A^j).trace=(B^i*D m B^j).trace := by
  obtain ⟨sa,da⟩ := deficit a e ord
  obtain ⟨sb,db⟩ := deficit b f ord
  induction j generalizing i with
  | zero => simpa using same i (by omega)
  | succ j ih =>
    rw [paso e.1 da sa,paso f.1 db sb,ih i (by omega),ih (i+2) (by omega),ih (i+1) (by omega)]

end Libro.Huella
#print axioms Libro.Huella.deficit
#print axioms Libro.Huella.levanta
