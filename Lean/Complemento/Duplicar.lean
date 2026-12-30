import Bloque
namespace Libro.Orden
open Finset Matrix Huella Ocho
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}

def comp (A : M ι) := uno ι-1-A
def doble (A : M ι) := fromBlocks A A A (comp A)
def dos (A : M ι) := fromBlocks A 0 0 A

lemma Conf.complemento (c : Conf h A) : Simple (comp A) ∧ Reg (2*h) (comp A) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    by_cases e : i=j
    · subst j;simp [comp,uno,c.s.diag]
    simp [comp,uno,e];rcases c.s.bin i j with t|t <;> simp [t]
  · intro i j
    simp only [comp,sub_apply,c.s.sim i j,one_apply,eq_comm (a:=j)]
    rfl
  · intro i;simp [comp,uno,c.s.diag]
  · intro i
    have r := c.r i
    unfold grado at r ⊢
    simp only [comp,sub_apply,sum_sub_distrib,uno,of_apply,one_apply,sum_ite_eq,mem_univ,
      if_true,r,sum_const,card_univ,nsmul_eq_mul,c.n]
    push_cast;ring

lemma Conf.dobla (c : Conf h A) : Simple (doble A) ∧ Reg (2*(2*h)) (doble A) := by
  obtain ⟨s,r⟩ := c.complemento
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro (i|i) (j|j) <;> first | exact c.s.bin i j | exact s.bin i j
  · rintro (i|i) (j|j) <;> first | exact c.s.sim i j | exact s.sim i j
  · rintro (i|i) <;> first | exact c.s.diag i | exact s.diag i
  · rintro (i|i) <;> simp only [grado,doble,Fintype.sum_sum_type,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,show (∑ j,A i j)=2*(h:ℤ) from c.r i,
      show (∑ j,comp A i j)=2*(h:ℤ) from r i] <;> ring

lemma Conf.deficitDoble (c : Conf h A) : D (2*h) (doble A)=dos A := by
  have jj : uno ι*uno ι=(4*(h:ℤ)+1) • uno ι := by
    ext i j;simp [mul_apply,uno,c.n]
  have e : Z (comp A)=Z A := by
    simp only [Z,comp,sub_mul,mul_sub,jj,c.r.izquierda c.s,c.r.derecha,mul_one,one_mul]
    ext i j
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
    ring
  have p : A*A + A*comp A + A=(2*(h:ℤ)) • uno ι := by
    rw [comp,mul_sub,mul_sub,mul_one,c.r.derecha];abel
  have q : A*A + comp A*A + A=(2*(h:ℤ)) • uno ι := by
    rw [comp,sub_mul,sub_mul,one_mul,c.r.izquierda c.s];abel
  have z : A*A+A*A + A+A=(2*(h:ℤ)) • (1+uno ι) := by
    rw [two_mul,add_smul,←c.z,Z];abel
  have w : A*A+comp A*comp A+comp A+A=(2*(h:ℤ)) • (1+uno ι) := by
    rw [add_assoc (A*A) (comp A*comp A),show comp A*comp A+comp A=Z A from e,Z]; rw [←z]; abel
  have ju : uno (ι ⊕ ι)=fromBlocks (uno ι) (uno ι) (uno ι) (uno ι) := by
    ext (i|i) (j|j) <;> rfl
  rw [D,sub_eq_iff_eq_add',Z,doble,dos,fromBlocks_multiply,fromBlocks_add,fromBlocks_add,ju,
      ←fromBlocks_one (l:=ι) (m:=ι),fromBlocks_add,fromBlocks_smul]
  simp only [add_zero,zero_add,z,w,p,q]

lemma Conf.pareja (c : Conf h A) : Simple (dos A) ∧ Reg (2*h) (dos A) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro (i|i) (j|j) <;> first | exact c.s.bin i j | exact .inl rfl
  · rintro (i|i) (j|j) <;> first | exact c.s.sim i j | rfl
  · rintro (i|i) <;> exact c.s.diag _
  · rintro (i|i) <;> simp [grado,dos,Fintype.sum_sum_type] <;> exact c.r i

end
end Libro.Orden

#print axioms Libro.Orden.Conf.deficitDoble
