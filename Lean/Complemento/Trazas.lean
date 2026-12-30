import Duplicar
namespace Libro.Orden
open Finset Matrix Huella Ocho
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}

def a (h : ℕ) := 2*h-u h
def b (h : ℕ) := 2*h-v h
def tc (h j : ℕ) : ℝ := (2*h)^j+2*h*((a h)^j+(b h)^j)

lemma recTc (h j : ℕ) :
    tc h (j+2) + tc h (j+1) = h*(tc h j+(2*h:ℝ)^j*(4*h+1)) := by
  have r : a h^2+a h=h := by
    unfold a u; have t:=sqp h; unfold p at t ⊢;linear_combination t/4
  have s : b h^2+b h=h := by
    unfold b v; have t:=sqp h; unfold p at t ⊢;linear_combination t/4
  simp only [tc,pow_add,pow_one]
  linear_combination 2*(h:ℝ)*(a h)^j*r+2*(h:ℝ)*(b h)^j*s

lemma Conf.traza (c : Conf h A) (j : ℕ) : ((A^j).trace:ℝ) = tc h j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [tc,c.n];ring
  | one => simp [tc,trace,Matrix.diag,c.s.diag,a,b,u,v,p];ring
  | more k x y =>
    have f : (A^(k+2)).trace + (A^(k+1)).trace=
        (h:ℤ)*((A^k).trace+(2*(h:ℤ))^k*(4*(h:ℤ)+1)) := by
      rw [←trace_add,pow_add,pow_add,sq,pow_one,←mul_add,show A*A+A=Z A by rfl,c.z,
        Matrix.mul_smul,mul_add,mul_one,c.r.derPot,trace_smul,trace_add,trace_smul,
        show (uno ι).trace=4*(h:ℤ)+1 by simp [uno,trace,Matrix.diag,c.n]]
      rfl
    apply add_right_cancel (b:=tc h (k+1))
    rw [recTc,←x,←y]
    exact_mod_cast f

omit [DecidableEq ι] in
lemma trBloques (A B C D : M ι) :
    (fromBlocks A B C D).trace=A.trace+D.trace := by
  simp [trace,Matrix.diag,Fintype.sum_sum_type]

lemma Conf.bases (c : Conf h A) (j : ℕ) :
    (((dos A)^j).trace:ℝ) = 2*tc h j ∧
    (((doble A)*(dos A)^j).trace:ℝ)=(2*(h:ℝ))^j*(4*h+1)-tc h j := by
  rw [dos,fromBlocks_diagonal_pow,trBloques,doble,fromBlocks_multiply,trBloques]
  simp only [mul_zero,add_zero,zero_add]
  constructor
  · push_cast; rw [c.traza];ring
  · rw [←trace_add,←add_mul,comp,show A+(uno ι-1-A)=uno ι-1 by abel,
        sub_mul,one_mul,c.r.izqPot c.s,trace_sub,trace_smul,
        show (uno ι).trace=4*(h:ℤ)+1 by simp [uno,trace,Matrix.diag,c.n]]
    simp only [smul_eq_mul]
    push_cast;rw [c.traza]

lemma basesR (ph : 0<h) (j : ℕ) :
    (2*(h:ℝ))^j+res h (mix h 0 j)=2*tc h j ∧
    (4*(h:ℝ))*(2*h)^j+res h (mix h 1 j)=(2*h)^j*(4*h+1)-tc h j := by
  obtain ⟨_,_,u₁,u₂⟩ := raices (uv ph).1
  obtain ⟨_,_,v₁,v₂⟩ := raices (uv ph).2
  have u₃ : negR (u h)+posR (u h) = -1 := by unfold negR posR;ring
  have v₃ : negR (v h)+posR (v h) = -1 := by unfold negR posR;ring
  simp only [tc,a,b,res,ref,LinearMap.coe_mk,AddHom.coe_mk,mix,u₁,u₂,v₁,v₂,pow_zero,pow_one,
    show Zr 0=0 by simp [Zr],sub_zero]
  constructor
  · ring
  · linear_combination 2*(h:ℝ)*(2*h-u h)^j*u₃+2*(h:ℝ)*(2*h-v h)^j*v₃

theorem Conf.trazas (c : Conf h A) (ph : 0<h) (i : ℕ) :
    T (doble A) i=obj h i := by
  have f (k j : ℕ) : (((doble A)^k*(dos A)^j).trace:ℝ) =
      (4*(h:ℝ))^k*(2*h)^j+res h (mix h k j) := by
    induction k using Nat.twoStepInduction generalizing j with
    | zero => rw [pow_zero,one_mul,pow_zero,one_mul,(basesR ph j).1,(c.bases j).1]
    | one => rw [pow_one,pow_one,(basesR ph j).2,(c.bases j).2]
    | more k x y =>
      obtain ⟨s,r⟩ := c.pareja
      rw [←c.deficitDoble] at r s
      have t := paso c.dobla.2 r s k j
      rw [c.deficitDoble,show (uno (ι ⊕ ι)).trace=8*(h:ℤ)+2 by
        simp [uno,trace,Matrix.diag,Fintype.card_sum,c.n];ring] at t
      have g := congrArg (Int.cast (R:=ℝ)) t
      push_cast at g
      rw [x (j+1),x j,y j,pasoR,show 2*(2*(h:ℝ))=4*h by ring,
        pow_succ (2*(h:ℝ)) j] at g
      rw [pow_succ (4*(h:ℝ)) (k+1),pow_succ (4*(h:ℝ)) k]
      rw [pow_succ (4*(h:ℝ)) k] at g
      linear_combination g
  have z := f i 0
  rw [show mix h i 0=pot i by ext;simp [mix,pot]] at z
  simpa [res,pot,T,obj] using z

theorem construir (ph : 0<h) (y : Existe h) : Realiza h := by
  obtain ⟨V,f,d,G,c⟩ := y
  have n : Fintype.card (V ⊕ V)=8*h+2 := by rw [Fintype.card_sum,c.n];omega
  refine ⟨V ⊕ V, inferInstance, inferInstance, doble G,c.dobla.1,n,?_⟩
  exact reconoce c.dobla.1 ph n (fun i _ _ => c.trazas ph i) (c.trazas ph 8).le

theorem equivalencia (ph : 0<h) : Realiza h ↔ Existe h :=
  ⟨extraer ph,construir ph⟩

end
end Libro.Orden
#print axioms Libro.Orden.equivalencia
#print axioms Libro.Orden.Conf.trazas
