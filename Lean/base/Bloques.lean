import Cuarticas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

abbrev Mat (m : ℕ) := Matrix (ZMod m) (ZMod m) ℤ
abbrev V (m : ℕ) := ZMod m ⊕ ZMod m
abbrev Grande (m : ℕ) := Matrix (V m) (V m) ℤ

def J (m : ℕ) : Mat m := Matrix.of fun _ _ => 1
def C (B : F p) : Mat p := Matrix.of fun i j => B (j-i)
def R (A B : F p) : Grande p :=
  fromBlocks (C (alt A)) (C B) (C B)ᵀ (C A)

lemma cAp (B : F p) (i j : K) : C B i j=B (j-i) := rfl

lemma conmuta (A B : F p) : C A*C B=C B*C A := by
  ext i j
  rw [mul_apply,mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (i+j)) _ _ fun k => ?_
  change A (k-i)*B (j-k)=B (i+j-k-i)*A (j-(i+j-k))
  rw [show i+j-k-i=j-k by abel,show j-(i+j-k)=k-i by abel,mul_comm]

lemma cSim (r : Regular h N) : (C N)ᵀ=C N := by
  ext i j
  change N (i-j)=N (j-i)
  rw [← neg_sub,r.sim]

lemma gram (A : F p) : C A*(C A)ᵀ=C (Corr A) := by
  ext i j
  rw [mul_apply,cAp,← corr_neg]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => ?_
  change A (k-i)*A (k-j)=A (k-i)*A (k-i+ -(j-i))
  rw [show k-i+ -(j-i)=k-j by abel]

lemma gramT (A : F p) : (C A)ᵀ*C A=C (Corr A) := by
  ext i j
  rw [mul_apply,cAp]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k => ?_
  change A (i-k)*A (j-k)=A (i-k)*A (i-k+(j-i))
  rw [show i-k+(j-i)=j-k by abel]

lemma formaC (r : Regular h N) (i j : K) :
    Corr N (j-i)=(if i=j then (h:ℤ) else 0)+h-N (j-i) := by
  by_cases e : i=j
  · rw [e,sub_self,cero N r.bin,r.suma,r.origen,if_pos rfl];ring
  · rw [r.forma _ (sub_ne_zero.mpr (Ne.symm e)),if_neg e,zero_add]

lemma cuadrado (r : Regular h N) : C N*C N+C N=(h:ℤ) • (1+J p) := by
  have e := gram N
  rw [cSim r] at e
  rw [e]
  ext i j
  simp only [add_apply,cAp,formaC r,smul_apply,one_apply,J,of_apply,smul_eq_mul]
  split <;> ring

lemma complemento (A : F p) : C (alt A)+C A=J p-1 := by
  ext i j
  simp only [add_apply,cAp,alt,sub_apply,J,of_apply,one_apply,sub_eq_zero,eq_comm (a:=j)]
  split <;> ring

lemma masaC (B : F p) : C B * J p=(∑ i,B i) • J p ∧ J p * C B=(∑ i,B i) • J p := by
  constructor
  · ext i j
    simp only [mul_apply,cAp,J,of_apply,mul_one,smul_apply,smul_eq_mul]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
  · ext i j
    simp only [mul_apply,cAp,J,of_apply,one_mul,smul_apply,smul_eq_mul,mul_one]
    exact Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun _ => rfl)

structure Datos (h : ℕ) (N X : F p) : Prop where
  tam : p=4*h+1
  grande : 3≤h
  reg : Regular h N
  bin : Binaria X
  peso : ∑ i,X i=2*(h:ℤ)
  igual : Corr X=Corr N

lemma Gemela.base (b : Gemela h N X) : Datos h N N :=
  ⟨b.tam,b.grande,b.reg,b.reg.bin,b.reg.suma,rfl⟩
lemma Gemela.nueva (b : Gemela h N X) : Datos h N X :=
  ⟨b.tam,b.grande,b.reg,b.bin,b.peso,b.igual⟩

lemma arista (b : Datos h N X) :
    C (alt N)*C X+C X*C N+C X=(2*(h:ℤ)) • J p := by
  rw [conmuta X N,← add_mul,complemento,sub_mul,one_mul,sub_add_cancel,(masaC X).2,b.peso]

def Kdiag (h : ℕ) (N : F p) := (h:ℤ) • (1+J p)+C (Corr N)
def marca (h : ℕ) (N : F p) : Grande p :=
  fromBlocks (Kdiag h N) ((2*(h:ℤ)) • J p) ((2*(h:ℤ)) • J p) (Kdiag h N)

theorem identidad (b : Datos h N X) : R N X * R N X + R N X = marca h N := by
  have a := arista b
  have f := congrArg Matrix.transpose a
  have jt : (J p)ᵀ=J p := rfl
  simp only [transpose_add,transpose_mul,cSim b.reg,cSim (opuesta b.tam b.reg),transpose_smul,jt] at f
  unfold R marca Kdiag
  rw [fromBlocks_multiply,fromBlocks_add,fromBlocks_inj]
  refine ⟨?_,a,f,?_⟩
  · rw [gram,b.igual,add_right_comm,cuadrado (opuesta b.tam b.reg)]
  · rw [gramT,b.igual,add_comm (C (Corr N)),add_right_comm,cuadrado b.reg]

theorem mismoMargen (b : Gemela h N X) : R N N*R N N+R N N=R N X*R N X+R N X :=
  (identidad b.base).trans (identidad b.nueva).symm

lemma diagAp (r : Regular h N) (i j : K) :
    Kdiag h N i j=(if i=j then 2*(h:ℤ) else 0)+2*h-N (j-i) := by
  simp only [Kdiag,add_apply,smul_apply,smul_eq_mul,one_apply,J,of_apply,cAp,formaC r]
  split <;>ring

theorem margen (b : Datos h N X) (j : K) (n : j≠0) :
    Corr (alt N) j + Corr X j + alt N j=2*(h:ℤ)-N j := by
  rw [(opuesta b.tam b.reg).forma j n,b.igual,b.reg.forma j n]
  ring
end Libro.Gemelos
#print axioms Libro.Gemelos.mismoMargen
#print axioms Libro.Gemelos.margen
