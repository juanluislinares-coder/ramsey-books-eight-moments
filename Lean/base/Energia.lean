import Generador
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {g : ZMod p}
section
variable {m : ℕ} [NeZero m]
def par (A B : F m) (j : ZMod m) := ∑ i,A i*B (i+j)

lemma energia (A B : F m) : ∑ j,par A B j ^ 2=∑ j,Corr A j*Corr B j := by
  calc
    _ = ∑ i,∑ k, A i*A k*Corr B (k-i) := by
      simp only [sq,par,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Corr,mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
      simp only [Equiv.coe_addLeft]
      rw [show i+j+(k-i)=k+j by abel]
      ring
    _ = _ := by
      conv_rhs =>
        arg 2
        ext
        lhs
        unfold Corr
      rw [show (∑ j, (∑ i,A i*A (i+j))*Corr B j) =
          ∑ i,∑ j,A i*A (i+j)*Corr B j by simp only [sum_mul];rw [sum_comm]]
      refine sum_congr rfl fun i _ => ?_
      symm
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
      simp [Equiv.coe_addLeft]

lemma cero (B : F m) (b : Binaria B) : Corr B 0 = ∑ i,B i := by
  apply sum_congr rfl
  intro i _
  rcases b i with k|k <;> simp [k]

lemma peso (B : F m) (a : ∀ i,B i+B (-i)=1-(if i=0 then 1 else 0)) :
    2*(∑ i,B i)=(m:ℤ)-1 := by
  have z : ∑ i,B (-i)=∑ i,B i := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  rw [two_mul]
  conv_lhs => rhs; rw [← z]
  rw [← sum_add_distrib]
  simp [a,sum_sub_distrib,ZMod.card]

lemma fuera (U : F m) (z : ℤ) (u : ∀ j,j≠0 → U j=z) :
    ∑ j,U j=U 0+((m:ℤ)-1)*z := by
  rw [← add_sum_erase _ _ (mem_univ 0)]
  congr 1
  rw [sum_congr (s₂:=univ.erase 0) (g:=fun _ => z) rfl (fun j b => u j (mem_erase.mp b).1),
    sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,
    Nat.cast_sub (NeZero.pos m),Nat.cast_one]
end

lemma uniforme (c : Ciclo h g) (U : F p) (d : ∀ j,U (g*j)=U j)
    (j : K) (a : j≠0) : U j=U 1 := by
  obtain ⟨n,rfl⟩ := c.genera j a
  clear a
  induction n with
  | zero => rw [pow_zero]
  | succ n ih => rw [pow_succ',d,ih]

structure ParSignos (g : K) (W Z : F p) : Prop where
  cero : W 0=0
  signo : ∀ i,i≠0 → W i=1 ∨ W i= -1
  impar : ∀ i,W (-i)= -W i
  gira : ∀ i,W (g*i)=Z i
  vuelve : ∀ i,Z (g*i)= -W i

variable {W Z : F p}
lemma ParSignos.segundo (a : ParSignos g W Z) (ng : g≠0) :
    ParSignos g Z (fun i => -W i) := by
  refine ⟨by rw [← a.gira,mul_zero,a.cero],?_,?_,a.vuelve,fun i => by rw [a.gira]⟩
  · intro i hi
    rw [← a.gira]
    exact a.signo _ (mul_ne_zero ng hi)
  · intro i
    rw [← a.gira,mul_neg,a.impar,a.gira]

lemma acciones (a : ParSignos g W Z) (ng : g≠0) (j : K) :
    Corr W (g*j)=Corr Z j ∧ Corr Z (g*j)=Corr W j ∧ par W Z (g*j)= -par W Z j := by
  refine ⟨?_,?_,?_⟩
  · symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ g ng) _ _ fun i => ?_
    change _=W (g*i)*W (g*i+g*j)
    rw [← mul_add,a.gira,a.gira]
  · symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ g ng) _ _ fun i => ?_
    change _=Z (g*i)*Z (g*i+g*j)
    rw [← mul_add,a.vuelve,a.vuelve,neg_mul_neg]
  · unfold par
    symm
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (((Equiv.addRight j).trans (Equiv.neg _)).trans
      (Equiv.mulLeft₀ g ng)) _ _ fun i => ?_
    change _=W (g* (-(i+j)))*Z (g* (-(i+j))+g*j)
    rw [← mul_add,show -(i+j)+j= -i by abel,a.gira,a.vuelve,a.impar,
      (a.segundo ng).impar]
    ring

lemma masa (a : ParSignos g W Z) : ∑ i,Corr W i=0 ∧ Corr W 0=(p:ℤ)-1 := by
  have u : ∑ i,W i= -∑ i,W i := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg K) _ _ fun i => ?_
    simp [a.impar]
  rw [sum_corr,show (∑ i,W i)=0 by omega]
  refine ⟨by norm_num,?_⟩
  have v : Corr W 0=∑ i, (1-(if i=(0:K) then 1 else 0):ℤ) := by
    apply sum_congr rfl
    intro i _
    by_cases e : i=0
    · simp [e,a.cero]
    · rcases a.signo i e with y|y <;> simp [e,y]
  simpa [sum_sub_distrib,ZMod.card] using v

theorem circulo (c : Ciclo h g) (a : ParSignos g W Z) :
    (p:ℤ)=(par W Z 1)^2+(Corr W 1+1)^2 ∧
    ∀ j : K,j≠0 → Corr W j+Corr Z j= -2 := by
  have w := masa a
  have z := masa (a.segundo c.nz)
  have pp : 1<(p:ℤ) := by have := c.tam;have := c.grande;omega
  have act := acciones a c.nz
  have f (j : K) (e : j≠0) : Corr W j+Corr Z j=Corr W 1+Corr Z 1 :=
    uniforme c (fun k => Corr W k+Corr Z k)
      (fun i => by dsimp only; rw [(act i).1,(act i).2.1,add_comm]) j e
  have v := fuera (fun j => Corr W j+Corr Z j) _ f
  dsimp only at v
  rw [sum_add_distrib,w.1,z.1,w.2,z.2] at v
  have ww : Corr W 1+Corr Z 1= -2 := by
    apply mul_left_cancel₀ (show (p:ℤ)-1≠0 by omega)
    linarith
  have l := fuera (fun j => par W Z j^2) (par W Z 1^2)
    (uniforme c _ (fun i => by rw [(act i).2.2,neg_sq]))
  have r := fuera (fun j => Corr W j*Corr Z j) (Corr W 1*Corr Z 1)
    (uniforme c _ (fun i => by rw [(act i).1,(act i).2.1,mul_comm]))
  dsimp only at l r
  have x := (act 0).2.2
  rw [mul_zero] at x
  rw [energia,r,w.2,z.2,show par W Z 0=0 by omega,show Corr Z 1= -2-Corr W 1 by omega] at l
  refine ⟨?_,fun j e => (f j e).trans ww⟩
  apply mul_left_cancel₀ (show (p:ℤ)-1≠0 by omega)
  linarith
end Libro.Gemelos
#print axioms Libro.Gemelos.circulo
