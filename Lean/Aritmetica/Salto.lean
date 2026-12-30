import BaseLibros
-- Dos lemas de paridad adaptados de INVERSA_V3/Duplica.lean, TK-2404.
namespace Libro.Huella.Salto
open Libro.Inversa
open Finset
variable {m : ℕ} [NeZero m] {A B : ZMod m → ℤ}


lemma par_suma (hm : Odd m) (f : ZMod m → ℤ) (hs : Sym f) :
    ∃ k : ℤ, (∑ i, f i) = f 0 + 2*k := by
  let g (i : ZMod m) : ℤ := if i.val < (-i).val then f i else 0
  have part (i : ZMod m) : f i = (if i = 0 then f 0 else 0) + g i + g (-i) := by
    by_cases hi : i = 0
    · simp [g,hi]
    have hne : i.val ≠ (-i).val := by
      letI : NeZero i := ⟨hi⟩
      rw [ZMod.val_neg_of_ne_zero i]
      obtain ⟨a,ha⟩ := hm
      have hiv := ZMod.val_lt i
      omega
    simp only [if_neg hi,g,neg_neg,hs i]
    rcases lt_or_gt_of_ne hne with h|h <;> simp [h,not_lt.mpr h.le]
  have sum : ∑ i, g (-i) = ∑ i, g i := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  refine ⟨∑ i, g i,?_⟩
  rw [sum_congr (s₁:=univ) rfl (fun i _ => part i),sum_add_distrib,sum_add_distrib,sum]
  simp
  ring

lemma par_corr (hm : Odd m) (ha : Binaria A) (hs : Sym A) (j : ZMod m) :
    ∃ k : ℤ, Corr A (j+j) = A j + 2*k := by
  let f (i : ZMod m) := A (i-j) * A (i+j)
  have hsym : Sym f := by
    intro i
    unfold f
    rw [show -i-j= -(i+j) by abel,show -i+j= -(i-j) by abel,hs,hs,mul_comm]
  have h0 : f 0 = A j := by
    simp only [f,zero_sub,zero_add,hs j]
    rcases ha j with h|h <;> simp [h]
  have he : Corr A (j+j) = ∑ i, f i := by
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun i => ?_
    simp [f,add_assoc]
  rw [he,← h0]
  exact par_suma hm f hsym


set_option maxHeartbeats 2000000
def resto (z x : ℤ) := (z/2)*(z/2+z%2-x)
lemma bit (x y z h : ℤ) (bx : x=0 ∨ x=1) (by' : y=0 ∨ y=1)
    (t : ∃ k : ℤ,z=y+2*k+x-h) :
    z^2=2*(x*z)+(1-h%2)*(y-x)+h%2*(1-x-y)+4*resto z x := by
  obtain ⟨k,u⟩ := t
  have a : (1-2*x)*(z%2)=(1-h%2)*(y-x)+h%2*(1-x-y) := by
    rcases bx with rfl|rfl <;> rcases by' with rfl|rfl <;> omega
  rw [add_assoc (2*(x*z)) ((1-h%2)*(y-x)) (h%2*(1-x-y)),←a,resto]
  have b : z=2*(z/2)+z%2 := by omega
  have c : (z%2)^2=z%2 := by
    rcases (show z%2=0 ∨ z%2=1 by omega) with d|d <;> rw [d] <;> norm_num
  linear_combination (z+2*(z/2)+z%2-2*x)*b+c

lemma noDoble (hm : Odd m) (i : ZMod m) (t : i+i=0) : i=0 := by
  by_contra n
  have u : i= -i := eq_neg_of_add_eq_zero_left t
  have r := congrArg ZMod.val u
  letI : NeZero i := ⟨n⟩
  rw [ZMod.val_neg_of_ne_zero i] at r
  obtain ⟨a,ha⟩ := hm
  omega

lemma permuta (hm : Odd m) (f : ZMod m → ℤ) :
    (∑ i, f (i+i))=∑ i,f i := by
  have inj : Function.Injective (fun i : ZMod m => i+i) := by
    intro x y e
    change x+x=y+y at e
    apply sub_eq_zero.mp
    apply noDoble hm
    rw [show x-y+(x-y)=x+x-(y+y) by abel,e,sub_self]
  exact Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj))
    _ _ (fun _ => rfl)

theorem ochoDivide (hm : Odd m) (h : ℤ) (ord : (m:ℤ)=4*h+1)
    (ha : Binaria A) (hs : Sym A) (a0 : A 0=0) (w : (∑ i,A i)=2*h)
    (v : ZMod m → ℤ) (z : v 0=0) (nv : ∀ j, j≠0 → v j=Corr A j + A j - h)
    (t : (∑ i,A i*v i)=0) : (8:ℤ) ∣ ∑ i,v i^2 := by
  let R (i : ZMod m) := resto (v i) (A i)
  have vs (i : ZMod m) : v (-i)=v i := by
    by_cases n : i=0
    · simp [n]
    rw [nv i n,nv (-i) (neg_ne_zero.mpr n),corr_neg,hs i]
  obtain ⟨k,b⟩ := par_suma hm R (fun i => by simp [R,vs,hs i])
  have o : R 0=0 := by simp [R,resto,z]
  rw [o,zero_add] at b
  have l (i : ZMod m) : (v (i+i))^2=2*(A (i+i)*v (i+i))+
       (1-h%2)*(A i-A (i+i))+h%2*((if i=0 then 0 else 1)-A (i+i)-A i)+4*R (i+i) := by
    by_cases n : i=0
    · simp [n,z,a0,o]
    rw [if_neg n]
    apply bit _ _ _ h (ha _) (ha _)
    obtain ⟨j,jj⟩ := par_corr hm ha hs i
    exact ⟨j,by rw [nv _ (fun e => n (noDoble hm i e)),jj]⟩
  have qt : (∑ i,A (i+i)*v (i+i))=0 :=
    (permuta hm (fun i => A i*v i)).trans t
  have one : (∑ i : ZMod m,if i=0 then (0:ℤ) else 1)=4*h := by
    simp only [show ∀ i : ZMod m,(if i=0 then (0:ℤ) else 1)=1-(if i=0 then 1 else 0) from
      fun i => by split <;> simp,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ZMod.card,ord,sum_ite_eq',mem_univ,if_true]
    ring
  refine ⟨k,?_⟩
  rw [←permuta hm (fun i => v i^2)]
  simp only [l,sum_add_distrib,←mul_sum,sum_sub_distrib,one,qt,permuta hm A,
      permuta hm R,w,b]
  ring
end Libro.Huella.Salto
#print axioms Libro.Huella.Salto.ochoDivide
