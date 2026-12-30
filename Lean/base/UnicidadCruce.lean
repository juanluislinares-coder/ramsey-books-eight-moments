import Cuarticas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
variable {N X : F p}

variable {Y : F p}

def psi (p : ℕ) [Fact (Nat.Prime p)] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p (NeZero.ne _)).pow_eq_one

def evalua (A : F p) := ∑ i,(A i : ℂ)*psi p i
def refleja (A : F p) : F p := fun i => A (-i)
def giraPor (a : K) (A : F p) : F p := fun i => A (a*i)

lemma constante (A : F p) : evalua A=0 ↔ ∀ i j,A i=A j := by
  let e := ZMod.finEquiv p
  have he (i : Fin p) : (e i).val=i.val := by
    have s (m : ℕ) [NeZero m] (j : Fin m) : (ZMod.finEquiv m j).val=j.val := by
      cases m with
      | zero => exact Fin.elim0 j
      | succ n => rfl
    exact s p i
  have a := IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int (Fact.out : Nat.Prime p)
    (Complex.isPrimitiveRoot_exp p (NeZero.ne _)) (fun i => A (e i))
  rw [evalua,← Equiv.sum_comp e.toEquiv]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,psi,AddChar.zmodChar_apply,he]
  rw [a]
  constructor
  · intro v i j
    simpa using v (e.symm i) (e.symm j)
  · exact fun v i j => v _ _

lemma inyectiva (o : X 0=Y 0) (f : evalua X=evalua Y) : X=Y := by
  have a : evalua (fun i => X i-Y i)=0 := by
    simp only [evalua,Int.cast_sub,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr f
  funext i
  have u := (constante _).mp a i 0
  exact sub_eq_zero.mp (u.trans (sub_eq_zero.mpr o))

lemma mas (A B : F p) : evalua (fun i => A i+B i)=evalua A+evalua B := by
  simp [evalua,add_mul,sum_add_distrib]

lemma unoMenos (A B : F p) (s : ∀ i,A i+B i=1-(if i=0 then 1 else 0)) :
    evalua A+evalua B= -1 := by
  have u : evalua (fun _ : K => 1)=0 := (constante _).mpr fun _ _ => rfl
  rw [← mas,show (fun i => A i+B i)=(fun i => 1-(if i=0 then 1 else 0)) from funext s]
  have t : ∑ i : K,psi p i=0 := by simpa [evalua] using u
  simp [evalua,sub_mul,ite_mul,sum_sub_distrib,t,AddChar.map_zero_eq_one]

lemma producto (A : F p) : evalua (Corr A)=evalua (refleja A)*evalua A := by
  simp only [evalua,Corr,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.neg K) _ _ fun i => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
  change (A i:ℂ)*A (i+j)*psi p j=(A (- -i):ℂ)*psi p (-i)*(A (i+j)*psi p (i+j))
  rw [neg_neg]
  have w : psi p j=psi p (-i)*psi p (i+j) := by rw [← AddChar.map_add_eq_mul,neg_add_cancel_left]
  rw [w]
  ring

lemma corrGiro (a : K) (na : a≠0) (A : F p) (j : K) :
    Corr (giraPor a A) j=Corr A (a*j) := by
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a na) _ _ fun i => ?_
  change A (a*i)*A (a*(i+j))=A (a*i)*A (a*i+a*j)
  rw [mul_add]

lemma Gemela.cero (b : Gemela h N X) : X 0=0 := by
  have e := b.sesgo 0
  simp at e
  omega

theorem unico (b : Gemela h N X) (a : Gemela h N Y) : Y=X ∨ Y=refleja X := by
  have u := unoMenos X (refleja X) b.sesgo
  have v := unoMenos Y (refleja Y) a.sesgo
  have d : evalua (refleja X)*evalua X=evalua (refleja Y)*evalua Y := by
    rw [← producto,← producto,a.igual,b.igual]
  have e : (evalua Y-evalua X)*(evalua Y-evalua (refleja X))=0 := by
    linear_combination d + evalua Y * (v-u)
  rcases mul_eq_zero.mp e with l|r
  · exact .inl (inyectiva (a.cero.trans b.cero.symm) (sub_eq_zero.mp l))
  · exact .inr (inyectiva (by simp [refleja,a.cero,b.cero]) (sub_eq_zero.mp r))

lemma RegGiro (r : Regular h N) (a : K) (na : a≠0) : Regular h (giraPor a N) := by
  refine ⟨fun _ => r.bin _,by simp [giraPor,r.origen],fun i => by simp [giraPor,r.sim],?_,?_⟩
  · rw [← r.suma]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ a na) _ _ fun i => rfl
  · intro j nj
    rw [corrGiro a na,r.forma _ (mul_ne_zero na nj)]
    rfl

lemma paleyUnico (r : Regular h N) (s : Regular h Y) : Y=N ∨ Y=alt N := by
  have u : evalua N+evalua (alt N)= -1 :=
    unoMenos _ _ fun i => by unfold alt;ring
  have q : (fun i => Corr Y i+Y i)=(fun i => Corr N i+N i) := by
    funext i
    by_cases z : i=0
    · rw [z,cero _ r.bin,cero _ s.bin,r.suma,s.suma,r.origen,s.origen]
    · rw [r.forma _ z,s.forma _ z];ring
  have v := congrArg evalua q
  rw [mas,mas,producto,producto,show refleja Y=Y from funext s.sim,
      show refleja N=N from funext r.sim] at v
  have f : (evalua Y-evalua N)*(evalua Y-evalua (alt N))=0 := by
    linear_combination v + (evalua N-evalua Y)*u
  rcases mul_eq_zero.mp f with l|d
  · exact .inl (inyectiva (s.origen.trans r.origen.symm) (sub_eq_zero.mp l))
  · exact .inr (inyectiva (by simp [s.origen,alt,r.origen]) (sub_eq_zero.mp d))

lemma parInvariante (r : Regular h N) (a : K) (na : a≠0) (i : K) :
    N (a^2*i)=N i := by
  rw [sq,mul_assoc]
  rcases paleyUnico r (RegGiro r a na) with u|u
  · have d (j : K) : N (a*j)=N j := congrFun u j
    rw [d,d]
  · have d (j : K) : N (a*j)=alt N j := congrFun u j
    simp [d,alt,na]
    ring

theorem dobleGiro (b : Gemela h N X) (a : K) (na : a≠0) :
    giraPor (a^2) X=X ∨ giraPor (a^2) X=refleja X := by
  have n : a^2≠0 := pow_ne_zero 2 na
  apply unico b
  refine ⟨b.tam,b.grande,b.reg,fun _ => b.bin _,?_,?_,?_⟩
  · rw [← b.peso]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ _ n) _ _ fun _ => rfl
  · intro i
    rw [giraPor,giraPor,mul_neg,b.sesgo]
    by_cases z : i=0
    · simp [z]
    · rw [if_neg (mul_ne_zero n z),if_neg z]
  · funext i
    rw [corrGiro _ n,b.igual]
    by_cases z : i=0
    · rw [z,mul_zero]
    rw [b.reg.forma _ z,b.reg.forma _ (mul_ne_zero n z),parInvariante b.reg a na]

end
end Libro.Gemelos
#print axioms Libro.Gemelos.dobleGiro
#print axioms Libro.Gemelos.unico
