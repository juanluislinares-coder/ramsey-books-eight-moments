import Bloques
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

open Vecindad

def Iso (N X : F p) : Prop :=
  ∃ e : V p ≃ V p, ∀ i j, R N N (e i) (e j)=R N X i j

def senal (h : ℕ) (N X : F p) (i : V p) : Prop :=
  ∃ j, R N X i j=1 ∧ marca h N i j<2*(h:ℤ)

lemma primera (b : Datos h N X) (i : K) : ¬senal h N X (.inl i) := by
  rintro ⟨j,roja,m⟩
  cases j with
  | inl j =>
    change alt N (j-i)=1 at roja
    change Kdiag h N i j<2*(h:ℤ) at m
    rw [diagAp b.reg] at m
    unfold alt at roja
    split at roja <;> split at m <;> omega
  | inr j =>
    change 2*(h:ℤ)*1<2*(h:ℤ) at m
    omega

lemma segunda (b : Datos h N X) (i : K) : senal h N X (.inr i) := by
  have ex : ∃ k, N k=1 := by
    by_contra! bad
    have z (i : K) : N i=0 := (b.reg.bin i).resolve_right (bad i)
    have w := b.reg.suma
    simp [z] at w
    have := b.grande
    omega
  obtain ⟨k,v⟩ := ex
  have dif : i≠k+i := by
    intro e
    have u : k=0 := add_right_cancel (e.symm.trans (zero_add i).symm)
    rw [u,b.reg.origen] at v
    contradiction
  refine ⟨.inr (k+i),?_,?_⟩
  · change N (k+i-i)=1
    rwa [add_sub_cancel_right]
  · change Kdiag h N i (k+i)<2*(h:ℤ)
    rw [diagAp b.reg,if_neg dif,add_sub_cancel_right,v]
    omega

lemma respeta (b : Gemela h N X) (e : V p ≃ V p)
    (f : ∀ i j, R N N (e i) (e j)=R N X i j) (i : V p) :
    senal h N N (e i) ↔ senal h N X i := by
  have pr (j : V p) : marca h N (e i) (e j)=marca h N i j := by
    conv_lhs => rw [← identidad b.base]
    conv_rhs => rw [← identidad b.nueva]
    rw [add_apply,add_apply,f,mul_apply,mul_apply]
    congr 1
    symm
    exact Fintype.sum_equiv e _ _ fun k => by rw [f,f]
  constructor
  · rintro ⟨k,r,s⟩
    obtain ⟨j,rfl⟩ := e.surjective k
    exact ⟨j,by rwa [← f],by rwa [← pr]⟩
  · rintro ⟨j,r,s⟩
    exact ⟨e j,by rwa [f],by rwa [pr]⟩

lemma conf (b : Gemela h N X) : Conferencia (h:ℤ) (C N) := by
  refine ⟨?_,fun i j => b.reg.bin (j-i),?_,?_,?_,?_⟩
  · rw [ZMod.card];exact_mod_cast b.tam
  · intro i;rw [cAp,sub_self,b.reg.origen]
  · intro i j;exact congrArg (fun m : Mat p => m j i) (cSim b.reg)
  · intro i
    rw [← b.reg.suma]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ => rfl
  · intro i j
    have v := congrArg (fun m : Mat p => m i j) (gramT N)
    change ((C N)ᵀ*C N) i j = Corr N (j-i) at v
    simp only [mul_apply,formaC b.reg,eq_comm (a:=i)] at v
    exact v

def cuenta (N X : F p) (a b : V p) : ℤ :=
  ∑ t : V p, (if t.isRight then R N X a t * R N X b t else 0)

lemma cuentaAp (u v : K) : cuenta N X (.inl u) (.inr v)=(C X*(C N)ᵀ) u v := by
  rw [cuenta,Fintype.sum_sum_type,mul_apply]
  simp only [Sum.isRight_inl,Sum.isRight_inr,Bool.false_eq_true,if_false,if_true,
    sum_const_zero,zero_add]
  rfl

theorem distintos (b : Gemela h N X) : ¬Iso N X := by
  rintro ⟨e,f⟩
  have lado (i : V p) : (e i).isRight=i.isRight := by
    have s := respeta b e f i
    cases i <;> cases z : e _ <;> rw [z] at s
    · rfl
    · exact (primera b.nueva _ (s.mp (segunda b.base _))).elim
    · exact (primera b.base _ (s.mpr (segunda b.nueva _))).elim
    · rfl
  have tras (i j : V p) : cuenta N X i j=cuenta N N (e i) (e j) := by
    exact Fintype.sum_equiv e _ _ fun k => by rw [lado,f,f]
  have a : Mitad (h:ℤ) (Equiv.neg K) (0:K) X := ⟨b.bin,b.peso,b.sesgo⟩
  have aut (i j : K) : C N (-i) (-j)=C N i j := by
    rw [cAp,cAp,show -j - -i= -(j-i) by abel,b.reg.sim]
  obtain ⟨i,xi,bad⟩ := imposible (by exact_mod_cast b.grande) (conf b) a aut (neg_zero : -(0:K)=0)
  have r := f (.inl 0) (.inr i)
  have d := tras (.inl 0) (.inr i)
  cases z : e (.inl 0) with
  | inr u => have w := lado (.inl 0);rw [z] at w;contradiction
  | inl u =>
    cases z' : e (.inr i) with
    | inl v => have w := lado (.inr i);rw [z'] at w;contradiction
    | inr v =>
      rw [z,z'] at r d
      change N (v-u)=X (i-0) at r
      rw [sub_zero,xi] at r
      have nz : v-u≠0 := by intro q;rw [q,b.reg.origen] at r;contradiction
      rw [cuentaAp,cuentaAp,gram,cAp,b.reg.forma _ nz,r] at d
      apply bad
      rw [← d,mul_apply]
      exact sum_congr rfl fun j _ => by rw [transpose_apply,cAp X,sub_zero,mul_comm]

end Libro.Gemelos
#print axioms Libro.Gemelos.distintos
