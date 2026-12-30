import Clasifica

/- TK-2404. Criterio exacto de isomorfía con el modelo de conferencia.
   Juan Luis Linares Oyarzún, con asistencia de Codex. -/
namespace Libro.Gemelos
open Finset Solapes Inversa Matrix
variable {p h : ℕ} [Fact (Nat.Prime p)] {N Y : F p}
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def Perfil (h : ℕ) (N Y : F p) : Prop :=
  Binaria Y ∧ ∀ j,j≠0 → deficit h N Y j=N j

def Traslado (N Y : F p) : Prop := ∃ a, ∀ i,Y i=N (i-a)

theorem libre (r : Regular h N) (t : p=4*h+1) (l : 3≤h)
    (b : Perfil h N Y) : Datos h N Y := by
  have u (j : K) (n : j≠0) : Corr Y j=Corr N j := by
    have v := b.2 j n
    rw [deficit,(opuesta t r).forma _ n] at v
    rw [r.forma _ n]
    omega
  have s : ∑ j,(Corr Y j-Corr N j)=∑ j,if j=(0:K) then Corr Y 0-Corr N 0 else 0 := by
    refine sum_congr rfl fun j _ => ?_
    by_cases n : j=0
    · simp [n]
    · simp [n,u _ n]
  rw [sum_sub_distrib,sum_corr,sum_corr,sum_ite_eq',if_pos (mem_univ _),
      cero Y b.1,cero N r.bin,r.suma] at s
  have pos : 0 ≤ ∑ i,Y i := sum_nonneg fun i _ => by
    rcases b.1 i with z|z <;> omega
  have a : 0< (∑ i,Y i)+2*(h:ℤ)-1 := by omega
  have m : (∑ i,Y i)=2*(h:ℤ) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((∑ i,Y i)-2*(h:ℤ))*((∑ i,Y i)+2*(h:ℤ)-1)=0 by
      linear_combination s)).resolve_right
    exact a.ne'
  refine ⟨t,l,r,b.1,m,?_⟩
  funext j
  by_cases n : j=0
  · rw [n,cero _ b.1,cero _ r.bin,m,r.suma]
  · exact u _ n

lemma Datos.modelo (b : Datos h N Y) : Datos h N N :=
  ⟨b.tam,b.grande,b.reg,b.reg.bin,b.reg.suma,rfl⟩

lemma preservaLado (b : Datos h N Y) (e : V p ≃ V p)
    (f : ∀ i j,R N N (e i) (e j)=R N Y i j) (i : V p) :
    (e i).isRight=i.isRight := by
  have pr (j : V p) : marca h N (e i) (e j)=marca h N i j := by
    conv_lhs => rw [← identidad b.modelo]
    conv_rhs => rw [← identidad b]
    rw [add_apply,add_apply,f,mul_apply,mul_apply]
    congr 1
    symm
    exact Fintype.sum_equiv e _ _ fun k => by rw [f,f]
  have s : senal h N N (e i) ↔ senal h N Y i := by
    constructor
    · rintro ⟨k,r,m⟩
      obtain ⟨j,rfl⟩ := e.surjective k
      exact ⟨j,by rwa [← f],by rwa [← pr]⟩
    · rintro ⟨j,r,m⟩
      exact ⟨e j,by rwa [f],by rwa [pr]⟩
  cases i <;> cases z : e _ <;> rw [z] at s
  · rfl
  · exact (primera b _ (s.mp (segunda b.modelo _))).elim
  · exact (primera b.modelo _ (s.mpr (segunda b _))).elim
  · rfl

theorem isoModelo (b : Datos h N Y) : Iso N Y ↔ Traslado N Y := by
  constructor
  · rintro ⟨e,f⟩
    have d := preservaLado b e f
    obtain ⟨v,hv⟩ : ∃ v,e (.inl 0) = Sum.inl v := by
      cases z : e (.inl 0) with
      | inl v => exact ⟨v,rfl⟩
      | inr v => have t := d (.inl 0); rw [z] at t;contradiction
    obtain ⟨a,ha⟩ : ∃ a,e (.inr a)=Sum.inr v := by
      obtain ⟨i,hi⟩ := e.surjective (.inr v)
      cases i with
      | inl i => have t := d (.inl i);rw [hi] at t;contradiction
      | inr i => exact ⟨i,hi⟩
    refine ⟨a,fun j => ?_⟩
    have l := f (.inl 0) (.inr j)
    have r := f (.inr a) (.inr j)
    cases z : e (.inr j) with
    | inl k => have t := d (.inr j);rw [z] at t;contradiction
    | inr k =>
      rw [hv,z] at l
      rw [ha,z] at r
      change N (k-v)=Y (j-0) at l
      change N (k-v)=N (j-a) at r
      rw [sub_zero] at l
      exact l.symm.trans r
  · rintro ⟨a,u⟩
    refine ⟨Equiv.sumCongr (Equiv.addRight a) (Equiv.refl K),?_⟩
    rintro (i|i) (j|j)
    · change alt N (j+a-(i+a))=alt N (j-i)
      rw [add_sub_add_right_eq_sub]
    · change N (j-(i+a))=Y (j-i)
      rw [u,sub_add_eq_sub_sub]
    · change N (i-(j+a))=Y (i-j)
      rw [u,sub_add_eq_sub_sub]
    · rfl

theorem criterio (r : Regular h N) (t : p=4*h+1) (l : 3≤h)
    (b : Perfil h N Y) :
    (Iso N Y ↔ Traslado N Y) ∧
    R N N*R N N+R N N=R N Y*R N Y+R N Y ∧
    (sobreQ p (R N N)).charpoly=(sobreQ p (R N Y)).charpoly ∧
    BookTheorem.Avoids (2*h) (2*h+1) (color (R N Y)) ∧
    BookTheorem.BookRamsey (2*h) (2*h+1) (2*p+1) := by
  have d := libre r t l b
  exact ⟨isoModelo d,(identidad d.modelo).trans (identidad d).symm,cospectrales d,evita d,exacto d⟩

/-- Otra prueba de separación, sin el cálculo de varianza. -/
lemma noTraslado (b : Gemela h N Y) : ¬Traslado N Y := by
  rintro ⟨a,z⟩
  have d : Corr N (a+a)=0 := by
    refine sum_eq_zero fun i _ => ?_
    have u := b.sesgo (i+a)
    rw [z,z,add_sub_cancel_right,show -(i+a)-a= -(i+(a+a)) by abel,b.reg.sim] at u
    rcases b.reg.bin i with x|x <;> rcases b.reg.bin (i+(a+a)) with y|y <;>
      rw [x,y] <;> split at u <;> omega
  have l := b.grande
  by_cases v : a+a=0
  · rw [v,cero N b.reg.bin,b.reg.suma] at d
    omega
  · rw [b.reg.forma _ v] at d
    rcases b.reg.bin (a+a) with f|f <;> omega

theorem separacionDirecta (b : Gemela h N Y) : ¬Iso N Y :=
  fun f => noTraslado b ((isoModelo b.nueva).mp f)

end Libro.Gemelos
#print axioms Libro.Gemelos.separacionDirecta
#print axioms Libro.Gemelos.libre
#print axioms Libro.Gemelos.isoModelo
#print axioms Libro.Gemelos.criterio
