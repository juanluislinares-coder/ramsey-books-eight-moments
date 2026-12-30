import Cotas
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ι : Type} {s : Finset ι} {x : ι → ℝ} {a b c d : ℝ} {m : ℕ}

def dif (s : Finset ι) (x : ι → ℝ) (m : ℕ) (a b c d : ℝ) : Med where
  toFun f := (∑ i ∈ s,f (x i)) - (f 0 + (m:ℝ)*(f a+f b+f c+f d))
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib];ring
  map_smul' t f := by
    simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply,←mul_sum]
    ring

def dentro (a b c d t : ℝ) := t=0 ∨ t=a ∨ t=b ∨ t=c ∨ t=d

lemma corte (ha : a<0) (hb : b<0) (hc : 0<c) (hd : 0<d)
    (same : ∀ j : ℕ,j<8 → dif s x m a b c d (pot j)=0)
    (top : dif s x m a b c d (pot 8) ≤ 0)
    {i : ι} (hi : i∈s) (off : ¬dentro a b c d (x i)) :
    2*m<(s.filter fun j => x j<0).card := by
  obtain ⟨f,u,v⟩ := interp [a,a,b,b] [0,c,c,d,d]
    (by simp [ha,hb]) (by simp [hc.le,hd.le])
  have t : buen 8 (-1) f := by norm_num at v;exact v
  have g := t _ same (by simpa using top)
  have fa : f a=1 := by
    obtain ⟨u,v,w,_⟩ := u a
    simp [iz] at w;linarith
  have fb : f b=1 := by
    obtain ⟨u,v,w,_⟩ := u b
    simp [iz] at w;linarith
  have fc : f c=0 := by
    obtain ⟨u,v,_,w,_⟩ := u c
    simpa [de] using w
  have fd : f d=0 := by
    obtain ⟨u,v,_,w,_⟩ := u d
    simpa [de] using w
  have fo : f 0=0 := by
    obtain ⟨u,v,_,w,_⟩ := u 0
    simpa [de] using w
  have mono (z : ℝ) : f z ≤ (if z<0 then (1:ℝ) else 0) ∧
      (¬dentro a b c d z → f z < (if z<0 then (1:ℝ) else 0)) := by
    obtain ⟨r,t,h,k,p,q⟩ := u z
    rcases lt_trichotomy z 0 with l|l|l
    · have rr := (p l).2 (by simp)
      rw [if_pos l]
      have U : 1-f z=(z-a)^2*(z-b)^2*r := by rw [h];simp only [iz];ring
      constructor
      · apply sub_nonneg.mp;rw [U];positivity
      intro o
      have j : z-a≠0 := sub_ne_zero.mpr (fun e => o (.inr (.inl e)))
      have k : z-b≠0 := sub_ne_zero.mpr (fun e => o (.inr (.inr (.inl e))))
      apply sub_pos.mp
      rw [U];positivity
    · subst z
      simp [fo,dentro]
    · have rr := (q l).2 (by simp)
      rw [if_neg (not_lt.mpr l.le)]
      have U : -f z=z*(c-z)^2*(d-z)^2*t := by rw [k];simp only [de];ring
      constructor
      · apply neg_nonneg.mp
        rw [U];positivity
      · intro o
        have j : c-z≠0 := sub_ne_zero.mpr (fun e => o (.inr (.inr (.inr (.inl e.symm)))))
        have k : d-z≠0 := sub_ne_zero.mpr (fun e => o (.inr (.inr (.inr (.inr e.symm)))))
        apply neg_pos.mp
        rw [U];positivity
  have w : ∑ j ∈ s, f (x j)<∑ j ∈ s, if x j<0 then (1:ℝ) else 0 :=
    sum_lt_sum (fun j _ => (mono _).1) ⟨i,hi,(mono _).2 off⟩
  rw [←sum_filter, sum_const,nsmul_eq_mul,mul_one] at w
  change 0 ≤ (∑ i ∈ s, f (x i))-(f 0+(m:ℝ)*(f a+f b+f c+f d)) at g
  rw [fa,fb,fc,fd,fo] at g
  have l : 2*(m:ℝ)<((s.filter fun j => x j<0).card:ℝ) := by linarith
  exact_mod_cast l

lemma recobra (μ : Med) (L : List ℝ)
    (z : ∀ j : ℕ,j<L.length → μ (pot j)=0)
    (so : ∀ f : ℝ → ℝ,(∀ a∈L,f a=0) → μ f=0) (f : ℝ → ℝ) : μ f=0 := by
  induction L generalizing μ f with
  | nil => exact so f (by simp)
  | cons a l ih =>
    let ν := peso μ (fun x => 1*x+ -a)
    let g := fun x => (f x-f a)/(x-a)
    have w : ν g=0 := by
      apply ih
      · intro j hj
        unfold ν
        rw [afin,z (j+1) (by simp;exact hj),z j (by simp;omega)];ring
      · intro k hk
        apply so
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · simp
        · simp [hk x h]
    have u : (fun x => (1*x+ -a)*g x)=f-f a • pot 0 := by
      ext x
      by_cases h : x=a
      · simp [h,pot,g]
      · simp [g,pot,←sub_eq_add_neg,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
    change μ (fun x => (1*x+ -a)*g x)=0 at w
    rw [u,map_sub,map_smul,z 0 (by simp),smul_zero,sub_zero] at w
    exact w

lemma reflejo (s : Finset ι) (x : ι → ℝ) (a b c d : ℝ) (m k : ℕ) :
    dif s (fun i => -x i) m (-c) (-d) (-a) (-b) (pot k)=
      (-1:ℝ)^k * dif s x m a b c d (pot k) := by
  have e (u : ℝ) : pot k (-u)=(-1:ℝ)^k*pot k u := by
    unfold pot;rw [neg_eq_neg_one_mul u,mul_pow]
  have z : pot k 0=(-1:ℝ)^k*pot k 0 := by simpa using e 0
  change (∑ i ∈ s,pot k (-x i)) - (pot k 0 + (m:ℝ)*(pot k (-c)+pot k (-d)+pot k (-a)+pot k (-b)))=
    (-1:ℝ)^k*((∑ i ∈ s,pot k (x i))-(pot k 0+(m:ℝ)*(pot k a+pot k b+pot k c+pot k d)))
  simp only [e,←mul_sum]
  linear_combination -z

theorem cinco (ha : a<0) (hb : b<0) (hc : 0<c) (hd : 0<d)
    (ord : s.card=4*m+1)
    (same : ∀ j : ℕ,j<8 → dif s x m a b c d (pot j)=0)
    (top : dif s x m a b c d (pot 8) ≤ 0) :
    ∀ f : ℝ → ℝ, dif s x m a b c d f=0 := by
  have supp (i : ι) (hi : i∈s) : dentro a b c d (x i) := by
    by_contra o
    have t := corte ha hb hc hd same top hi o
    have r : 2*m<(s.filter fun j => -x j<0).card := by
      apply corte (x:=fun j => -x j) (neg_neg_of_pos hc) (neg_neg_of_pos hd)
        (neg_pos.mpr ha) (neg_pos.mpr hb) _ _ hi
      · simp [dentro] at o ⊢
        tauto
      · intro k hk;rw [reflejo,same k hk,mul_zero]
      · rw [reflejo,show (-1:ℝ)^8=1 by norm_num,one_mul];exact top
    have r' := card_le_card (show (s.filter fun j => -x j<0) ⊆
        (s.filter fun j => ¬ x j<0) from by
          intro j hj
          obtain ⟨j1,j2⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨j1,by linarith⟩)
    have l := card_filter_add_card_filter_not (s:=s) (fun j => x j<0)
    omega
  apply recobra _ [0,a,b,c,d] (fun j hj => same j (by simp at hj;omega))
  intro f hz
  have z (j : ι) (hj : j∈s) : f (x j)=0 := hz _ (by simpa [dentro] using supp j hj)
  simp at hz
  obtain ⟨o,u,v,w,y⟩ := hz
  change (∑ i ∈ s,f (x i)) - (f 0 + (m:ℝ)*(f a+f b+f c+f d))=0
  rw [sum_eq_zero z,o,u,v,w,y];ring

end
end Libro.Ocho
#print axioms Libro.Ocho.cinco
