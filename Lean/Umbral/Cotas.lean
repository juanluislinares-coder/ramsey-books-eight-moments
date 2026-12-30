import Espectral
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Med := (ℝ → ℝ) →ₗ[ℝ] ℝ
def pot (k : ℕ) (x : ℝ) : ℝ := x^k
def buen (n : ℕ) (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ μ : Med, (∀ j : ℕ, j<n → μ (pot j)=0) → 0≤s*μ (pot n) → 0≤μ f

def peso (μ : Med) (g : ℝ → ℝ) : Med where
  toFun f := μ (fun x => g x * f x)
  map_add' f k := by
    change μ (fun x => g x * (f x+k x)) = _
    simp_rw [mul_add]
    exact map_add μ (fun x => g x*f x) (fun x => g x*k x)
  map_smul' a f := by
    change μ (fun x => g x * (a*f x)) = a*μ (fun x => g x * f x)
    simp_rw [mul_left_comm (g _) a]
    exact map_smul μ a (fun x => g x * f x)

lemma afin (μ : Med) (a b : ℝ) (j : ℕ) :
    peso μ (fun x => a*x+b) (pot j) = a*μ (pot (j+1))+b*μ (pot j) := by
  change μ (fun x => (a*x+b)*pot j x)=_
  rw [show (fun x => (a*x+b)*pot j x)=a • pot (j+1)+b • pot j by
    ext x; simp [pot,pow_succ];ring, map_add,map_smul,map_smul]
  rfl

lemma sube {n : ℕ} {s : ℝ} {f : ℝ → ℝ} (hf : buen n s f) (a b : ℝ) :
    buen (n+1) (s*a) (fun x => (a*x+b)*f x) := by
  intro μ z q
  apply hf (peso μ (fun x => a*x+b))
  · intro j hj
    rw [afin,z (j+1) (by omega),z j (by omega)]; ring
  · rw [afin,z n (by omega),mul_zero,add_zero,←mul_assoc]
    exact q

def iz : List ℝ → ℝ → ℝ
 | [],_ => 1
 | l::ls,x => (x-l)*iz ls x
def de : List ℝ → ℝ → ℝ
 | [],_ => 1
 | r::rs,x => (r-x)*de rs x

def test (l r : List ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, ∃ u v : ℝ, 1-f x=iz l x*u ∧ f x=de r x*v ∧
   (x<0 → 0≤u ∧ (r≠[] → 0<u)) ∧ (0<x → 0≤v ∧ (l≠[] → 0<v))

lemma junta {l r : List ℝ} {a b : ℝ} (ha : a<0) (hb : 0≤b)
    {f g : ℝ → ℝ} (u : test l (b::r) f) (v : test (a::l) r g) :
    test (a::l) (b::r) (fun x => ((x-a)*f x+(b-x)*g x)/(b-a)) := by
  intro x
  obtain ⟨u₁,v₁,fu,fv,h1,k1⟩ := u x
  obtain ⟨u₂,v₂,gu,gv,h2,k2⟩ := v x
  have den := sub_pos.mpr (lt_of_lt_of_le ha hb)
  refine ⟨(u₁+(b-x)*u₂)/(b-a),((x-a)*v₁+v₂)/(b-a),?_,?_,?_,?_⟩
  · simp only [iz] at gu ⊢
    rw [←mul_div_assoc,sub_div' den.ne']
    congr 1
    linear_combination (x-a)*fu + (b-x)*gu
  · simp only [de] at fv ⊢
    rw [←mul_div_assoc,fv,gv];ring
  · intro hx
    have k := (h1 hx).2 (by simp)
    have z := (h2 hx).1
    have p : 0<b-x := by linarith
    have q := div_pos (add_pos_of_pos_of_nonneg k (mul_nonneg p.le z)) den
    exact ⟨q.le,fun _ => q⟩
  · intro hx
    have k := (k2 hx).2 (by simp)
    have z := (k1 hx).1
    have p : 0<x-a := by linarith
    have q := div_pos (add_pos_of_nonneg_of_pos (mul_nonneg p.le z) k) den
    exact ⟨q.le,fun _ => q⟩

lemma interp (l r : List ℝ) (hl : ∀ a ∈ l,a<0) (hr : ∀ b ∈ r,0≤b) :
    ∃ f, test l r f ∧ buen (l.length+r.length-1) ((-1)^r.length) f := by
  induction l generalizing r with
  | nil =>
    refine ⟨0,?_,?_⟩
    · intro x
      exact ⟨1,0,by simp [iz],by simp,by simp,by simp⟩
    · intro μ _ _;simp
  | cons a l ih =>
    induction r with
    | nil =>
      refine ⟨pot 0,?_,?_⟩
      · intro x
        exact ⟨0,1,by simp [pot],by simp [de,pot],by simp,by simp⟩
      · simp only [List.length_nil,List.length_cons,Nat.add_zero,Nat.add_sub_cancel,pow_zero]
        intro μ e g
        by_cases h : l.length=0
        · simpa [h] using g
        · exact (e 0 (by omega)).ge
    | cons b r jh =>
      obtain ⟨f,u,fu⟩ := ih (b::r) (fun x hx => hl x (by simp [hx])) hr
      obtain ⟨g,v,gv⟩ := jh (fun x hx => hr x (by simp [hx]))
      have ha := hl a (by simp)
      have hb := hr b (by simp)
      refine ⟨_,junta ha hb u v,?_⟩
      simp only [List.length_cons,Nat.add_succ,Nat.succ_add,pow_succ] at fu gv ⊢
      have F := sube fu 1 (-a)
      have G := sube gv (-1) b
      simp only [mul_one,one_mul,← sub_eq_add_neg,neg_one_mul,neg_add_eq_sub] at F G
      intro μ e hμ
      have A := F μ e hμ
      have B := G μ e hμ
      have den := sub_pos.mpr (lt_of_lt_of_le ha hb)
      let U := fun x => (x-a)*f x
      let V := fun x => (b-x)*g x
      rw [show (fun x => ((x-a)*f x+(b-x)*g x)/(b-a))=(b-a)⁻¹ • (U+V)
        by ext x; simp [U,V,div_eq_mul_inv,mul_comm],map_smul,map_add]
      exact mul_nonneg (inv_nonneg.mpr den.le) (add_nonneg A B)

end
end Libro.Ocho
#print axioms Libro.Ocho.interp
