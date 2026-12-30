import Ocho
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : M ι} {h m : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

lemma borde (a : Simple A) (b : Simple B) (e : Exacto m A) (f : Exacto m B)
    (ord : (Fintype.card ι:ℤ)=4*m+2)
    (same : ∀ t : ℕ,t≤7 → (A^t).trace=(B^t).trace)
    (i j : ℕ) (l : i+2*j=8) :
    (B^i*D m B^j).trace-(A^i*D m A^j).trace =
      (-1:ℤ)^j*((B^8).trace-(A^8).trace) := by
  obtain ⟨sa,da⟩ := deficit a e ord
  obtain ⟨sb,db⟩ := deficit b f ord
  induction j generalizing i with
  | zero =>
    have e8 : i=8 := by omega
    simp [e8]
  | succ j ih =>
    have z := ih (i+2) (by omega)
    rw [paso f.1 db sb,paso e.1 da sa,levanta a b e f ord same i j (by omega),
      levanta a b e f ord same (i+1) j (by omega),pow_succ (-1:ℤ)]
    linear_combination -z

lemma eigenZ (s : Simple A) (r : Reg (4*h) A) (p : 0<h)
    {v : ι → ℤ} (e : Z A *ᵥ v=0) :
    (∑ i,v i)=0 ∧ W h (D (2*h) A) *ᵥ v=(h*(4*h+1)) • v := by
  have w : uno ι *ᵥ v=0 := by
    have a : (uno ι * Z A) *ᵥ v=0 := by rw [← mulVec_mulVec,e,mulVec_zero]
    have y : uno ι * Z A = ((4*h)^2+4*h) • uno ι := by
      rw [Z,mul_add,←pow_two,r.izqPot s,r.izquierda s,add_smul]
    rw [y,smul_mulVec] at a
    exact (smul_eq_zero.mp a).resolve_left (by positivity)
  constructor
  · cases isEmpty_or_nonempty ι with
    | inl x => simp
    | inr x =>
      obtain ⟨i⟩ := x
      simpa [uno,mulVec,dotProduct] using congrFun w i
  · have d : D (2*h) A *ᵥ v=(2*h) • v := by
      rw [D,sub_mulVec,smul_mulVec,add_mulVec,one_mulVec,w,add_zero,e,sub_zero]
    rw [W,sub_mulVec,smul_mulVec,one_mulVec,Z,add_mulVec,←mulVec_mulVec,d,mulVec_smul,d,
        smul_smul,←add_smul,←sub_smul]
    congr 1
    ring

theorem diferencia (a : Simple A) (b : Simple B) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2)
    (e : Exacto (2*h) A) (w : Pareja h (D (2*h) A))
    (same : ∀ t : ℕ, t≤7 → (A^t).trace=(B^t).trace) :
    Exacto (2*h) B ∧ (W h (D (2*h) B)*W h (D (2*h) B)).trace-2*(h*(4*h+1))^2 =
       (B^8).trace-(A^8).trace := by
  have l : 0<2*h := by omega
  have y : coste (2*h) A=coste (2*h) B := by
    rw [coste,coste,same 2 (by omega),same 3 (by omega),same 4 (by omega)]
  have f := (caracteriza l b).mp (y.symm.trans ((caracteriza l a).mpr e))
  have o : (Fintype.card ι:ℤ)=4*(2*h)+2 := by omega
  obtain ⟨sa,ra⟩ := deficit a e o
  refine ⟨f,?_⟩
  have q (i : ℕ) (x : i≤3) : (D (2*h) A ^ i).trace=(D (2*h) B ^ i).trace := by
    simpa using levanta a b e f o same 0 i (by omega)
  have z (C : M ι) : (W h C*W h C).trace =
      ((C^4).trace+(C^3).trace-h*(C^2).trace)+
      ((C^3).trace+(C^2).trace-h*(C^1).trace)-
      h*((C^2).trace+(C^1).trace-h*(C^0).trace) := by
    have u := trW h C 0 (W h C)
    rw [trDosW,trDosW,trDosW,pow_zero,one_mul] at u
    simpa only [pow_zero] using u
  have g := borde a b e f o same 0 4 (by omega)
  rw [pow_zero,one_mul,pow_zero,one_mul,show (-1:ℤ)^4=1 by decide,one_mul] at g
  rw [←bruto sa ra ord w,z,z,q 3 (by decide),q 2 (by decide),q 1 (by decide),q 0 (by decide)]
  linear_combination g

theorem saltoExacto (a : Simple A) (b : Simple B) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2) (e : Exacto (2*h) A) (w : Pareja h (D (2*h) A))
    (same : ∀ t : ℕ, t≤7 → (A^t).trace=(B^t).trace)
    {v : ι → ℤ} (nul : Z B *ᵥ v=0) :
    (∑ i,∑ j,((Fintype.card ι:ℤ)*norma v*W h (D (2*h) B) i j-
      h*(4*h+1)*rangoDos v i j)^2) =
    ((Fintype.card ι:ℤ)*norma v)^2*((B^8).trace-(A^8).trace) := by
  obtain ⟨f,g⟩ := diferencia a b p ord e w same
  obtain ⟨s,r⟩ := deficit b f (by omega)
  obtain ⟨t,y⟩ := eigenZ b (show Reg (4*h) B by intro i;rw [f.1];ring) p nul
  rw [residual t (Wreg r) y (simW h s),g]

theorem umbral (a : Simple A) (b : Simple B) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2) (e : Exacto (2*h) A) (w : Pareja h (D (2*h) A))
    (same : ∀ t : ℕ, t≤7 → (A^t).trace=(B^t).trace)
    (sing : (Z B).det=0) :
    (A^8).trace ≤ (B^8).trace ∧ ((A^8).trace=(B^8).trace ↔ Pareja h (D (2*h) B)) := by
  obtain ⟨f,g⟩ := diferencia a b p ord e w same
  obtain ⟨s,r⟩ := deficit b f (by omega)
  obtain ⟨v,nz,nul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  obtain ⟨t,y⟩ := eigenZ b (show Reg (4*h) B by intro i;rw [f.1];ring) p nul
  constructor
  · have q : 0 ≤ ((Fintype.card ι:ℤ)*norma v)^2*((B^8).trace-(A^8).trace) := by
      rw [←saltoExacto a b p ord e w same nul]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    have u : 0<(Fintype.card ι:ℤ) := by omega
    have l := normaPos nz
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right q (by positivity))
  · constructor
    · intro eq
      apply (particion s r p ord).mp
      apply (criterioDos s r).mpr
      exact cauchyIgual s r p ord nz t y (by omega)
    · intro d
      rw [bruto s r ord d] at g
      omega

end Libro.Huella
#print axioms Libro.Huella.diferencia
#print axioms Libro.Huella.saltoExacto
#print axioms Libro.Huella.umbral
