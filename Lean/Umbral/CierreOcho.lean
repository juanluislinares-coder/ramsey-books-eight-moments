import Enlace
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Huella Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}


abbrev grafo (A : M ι) (h : ℕ) := D (2*(h:ℤ)) A

lemma triangulos (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2) (r : Siete A h) :
    seisT (grafo A h)=(8*(h:ℤ)+2)*(2*h)*(h-1) := by
  have l := resultadoD s ph ord r 3 (by decide)
  rw [r (2*3) (by decide) (by decide),sub_self,mul_zero,add_zero,trTres] at l
  apply Int.cast_injective (α:=ℝ)
  unfold grafo
  rw [l]
  push_cast
  have q := sqp h
  unfold u v p
  unfold p at q
  linear_combination (-3*(h:ℝ))*q

lemma cuadrilateros (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) :
    (ochoQ (grafo A h):ℝ) - 8*(4*h+1)*(h:ℝ)*(h-1)^2 =
      T A 8-obj h 8 := by
  obtain ⟨_,sd,rd⟩ := primeros s ph ord r
  have l := resultadoD s ph ord r 4 (by decide)
  rw [trCuatro sd rd,ord] at l
  push_cast at l
  have q := sqp h
  unfold u v p at l
  unfold p at q
  unfold grafo
  change _ = _ + _ + (-1:ℝ)^4*(T A 8-obj h 8) at l
  linear_combination l + ((h:ℝ)/2)*(6+Real.sqrt (4*h+1)^2+(4*h+1))*q

lemma pesoCiclos (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) :
    (ochoQ (grafo A h)+2*seisT (grafo A h)-8*(4*h+1)*(h:ℤ)^2*(h-1):ℤ) =
      ochoQ (grafo A h)-8*(4*h+1)*(h:ℤ)*(h-1)^2 := by
  rw [triangulos s ph ord r];ring

lemma identidad (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) :
    (W h (grafo A h)*W h (grafo A h)).trace-2*((h:ℤ)*(4*h+1))^2 =
      ochoQ (grafo A h)-8*(4*h+1)*(h:ℤ)*(h-1)^2 := by
  obtain ⟨_,sd,rd⟩ := primeros s ph ord r
  rw [←pesoCiclos s ph ord r,cuentaCiclos sd rd,ord]
  unfold grafo
  push_cast;ring

theorem octavo (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) : T A 8=obj h 8 ↔ Pareja h (grafo A h) := by
  obtain ⟨e,sd,rd⟩ := primeros s ph ord r
  have u : T A 8=obj h 8 ↔
      (W h (grafo A h)*W h (grafo A h)).trace=2*((h:ℤ)*(4*h+1))^2 := by
    rw [←sub_eq_zero,←cuadrilateros s ph ord r,
        ←sub_eq_zero (a:=(W h (grafo A h)*W h (grafo A h)).trace),identidad s ph ord r]
    norm_cast
  exact ⟨fun eq => ocho s e (by omega) (by omega)
      (singular s ((minimo s ph ord r).2.mp eq)) (u.mp eq),
    fun w => u.mpr (bruto sd rd (by omega) w)⟩

theorem ciclosSinDesconexion (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) :
    8*(4*h+1)*(h:ℤ)^2*(h-1) ≤ ochoQ (grafo A h)+2*seisT (grafo A h) ∧
    (ochoQ (grafo A h)+2*seisT (grafo A h)=8*(4*h+1)*(h:ℤ)^2*(h-1) ↔
      Pareja h (grafo A h)) := by
  have l := cuadrilateros s ph ord r
  constructor
  · rw [←sub_nonneg,pesoCiclos s ph ord r]
    have a := sub_nonneg.mpr (minimo s ph ord r).1
    rw [←l] at a
    exact_mod_cast a
  · rw [←sub_eq_zero,pesoCiclos s ph ord r,←octavo s ph ord r,←sub_eq_zero (a:=T A 8),←l]
    norm_cast

open BookTheorem
theorem ochoSinHipotesis (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (momentos : ∀ k : ℕ, 1≤k → k≤8 → T A k=obj h k) :
    Espectro s h ∧ (∀ k : ℕ,T A k=obj h k) ∧ A.det=0 ∧
    Pareja h (grafo A h) ∧ Avoids (2*h) (2*h+1) (color A) ∧
    BookRamsey (2*h) (2*h+1) (8*h+3) := by
  have r : Siete A h := fun k a b => momentos k a (by omega)
  have g := momentos 8 (by decide) (by decide)
  have f := reconoce s ph ord r g.le
  refine ⟨f,iguales s f,singular s f,(octavo s ph ord r).mp g,?_⟩
  rw [show 8*h+3=4*(2*h)+3 by omega]
  apply critico (by omega) (by omega) s
  simpa using costeCero s ph ord r


end
end Libro.Ocho

#print axioms Libro.Ocho.triangulos
#print axioms Libro.Ocho.cuadrilateros
#print axioms Libro.Ocho.octavo
#print axioms Libro.Ocho.ciclosSinDesconexion
#print axioms Libro.Ocho.ochoSinHipotesis
