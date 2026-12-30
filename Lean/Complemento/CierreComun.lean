import Recorridos
import Componentes
import Enlace13
import Prisma
namespace Libro.Orden
open Huella Ocho
set_option maxHeartbeats 2000000

/-- A trace-only version of the existence equivalence. -/
theorem realizacionOcho {h : ℕ} (pos : 0<h) :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : M V), Simple G ∧
      Fintype.card V=8*h+2 ∧ ∀ k : ℕ, 1≤k → k≤8 → T G k=obj h k) ↔ Existe h := by
  rw [← equivalencia pos]
  constructor
  · rintro ⟨V,f,d,G,s,n,t⟩
    exact ⟨V,f,d,G,s,n,(ochoSinHipotesis s pos n t).1⟩
  · rintro ⟨V,f,d,G,s,n,t⟩
    exact ⟨V,f,d,G,s,n,fun i _ _ => iguales s t i⟩

theorem ciclos26 (b : Bool) :
    seisT (grafo (G b) 3)=6*52 ∧
    ochoQ (grafo (G b) 3)=8*(if b then 182 else 156) := by
  have n : Fintype.card J26=8*3+2 := by decide
  have a := triangulos (simple26 b) (by decide) n (siete26 b)
  have c := cuadrilateros (simple26 b) (by decide) n (siete26 b)
  have t := (todo26 b).2.2.2.2.2.2.2
  have e := trazasModelo.2.2.2.2.2.2.2
  refine ⟨by simpa using a,?_⟩
  apply Int.cast_injective (α:=ℝ)
  cases b <;> rw [t,e] at c <;> norm_num at c ⊢ <;> linarith

end Libro.Orden
#print axioms Libro.Orden.realizacionOcho
#print axioms Libro.Orden.ciclos26
