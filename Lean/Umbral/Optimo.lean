import CierreOcho
import Matriz26
import Valores
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Huella Matrix BookTheorem

lemma todo26 (b : Bool) :
    T (G b) 1=0 ∧ T (G b) 2=312 ∧ T (G b) 3=1482 ∧ T (G b) 4=22152 ∧
    T (G b) 5=245700 ∧ T (G b) 6=2999490 ∧ T (G b) 7=35795214 ∧
    T (G b) 8=(if b then 430121224 else 430121016) := by
  have c : ∀ w : Bool, cuenta w 1 1=312 ∧ cuenta w 1 2=1482 ∧ cuenta w 2 2=22152 ∧
      cuenta w 2 3=245700 ∧ cuenta w 3 3=2999490 ∧ cuenta w 3 4=35795214 ∧
      cuenta w 4 4=(if w then 430121224 else 430121016) := by decide +kernel
  obtain ⟨p,q,z,t,u,v,w⟩ := c b
  have t1 : T (G b) 1=0 := by simp [T,trace,Matrix.diag,(simple26 b).diag]
  have t2 := trazas26 b 0 0 (by decide) (by decide)
  have t3 := trazas26 b 0 1 (by decide) (by decide)
  have t4 := trazas26 b 1 1 (by decide) (by decide)
  have t5 := trazas26 b 1 2 (by decide) (by decide)
  have t6 := trazas26 b 2 2 (by decide) (by decide)
  have t7 := trazas26 b 2 3 (by decide) (by decide)
  have t8 := trazas26 b 3 3 (by decide) (by decide)
  norm_num [p,q,z,t,u,v,w] at t2 t3 t4 t5 t6 t7 t8
  refine ⟨t1,?_⟩
  norm_num [T,t2,t3,t4,t5,t6,t7,t8]


theorem siete26 (b : Bool) : Siete (G b) 3 := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,_⟩ := trazasModelo
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,_⟩ := todo26 b
  intro k l r
  have f : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact t1.trans a1.symm
  · exact t2.trans a2.symm
  · exact t3.trans a3.symm
  · exact t4.trans a4.symm
  · exact t5.trans a5.symm
  · exact t6.trans a6.symm
  · exact t7.trans a7.symm

theorem agudo :
    (∀ b, Siete (G b) 3 ∧ Avoids 6 7 (color (G b))) ∧
    BookRamsey 6 7 27 ∧
    Espectro (simple26 false) 3 ∧ ¬Espectro (simple26 true) 3 ∧
    T (G true) 8-T (G false) 8=208 ∧
    Pareja 3 (grafo (G false) 3) ∧ ¬ Pareja 3 (grafo (G true) 3) := by
  have o : Fintype.card J26=8*3+2 := by decide
  have cr (b : Bool) : Avoids 6 7 (color (G b)) ∧ BookRamsey 6 7 27 :=
    critico (m:=6) (by decide) (by decide) (simple26 b)
      (by simpa using costeCero (simple26 b) (by decide) o (siete26 b))
  have sp (b : Bool) := (minimo (simple26 b) (by decide) o (siete26 b)).2
  have pa (b : Bool) := octavo (simple26 b) (by decide) o (siete26 b)
  have e := trazasModelo.2.2.2.2.2.2.2
  have a : T (G false) 8=430121016 := (todo26 false).2.2.2.2.2.2.2
  have b : T (G true) 8=430121224 := (todo26 true).2.2.2.2.2.2.2
  have n : T (G true) 8 ≠ obj 3 8 := by rw [b,e];norm_num
  exact ⟨fun t => ⟨siete26 t,(cr t).1⟩,(cr false).2,(sp false).mp (a.trans e.symm),
      fun g => n ((sp true).mpr g),by rw [b,a];norm_num,
      (pa false).mp (a.trans e.symm),fun g => n ((pa true).mpr g)⟩


end
end Libro.Ocho

#print axioms Libro.Ocho.agudo
