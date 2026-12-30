import Trazas
import Filas13
import Optimo
namespace Libro.Orden
open Finset Matrix Huella Gemelos
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {p h : ℕ} [Fact (Nat.Prime p)] {N X : Solapes.F p}

theorem trazaIso {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : M ι} {B : M κ} (e : ι ≃ κ) (q : ∀ i j, A i j=B (e i) (e j)) (k : ℕ) :
    Ocho.T A k=Ocho.T B k := by
  have w (m : ℕ) (i j : ι) : (A^m) i j=(B^m) (e i) (e j) := by
    induction m generalizing i j with
    | zero => simp [one_apply]
    | succ m ih =>
      rw [pow_succ,pow_succ,mul_apply,mul_apply]
      exact Fintype.sum_equiv e _ _ fun t => by rw [ih,q]
  exact congrArg Int.cast (Fintype.sum_equiv e _ _ fun i => w k i i :
    (A^k).trace=(B^k).trace)

theorem modeloDeCruce (b : Datos h N X) (k : ℕ) : Ocho.T (R N X) k=Ocho.obj h k := by
  have c : Conf h (C N) := by
    refine ⟨by rw [ZMod.card,b.tam],⟨fun i j => b.reg.bin _,?_,?_⟩,?_,cuadrado b.reg⟩
    · intro i j;exact (congrArg (fun A : Mat p => A j i) (cSim b.reg))
    · intro i;rw [cAp,sub_self,b.reg.origen]
    · intro i
      exact (Fintype.sum_equiv (Equiv.subRight i) (fun j => C N i j) N (fun _ => rfl)).trans b.reg.suma
  have f : (R N N).charpoly=(R N X).charpoly := by
    have eq := cospectrales b
    rw [sobreQ,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,charpoly_map,charpoly_map] at eq
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective eq
  have a := momentos (modelo b.modelo).1 (modelo b).1 f k
  have swap : Ocho.T (R N N) k=Ocho.T (doble (C N)) k := by
    apply trazaIso (Equiv.sumComm _ _)
    have z : C (alt N)=comp (C N) := eq_sub_iff_add_eq.mpr (complemento N)
    rw [R,z,cSim b.reg]
    rintro (i|i) (j|j) <;> rfl
  unfold Ocho.T at swap ⊢
  rw [←a,swap]
  exact c.trazas (by have := b.grande;omega) k

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
theorem testigo13 : ¬Iso n13 x13 ∧
    ∀ k : ℕ, Ocho.T (R n13 n13) k=Ocho.obj 3 k ∧ Ocho.T (R n13 x13) k=Ocho.obj 3 k :=
  ⟨ejemplo13.1.noIso, fun k => ⟨modeloDeCruce filas13.base k, modeloDeCruce filas13.nueva k⟩⟩

end
end Libro.Orden
#print axioms Libro.Orden.modeloDeCruce
#print axioms Libro.Orden.testigo13
