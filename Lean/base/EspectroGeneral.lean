import Bloques
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

def puente (N X : F p) : Grande p := fromBlocks (C N) 0 0 (C X)
def auxiliar (N : F p) : Mat p := (2:ℤ) • (C N+1)-J p

lemma derecha (r : Regular h N) : C N*auxiliar N=(2*(h:ℤ)) • (1:Mat p) := by
  unfold auxiliar
  rw [mul_sub,Matrix.mul_smul,mul_add,mul_one,cuadrado r,smul_smul,
      smul_add,(masaC N).1,r.suma,add_sub_cancel_right]

lemma entrelaza (b : Datos h N X) : R N N*puente N X=puente N X*R N X := by
  unfold R puente
  rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj]
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  have j := gram N
  rw [cSim b.reg] at j
  rw [cSim b.reg,gram,b.igual,j]
  repeat' first | constructor | exact conmuta _ _

lemma inversa (b : Datos h N X) :
    ∃ T : Grande p, puente N X*T=((2*(h:ℤ))^2) • (1:Grande p) := by
  let P := auxiliar N
  have a : C N*(C N*(P*P))=((2*(h:ℤ))^2) • (1:Mat p) := by
    rw [← mul_assoc (C N) P P,show C N * P=_ from derecha b.reg,Matrix.smul_mul,
      one_mul,Matrix.mul_smul,show C N * P=_ from derecha b.reg,smul_smul,sq]
  have j := gram N
  rw [cSim b.reg] at j
  have u : C X*((C X)ᵀ*(P*P))=((2*(h:ℤ))^2) • (1:Mat p) := by
    rw [← mul_assoc,gram,b.igual,← j,mul_assoc]
    exact a
  refine ⟨fromBlocks (C N*(P*P)) 0 0 ((C X)ᵀ*(P*P)),?_⟩
  unfold puente
  rw [fromBlocks_multiply]
  simp only [zero_mul,mul_zero,zero_add,add_zero,a,u]
  rw [← fromBlocks_one (l:=K) (m:=K),fromBlocks_smul,smul_zero]

def sobreQ (m : ℕ) [NeZero m] := (Int.castRingHom ℚ).mapMatrix (m:=V m)

lemma semejanza (A B U T : Grande p) (k : ℤ) (nz : k≠0) (f : A*U=U*B)
    (v : U*T=k • (1:Grande p)) :
    (sobreQ p A).charpoly=(sobreQ p B).charpoly := by
  have a := congrArg (sobreQ p) f
  have r := congrArg (sobreQ p) v
  rw [map_mul,map_mul] at a
  rw [map_mul,map_zsmul,map_one] at r
  let L := (k:ℚ)⁻¹ • sobreQ p T
  have b : sobreQ p U*L=1 := by
    unfold L
    rw [Matrix.mul_smul,r,← Int.cast_smul_eq_zsmul ℚ,smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast nz : (k:ℚ)≠0),one_smul]
  have c : L*sobreQ p U=1 := mul_eq_one_comm.mp b
  calc
    _ = ((sobreQ p A*sobreQ p U)*L).charpoly := by rw [mul_assoc,b,mul_one]
    _ = _ := by rw [a,charpoly_mul_comm,← mul_assoc,c,one_mul]

theorem cospectrales (b : Datos h N X) :
    (sobreQ p (R N N)).charpoly=(sobreQ p (R N X)).charpoly := by
  obtain ⟨T,u⟩ := inversa b
  have a : (0:ℤ)<h := by have := b.grande;omega
  exact semejanza _ _ _ _ _ (by positivity) (entrelaza b) u

end Libro.Gemelos
#print axioms Libro.Gemelos.cospectrales
