import Minimo
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Huella Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}

def vS (t : ℝ) (k : ℕ) := (negR t)^k+(posR t)^k
def va (k : ℕ) := vS (u 3) k + vS (v 3) k
def vb (k : ℕ) := u 3*vS (u 3) k + v 3*vS (v 3) k
lemma vs0 (t : ℝ) : vS t 0=2 := by norm_num [vS]
lemma vs1 (t : ℝ) : vS t 1= -1 := by simp [vS,negR,posR];ring
lemma vs2 {t : ℝ} (q : 0<t) (k : ℕ) :
    vS t (k+2)=t*vS t k - vS t (k+1) := by
  obtain ⟨_,_,r,w⟩ := raices q
  unfold Zr at r w
  simp only [vS,pow_succ]
  linear_combination (negR t)^k*r+(posR t)^k*w

lemma suma3 : u 3+v 3=13 := by unfold u v p;push_cast;ring
lemma pol3 : (u 3)^2=13*u 3-39 ∧ (v 3)^2=13*v 3-39 := by
  have l := sqp 3
  unfold u v p
  unfold p at l
  push_cast at l ⊢
  constructor <;> linear_combination l/4

lemma iniA : va 0=4 ∧ va 1= -2 ∧ vb 0=26 ∧ vb 1= -13 := by
  simp only [va,vb,vs0,vs1]
  refine ⟨by norm_num,by norm_num,?_,?_⟩ <;> linarith [suma3]

lemma recA (k : ℕ) : va (k+2)=vb k-va (k+1) := by
  unfold va vb
  rw [vs2 (uv (show 0<3 by decide)).1,vs2 (uv (show 0<3 by decide)).2]
  ring
lemma recB (k : ℕ) : vb (k+2)=13*vb k-39*va k-vb (k+1) := by
  unfold vb va
  rw [vs2 (uv (show 0<3 by decide)).1,vs2 (uv (show 0<3 by decide)).2]
  linear_combination vS (u 3) k*pol3.1 + vS (v 3) k*pol3.2

lemma modelo3 (k : ℕ) : obj 3 k=(12:ℝ)^k+0^k+6*va k := by
  simp only [obj,ref,LinearMap.coe_mk,AddHom.coe_mk,va,vS,pot]
  norm_num
  ring

theorem trazasModelo : obj 3 1=0 ∧ obj 3 2=312 ∧ obj 3 3=1482 ∧ obj 3 4=22152 ∧
    obj 3 5=245700 ∧ obj 3 6=2999490 ∧ obj 3 7=35795214 ∧ obj 3 8=430121016 := by
  obtain ⟨a,b,c,d⟩ := iniA
  have s0 := recA 0
  have s1 := recA 1
  have s2 := recA 2
  have s3 := recA 3
  have s4 := recA 4
  have s5 := recA 5
  have s6 := recA 6
  have t0 := recB 0
  have t1 := recB 1
  have t2 := recB 2
  have t3 := recB 3
  have t4 := recB 4
  norm_num at s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4
  norm_num [modelo3,a,b,c,d,s0,s1,s2,s3,s4,s5,s6,t0,t1,t2,t3,t4]

end
end Libro.Ocho

#print axioms Libro.Ocho.trazasModelo
