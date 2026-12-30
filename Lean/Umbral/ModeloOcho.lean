import Rigidez
import Cierre
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Huella Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}

def p (h : ℕ) : ℝ := 4*h+1
def u (h : ℕ) := (p h + Real.sqrt (p h))/2
def v (h : ℕ) := (p h - Real.sqrt (p h))/2
def negR (t : ℝ) := (-1-Real.sqrt (1+4*t))/2
def posR (t : ℝ) := (-1+Real.sqrt (1+4*t))/2
def Zr (t : ℝ) := t^2+t
def ref (h : ℕ) : Med where
  toFun f := f (4*h)+f 0+2*(h:ℝ)*
    (f (negR (u h))+f (negR (v h))+f (posR (u h))+f (posR (v h)))
  map_add' f g := by simp only [Pi.add_apply];ring
  map_smul' k f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def T (A : M ι) (k : ℕ) : ℝ := (A^k).trace
def obj (h k : ℕ) : ℝ := ref h (pot k)
def Siete (A : M ι) (h : ℕ) := ∀ k : ℕ, 1≤k → k≤7 → T A k=obj h k

lemma sqp (h : ℕ) : Real.sqrt (p h)^2=p h := Real.sq_sqrt (by unfold p; positivity)
lemma uv (ph : 0<h) : 0<u h ∧ 0<v h := by
  have y : 1<p h := by unfold p; have hh : 0<(h:ℝ) := by exact_mod_cast ph
                       linarith
  have z : Real.sqrt (p h)<p h := by nlinarith [sqp h]
  unfold u v
  constructor <;> linarith [Real.sqrt_nonneg (p h)]

lemma raices {t : ℝ} (q : 0<t) :
    negR t < 0 ∧ 0 < posR t ∧ Zr (negR t)=t ∧ Zr (posR t)=t := by
  have e : Real.sqrt (1+4*t)^2=1+4*t := Real.sq_sqrt (by positivity)
  unfold negR posR Zr
  have g : 1<Real.sqrt (1+4*t) := by nlinarith [Real.sqrt_nonneg (1+4*t)]
  refine ⟨by linarith,by linarith,?_,?_⟩ <;> nlinarith

lemma modeloZ (ph : 0<h) (f : ℝ → ℝ) :
    ref h (fun x => f (Zr x)) =
      f ((4*(h:ℝ))^2+4*h)+f 0+4*(h:ℝ)*(f (u h)+f (v h)) := by
  obtain ⟨_,_,a,b⟩ := raices (uv ph).1
  obtain ⟨_,_,c,d⟩ := raices (uv ph).2
  simp only [ref,LinearMap.coe_mk,AddHom.coe_mk,a,b,c,d,show Zr 0=0 by simp [Zr]]
  unfold Zr
  ring

lemma primera (A : M ι) (ph : 0<h) (r : Siete A h) :
    T A 2+T A 1 = (8*(h:ℝ)+2)*(4*h) := by
  rw [r 2 (by decide) (by decide),r 1 (by decide) (by decide),obj,obj,←map_add,
      show pot 2+pot 1=(fun x => id (Zr x)) by ext;simp [pot,Zr],modeloZ ph id]
  simp only [id,u,v,p]
  ring

lemma segunda (A : M ι) (ph : 0<h) (r : Siete A h) :
    T A 4+2*T A 3+T A 2 = ((4*(h:ℝ))^2+4*h)^2 + 2*(h:ℝ)*((4*h+1)^2+(4*h+1)) := by
  rw [r 4 (by decide) (by decide),r 3 (by decide) (by decide),r 2 (by decide) (by decide)]
  have w := modeloZ ph (fun t => t^2)
  rw [show (fun x => (Zr x)^2)=pot 4+(2:ℝ) • pot 3+pot 2 by ext; simp [Zr,pot];ring] at w
  rw [map_add,map_add,map_smul] at w
  unfold obj
  change _ + (2:ℝ)*_ + _ = _ at w
  rw [w]
  unfold u v
  have sq := sqp h
  unfold p at sq ⊢
  linear_combination 2*(h:ℝ)*sq

lemma costeCero (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2) (r : Siete A h) :
    coste (2*(h:ℤ)) A=0 := by
  have uno : T A 1=0 := by simp [T,trace,Matrix.diag,s.diag]
  have g := primera A ph r
  rw [uno,add_zero] at g
  have z := segunda A ph r
  rw [g] at z
  apply Int.cast_injective (α:=ℝ)
  rw [coste,ord]
  push_cast
  unfold T at g z
  rw [g]
  linear_combination z

lemma sumaEig (s : Simple A) (k : ℕ) :
    T A k=∑ i,pot k ((hreal s).eigenvalues i) := by
  rw [T,traspaso]
  conv_lhs => rw [(hreal s).spectral_theorem,← map_pow,trace_map,diagonal_pow,trace_diagonal]
  simp [pot]

lemma principal (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) : ∃ i,(hreal s).eigenvalues i=4*h := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have e := (caracteriza (show 0<2*(h:ℤ) by omega) s).mp (costeCero s ph ord r)
  have z : (realM A).charpoly.eval (4*(h:ℝ))=0 := by
    rw [eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => (1:ℝ),by
      obtain ⟨j⟩ := (inferInstance : Nonempty ι)
      intro ez
      simpa using congrFun ez j,?_⟩
    ext i
    have row := congrArg (Int.cast (R:=ℝ)) (e.1 i)
    unfold grado at row
    push_cast at row
    rw [sub_mulVec,Matrix.scalar_apply]
    simp [realM,RingHom.mapMatrix_apply,mulVec,dotProduct,row]
    ring
  rw [(hreal s).charpoly_eq,Polynomial.eval_prod,prod_eq_zero_iff] at z
  obtain ⟨i,_,w⟩ := z
  refine ⟨i,?_⟩
  symm;apply sub_eq_zero.mp;simpa using w

end
end Libro.Ocho

#print axioms Libro.Ocho.costeCero
