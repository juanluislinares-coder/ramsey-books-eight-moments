import Minimo
import Ciclos
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Huella Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}

def res (h : ℕ) : Med where
  toFun f := ref h f-f (4*h)
  map_add' f g := by rw [map_add,Pi.add_apply];ring
  map_smul' k f := by rw [map_smul]; simp [mul_sub]

def mix (h i j : ℕ) (x : ℝ) := x^i*(2*h-Zr x)^j

lemma pasoR (h i j : ℕ) :
    res h (mix h i (j+1)) =
    2*h*res h (mix h i j) - (res h (mix h (i+2) j)+res h (mix h (i+1) j)) := by
  rw [show mix h i (j+1)=(2*(h:ℝ)) • mix h i j -
    (mix h (i+2) j + mix h (i+1) j) by
      ext x; simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,mix,Zr,pow_succ];ring]
  rw [map_sub,map_add,map_smul];rfl

lemma primeros (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) :
    Exacto (2*(h:ℤ)) A ∧ Simple (D (2*h) A) ∧ Reg (2*h) (D (2*h) A) := by
  have e := (caracteriza (show 0<2*(h:ℤ) by omega) s).mp (costeCero s ph ord r)
  exact ⟨e,deficit s e (by omega)⟩

lemma mixtos (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) (i j : ℕ) (b : i+2*j≤8) :
    ((A^i*D (2*h) A^j).trace:ℝ) =
     (4*(h:ℝ))^i*(2*h)^j + res h (mix h i j) +
       (-1:ℝ)^j*(T A (i+2*j)-obj h (i+2*j)) := by
  obtain ⟨e,sd,rd⟩ := primeros s ph ord r
  have tz (k : ℕ) (g : k<8) : T A k=obj h k := by
    by_cases q : k=0
    · subst k
      simp [T,obj,ref,pot,ord];ring
    · exact r k (by omega) (by omega)
  have u : (uno ι).trace=(8*(h:ℤ)+2) := by simp [trace,Matrix.diag,uno,ord]
  induction j generalizing i with
  | zero =>
    rw [show mix h i 0=pot i by ext; simp [mix,pot]]
    simp [res,T,obj,pot]
  | succ j ih =>
    rw [paso e.1 rd sd,u]
    push_cast
    rw [ih i (by omega),ih (i+2) (by omega),ih (i+1) (by omega),pasoR,
       tz (i+2*j) (by omega),tz (i+1+2*j) (by omega),
       show i+2*(j+1)=i+2+2*j by omega,
       show 2*(2*(h:ℝ))=4*h by ring,pow_succ (-1:ℝ) j,
       pow_succ (2*(h:ℝ)) j,pow_succ (4*(h:ℝ)) (i+1),pow_succ (4*(h:ℝ)) i]
    ring

lemma resultadoD (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) (j : ℕ) (b : j≤4) :
    ((D (2*h) A^j).trace:ℝ)=2*(2*(h:ℝ))^j +
      4*h*((2*h-u h)^j+(2*h-v h)^j)+(-1:ℝ)^j*(T A (2*j)-obj h (2*j)) := by
  have z := mixtos s ph ord r 0 j (by omega)
  rw [pow_zero,one_mul,Nat.zero_add,pow_zero,one_mul] at z
  have q : res h (mix h 0 j)=(2*(h:ℝ))^j+4*h*((2*h-u h)^j+(2*h-v h)^j) := by
    have y := modeloZ ph (fun t => (2*h-t)^j)
    have f : mix h 0 j=(fun x => (2*h-Zr x)^j) := by ext; simp [mix]
    rw [f]
    change ref h _ - _=_
    rw [y];unfold Zr;ring
  rw [z,q];ring

end
end Libro.Ocho

#print axioms Libro.Ocho.resultadoD
