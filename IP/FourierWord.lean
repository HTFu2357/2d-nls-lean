import IP.WickPairing
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.BigOperators

/-!
# Words in the Fourier variables and their conjugates

The positive and negative lists retain occurrences, including repeated labels.
-/

namespace IP

structure FourierWord where
  positive : List FrequencyLabel
  negative : List FrequencyLabel
  deriving DecidableEq

namespace FourierWord

def eval (w : FourierWord) (g : FrequencyLabel → ℂ) : ℂ :=
  (w.positive.map g).prod * (w.negative.map (fun k => star (g k))).prod

def mul (u v : FourierWord) : FourierWord :=
  ⟨u.positive ++ v.positive, u.negative ++ v.negative⟩

def conj (w : FourierWord) : FourierWord := ⟨w.negative, w.positive⟩

@[simp] theorem eval_mul (u v : FourierWord) (g : FrequencyLabel → ℂ) :
    (u.mul v).eval g = u.eval g * v.eval g := by
  simp [eval, mul, List.prod_append, mul_mul_mul_comm]

private theorem star_prod_map (l : List FrequencyLabel) (f : FrequencyLabel → ℂ) :
    star ((l.map f).prod) = (l.map (fun k => star (f k))).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_comm]

@[simp] theorem eval_conj (w : FourierWord) (g : FrequencyLabel → ℂ) :
    w.conj.eval g = star (w.eval g) := by
  simp [conj, eval, star_prod_map, mul_comm]

end FourierWord
end IP
