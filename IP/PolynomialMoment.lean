import IP.FourierWord
import IP.ProductWick
import Mathlib.Algebra.BigOperators.Fin

/-!
# Second moments of finite Fourier polynomials

The coefficients can be arbitrary complex scalars, for instance a kernel
evaluated at a fixed time and output frequency. For every pair of words the
expectation of their product with one conjugated is a compatible Wick
pairing count, including all contractions internal to either word.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace IP

namespace FourierWord

/-- The number of compatible complete pairings of a word. -/
def pairingWeight (w : FourierWord) : ℕ :=
  if h : w.positive.length = w.negative.length then
    wickPairingCount w.positive.length w.positive.get (fun i => w.negative.get (i.cast h))
  else 0

private theorem eval_eq_products (w : FourierWord) (ω : FourierSample) :
    w.eval ω = (∏ i, ω (w.positive.get i)) * (∏ j, star (ω (w.negative.get j))) := by
  rw [eval, ← Fin.prod_univ_fun_getElem w.positive ω,
    ← Fin.prod_univ_fun_getElem w.negative (fun k => star (ω k))]
  rfl

theorem integrable_eval (w : FourierWord) :
    Integrable w.eval (fourierProductLaw circularGaussian) := by
  change Integrable (fun ω => w.eval ω) _
  simp_rw [eval_eq_products]
  exact integrable_fourier_label_product _ _

private theorem exists_pow_word (w : FourierWord) (n : ℕ) :
    ∃ v : FourierWord, ∀ ω, v.eval ω = (w.eval ω)^n := by
  induction n with
  | zero => exact ⟨⟨[], []⟩, fun ω => by simp [eval]⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v.mul w, fun ω => by rw [eval_mul, hv, pow_succ]⟩

theorem memLp_eval (w : FourierWord) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp w.eval p (fourierProductLaw circularGaussian) := by
  obtain ⟨n, hn⟩ := exists_nat_gt p.toReal
  have hn0 : n ≠ 0 := by
    rintro rfl
    simpa using (lt_of_le_of_lt ENNReal.toReal_nonneg hn)
  obtain ⟨v, hv⟩ := exists_pow_word w n
  have hnmem : MemLp w.eval (n : ℝ≥0∞) (fourierProductLaw circularGaussian) := by
    apply (integrable_norm_rpow_iff w.integrable_eval.1 (by exact_mod_cast hn0) (by simp)).1
    simpa only [hv, norm_pow, ENNReal.toReal_natCast, Real.rpow_natCast] using v.integrable_eval.norm
  exact hnmem.mono_exponent ((ENNReal.toReal_le_toReal hp (by simp)).mp (by simpa using hn.le))

private theorem prod_cast {m n : ℕ} (h : m = n) (f : Fin n → ℂ) :
    (∏ i : Fin m, f (i.cast h)) = ∏ j, f j := by subst n; rfl

theorem integral_eval (w : FourierWord) :
    (∫ ω, w.eval ω ∂fourierProductLaw circularGaussian) = (w.pairingWeight : ℂ) := by
  simp_rw [eval_eq_products]
  unfold pairingWeight
  split_ifs with h
  · have hcast (ω : FourierSample) := prod_cast h (fun j => star (ω (w.negative.get j)))
    simpa only [hcast] using integral_fourier_eq_wickPairingCount
      w.positive.length w.positive.get (fun i => w.negative.get (i.cast h))
  · simpa only [Nat.cast_zero] using
      integral_fourier_eq_zero_of_ne_length h w.positive.get w.negative.get

end FourierWord

def gaussianWordSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (w : ι → FourierWord)
    (ω : FourierSample) : ℂ := ∑ i ∈ S, c i * (w i).eval ω

theorem memLp_gaussianWordSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (w : ι → FourierWord)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (gaussianWordSum S c w) p (fourierProductLaw circularGaussian) :=
  memLp_finset_sum S fun i _ => ((w i).memLp_eval p hp).const_mul _

/-- This also gives finite Bochner moments when the deterministic
coefficients are continuous Sobolev paths. -/
theorem memLp_gaussianWordSum_smul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset ι) (v : ι → E) (w : ι → FourierWord) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω => ∑ i ∈ S, (w i).eval ω • v i) p (fourierProductLaw circularGaussian) := by
  refine memLp_finset_sum S fun i _ => ?_
  have hi := (w i).memLp_eval p hp
  refine hi.of_le_mul (c := ‖v i‖) (hi.1.smul_const _) ?_
  exact ae_of_all _ fun ω => (norm_smul_le ((w i).eval ω) (v i)).trans_eq (mul_comm _ _)

private theorem gaussianWordSum_mul_star {ι κ : Type*} (S : Finset ι) (U : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (w : ι → FourierWord) (v : κ → FourierWord) (ω : FourierSample) :
    gaussianWordSum S a w ω * star (gaussianWordSum U b v ω) =
      ∑ i ∈ S, ∑ j ∈ U, (a i * star (b j)) * ((w i).mul (v j).conj).eval ω := by
  simp only [gaussianWordSum, star_sum, star_mul', FourierWord.eval_mul, FourierWord.eval_conj,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integral_gaussianWordSum_mul_star {ι κ : Type*} (S : Finset ι) (U : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (w : ι → FourierWord) (v : κ → FourierWord) :
    (∫ ω, gaussianWordSum S a w ω * star (gaussianWordSum U b v ω)
      ∂fourierProductLaw circularGaussian) =
      ∑ i ∈ S, ∑ j ∈ U, (a i * star (b j)) * (((w i).mul (v j).conj).pairingWeight : ℂ) := by
  simp_rw [gaussianWordSum_mul_star]
  have hint (i : ι) (j : κ) := ((w i).mul (v j).conj).integrable_eval.const_mul (a i * star (b j))
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hint i j)]
  simp only [integral_const_mul, FourierWord.integral_eval]

private theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm]; exact Complex.mul_conj z

theorem integral_norm_sq_gaussianWordSum {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (w : ι → FourierWord) :
    (∫ ω, ‖gaussianWordSum S a w ω‖ ^ 2 ∂fourierProductLaw circularGaussian) =
      (∑ i ∈ S, ∑ j ∈ S, (a i * star (a j)) * (((w i).mul (w j).conj).pairingWeight : ℂ)).re := by
  have h := integral_gaussianWordSum_mul_star S S a a w w
  simp_rw [mul_star_eq_norm_sq] at h
  rw [integral_complex_ofReal] at h
  exact congrArg Complex.re h

end IP
