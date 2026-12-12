import IP.FourierProbability
import IP.GaussianMoments
import IP.ComplexGaussianWick
import IP.WickMultiplicity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Moments of the lattice Gaussian family

The finite-coordinate restriction of the product law lets us group all
occurrences of a frequency before taking expectations. This treats diagonal
terms in the complex Gaussian pairing formula of `IP.tex`, Lemma
`l:Gaussian-pair`, with their multiplicities.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace IP

variable {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- Fubini on the finite set of frequencies on which the monomial depends. -/
theorem integral_fourier_coordinate_product (S : Finset (ℤ × ℤ))
    (f : (ℤ × ℤ) → ℂ → ℂ) (hf : ∀ k ∈ S, Continuous (f k)) :
    (∫ ω : FourierSample, ∏ k ∈ S, f k (ω k) ∂fourierProductLaw ν) =
      ∏ k ∈ S, ∫ z, f k z ∂ν := by
  classical
  letI : MeasureSpace ℂ := { volume := ν }
  letI : IsProbabilityMeasure (volume : Measure ℂ) := inferInstanceAs (IsProbabilityMeasure ν)
  let F (x : S → ℂ) := ∏ k : S, f k (x k)
  have hF : Continuous F :=
    continuous_finset_prod _ fun (k : S) _ => (hf k k.property).comp (continuous_apply k)
  calc
    _ = ∫ ω : FourierSample, F (S.restrict ω) ∂fourierProductLaw ν := by
      apply integral_congr_ae
      filter_upwards with ω
      exact (Finset.prod_attach S (fun k => f k (ω k))).symm
    _ = ∫ x : S → ℂ, F x ∂Measure.pi (fun _ : S => ν) :=
      integral_restrict_infinitePi (fun _ : ℤ × ℤ => ν) hF.aestronglyMeasurable
    _ = ∏ k : S, ∫ z, f k z ∂ν :=
      integral_fintype_prod_eq_prod S (fun (k : S) (z : ℂ) => f k z)
    _ = _ := Finset.prod_attach S (fun k => ∫ z, f k z ∂ν)

theorem integrable_fourier_coordinate_product (S : Finset (ℤ × ℤ))
    (f : (ℤ × ℤ) → ℂ → ℂ) (hf : ∀ k ∈ S, Integrable (f k) ν) :
    Integrable (fun ω : FourierSample => ∏ k ∈ S, f k (ω k)) (fourierProductLaw ν) := by
  classical
  letI : MeasureSpace ℂ := { volume := ν }
  letI : IsProbabilityMeasure (volume : Measure ℂ) := inferInstanceAs (IsProbabilityMeasure ν)
  let F (x : S → ℂ) := ∏ k : S, f k (x k)
  have hF : Integrable F (Measure.pi (fun _ : S => ν)) :=
    Integrable.fintype_prod (fun k : S => hf k k.property)
  have hrestrict : MeasurePreserving S.restrict (fourierProductLaw ν)
      (Measure.pi (fun _ : S => ν)) :=
    ⟨S.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℤ × ℤ => ν)⟩
  have h := (hrestrict.integrable_comp hF.aestronglyMeasurable).2 hF
  apply h.congr
  filter_upwards with ω
  exact Finset.prod_attach S (fun k => f k (ω k))

theorem integrable_fourier_mixedMonomial (S : Finset (ℤ × ℤ)) (m n : (ℤ × ℤ) → ℕ) :
    Integrable (fun ω : FourierSample => ∏ k ∈ S, (ω k)^(m k) * (star (ω k))^(n k))
      (fourierProductLaw circularGaussian) := by
  apply integrable_fourier_coordinate_product S (fun k z => z^(m k) * (star z)^(n k))
  intro k _
  have h : MemLp (id : ℂ → ℂ) (↑(m k + n k) : ℝ≥0∞) circularGaussian := by
    simpa using memLp_id_circularGaussian ((m k + n k : ℕ) : ℝ≥0)
  refine (h.integrable_norm_pow' (p := m k + n k)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with z
  simp [norm_mul, norm_pow, pow_add]

/-- Explicit mixed moments for arbitrary multiplicities at finitely many
frequencies. A mismatch at even one frequency kills the entire moment. -/
theorem integral_fourier_mixedMonomial (S : Finset FrequencyLabel) (m n : FrequencyLabel → ℕ) :
    (∫ ω : FourierSample, ∏ k ∈ S, (ω k)^(m k) * (star (ω k))^(n k)
      ∂fourierProductLaw circularGaussian) =
      ∏ k ∈ S, if m k = n k then ((m k).factorial : ℂ) else 0 := by
  rw [integral_fourier_coordinate_product S (fun k z => z^(m k) * (star z)^(n k))
    (by intros; fun_prop)]
  simp_rw [integral_pow_mul_star_pow_circularGaussian]

private lemma prod_group_by_label {r : ℕ} (a : Fin r → FrequencyLabel)
    (S : Finset FrequencyLabel) (ha : ∀ i, a i ∈ S) (f : FrequencyLabel → ℂ) :
    (∏ i, f (a i)) = ∏ k ∈ S, (f k)^((Finset.univ.filter fun i => a i = k).card) := by
  simpa only [Finset.prod_const] using
    (Finset.prod_fiberwise_of_maps_to' (fun i (_ : i ∈ Finset.univ) => ha i) f).symm

private theorem label_product_eq_grouped {r p : ℕ} (a : Fin r → FrequencyLabel)
    (b : Fin p → FrequencyLabel) (S : Finset FrequencyLabel)
    (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S) (ω : FourierSample) :
    (∏ i, ω (a i)) * (∏ i, star (ω (b i))) = ∏ k ∈ S,
      (ω k)^((Finset.univ.filter fun i => a i = k).card) *
      (star (ω k))^((Finset.univ.filter fun i => b i = k).card) := by
  rw [prod_group_by_label a S ha ω, prod_group_by_label b S hb (fun k => star (ω k)),
    Finset.prod_mul_distrib]

theorem integrable_fourier_label_product {r p : ℕ} (a : Fin r → FrequencyLabel)
    (b : Fin p → FrequencyLabel) :
    Integrable (fun ω : FourierSample => (∏ i, ω (a i)) * ∏ i, star (ω (b i)))
      (fourierProductLaw circularGaussian) := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i) : a i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hb (i) : b i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  simp_rw [label_product_eq_grouped a b S ha hb]
  exact integrable_fourier_mixedMonomial _ _ _

/-- An imbalance in the total numbers of conjugated and unconjugated factors
forces an imbalance at some individual label. -/
theorem integral_fourier_eq_zero_of_ne_length {r p : ℕ} (hrp : r ≠ p)
    (a : Fin r → FrequencyLabel) (b : Fin p → FrequencyLabel) :
    (∫ ω : FourierSample, (∏ i, ω (a i)) * (∏ i, star (ω (b i)))
      ∂fourierProductLaw circularGaussian) = 0 := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i) : a i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hb (i) : b i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have hd : ∃ k ∈ S, (Finset.univ.filter fun i => a i = k).card ≠
      (Finset.univ.filter fun i => b i = k).card := by
    by_contra! he
    have hA := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := a)
      (fun i _ => ha i)
    have hB := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := b)
      (fun i _ => hb i)
    exact hrp (by simpa using (hA.trans (Finset.sum_congr rfl he)).trans hB.symm)
  obtain ⟨k, hk, hd⟩ := hd
  simp_rw [label_product_eq_grouped a b S ha hb]
  rw [integral_fourier_mixedMonomial]
  exact Finset.prod_eq_zero hk (if_neg hd)

/-- The complete permutation form of the complex Gaussian pairing identity
for arbitrary equally long positive and negative label lists in `IP.tex`. -/
theorem integral_fourier_eq_wickPairingCount (r : ℕ) (a b : Fin r → FrequencyLabel) :
    (∫ ω : FourierSample, (∏ i, ω (a i)) * (∏ i, star (ω (b i)))
      ∂fourierProductLaw circularGaussian) = (wickPairingCount r a b : ℂ) := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i) : a i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hb (i) : b i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  simp_rw [label_product_eq_grouped a b S ha hb]
  rw [integral_fourier_mixedMonomial, wickPairingCount_eq_prod_factorial r a b S ha hb,
    Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro k _
  split_ifs with h <;> simp [h]

end IP
