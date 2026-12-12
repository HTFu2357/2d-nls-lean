import IP.SobolevCompletion

/-! Fourier coefficients of elements of the completed Sobolev space on the torus. -/

noncomputable section

namespace IP

/-- The Fourier coefficient without the Sobolev weight. -/
def torusFourierCoeff (s : ℝ) (u : TorusSobolev s) (k : Frequency) : ℂ :=
  sobolevFourierIso s u k / (sobolevWeight s k : ℂ)

theorem weight_mul_torusFourierCoeff (s : ℝ) (u : TorusSobolev s) (k : Frequency) :
    (sobolevWeight s k : ℂ) * torusFourierCoeff s u k = sobolevFourierIso s u k := by
  have h : (sobolevWeight s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne'
  unfold torusFourierCoeff
  field_simp

theorem continuous_torusFourierCoeff (s : ℝ) (k : Frequency) :
    Continuous (fun u : TorusSobolev s => torusFourierCoeff s u k) :=
  (((continuous_apply k).comp lp.uniformContinuous_coe.continuous).comp
    (sobolevFourierIso s).continuous).div_const _

/-- On a trigonometric polynomial these coordinates agree with the normalized torus integral. -/
theorem torusFourierCoeff_polynomial (s : ℝ) (a : Frequency →₀ ℂ) (k : Frequency) :
    torusFourierCoeff s (sobolevPolynomial s a) k =
      spatialFourierCoeff (trigonometricPolynomial a) k := by
  rw [spatialFourierCoeff_trigonometricPolynomial, torusFourierCoeff, sobolevFourierIso_polynomial_apply]
  have hw := Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne'
  field_simp

private theorem norm_sq_weight_mul (s : ℝ) (k : Frequency) (z : ℂ) :
    ‖(sobolevWeight s k : ℂ) * z‖ ^ 2 = sobolevWeight s k ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s k).le, mul_pow]

/-- Parseval's formula in the Sobolev norm of the manuscript. -/
theorem torusSobolev_norm_sq (s : ℝ) (u : TorusSobolev s) :
    ‖u‖ ^ 2 = ∑' k, sobolevWeight s k ^ 2 * ‖torusFourierCoeff s u k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (sobolevFourierIso s u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    ← weight_mul_torusFourierCoeff, norm_sq_weight_mul] using h

private def multiplyWeight (s : ℝ) : (Frequency → ℂ) →ₗ[ℂ] (Frequency → ℂ) :=
  LinearMap.mulLeft ℂ (fun k => (sobolevWeight s k : ℂ))

/-- Raw Fourier sequences whose pointwise product with the Sobolev weight belongs to ℓ². -/
def weightedFourierSubmodule (s : ℝ) : Submodule ℂ (Frequency → ℂ) :=
  (lpSubmodule ℂ (fun _ : Frequency => ℂ) 2).comap (multiplyWeight s)

/-- Equip these sequences with the weighted norm topology. -/
def WeightedFourierSpace (s : ℝ) := ↥(weightedFourierSubmodule s)

instance (s : ℝ) : AddCommGroup (WeightedFourierSpace s) :=
  inferInstanceAs (AddCommGroup ↥(weightedFourierSubmodule s))

instance (s : ℝ) : Module ℂ (WeightedFourierSpace s) :=
  inferInstanceAs (Module ℂ ↥(weightedFourierSubmodule s))

theorem mem_weightedFourierSubmodule_iff (s : ℝ) (a : Frequency → ℂ) :
    a ∈ weightedFourierSubmodule s ↔ Summable (fun k => sobolevWeight s k ^ 2 * ‖a k‖ ^ 2) := by
  change Memℓp (fun k => (sobolevWeight s k : ℂ) * a k) 2 ↔ _
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_weight_mul]

private def weightSequence (s : ℝ) : WeightedFourierSpace s →ₗ[ℂ] FourierHilbert :=
  ((multiplyWeight s).comp (weightedFourierSubmodule s).subtype).codRestrict
    (lpSubmodule ℂ (fun _ : Frequency => ℂ) 2) (fun a => a.property)

private theorem weightSequence_injective (s : ℝ) : Function.Injective (weightSequence s) := by
  intro a b h
  apply Subtype.ext
  funext k
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne')
    (congrArg (fun z : FourierHilbert => z k) h)

instance (s : ℝ) : NormedAddCommGroup (WeightedFourierSpace s) :=
  NormedAddCommGroup.induced _ _ (weightSequence s) (weightSequence_injective s)

instance (s : ℝ) : NormedSpace ℂ (WeightedFourierSpace s) :=
  NormedSpace.induced ℂ _ _ (weightSequence s)

theorem weightedFourier_norm_sq (s : ℝ) (a : WeightedFourierSpace s) :
    ‖a‖ ^ 2 = ∑' k, sobolevWeight s k ^ 2 * ‖a.val k‖ ^ 2 := by
  change ‖weightSequence s a‖ ^ 2 = _
  have h (k : Frequency) : ‖weightSequence s a k‖ ^ 2 =
      sobolevWeight s k ^ 2 * ‖a.val k‖ ^ 2 := norm_sq_weight_mul s k (a.val k)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, h] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (weightSequence s a)

private def sequenceIso (s : ℝ) : WeightedFourierSpace s ≃ₗᵢ[ℂ] FourierHilbert :=
  LinearIsometryEquiv.ofSurjective
    ({ (weightSequence s) with norm_map' := fun _ => rfl } : WeightedFourierSpace s →ₗᵢ[ℂ] FourierHilbert)
    (by
      intro b
      let a (k) := b k / (sobolevWeight s k : ℂ)
      have ha : (fun k => (sobolevWeight s k : ℂ) * a k) = b := by
        funext k
        have hw := Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne'
        dsimp [a]
        field_simp
      have hm : a ∈ weightedFourierSubmodule s := by
        change Memℓp (fun k => (sobolevWeight s k : ℂ) * a k) 2
        rw [ha]
        exact lp.memℓp b
      exact ⟨⟨a, hm⟩, Subtype.ext ha⟩)

/-- The spatial Sobolev space is linearly isometric to the space of raw Fourier
coefficients with their weighted ℓ² norm. -/
def sobolevWeightedFourierIso (s : ℝ) : TorusSobolev s ≃ₗᵢ[ℂ] WeightedFourierSpace s :=
  (sobolevFourierIso s).trans (sequenceIso s).symm

@[simp] theorem sobolevWeightedFourierIso_apply (s : ℝ) (u : TorusSobolev s) (k : Frequency) :
    (sobolevWeightedFourierIso s u).val k = torusFourierCoeff s u k := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s k).ne')
  rw [weight_mul_torusFourierCoeff]
  exact congrArg (fun z : FourierHilbert => z k) ((sequenceIso s).apply_symm_apply _)

/-- A sequence is the Fourier series of a unique Sobolev element exactly when
its weighted square sum converges. -/
theorem existsUnique_torusFourierCoeff_iff (s : ℝ) (a : Frequency → ℂ) :
    (∃! u : TorusSobolev s, ∀ k, torusFourierCoeff s u k = a k) ↔
      Summable (fun k => sobolevWeight s k ^ 2 * ‖a k‖ ^ 2) := by
  rw [← mem_weightedFourierSubmodule_iff]
  constructor
  · rintro ⟨u, hu, _⟩
    have he : (sobolevWeightedFourierIso s u).val = a :=
      funext fun k => (sobolevWeightedFourierIso_apply s u k).trans (hu k)
    exact he ▸ (sobolevWeightedFourierIso s u).property
  · intro h
    let b : WeightedFourierSpace s := ⟨a, h⟩
    refine ⟨(sobolevWeightedFourierIso s).symm b, ?_, ?_⟩
    · intro k
      rw [← sobolevWeightedFourierIso_apply, LinearIsometryEquiv.apply_symm_apply]
    · intro u hu
      apply (sobolevWeightedFourierIso s).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact Subtype.ext (funext fun k => (sobolevWeightedFourierIso_apply s u k).trans (hu k))

end IP
