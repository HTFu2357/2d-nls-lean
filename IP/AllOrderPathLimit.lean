import IP.AllOrderGridBound
import IP.AllOrderHigherMoments
import IP.AllCutoffMomentLimit
import IP.FourierLawTransfer

/-! Passing from fixed-time estimates to the path limit in Theorem 1.4. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace IP

private abbrev productGaussian := fourierProductLaw circularGaussian

/-- A fixed-time mean-square tail and a polynomial time modulus imply
the full-cutoff path limit. The modulus exponent is independent of the
chosen dyadic moment. -/
theorem cutoff_path_limit_of_estimates {α s T β : ℝ} (hT : 0 ≤ T)
    (hβ : 0 < β) (hβ' : β/2 ≤ 1) (n d : ℕ)
    (hfixed : ∃ B : ℝ, 0 ≤ B ∧ ∀ N M : ℕ, 1 ≤ N → N ≤ M → ∀ t : Set.Icc (-T) T,
      (∫ g, ‖cutoffSobolevPath α s T g M n t - cutoffSobolevPath α s T g N n t‖^2
        ∂productGaussian) ≤ B*(N:ℝ)^(-(2*β)))
    (hlipschitz : ∀ q : ℕ, 0 < q → ∃ D : ℝ, 0 ≤ D ∧ ∀ N M : ℕ, N ≤ M → 1 ≤ M →
      ∃ L : FourierSample → ℝ, (∀ g, 0 ≤ L g) ∧
        (∀ g (t r : Set.Icc (-T) T),
          dist ((cutoffSobolevPath α s T g M n - cutoffSobolevPath α s T g N n) t)
            ((cutoffSobolevPath α s T g M n - cutoffSobolevPath α s T g N n) r) ≤
              L g * dist (t:ℝ) (r:ℝ)) ∧
        Integrable (fun g => (L g)^q) productGaussian ∧
        (∫ g, (L g)^q ∂productGaussian) ≤ (D*(M:ℝ)^d)^q) :
    ∃ U, HasCutoffLimit productGaussian (fun N g => cutoffSobolevPath α s T g N n) U := by
  let f (N : ℕ) (g : FourierSample) := cutoffSobolevPath α s T g N n
  obtain ⟨B,hB,h₂⟩ := hfixed
  apply full_limit_of_block_moments f (δ := β/2) (by positivity)
    (fun N p hp => memLp_cutoffSobolevPath α s T N n p hp)
  intro R
  obtain ⟨j,hj⟩ := exists_nat_gt (max R (2*((d+1:ℕ):ℝ)/β))
  let q : ℕ := 2^(j+1)
  have hq : 0 < q := Nat.two_pow_pos _
  have hjq : j ≤ q := (Nat.le_succ j).trans (Nat.lt_two_pow_self (n := j+1)).le
  have hlarge := hj.trans_le (Nat.cast_le.mpr hjq)
  have hqβ : ((d+1:ℕ):ℝ)/(q:ℝ) ≤ β/2 := by
    have h := (div_lt_iff₀ hβ).mp ((le_max_right ..).trans_lt hlarge)
    apply (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ) < q)).mpr
    nlinarith
  obtain ⟨C,hC,hqMom⟩ := cutoff_fixedTime_dyadicMoment n j
  obtain ⟨D,hD,hLip⟩ := hlipschitz q hq
  let A := max 1 C * max 1 B
  have hA : 0 ≤ A := mul_nonneg (le_max_of_le_left zero_le_one) (le_max_of_le_left zero_le_one)
  refine ⟨q,(le_max_left ..).trans_lt hlarge,hq,2*(2*A+2*T*D*(2:ℝ)^d),by positivity,?_⟩
  intro N M hN hNM hMN
  obtain ⟨L,hL,hlip,hLi,hLm⟩ := hLip N M hNM (hN.trans hNM)
  let m := N^(d+1)
  have hm : 0 < m := pow_pos (by omega) _
  have hfix (t : Set.Icc (-T) T) :
      (∫ g, ‖(f M g - f N g) t‖^q ∂productGaussian) ≤ (A*(N:ℝ)^(-β))^q := by
    apply (hqMom α s T M N t).trans
    apply dyadic_moment_power_tail (integral_nonneg (fun _ => sq_nonneg _)) hC hB
    exact h₂ N M hN hNM t
  have hPath := path_Lq_le_timeGrid hT hm hq (f M - f N)
    ((memLp_cutoffSobolevPath α s T M n (q:ℝ≥0∞) (by simp)).sub
      (memLp_cutoffSobolevPath α s T N n (q:ℝ≥0∞) (by simp))) L (ae_of_all _ hL)
    (ae_of_all _ hlip) hLi (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (mul_nonneg hD (pow_nonneg (Nat.cast_nonneg _) _)) (fun i => hfix _) hLm
  exact hPath.trans (timeGrid_cutoff_power_le hT hA hD d q N M hN hMN hq hqβ hβ')

end IP
