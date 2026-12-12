import IP.PathGrid

/-! The power of the time-grid cardinality can be absorbed in the
fixed-time gain by choosing a sufficiently high moment, uniformly in N. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace IP

theorem timeGrid_cutoff_power_le {T A B β : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (d q N M : ℕ) (hN : 1 ≤ N) (hM : M ≤ 2*N) (hq : 0 < q)
    (hqβ : ((d+1:ℕ):ℝ)/(q:ℝ) ≤ β/2) (hβ : β/2 ≤ 1) :
    2 * (((((N^(d+1):ℕ):ℝ)+1)^((q:ℝ)⁻¹)) * (A*(N:ℝ)^(-β)) +
      (2*T/((N^(d+1):ℕ):ℝ)) * (B*(M:ℝ)^d)) ≤
        (2*(2*A + 2*T*B*(2:ℝ)^d))*(N:ℝ)^(-(β/2)) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := zero_lt_one.trans_le hn
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have hj : (1:ℝ) ≤ (N:ℝ)^(d+1) := one_le_pow₀ hn
  have hqinv : (q:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hgrid : (((N:ℝ)^(d+1)+1)^((q:ℝ)⁻¹)) ≤ 2*(N:ℝ)^(((d+1:ℕ):ℝ)/(q:ℝ)) := by
    calc
      _ ≤ (2*(N:ℝ)^(d+1))^((q:ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_natCast_mul hn0.le, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn0.le _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hqinv
  have hfirst : (((N:ℝ)^(d+1)+1)^((q:ℝ)⁻¹)) * (A*(N:ℝ)^(-β)) ≤
      2*A*(N:ℝ)^(-(β/2)) := by
    apply (mul_le_mul_of_nonneg_right hgrid (mul_nonneg hA (Real.rpow_nonneg hn0.le _))).trans
    rw [mul_mul_mul_comm, ← Real.rpow_add hn0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
  have hMn : (M:ℝ)^d ≤ (2:ℝ)^d*(N:ℝ)^d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hM) d
  have hsecond : (2*T / (N:ℝ)^(d+1)) * (B*(M:ℝ)^d) ≤
      (2*T*B*(2:ℝ)^d)*(N:ℝ)^(-(β/2)) := by
    calc
      _ ≤ (2*T / (N:ℝ)^(d+1)) * (B*((2:ℝ)^d*(N:ℝ)^d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMn hB) (by positivity)
      _ = (2*T*B*(2:ℝ)^d)*(N:ℝ)^(-(1:ℝ)) := by
        rw [pow_succ, Real.rpow_neg_one]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
  push_cast
  nlinarith only [hfirst,hsecond]

theorem dyadic_moment_power_tail {I C B β : ℝ} (hI : 0 ≤ I) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (N j : ℕ) (h : I ≤ B*(N:ℝ)^(-(2*β))) :
    C*I^(2^j) ≤ ((max 1 C * max 1 B)*(N:ℝ)^(-β))^(2^(j+1)) := by
  let p := 2^j
  let q := 2^(j+1)
  have hpp : 0 < p := Nat.two_pow_pos _
  have hpq : p ≤ q := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hq : 1 ≤ q := Nat.two_pow_pos _
  have hCB : C*B^p ≤ (max 1 C * max 1 B)^q := by
    rw [mul_pow]
    apply mul_le_mul _ _ (pow_nonneg hB _) (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left ..)) _)
    · have hpower := pow_le_pow_right₀ (le_max_left 1 C) hq
      exact (le_max_right 1 C).trans (by simpa only [pow_one] using hpower)
    · exact (pow_le_pow_left₀ hB (le_max_right 1 B) p).trans (pow_le_pow_right₀ (le_max_left ..) hpq)
  have hpow : ((N:ℝ)^(-(2*β)))^p = ((N:ℝ)^(-β))^q := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    congr 1
    simp [p,q,pow_succ]
    ring
  change C*I^p ≤ _^q
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI h _) hC).trans
  rw [mul_pow, hpow, ← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right hCB (by positivity)

end IP
