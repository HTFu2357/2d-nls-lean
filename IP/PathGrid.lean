import IP.FreePath
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Moment bounds on a uniform time grid

Step 3 of the proof of `t:conv` uses a grid on the time interval to turn
fixed-time moments into path moments. The grid here has `m+1` points
and mesh `2*T/m`. A sample-dependent Lipschitz bound controls motion
between grid points.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace IP

def timeGridPoint {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 0 < m)
    (j : Fin (m+1)) : Set.Icc (-T) T := by
  let d := 2*T/(m:ℝ)
  have hd : 0 ≤ d := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hdm : d * (m:ℝ) = 2*T := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
  have hj : (j.val : ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  refine ⟨-T + d * (j.val:ℝ), ?_, ?_⟩
  · linarith [mul_nonneg hd (show 0 ≤ (j.val:ℝ) from Nat.cast_nonneg _)]
  · linarith [mul_le_mul_of_nonneg_left hj hd]

/-- Every interval point lies within one mesh width of a grid point. -/
theorem exists_dist_le_timeGrid {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 0 < m)
    (t : Set.Icc (-T) T) :
    ∃ j : Fin (m+1), dist (t:ℝ) (timeGridPoint hT hm j : ℝ) ≤ 2*T/(m:ℝ) := by
  rcases hT.eq_or_lt with h | h
  · subst T
    have he : (t:ℝ) = 0 := by linarith [t.property.1, t.property.2]
    exact ⟨0, by simp [timeGridPoint, he]⟩
  let d := 2*T/(m:ℝ)
  have hd : 0 < d := div_pos (by linarith) (by exact_mod_cast hm)
  have hdm : d * (m:ℝ) = 2*T := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
  let x := ((t:ℝ)+T)/d
  have hx : 0 ≤ x := div_nonneg (by linarith [t.property.1]) hd.le
  have hxt : x*d = (t:ℝ)+T := div_mul_cancel₀ _ hd.ne'
  have hxm : x ≤ (m:ℝ) := (div_le_iff₀ hd).2 (by linarith [mul_comm d (m:ℝ), t.property.2])
  have hj := Nat.floor_le hx
  have hjm : ⌊x⌋₊ ≤ m := by exact_mod_cast hj.trans hxm
  refine ⟨⟨⌊x⌋₊, Nat.lt_succ_of_le hjm⟩, ?_⟩
  change dist (t:ℝ) (-T+d*(⌊x⌋₊:ℝ)) ≤ d
  have hlo := mul_le_mul_of_nonneg_right hj hd.le
  have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one x) hd
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

/-- Deterministic control of the path norm by the sampled energies and the
Lipschitz constant. This inequality also applies samplewise to a random path. -/
theorem path_norm_pow_le_timeGrid {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) {m : ℕ} (hm : 0 < m) (q : ℕ) (f : C(Set.Icc (-T) T, E))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t r : Set.Icc (-T) T, dist (f t) (f r) ≤ L * dist (t:ℝ) (r:ℝ)) :
    ‖f‖^q ≤ 2^(q-1) * ((∑ j : Fin (m+1), ‖f (timeGridPoint hT hm j)‖^q) +
      (2*T/(m:ℝ)*L)^q) := by
  let g (j : Fin (m+1)) := ‖f (timeGridPoint hT hm j)‖
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  let d := 2*T/(m:ℝ)
  have hd : 0 ≤ d := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hsup : ‖f‖ ≤ g j + d*L := by
    apply (f.norm_le (add_nonneg (norm_nonneg _) (mul_nonneg hd hL))).2
    intro t
    obtain ⟨i, hi⟩ := exists_dist_le_timeGrid hT hm t
    have ht := norm_sub_norm_le (f t) (f (timeGridPoint hT hm i))
    rw [← dist_eq_norm] at ht
    have hl := (hlip t (timeGridPoint hT hm i)).trans (mul_le_mul_of_nonneg_left hi hL)
    have hj' := hj i (Finset.mem_univ i)
    change ‖f (timeGridPoint hT hm i)‖ ≤ g j at hj'
    dsimp only [d] at *
    linarith [mul_comm L (2*T/(m:ℝ))]
  calc
    _ ≤ (g j+d*L)^q := pow_le_pow_left₀ (norm_nonneg _) hsup _
    _ ≤ 2^(q-1) * ((g j)^q + (d*L)^q) :=
      add_pow_le (norm_nonneg _) (mul_nonneg hd hL) _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      exact Finset.single_le_sum (f := fun i => (g i)^q)
        (fun i _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)

/-- The q-th moment of the path, with separate terms for the finite grid
and the between-grid error. The constants are independent of its size. -/
theorem integral_path_norm_pow_le_grid {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (u : Ω → C(Set.Icc (-T) T, E)) (hu : MemLp u (q:ℝ≥0∞) μ)
    (L : Ω → ℝ) (hL : ∀ᵐ ω ∂μ, 0 ≤ L ω)
    (hlip : ∀ᵐ ω ∂μ, ∀ t r : Set.Icc (-T) T,
      dist (u ω t) (u ω r) ≤ L ω * dist (t:ℝ) (r:ℝ))
    (hLi : Integrable (fun ω => (L ω)^q) μ)
    {A B : ℝ} (hA : ∀ j : Fin (m+1), (∫ ω, ‖u ω (timeGridPoint hT hm j)‖^q ∂μ) ≤ A^q)
    (hB : (∫ ω, (L ω)^q ∂μ) ≤ B^q) :
    (∫ ω, ‖u ω‖^q ∂μ) ≤ 2^(q-1) * (((m:ℝ)+1)*A^q + (2*T/(m:ℝ)*B)^q) := by
  let G (j : Fin (m+1)) (ω : Ω) := ‖u ω (timeGridPoint hT hm j)‖^q
  let d := 2*T/(m:ℝ)
  have hd : 0 ≤ d := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hi (j : Fin (m+1)) : Integrable (G j) μ := by
    let t := timeGridPoint hT hm j
    have he : MemLp (fun ω => u ω t) (q:ℝ≥0∞) μ :=
      hu.norm.mono' ((continuous_eval_const t).comp_aestronglyMeasurable hu.1)
        (ae_of_all μ fun ω => (u ω).norm_coe_le_norm t)
    exact he.integrable_norm_pow hq.ne'
  have hg : (∑ j, ∫ ω, G j ω ∂μ) ≤ ((m:ℝ)+1)*A^q := by
    calc
      _ ≤ ∑ _j : Fin (m+1), A^q := Finset.sum_le_sum fun j _ => hA j
      _ = _ := by simp
  have hi' := ((integrable_finset_sum Finset.univ (fun j _ => hi j)).add
    (hLi.const_mul (d^q))).const_mul ((2:ℝ)^(q-1))
  calc
    _ ≤ ∫ ω, 2^(q-1) * ((∑ j, G j ω) + d^q*(L ω)^q) ∂μ := by
      apply integral_mono_ae (hu.integrable_norm_pow hq.ne') hi'
      filter_upwards [hL, hlip] with ω hω hω'
      simpa only [d, G, mul_pow] using path_norm_pow_le_timeGrid hT hm q (u ω) hω hω'
    _ = 2^(q-1) * ((∑ j, ∫ ω, G j ω ∂μ) + d^q * ∫ ω, (L ω)^q ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_finset_sum _ fun j _ => hi j)
        (hLi.const_mul _), integral_finset_sum _ (fun j _ => hi j), integral_const_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add hg (mul_le_mul_of_nonneg_left hB
        (pow_nonneg hd _))) (by positivity)

/-- The Bochner moment norm form of the grid estimate. The pointwise moment
bound costs the q-th root of the grid cardinality. -/
theorem path_Lq_le_timeGrid {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (u : Ω → C(Set.Icc (-T) T, E)) (hu : MemLp u (q:ℝ≥0∞) μ)
    (L : Ω → ℝ) (hL : ∀ᵐ ω ∂μ, 0 ≤ L ω)
    (hlip : ∀ᵐ ω ∂μ, ∀ t r : Set.Icc (-T) T,
      dist (u ω t) (u ω r) ≤ L ω * dist (t:ℝ) (r:ℝ))
    (hLi : Integrable (fun ω => (L ω)^q) μ)
    {A B : ℝ} (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : ∀ j : Fin (m+1), (∫ ω, ‖u ω (timeGridPoint hT hm j)‖^q ∂μ) ≤ A^q)
    (hB : (∫ ω, (L ω)^q ∂μ) ≤ B^q) :
    (eLpNorm u (q:ℝ≥0∞) μ).toReal ≤
      2 * ((((m:ℝ)+1)^((q:ℝ)⁻¹))*A + (2*T/(m:ℝ))*B) := by
  let a := (((m:ℝ)+1)^((q:ℝ)⁻¹))*A
  let b := (2*T/(m:ℝ))*B
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (by positivity) _) hA₀
  have hb : 0 ≤ b := mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) hB₀
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have ha' : a^q = ((m:ℝ)+1)*A^q := by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), inv_mul_cancel₀ hqr, Real.rpow_one]
  have hE : (∫ ω, ‖u ω‖^q ∂μ) ≤ (2*(a+b))^q := by
    apply (integral_path_norm_pow_le_grid hT hm hq u hu L hL hlip hLi hA hB).trans
    rw [← ha', mul_pow (2:ℝ) (a+b)]
    exact mul_le_mul
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le q 1))
      (pow_add_pow_le ha hb hq.ne') (add_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (by positivity)
  have hent := integral_nonneg (μ := μ) (fun ω => pow_nonneg (norm_nonneg (u ω)) q)
  rw [hu.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hq.ne') (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, ENNReal.toReal_ofReal
    (Real.rpow_nonneg hent _)]
  calc
    _ ≤ ((2*(a+b))^q)^((q:ℝ)⁻¹) := Real.rpow_le_rpow hent hE (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*(a+b)), mul_inv_cancel₀ hqr,
        Real.rpow_one]

end IP
