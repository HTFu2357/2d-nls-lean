import IP.FourierLawTransfer
import Mathlib.Topology.ContinuousMap.Compact

/-! Transport of uniform paths and their random cutoff limits through an isometry. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace IP

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

/-- Applying a linear isometry pointwise preserves the uniform norm on a compact time interval. -/
def pathCongr (e : E ≃ₗᵢ[ℂ] F) (T : ℝ) :
    C(Set.Icc (-T) T, E) ≃ₗᵢ[ℂ] C(Set.Icc (-T) T, F) where
  toFun f := ⟨fun t => e (f t), e.continuous.comp f.continuous⟩
  invFun g := ⟨fun t => e.symm (g t), e.symm.continuous.comp g.continuous⟩
  left_inv f := ContinuousMap.ext fun t => e.symm_apply_apply (f t)
  right_inv g := ContinuousMap.ext fun t => e.apply_symm_apply (g t)
  map_add' f g := ContinuousMap.ext fun t => e.map_add (f t) (g t)
  map_smul' c f := ContinuousMap.ext fun t => e.map_smul c (f t)
  norm_map' f := by
    let g : C(Set.Icc (-T) T, F) := ⟨fun t => e (f t), e.continuous.comp f.continuous⟩
    change ‖g‖ = ‖f‖
    have hn (t) : ‖g t‖ = ‖f t‖ := e.norm_map (f t)
    exact le_antisymm ((g.norm_le (norm_nonneg _)).2 fun t => (hn t).trans_le (f.norm_coe_le_norm t))
      ((f.norm_le (norm_nonneg _)).2 fun t => (hn t).symm.trans_le (g.norm_coe_le_norm t))

@[simp] theorem pathCongr_apply (e : E ≃ₗᵢ[ℂ] F) (T : ℝ)
    (f : C(Set.Icc (-T) T, E)) (t : Set.Icc (-T) T) :
    pathCongr e T f t = e (f t) := rfl

/-- The same transported representative gives the almost-sure and all finite Bochner limits. -/
theorem HasCutoffLimit.map_isometry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → E} {U : Ω → E} (h : HasCutoffLimit μ f U) (e : E ≃ₗᵢ[ℂ] F) :
    HasCutoffLimit μ (fun N ω => e (f N ω)) (fun ω => e (U ω)) := by
  refine ⟨h.1.mono (fun ω hω => (e.continuous.tendsto (U ω)).comp hω), ?_⟩
  intro p hp hfin
  letI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨hf, hU, ht⟩ := h.2 p hp hfin
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hmap {u : Ω → E} (hu : MemLp u p μ) :
      (L.comp_memLp' hu).toLp (L ∘ u) = L.compLp (hu.toLp u) := by
    apply Lp.ext
    exact (L.comp_memLp' hu).coeFn_toLp.trans
      (((hu.coeFn_toLp.fun_comp L).symm).trans (L.coeFn_compLp' _).symm)
  refine ⟨fun n => L.comp_memLp' (hf n), L.comp_memLp' hU, ?_⟩
  simpa only [hmap] using ((L.compLpL p μ).continuous.tendsto (hU.toLp U)).comp ht

end IP
