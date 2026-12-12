import IP.FourierProbability
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Gaussian Fourier variables on a general probability space

An independent family with the prescribed marginal law has the canonical
product law on its full lattice-indexed sample. Almost-sure and Bochner
limits pull back along this measure-preserving map.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace IP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurePreserving_fourierFamily (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (g : (ℤ × ℤ) → Ω → ℂ) (hg : ∀ k, MeasurePreserving (g k) μ ν)
    (hind : iIndepFun g μ) :
    MeasurePreserving (fun ω k => g k ω) μ (fourierProductLaw ν) := by
  have hG : Measurable (fun ω : Ω => fun k => g k ω) := measurable_pi_lambda _ fun k => (hg k).measurable
  refine ⟨hG, Measure.eq_infinitePi _ ?_⟩
  intro S sets hm
  have hpi : MeasurableSet (Set.pi (↑S) sets) :=
    MeasurableSet.pi S.countable_toSet hm
  rw [Measure.map_apply hG hpi]
  have hpre : (fun ω : Ω => fun k => g k ω) ⁻¹' Set.pi (↑S) sets =
      ⋂ k ∈ S, g k ⁻¹' sets k := by ext ω; simp [Set.mem_pi]
  rw [hpre, hind.measure_inter_preimage_eq_mul S hm]
  exact Finset.prod_congr rfl fun k hk => (hg k).measure_preimage (hm k hk).nullMeasurableSet

/-- Almost-sure convergence and convergence in every finite Bochner space to the same path. -/
def HasCutoffLimit {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (f : ℕ → Ω → E) (U : Ω → E) : Prop :=
  (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (U x))) ∧
    ∀ p : ℝ≥0∞, ∀ hp : 1 ≤ p, p ≠ ∞ →
      letI : Fact (1 ≤ p) := ⟨hp⟩
      ∃ (hn : ∀ n, MemLp (f n) p μ) (hU : MemLp U p μ),
        Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hU.toLp _))

theorem hasCutoffLimit_pullback {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [NormedAddCommGroup E] (G : Ω → Ξ)
    (hG : MeasurePreserving G μ ν) (f : ℕ → Ξ → E) (U : Ξ → E)
    (h : HasCutoffLimit ν f U) : HasCutoffLimit μ (fun n => f n ∘ G) (U ∘ G) := by
  refine ⟨hG.quasiMeasurePreserving.ae (p := fun x =>
    Tendsto (fun n => f n x) atTop (𝓝 (U x))) h.1, ?_⟩
  intro p hp hfin
  letI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨hN,hU,ht⟩ := h.2 p hp hfin
  refine ⟨fun n => (hN n).comp_measurePreserving hG, hU.comp_measurePreserving hG, ?_⟩
  have hc := (Lp.isometry_compMeasurePreserving (E := E) (p := p) hG).continuous
  simpa only [Function.comp_apply, Lp.toLp_compMeasurePreserving] using
    (hc.tendsto (hU.toLp U)).comp ht

end IP
