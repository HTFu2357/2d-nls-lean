import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Max

/-! The greedy spanning-forest argument of Appendix `app:flow-count`.
Taking high scales first gives a single independent set spanning every
superlevel set. It applies to the incidence columns of a multigraph. -/

namespace IP.ScaleGraph

variable {E W : Type*} [AddCommGroup W] [Module ℚ W]

def superlevel (S : Finset E) (n : E → ℕ) (j : ℕ) : Finset E :=
  S.filter (fun e => j ≤ n e)

@[simp] theorem mem_superlevel {S : Finset E} {n : E → ℕ} {j : ℕ} {e : E} :
    e ∈ superlevel S n j ↔ e ∈ S ∧ j ≤ n e := Finset.mem_filter

private theorem greedy_independent (f : E → W) (n : E → ℕ) (S : Finset E) :
    ∃ T ⊆ S, LinearIndepOn ℚ f (T : Set E) ∧ ∀ e ∈ S,
      f e ∈ Submodule.span ℚ (f '' (superlevel T n (n e) : Set E)) := by
  classical
  induction S using Finset.strongInductionOn
  case _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image n hS
    obtain ⟨T, hT, hind, hspan⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
    have hTS : T ⊆ S := hT.trans (Finset.erase_subset _ _)
    have hhigh : superlevel T n (n a) = T := by
      ext e
      exact mem_superlevel.trans ⟨And.left, fun he => ⟨he, hmin e (hTS he)⟩⟩
    by_cases hdep : f a ∈ Submodule.span ℚ (f '' (T : Set E))
    · refine ⟨T, hTS, hind, ?_⟩
      intro e he
      by_cases hea : e = a
      · subst e
        rwa [hhigh]
      exact hspan e (Finset.mem_erase.mpr ⟨hea, he⟩)
    · have haT : a ∉ T := fun haT => (Finset.mem_erase.1 (hT haT)).1 rfl
      refine ⟨insert a T, Finset.insert_subset ha hTS, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact (linearIndepOn_insert haT).2 ⟨hind, hdep⟩
      intro e he
      by_cases hea : e = a
      · subst e
        exact Submodule.subset_span ⟨a, mem_superlevel.2 ⟨Finset.mem_insert_self .., le_rfl⟩, rfl⟩
      apply Submodule.span_mono _ (hspan e (Finset.mem_erase.mpr ⟨hea, he⟩))
      apply Set.image_mono
      intro b hb
      obtain ⟨hbT, hbscale⟩ := mem_superlevel.mp hb
      exact mem_superlevel.mpr ⟨Finset.mem_insert_of_mem hbT, hbscale⟩

/-- A single independent set realizes the column rank on every superlevel. -/
theorem exists_scale_basis (f : E → W) (n : E → ℕ) (S : Finset E) :
    ∃ T ⊆ S, LinearIndepOn ℚ f (T : Set E) ∧ ∀ j,
      (superlevel T n j).card =
        Module.finrank ℚ (Submodule.span ℚ (f '' (superlevel S n j : Set E))) := by
  classical
  obtain ⟨T, hT, hind, hspan⟩ := greedy_independent f n S
  refine ⟨T, hT, hind, fun j => ?_⟩
  have hsub : superlevel T n j ⊆ superlevel S n j := by
    intro e he
    obtain ⟨heT, hje⟩ := mem_superlevel.1 he
    exact mem_superlevel.2 ⟨hT heT, hje⟩
  have heq : Submodule.span ℚ (f '' (superlevel S n j : Set E)) =
      Submodule.span ℚ (f '' (superlevel T n j : Set E)) := by
    apply le_antisymm _ (Submodule.span_mono (Set.image_mono hsub))
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨heS, hje⟩ := mem_superlevel.1 he
    apply Submodule.span_mono _ (hspan e heS)
    apply Set.image_mono
    intro b hb
    obtain ⟨hbT, heb⟩ := mem_superlevel.1 hb
    exact mem_superlevel.2 ⟨hbT, hje.trans heb⟩
  rw [heq]
  have hi := hind.mono (show (superlevel T n j : Set E) ⊆ T from fun _ he =>
    (mem_superlevel.1 he).1)
  have hr : Set.range (fun e : ↥(superlevel T n j) => f e) =
      f '' (superlevel T n j : Set E) := Set.range_restrict _ _
  rw [← hr, ← Fintype.card_coe]
  exact (finrank_span_eq_card (show LinearIndependent ℚ (fun e : ↥(superlevel T n j) => f e) from hi)).symm

end IP.ScaleGraph
