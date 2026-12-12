import IP.GraphTailEstimate
import IP.GraphLevel
import IP.ScaleForest
import IP.Parameters

/-! The weighted graph-tail lemma `l:graph-tail` of `IP.tex`, by the
spanning-tree argument of Appendix `app:flow-count`. The edge type is a
finite set of identifiers, allowing distinct edges with equal endpoints. -/

noncomputable section
open scoped BigOperators
namespace IP.ScaleGraph

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

def IsConserved (tail head : E → V) (k : E → Frequency) : Prop :=
  ∀ v, (∑ e, if tail e = v then k e else 0) = ∑ e, if head e = v then k e else 0

/-- Structural hypotheses shared by the complete moment graphs. Acyclicity
of the nondata edges is expressed by zero cycle rank on their subgraphs. -/
structure MomentGraph (tail head : E → V) (black : V → Bool) (D : Finset E) : Prop
    extends IsCubicBipartite tail head black where
  connected : ∀ v w, componentMap tail head Finset.univ v = componentMap tail head Finset.univ w
  two_data : 2 ≤ D.card
  forest : ∀ S ⊆ Dᶜ, cycleRank tail head S = 0

variable {tail head : E → V} {black : V → Bool} {D : Finset E}

theorem MomentGraph.dyadicFlowBound (G : MomentGraph tail head black D) (out : E)
    {γ s : ℝ} (hγ : 0 < γ) (hs : s ≤ 0) (hsg : 2 + 2*s < γ) :
    DyadicFlowBound tail head D out γ s (min 1 γ) (IsConserved tail head) (cycleRank tail head) where
  count F σ hP hσ := by
    apply card_flow_family_le_dyadic tail head F σ (maxScale σ) (le_maxScale σ) hP
    intro k hk e
    rw [← hσ k hk]
    exact frequencyScale_disk _
  level S hS := by
    have h := level_exponent_le G.toIsCubicBipartite G.connected D out G.two_data G.forest hγ hs hsg hS
    by_cases he : out ∈ S <;> simpa [activeVertices, he] using h

/-- The full statement of the weighted frequency lemma for a finite
moment graph, with a constant depending only on the edge count and α. -/
theorem weighted_graph_tail (G : MomentGraph tail head black D) (out : E)
    {α s : ℝ} (hα : 0 ≤ α) (hα' : α < 1) (hs : s < -α) :
    Summable (fun k : {k // IsConserved tail head k} => graphWeight tail head D out (gamma α) s k.val) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (∑' k : {k // IsConserved tail head k ∧ ∃ e ∈ D, (N:ℝ)^2 < frequencySq (k e)},
        graphWeight tail head D out (gamma α) s k.val) ≤ C * (N:ℝ)^(-(3*tailExponent α/4)) := by
  have hg := gamma_pos hα hα'
  have hs' : s ≤ 0 := by linarith
  have hsg : 2+2*s < gamma α := by unfold gamma; linarith
  obtain ⟨hall, htail⟩ := (G.dyadicFlowBound out hg hs' hsg).graph_tail hg.le hs'
    (tailExponent_pos hα hα')
  exact ⟨hall, _, htail⟩

end IP.ScaleGraph
