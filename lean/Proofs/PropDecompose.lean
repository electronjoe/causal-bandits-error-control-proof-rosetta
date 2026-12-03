import Prelude
import Statements.PropDecompose

namespace Proofs
namespace PropDecompose

/-- Proof of Proposition 1 (`prop:decompose`): Every finite DAG has a unique incoming-edge
sub-graph decomposition `G i = ({i}, {(k, i) ∈ E})`. -/
theorem prop_decompose : Statements.PropDecompose.Statement := by
  intro N E _hDAG
  refine ⟨fun i => ({i}, E.filter (fun e => e.2 = i)), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨rfl, rfl⟩
    · ext x
      simp
    · intro i j hij
      exact Finset.disjoint_singleton.mpr hij
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, he, _⟩
        exact he
      · intro he
        exact ⟨e.2, he, rfl⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      simp only [Finset.mem_filter] at hei hej
      exact hij (hei.2.symm.trans hej.2)
  · intro G hG
    funext i
    exact Prod.ext (hG.1 i).1 (hG.1 i).2

end PropDecompose
end Proofs
