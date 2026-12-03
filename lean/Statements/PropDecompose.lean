import Prelude

namespace Statements
namespace PropDecompose

/-- A finite directed graph on `Fin N` with edge set `E` is a DAG if no vertex has a
nonempty directed path back to itself. -/
def IsDAG {N : ℕ} (E : Finset (Fin N × Fin N)) : Prop :=
  ∀ i : Fin N, ¬ Relation.TransGen (fun u v => (u, v) ∈ E) i i

/-- A family of sub-graphs `G i = (V_i, B_i)` indexed by `i : Fin N` is an incoming-edge
decomposition of `(Finset.univ, E)` if each sub-graph consists of `{i}` together with all
incoming edges to `i`, and the vertex and edge sets form pairwise disjoint partitions of
`Finset.univ` and `E`. -/
def IsIncomingDecomposition {N : ℕ} (E : Finset (Fin N × Fin N))
    (G : Fin N → Finset (Fin N) × Finset (Fin N × Fin N)) : Prop :=
  (∀ i : Fin N, (G i).1 = {i} ∧ (G i).2 = E.filter (fun e => e.2 = i)) ∧
  (Finset.univ.biUnion (fun i => (G i).1) = Finset.univ) ∧
  (∀ i j : Fin N, i ≠ j → Disjoint (G i).1 (G j).1) ∧
  (Finset.univ.biUnion (fun i => (G i).2) = E) ∧
  (∀ i j : Fin N, i ≠ j → Disjoint (G i).2 (G j).2)

/-- Proposition 1 (`prop:decompose`): Any finite DAG can be uniquely decomposed into
sub-graphs such that each sub-graph consists of a node and all incoming edges to that node. -/
def Statement : Prop :=
  ∀ (N : ℕ) (E : Finset (Fin N × Fin N)),
    IsDAG E →
    ∃! G : Fin N → Finset (Fin N) × Finset (Fin N × Fin N),
      IsIncomingDecomposition E G

end PropDecompose
end Statements
