/-
SPDX-License-Identifier: Apache-2.0
Triangle edges in the graph of prescribed same-colour pairs.
-/
module
public import MergePairs

@[expose] public section
namespace TuzaSplit.Redundant
open Finset SplitResidual MergePairs
open scoped Sym2
noncomputable section
variable {K : Type*} [DecidableEq K]

/-- Edges contained in triangles of the prescribed graph. -/
def bad (D : Finset (Sym2 K)) : Finset (Sym2 K) := by
  classical
  exact D.filter (fun e => ∃ W : Finset K, W.card = 3 ∧ e ∈ pairs W ∧ pairs W ⊆ D)

theorem mem_bad {D : Finset (Sym2 K)} {e : Sym2 K} :
    e ∈ bad D ↔ e ∈ D ∧ ∃ W : Finset K, W.card = 3 ∧ e ∈ pairs W ∧ pairs W ⊆ D := by
  classical
  exact mem_filter

theorem bad_subset (D : Finset (Sym2 K)) : bad D ⊆ D :=
  fun _ he => (mem_bad.mp he).1

end
end TuzaSplit.Redundant
