/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Incidence.DoubleCount
public import QuaternionicMUB.DimensionThree.BasisEquivalence

@[expose] public section
noncomputable section
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

/-- The theorem that no five bases are pairwise unbiased also bounds arbitrary sets, including those
for which `Set.ncard` would default to zero. -/
theorem card_le_four_of_no_five (hno : NoFiveBases) (S : Set Basis) (hS : S.Pairwise MutuallyUnbiased) :
    S.Finite ∧ S.ncard ≤ 4 := by
  classical
  have exclude (e : Fin 5 ↪ S) : False := by
    apply hno (fun i => basisEquivQBasis (e i).val)
    intro i j hij
    exact (basisEquivQBasis_unbiased _ _).mpr
      (hS (e i).property (e j).property (fun he => hij (e.injective (Subtype.ext he))))
  have hfin : S.Finite := by
    by_contra hinf
    exact exclude (Fin.valEmbedding.trans (Set.Infinite.natEmbedding S hinf))
  refine ⟨hfin, ?_⟩
  let := hfin.fintype
  rw [← Set.fintypeCard_eq_ncard]
  by_contra h
  have hc : Fintype.card (Fin 5) ≤ Fintype.card S := by simp only [Fintype.card_fin]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact exclude e

end QuaternionicMUB.DimensionThree
