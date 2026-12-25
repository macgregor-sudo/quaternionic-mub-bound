/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Incidence.DependentTriples
public import QuaternionicMUB.DimensionThree.Interference.PlaneBound
public import QuaternionicMUB.DimensionThree.Fourier.Quartet
public import QuaternionicMUB.DimensionThree.Incidence.SetBound

@[expose] public section
namespace QuaternionicMUB.DimensionThree

/-- A pairwise mutually unbiased set of quaternionic bases in dimension three has at most four elements. -/
theorem finite_and_card_le_four (S : Set Basis) (hS : S.Pairwise MutuallyUnbiased) :
    S.Finite ∧ S.ncard ≤ 4 :=
  card_le_four_of_no_five no_five_mutually_unbiased_bases S hS

/-- Every pairwise mutually unbiased set of bases is finite of size at most four, and four exist. -/
theorem maximum_four :
    (∀ S : Set Basis, S.Pairwise MutuallyUnbiased → S.Finite ∧ S.ncard ≤ 4) ∧
    (∃ B : Fin 4 → Basis, Function.Injective B ∧ Pairwise (fun i j => MutuallyUnbiased (B i) (B j))) :=
  ⟨finite_and_card_le_four, exists_four_mutually_unbiased_bases⟩

end QuaternionicMUB.DimensionThree
