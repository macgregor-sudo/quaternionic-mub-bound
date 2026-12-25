/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Incidence.RepeatedCosines
public import QuaternionicMUB.DimensionThree.Dependence.RightLinearDependence

/-! Triples admitting right-linearly dependent rays are the triples for which some product of three rank-one projections, one per basis, has trace with zero real part. -/

@[expose] public section
noncomputable section
open QuaternionicMUB
open scoped BigOperators
namespace QuaternionicMUB.DimensionThree

/-- Three distinct basis labels from which one may choose right-linearly dependent columns. -/
def dependentTriples (B : Fin 5 → QBasis) : Blocks := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun t =>
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ t = {i,j,k} ∧ HasDependentRays (B i) (B j) (B k)

theorem dependent_triples_eq_zero_trace_triples (B : Fin 5 → QBasis) (hB : IsMUBFamily B) :
    dependentTriples B = zeroTraceTriples B := by
  classical
  ext t
  simp only [dependentTriples, zeroTraceTriples, Finset.mem_filter, IsZeroTraceTriple]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i,j,k,hij,hjk,hik,ht,h⟩
    exact ⟨i,j,k,hij,hjk,hik,ht,(dependent_rays_iff_zero_triple_trace _ _ _ ⟨hB hij,hB hik,hB hjk⟩).mp h⟩
  · rintro ⟨i,j,k,hij,hjk,hik,ht,h⟩
    exact ⟨i,j,k,hij,hjk,hik,ht,(dependent_rays_iff_zero_triple_trace _ _ _ ⟨hB hij,hB hik,hB hjk⟩).mpr h⟩

/-- Each of five pairwise mutually unbiased bases belongs to four triples admitting dependent rays. -/
theorem four_dependent_triples_at_each_basis (B : Fin 5 → QBasis) (hB : IsMUBFamily B) (i : Fin 5) :
    ((dependentTriples B).filter (i ∈ ·)).card = 4 := by
  rw [dependent_triples_eq_zero_trace_triples B hB]
  exact four_zero_trace_triples_at_each_basis B hB i

end QuaternionicMUB.DimensionThree
