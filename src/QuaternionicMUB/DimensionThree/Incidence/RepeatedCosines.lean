/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Incidence.DoubleCount
public import QuaternionicMUB.DimensionThree.Dependence.CoordinateTrace
public import QuaternionicMUB.DimensionThree.CosineTable.SignedArea
public import QuaternionicMUB.DimensionThree.Interference.Bounds
public import QuaternionicMUB.DimensionThree.Incidence.CoordinateTriples
public import QuaternionicMUB.DimensionThree.Dependence.ThreeTriangles
public import QuaternionicMUB.DimensionThree.Dependence.TriangleRatios
public import QuaternionicMUB.DimensionThree.Alignment.CollinearGrams
public import QuaternionicMUB.DimensionThree.CosineTable.FourEdges
public import QuaternionicMUB.DimensionThree.CosineTable.NonzeroAreaColumns

/-! Whichever of the five bases is sent to the standard basis `QBasis.coordinate`, exactly four
pairs of the other bases give a column of `g` with a repeated entry; the incidence count then
excludes five bases. -/

@[expose] public section
noncomputable section
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

/-- For four phase vectors whose relative phases satisfy the autocorrelation condition, some two
columns of `g` have nonzero signed double area. -/
theorem exists_nonzero_area_columns (P : Fin 4 → UnitPhase) (hP : PhaseFamily P) :
    HasNonzeroAreaColumns (cosineTable P) :=
  nonzero_area_columns_of_rotation_bound collinear_grams_force_alignment rotation_bound
    P hP (no_triangle_with_pendant P hP)

theorem exactly_four_repeated_pairs :
    ∀ P : Fin 4 → UnitPhase, PhaseFamily P → repeatedPairCount (cosineTable P) = 4 :=
  four_repeated_pairs_of_table_geometry four_repeated_pairs_of_nonzero_area_columns
    signed_area_eq_zero_of_edges_sharing_a_basis exists_nonzero_area_columns no_triangle_with_pendant

theorem four_zero_trace_triples_at_each_basis :
    ∀ B : Fin 5 → QBasis, IsMUBFamily B → HasDegreeFour (zeroTraceTriples B) :=
  four_incident_triples_of_four_repeated_pairs exactly_four_repeated_pairs repeated_row_cosine_iff_zero_triple_trace

/-- There are no five pairwise mutually unbiased orthonormal bases of ℍ³ (Theorem 7 of the paper). -/
theorem no_five_mutually_unbiased_bases :
    ∀ B : Fin 5 → QBasis, ¬IsMUBFamily B :=
  no_five_of_four_incident_triples four_zero_trace_triples_at_each_basis

end QuaternionicMUB.DimensionThree
