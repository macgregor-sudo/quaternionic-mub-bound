/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

/-! Counting incidences between five labels and their three-element subsets. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

def IsZeroTraceTriple (B : Fin 5 → QBasis) (t : Finset (Fin 5)) : Prop :=
  ∃ (i j k : Fin 5), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ t = {i,j,k} ∧ HasZeroTripleTrace (B i) (B j) (B k)

abbrev Blocks := Finset (Finset (Fin 5))

def zeroTraceTriples (B : Fin 5 → QBasis) : Blocks := by
  classical
  exact (Finset.univ.powersetCard 3).filter (IsZeroTraceTriple B)

def HasDegreeFour (T : Blocks) : Prop := ∀ i : Fin 5, (T.filter (i ∈ ·)).card = 4
def HasThreeElementBlocks (T : Blocks) : Prop := ∀ t ∈ T, t.card = 3
def FourZeroTraceTriplesAtEachBasis : Prop := ∀ B : Fin 5 → QBasis, IsMUBFamily B → HasDegreeFour (zeroTraceTriples B)
def NoFiveBases : Prop := ∀ B : Fin 5 → QBasis, ¬IsMUBFamily B

theorem zero_trace_triples_have_three_elements (B : Fin 5 → QBasis) : HasThreeElementBlocks (zeroTraceTriples B) := by
  classical
  intro t ht
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2

/-- Counting ordered incidences gives 20 when counted by labels and a multiple
of three when counted by triples. This argument has no geometric hypotheses. -/
theorem five_vertices_cannot_each_lie_in_four_triples (T : Blocks) (sizes : HasThreeElementBlocks T) : ¬HasDegreeFour T := by
  classical
  intro deg
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 5))) (t := T) (fun i t => i ∈ t)
  have hbelow (t : Finset (Fin 5)) :
      Finset.bipartiteBelow (fun (i : Fin 5) t => i ∈ t) Finset.univ t = t := by
    ext i
    simp [Finset.bipartiteBelow]
  simp_rw [hbelow] at h
  change (∑ i : Fin 5, (T.filter (i ∈ ·)).card) = ∑ t ∈ T, t.card at h
  have hv : (∑ i : Fin 5, (T.filter (i ∈ ·)).card) = 20 := calc
    _ = ∑ _i : Fin 5, (4 : ℕ) := Finset.sum_congr rfl (fun i _ => deg i)
    _ = 20 := by decide
  have hb : ∑ t ∈ T, t.card = T.card * 3 := calc
    _ = ∑ _t ∈ T, (3 : ℕ) := Finset.sum_congr rfl (fun t ht => sizes t ht)
    _ = T.card * 3 := by simp
  rw [hv, hb] at h
  omega

/-- Four incidences at each basis contradict the count by triples. -/
theorem no_five_of_four_incident_triples (incidence : FourZeroTraceTriplesAtEachBasis) : NoFiveBases :=
  fun B hB => five_vertices_cannot_each_lie_in_four_triples (zeroTraceTriples B)
    (zero_trace_triples_have_three_elements B) (incidence B hB)

end QuaternionicMUB.DimensionThree
