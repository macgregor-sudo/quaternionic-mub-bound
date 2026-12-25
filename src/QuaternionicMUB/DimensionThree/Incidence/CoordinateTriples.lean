/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Definitions
public import QuaternionicMUB.DimensionThree.Incidence.DoubleCount
public import QuaternionicMUB.DimensionThree.Fourier.NormalForm
public import ThirteenPlanes.Quaternionic.PairProducts

public section
noncomputable section

open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

private theorem zeroTriple_swap_first {U V W : QBasis} :
    HasZeroTripleTrace U V W → HasZeroTripleTrace V U W := by
  rintro ⟨a, b, c, hz⟩
  exact ⟨b, a, c, by rwa [jordan_comm]⟩

private theorem zeroTriple_swap_last {U V W : QBasis} :
    HasZeroTripleTrace U V W → HasZeroTripleTrace U W V := by
  rintro ⟨a, b, c, hz⟩
  refine ⟨a, c, b, ?_⟩
  rw [traceForm_jordan_assoc, jordan_comm (W.point c) (V.point b), ← traceForm_jordan_assoc]
  exact hz

private theorem zeroTriple_rotate {U V W : QBasis} :
    HasZeroTripleTrace U V W → HasZeroTripleTrace W U V :=
  fun h => zeroTriple_swap_first (zeroTriple_swap_last h)

private theorem zeroTriple_transport (L U V W : QBasis) :
    HasZeroTripleTrace (L.transport U) (L.transport V) (L.transport W) ↔ HasZeroTripleTrace U V W := by
  simp only [HasZeroTripleTrace, QBasis.transport_point, ← unitaryConjugate_jordan, traceForm_unitaryConjugate]

private abbrev Outside (i : Fin 5) := {j : Fin 5 // j ≠ i}

private def edgeBlock (i : Fin 5) (e : Edge) : Finset (Fin 5) :=
  {i, (finSuccAboveEquiv i e.val.1).val, (finSuccAboveEquiv i e.val.2).val}

private theorem edgeBlock_injective (i : Fin 5) : Function.Injective (edgeBlock i) := by
  intro e f h
  let outside := finSuccAboveEquiv i
  have injectiveVal : Function.Injective (fun j => (outside j).val) :=
    Subtype.val_injective.comp outside.injective
  have mem (j : Fin 4) (g : Edge) :
      (outside j).val ∈ edgeBlock i g ↔ j = g.val.1 ∨ j = g.val.2 := by
    change (outside j).val ∈ ({i, (outside g.val.1).val, (outside g.val.2).val} : Finset (Fin 5)) ↔ _
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      or_iff_right (outside j).property, injectiveVal.eq_iff, injectiveVal.eq_iff]
  have same (j : Fin 4) :
      j = e.val.1 ∨ j = e.val.2 ↔ j = f.val.1 ∨ j = f.val.2 := by
    rw [← mem j e, ← mem j f, h]
  have he := e.property
  have hf := f.property
  rcases (same e.val.1).mp (Or.inl rfl) with hleft | hleft <;>
    rcases (same e.val.2).mp (Or.inr rfl) with hright | hright
  · exfalso
    omega
  · exact Subtype.ext (Prod.ext hleft hright)
  · exfalso
    omega
  · exfalso
    omega

private theorem marked_at {B : Fin 5 → QBasis} {i : Fin 5} {t : Finset (Fin 5)}
    (hi : i ∈ t) (ht : IsZeroTraceTriple B t) :
    ∃ j k : Outside i, j ≠ k ∧ t = {i, j.val, k.val} ∧ HasZeroTripleTrace (B i) (B j.val) (B k.val) := by
  rcases ht with ⟨a, b, c, hab, hbc, hac, rfl, hzero⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h | h | h
  · subst a
    exact ⟨⟨b, hab.symm⟩, ⟨c, hac.symm⟩, fun h => hbc (congrArg Subtype.val h), rfl, hzero⟩
  · subst b
    refine ⟨⟨a, hab⟩, ⟨c, hbc.symm⟩, fun h => hac (congrArg Subtype.val h), ?_,
      zeroTriple_swap_first hzero⟩
    exact Finset.insert_comm a i _
  · subst c
    refine ⟨⟨a, hac⟩, ⟨b, hbc⟩, fun h => hab (congrArg Subtype.val h), ?_,
      zeroTriple_rotate hzero⟩
    simp only [← Finset.insert_comm i, Finset.pair_comm b i]

private theorem edgeBlock_mem (B : Fin 5 → QBasis) (i : Fin 5) (e : Edge)
    (hz : HasZeroTripleTrace (B i) (B (finSuccAboveEquiv i e.val.1).val)
      (B (finSuccAboveEquiv i e.val.2).val)) :
    edgeBlock i e ∈ (zeroTraceTriples B).filter (i ∈ ·) := by
  classical
  let j := finSuccAboveEquiv i e.val.1
  let k := finSuccAboveEquiv i e.val.2
  have hjk : j.val ≠ k.val :=
    fun h => (ne_of_lt e.property) ((finSuccAboveEquiv i).injective (Subtype.ext h))
  have hi : i ∉ ({j.val, k.val} : Finset (Fin 5)) := by
    simp [Ne.symm j.property, Ne.symm k.property]
  have hcard : (edgeBlock i e).card = 3 := by
    change ({i, j.val, k.val} : Finset (Fin 5)).card = 3
    rw [Finset.card_insert_of_notMem hi, Finset.card_pair hjk]
  rw [Finset.mem_filter, zeroTraceTriples, Finset.mem_filter, Finset.mem_powersetCard_univ]
  exact ⟨⟨hcard, ⟨i, j.val, k.val, j.property.symm, hjk, k.property.symm, rfl, hz⟩⟩,
    by simp [edgeBlock]⟩

/-- Columns of `g` with a repeated entry count the unordered triples of bases that contain the selected basis and for which some product of three rank-one projections, one per basis, has trace with zero real part. -/
theorem four_incident_triples_of_four_repeated_pairs (hcount : FourRepeatedPairs)
    (hzero : ∀ p q : UnitPhase, FourierFlat (relativePhases p q) →
      (HasRepeatedEntry (pairCosineColumn p q) ↔ HasZeroTripleTrace QBasis.coordinate (phasedFourier p) (phasedFourier q))) :
    FourZeroTraceTriplesAtEachBasis := by
  classical
  intro B hB i
  obtain ⟨P, hP, hcoordinate, hpoint⟩ := exists_phased_fourier_representatives B hB i
  let Q := fun j => P (finSuccAboveEquiv i j)
  have hQ : PhaseFamily Q := by
    intro j k hjk
    exact hP (fun h => hjk ((finSuccAboveEquiv i).injective h))
  have repeat_iff (e : Edge) :
      HasRepeatedEntry (cosineTable Q e) ↔ HasZeroTripleTrace (B i) (B (finSuccAboveEquiv i e.val.1).val)
        (B (finSuccAboveEquiv i e.val.2).val) := by
    refine (hzero _ _ (hQ (ne_of_lt e.property))).trans ?_
    exact (zero_triple_trace_congr_projectors hcoordinate (hpoint _) (hpoint _)).symm.trans
      (zeroTriple_transport (B i) (B i) _ _)
  have card_eq : repeatedPairCount (cosineTable Q) = ((zeroTraceTriples B).filter (i ∈ ·)).card := by
    unfold repeatedPairCount
    refine Finset.card_nbij (edgeBlock i) ?_ (edgeBlock_injective i).injOn ?_
    · intro e he
      exact edgeBlock_mem B i e ((repeat_iff e).mp (Finset.mem_filter.mp he).2)
    · intro t ht
      have ht' := (Finset.mem_filter.mp ht).1
      have hm : IsZeroTraceTriple B t := by
        rw [zeroTraceTriples, Finset.mem_filter] at ht'
        exact ht'.2
      obtain ⟨j, k, hjk, heq, hmark⟩ := marked_at (Finset.mem_filter.mp ht).2 hm
      let x := (finSuccAboveEquiv i).symm j
      let y := (finSuccAboveEquiv i).symm k
      have hx : finSuccAboveEquiv i x = j := (finSuccAboveEquiv i).apply_symm_apply j
      have hy : finSuccAboveEquiv i y = k := (finSuccAboveEquiv i).apply_symm_apply k
      rcases lt_or_gt_of_ne (fun h => hjk ((finSuccAboveEquiv i).symm.injective h)) with hlt | hlt
      · let e : Edge := ⟨(x, y), hlt⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (repeat_iff e).mpr ?_⟩, ?_⟩
        · change HasZeroTripleTrace (B i) (B (finSuccAboveEquiv i x).val) (B (finSuccAboveEquiv i y).val)
          rwa [hx, hy]
        · change ({i, (finSuccAboveEquiv i x).val, (finSuccAboveEquiv i y).val} : Finset (Fin 5)) = t
          rw [hx, hy, heq]
      · let e : Edge := ⟨(y, x), hlt⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (repeat_iff e).mpr ?_⟩, ?_⟩
        · change HasZeroTripleTrace (B i) (B (finSuccAboveEquiv i y).val) (B (finSuccAboveEquiv i x).val)
          rw [hx, hy]
          exact zeroTriple_swap_last hmark
        · change ({i, (finSuccAboveEquiv i y).val, (finSuccAboveEquiv i x).val} : Finset (Fin 5)) = t
          rw [hx, hy, heq, Finset.pair_comm k.val j.val]
  exact card_eq.symm.trans (hcount Q hQ)

end QuaternionicMUB.DimensionThree
