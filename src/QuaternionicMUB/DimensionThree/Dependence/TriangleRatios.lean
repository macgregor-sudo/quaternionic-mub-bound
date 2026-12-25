/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Definitions
public import QuaternionicMUB.DimensionThree.Dependence.SharedVertices
public import QuaternionicMUB.DimensionThree.Fourier.NormalForm
public import QuaternionicMUB.DimensionThree.Dependence.CoordinateTrace
public import QuaternionicMUB.DimensionThree.Dependence.RightLinearDependence

@[expose] public section
noncomputable section
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

private def ratioIndex (r s b : Row) : Row :=
  phaseAdd (phaseProductIndex r b) (phaseNeg (phaseProductIndex s b))

private theorem ratioIndex_surj (r s : Row) (hrs : r ≠ s) (k : Row) :
    ∃ b, ratioIndex r s b = k := by
  revert r s k
  decide

private theorem phased_entry (p : UnitPhase) (r b : Row) :
    (phasedFourier p).mat r b = fourierScale • (p.val r * rootQ (phaseProductIndex r b)) := by
  change (phasedFourierBasis p.val p.property).column b r = _
  rw [phasedFourierBasis_column, phasedFourier_column_scale]
  simp only [Pi.smul_apply, unscaledPhasedFourierColumn, fourierPhaseMatrix_complex,
    complexFourierEntry]

private theorem phase_ratio (p : UnitPhase) (r s b : Row) :
    (phasedFourier p).mat r b * star ((phasedFourier p).mat s b) = (1 / 3 : ℝ) •
      triangleVertex p r s (ratioIndex r s b) := by
  rw [phased_entry, phased_entry]
  simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    fourierScale_square]
  congr 1
  have h : rootQ (phaseProductIndex r b) * star (rootQ (phaseProductIndex s b)) =
      rootQ (ratioIndex r s b) := by
    simp only [rootQ, quaternionComplex_star, quaternionComplex_mul, complexPhase_star,
      complexPhase_mul, ratioIndex]
  calc
    _ = p.val r * (rootQ (phaseProductIndex r b) *
      star (rootQ (phaseProductIndex s b))) * star (p.val s) := by
      rw [star_mul]
      noncomm_ring
    _ = _ := by rw [h]; rfl

private theorem relative_entry_iff_ratio (a b c d : Q)
    (ha : Quaternion.normSq a = (1 / 3 : ℝ)) (hd : Quaternion.normSq d = (1 / 3 : ℝ)) :
    star a * c = star b * d ↔ a * star b = c * star d := by
  let f : Q → Q := fun z => a * z * star d
  have hL : f (star a * c) = (1 / 3 : ℝ) • (c * star d) := by
    dsimp [f]
    rw [← mul_assoc a (star a), Quaternion.self_mul_star, ha, mul_assoc,
      Quaternion.coe_mul_eq_smul]
  have hR : f (star b * d) = (1 / 3 : ℝ) • (a * star b) := by
    dsimp [f]
    rw [← mul_assoc a (star b), mul_assoc _ d (star d), Quaternion.self_mul_star, hd,
      Quaternion.mul_coe_eq_smul]
  constructor
  · intro h
    have hf := congrArg f h
    rw [hL, hR] at hf
    rwa [smul_right_inj (by norm_num : (1 / 3 : ℝ) ≠ 0), eq_comm] at hf
  · intro h
    have hf : f (star a * c) = f (star b * d) :=
      hL.trans ((congrArg ((1 / 3 : ℝ) • ·) h).symm.trans hR.symm)
    have ha' : a ≠ 0 := Quaternion.normSq_ne_zero.mp (by rw [ha]; norm_num)
    have hd' : d ≠ 0 := Quaternion.normSq_ne_zero.mp (by rw [hd]; norm_num)
    exact mul_left_cancel₀ ha' (mul_right_cancel₀ (star_ne_zero.mpr hd') hf)

private theorem coordinate_trace_zero_iff_vertex (coordTrace : CoordinateTraceIdentity) (p q : UnitPhase)
    (hMU : IsUnbiasedTriple QBasis.coordinate (phasedFourier p) (phasedFourier q))
    (t r s b c : Row) (htr : t ≠ r) (hts : t ≠ s) (hrs : r ≠ s) :
    traceForm (jordan (QBasis.coordinate.point t) ((phasedFourier p).point b)) ((phasedFourier q).point c) = 0
      ↔ triangleVertex p r s (ratioIndex r s b) = triangleVertex q r s (ratioIndex r s c) := by
  let h := fun i => star ((phasedFourier p).mat i b) * (phasedFourier q).mat i c
  have h₁ := coordTrace _ _ hMU t r s b c htr hts hrs
  change 2 * traceForm (jordan (QBasis.coordinate.point t) ((phasedFourier p).point b)) ((phasedFourier q).point c) =
    Quaternion.normSq (h r - h s) at h₁
  have ha : Quaternion.normSq ((phasedFourier p).mat r b) = (1 / 3 : ℝ) := by
    simpa only [coordinate_column_inner] using hMU.1 r b
  have hd : Quaternion.normSq ((phasedFourier q).mat s c) = (1 / 3 : ℝ) := by
    simpa only [coordinate_column_inner] using hMU.2.1 s c
  have hh : h r = h s ↔ triangleVertex p r s (ratioIndex r s b) = triangleVertex q r s (ratioIndex r s c) := by
    rw [show h r = h s ↔ _ from relative_entry_iff_ratio _ _ _ _ ha hd,
      phase_ratio, phase_ratio]
    exact smul_right_inj (by norm_num : (1 / 3 : ℝ) ≠ 0)
  constructor
  · intro hz
    have hn : Quaternion.normSq (h r - h s) = 0 := by rw [← h₁, hz, mul_zero]
    exact hh.mp (sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp hn))
  · intro hv
    rw [hh.mpr hv, sub_self, map_zero] at h₁
    linarith

/-- For the standard basis `QBasis.coordinate`, some product of three rank-one projections, one per basis, has trace with zero real part exactly when there is a shared vertex on a pair of rows. -/
theorem zero_triple_trace_iff_shared_vertex_of_coordinate_trace (coordTrace : CoordinateTraceIdentity) (p q : UnitPhase)
    (hMU : IsUnbiasedTriple QBasis.coordinate (phasedFourier p) (phasedFourier q)) :
    HasZeroTripleTrace QBasis.coordinate (phasedFourier p) (phasedFourier q) ↔
      ∃ r s : Row, r ≠ s ∧ ∃ k l, triangleVertex p r s k = triangleVertex q r s l := by
  constructor
  · rintro ⟨t, b, c, hn⟩
    have hrows : ∀ t : Row, ∃ r s : Row, t ≠ r ∧ t ≠ s ∧ r ≠ s := by decide
    obtain ⟨r, s, htr, hts, hrs⟩ := hrows t
    exact ⟨r, s, hrs, _, _, (coordinate_trace_zero_iff_vertex coordTrace p q hMU t r s b c htr hts hrs).mp hn⟩
  · rintro ⟨r, s, hrs, k, l, hkl⟩
    obtain ⟨b, rfl⟩ := ratioIndex_surj r s hrs k
    obtain ⟨c, rfl⟩ := ratioIndex_surj r s hrs l
    obtain ⟨htr, hts⟩ := thirdRow_ne r s hrs
    exact ⟨thirdRow r s, b, c,
      (coordinate_trace_zero_iff_vertex coordTrace p q hMU _ r s b c htr hts hrs).mpr hkl⟩

theorem repeated_cosines_iff_zero_trace_of_coordinate_trace (shared : SharedVertexCriterion) (coordTrace : CoordinateTraceIdentity)
    (p q : UnitPhase) (hf : FourierFlat (relativePhases p q))
    (hMU : IsUnbiasedTriple QBasis.coordinate (phasedFourier p) (phasedFourier q)) :
    HasRepeatedEntry (pairCosineColumn p q) ↔ HasZeroTripleTrace QBasis.coordinate (phasedFourier p) (phasedFourier q) := by
  rw [zero_triple_trace_iff_shared_vertex_of_coordinate_trace coordTrace p q hMU]
  constructor
  · rintro ⟨r, s, hrs, hEq⟩
    exact ⟨r, s, hrs, (shared p q hf r s hrs).mp hEq⟩
  · rintro ⟨r, s, hrs, hV⟩
    exact ⟨r, s, hrs, (shared p q hf r s hrs).mpr hV⟩

theorem repeated_row_cosine_iff_zero_triple_trace (p q : UnitPhase) (h : FourierFlat (relativePhases p q)) :
    HasRepeatedEntry (pairCosineColumn p q) ↔ HasZeroTripleTrace QBasis.coordinate (phasedFourier p) (phasedFourier q) :=
  repeated_cosines_iff_zero_trace_of_coordinate_trace equal_row_cosines_iff_shared_vertex twice_coordinate_trace_eq_row_overlap_difference p q h
    ⟨coordinate_phased_unbiased p, coordinate_phased_unbiased q, (phased_fourier_unbiased_iff_flat p q).mpr h⟩

/-- For the standard basis `QBasis.coordinate`, dependent rays can be chosen exactly when, for some two rows `r`, `s`, the vertex sets `T_rs(p)` and `T_rs(q)` share a vertex. -/
theorem dependent_rays_iff_shared_vertex (p q : UnitPhase) (hf : FourierFlat (relativePhases p q)) :
    HasDependentRays QBasis.coordinate (phasedFourier p) (phasedFourier q) ↔
      ∃ r s : Row, r ≠ s ∧ ∃ k l, triangleVertex p r s k = triangleVertex q r s l := by
  have hmu : IsUnbiasedTriple QBasis.coordinate (phasedFourier p) (phasedFourier q) :=
    ⟨coordinate_phased_unbiased p, coordinate_phased_unbiased q, (phased_fourier_unbiased_iff_flat p q).mpr hf⟩
  exact (dependent_rays_iff_zero_triple_trace _ _ _ hmu).trans (zero_triple_trace_iff_shared_vertex_of_coordinate_trace twice_coordinate_trace_eq_row_overlap_difference p q hmu)

end QuaternionicMUB.DimensionThree
