/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

public import QuaternionicMUB.DimensionThree.CosineTable.Columns

/-! When the relative phase satisfies `FourierFlat`, equal entries of `g` in two rows are equivalent to a common vertex of the two triangles. -/

@[expose] public section
noncomputable section
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

def thirdRow (r s : Row) : Row := phaseNeg (phaseAdd r s)

theorem thirdRow_ne (r s : Row) (hrs : r ≠ s) :
    thirdRow r s ≠ r ∧ thirdRow r s ≠ s := by
  revert r s
  decide

abbrev rootQ (k : Row) : Q := quaternionOfComplexPair (complexPhase k) 0

private theorem phase_mul_star (k : Row) : star (complexPhase k) * complexPhase k = 1 := by
  rw [complexPhase_star, complexPhase_mul]
  have h : phaseAdd (phaseNeg k) k = 0 := by
    revert k
    decide
  rw [h]
  rfl

theorem complexPhase_normSq_one (k : Row) : Complex.normSq (complexPhase k) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
  exact phase_mul_star k

theorem rootQ_normSq (k : Row) : Quaternion.normSq (rootQ k) = 1 := by
  simp [rootQ, quaternionOfComplexPair_normSq, complexPhase_normSq_one]

theorem star_mul_unit {q : Q} (h : Quaternion.normSq q = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, h, Quaternion.coe_one]

private theorem phase_sum : complexPhase 1 + complexPhase 2 = -1 := by
  apply Complex.ext <;> norm_num [complexPhase]
  ring

private theorem phase_product : complexPhase 1 * complexPhase 2 = 1 := by
  rw [complexPhase_mul]
  rfl

private theorem phase_of_equal_cubes (x y : ℂ) (h : y ^ 3 = x ^ 3) :
    ∃ k : Row, y = complexPhase k * x := by
  have hf :
      (y - x) * (y - complexPhase 1 * x) * (y - complexPhase 2 * x) = 0 := by
    calc
      _ = (y - x) * (y ^ 2 - (complexPhase 1 + complexPhase 2) * x * y +
        (complexPhase 1 * complexPhase 2) * x ^ 2) := by ring
      _ = y ^ 3 - x ^ 3 := by rw [phase_sum, phase_product]; ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hf with hxy | hy
  · rcases mul_eq_zero.mp hxy with hx | hx
    · exact ⟨0, by simpa [complexPhase] using sub_eq_zero.mp hx⟩
    · exact ⟨1, sub_eq_zero.mp hx⟩
  · exact ⟨2, sub_eq_zero.mp hy⟩

/-- If the cyclic correlation of three complex numbers vanishes and two of them have equal magnitude,
one of the two is a cube root of unity times the other, including when both are zero. -/
private theorem phase_of_correlation (x y z : ℂ)
    (h : y * star x + x * star z + z * star y = 0)
    (hn : Complex.normSq x = Complex.normSq y) :
    ∃ k : Row, y = complexPhase k * x := by
  have hn' : star x * x = star y * y := by
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using
      congrArg (fun a : ℝ => (a : ℂ)) hn
  have hs := congrArg star h
  simp only [star_add, star_mul, star_star, star_zero] at hs
  have he : y ^ 2 * star x = x ^ 2 * star y := by
    linear_combination y * h - x * hs + z * hn'
  have hf : (y ^ 3 - x ^ 3) * star x = 0 := by
    linear_combination y * he - x ^ 2 * hn'
  apply phase_of_equal_cubes
  rcases mul_eq_zero.mp hf with hh | hh
  · exact sub_eq_zero.mp hh
  · have hx : x = 0 := star_eq_zero.mp hh
    have hy : y = 0 := Complex.normSq_eq_zero.mp (by simpa [hx] using hn.symm)
    simp [hx, hy]

private theorem correlation_reindex (z : Row → ℂ) (h : Heron.correlation z = 0)
    (r s : Row) (hrs : r ≠ s) :
    z s * star (z r) + z r * star (z (thirdRow r s)) +
      z (thirdRow r s) * star (z s) = 0 := by
  unfold Heron.correlation at h
  have hs := congrArg star h
  simp only [star_add, star_mul, star_star, star_zero] at hs
  fin_cases r <;> fin_cases s <;> try contradiction
  · exact h
  · change z 2 * star (z 0) + z 0 * star (z 1) + z 1 * star (z 2) = 0
    simpa only [add_comm, add_left_comm, add_assoc] using hs
  · change z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0) = 0
    simpa only [add_comm, add_left_comm, add_assoc] using hs
  · change z 2 * star (z 1) + z 1 * star (z 0) + z 0 * star (z 2) = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · change z 0 * star (z 2) + z 2 * star (z 1) + z 1 * star (z 0) = 0
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · change z 1 * star (z 2) + z 2 * star (z 0) + z 0 * star (z 1) = 0
    simpa only [add_comm, add_left_comm, add_assoc] using hs

theorem complexPhase_ratio_of_flat (z : Row → ℂ) (h : Heron.correlation z = 0)
    (r s : Row) (hrs : r ≠ s) (hn : Complex.normSq (z r) = Complex.normSq (z s)) :
    ∃ k : Row, z s = complexPhase k * z r :=
  phase_of_correlation (z r) (z s) (z (thirdRow r s)) (correlation_reindex z h r s hrs) hn

private theorem phase_pair_indices (u v : Row) :
    ∃ k l : Row, phaseAdd k u = l ∧ phaseAdd k v = phaseNeg l := by
  revert u v
  decide

private theorem roots_mul_iff (a b c d : ℂ) (k l : Row) :
    quaternionOfComplexPair a b * rootQ l = rootQ k * quaternionOfComplexPair c d ↔
      a * complexPhase l = complexPhase k * c ∧
        b * star (complexPhase l) = complexPhase k * d := by
  simp only [rootQ, quaternionOfComplexPair_mul, star_zero, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add]
  constructor
  · intro h
    exact ⟨congrArg (fun q : Q => quaternionComplexPart q) h,
      congrArg (fun q : Q => quaternionJPart q) h⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]

theorem triangle_vertex_eq_iff_relative_phases (p q : UnitPhase) (r s k l : Row) :
    triangleVertex p r s k = triangleVertex q r s l ↔ relativePhases p q r * rootQ l = rootQ k * relativePhases p q s := by
  let f : Q → Q := fun x => star (p.val r) * x * q.val s
  have hp : f (triangleVertex p r s k) = rootQ k * relativePhases p q s := calc
    _ = (star (p.val r) * p.val r) * rootQ k * (star (p.val s) * q.val s) := by
      change star (p.val r) * (p.val r * rootQ k * star (p.val s)) * q.val s = _
      noncomm_ring
    _ = _ := by rw [star_mul_unit (p.property r), one_mul]; rfl
  have hq : f (triangleVertex q r s l) = relativePhases p q r * rootQ l := calc
    _ = (star (p.val r) * q.val r) * rootQ l * (star (q.val s) * q.val s) := by
      change star (p.val r) * (q.val r * rootQ l * star (q.val s)) * q.val s = _
      noncomm_ring
    _ = _ := by rw [star_mul_unit (q.property s), mul_one]; rfl
  constructor
  · intro h
    have h' := congrArg f h
    rwa [hp, hq, eq_comm] at h'
  · intro h
    have hf : f (triangleVertex p r s k) = f (triangleVertex q r s l) := hp.trans (h.symm.trans hq.symm)
    have hn (a : UnitPhase) (m : Row) : a.val m ≠ 0 :=
      Quaternion.normSq_ne_zero.mp (by rw [a.property m]; norm_num)
    exact mul_left_cancel₀ (star_ne_zero.mpr (hn p r)) (mul_right_cancel₀ (hn q s) hf)

theorem shared_vertices_of_cosine_formula
    (cosines : ∀ (p q : UnitPhase) (m : Row), pairCosineColumn p q m =
      2 * Complex.normSq (phaseA (relativePhases p q) m) - 1) : SharedVertexCriterion := by
  intro p q hf r s hrs
  let a := phaseA (relativePhases p q)
  let b := phaseB (relativePhases p q)
  have hn (m : Row) : Complex.normSq (a m) + Complex.normSq (b m) = 1 := by
    rw [show Complex.normSq (a m) + Complex.normSq (b m) =
      Quaternion.normSq (relativePhases p q m) from phase_normSq_split _ _]
    simp [relativePhases, map_mul, Quaternion.normSq_star, p.property, q.property]
  have hab (m : Row) : relativePhases p q m = quaternionOfComplexPair (a m) (b m) :=
    (quaternion_parts (relativePhases p q m)).symm
  constructor
  · intro h
    rw [cosines, cosines] at h
    have ha : Complex.normSq (a r) = Complex.normSq (a s) := by
      change 2 * Complex.normSq (a r) - 1 = 2 * Complex.normSq (a s) - 1 at h
      linarith
    have hb : Complex.normSq (b r) = Complex.normSq (b s) := by linarith [hn r, hn s]
    obtain ⟨u, hu⟩ := complexPhase_ratio_of_flat a hf.1 r s hrs ha
    obtain ⟨v, hv⟩ := complexPhase_ratio_of_flat b hf.2 r s hrs hb
    obtain ⟨k, l, hk, hl⟩ := phase_pair_indices u v
    refine ⟨k, l, (triangle_vertex_eq_iff_relative_phases p q r s k l).mpr ?_⟩
    rw [hab r, hab s, roots_mul_iff, hu, hv]
    constructor
    · rw [← mul_assoc, complexPhase_mul, hk, mul_comm]
    · rw [← mul_assoc, complexPhase_mul, hl, ← complexPhase_star, mul_comm]
  · rintro ⟨k, l, h⟩
    have hr := (triangle_vertex_eq_iff_relative_phases p q r s k l).mp h
    rw [hab r, hab s, roots_mul_iff] at hr
    have hnorm := congrArg Complex.normSq hr.1
    simp only [map_mul, complexPhase_normSq_one, mul_one, one_mul] at hnorm
    rw [cosines, cosines]
    change 2 * Complex.normSq (a r) - 1 = 2 * Complex.normSq (a s) - 1
    rw [hnorm]

theorem equal_row_cosines_iff_shared_vertex :
    ∀ p q : UnitPhase, FourierFlat (relativePhases p q) →
  ∀ (r s : Row), r ≠ s →
  (pairCosineColumn p q r = pairCosineColumn p q s ↔ ∃ k l, triangleVertex p r s k = triangleVertex q r s l) :=
  shared_vertices_of_cosine_formula (fun p q m => congrFun (cosine_column_eq_relative_phase_norm p q) m)

end QuaternionicMUB.DimensionThree
