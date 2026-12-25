/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Interference.QuaternionAction

@[expose] public section
noncomputable section
open scoped BigOperators Pointwise
open QuaternionicMUB Submodule
namespace QuaternionicMUB.DimensionThree

/-- Hyperplane reflection with a possibly zero normal. -/
private def hyperplaneReflection (n : EuclideanThreeSpace) : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace :=
  ((ℝ ∙ n)ᗮ).reflection

private theorem hyperplaneReflection_zero : hyperplaneReflection 0 = 1 := by
  apply LinearIsometryEquiv.ext
  intro v
  change ((ℝ ∙ (0 : EuclideanThreeSpace))ᗮ).reflection v = v
  rw [reflection_orthogonal_apply, reflection_singleton_apply]
  simp

private theorem det_isometry_one :
    LinearMap.det (1 : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace).toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.det (1 : EuclideanThreeSpace →ₗ[ℝ] EuclideanThreeSpace) = 1
  exact map_one _

private theorem hyperplaneReflection_det (n : EuclideanThreeSpace) (hn : n ≠ 0) :
    LinearMap.det (hyperplaneReflection n).toLinearEquiv.toLinearMap = -1 := by
  rw [hyperplaneReflection, det_reflection, orthogonal_orthogonal]
  simp [finrank_span_singleton hn]

/-- A single hyperplane reflection acts on imaginary coordinates by quaternion
conjugation multiplied by its determinant. -/
private theorem hyperplaneReflection_lift (n : EuclideanThreeSpace) :
    ∃ q : Q, Quaternion.normSq q = 1 ∧ ∀ v,
      pureQuaternion (hyperplaneReflection n v) =
        LinearMap.det (hyperplaneReflection n).toLinearEquiv.toLinearMap •
          (q * pureQuaternion v * star q) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by simp, fun v => ?_⟩
    rw [hyperplaneReflection_zero]
    simp [det_isometry_one]
  let q := ‖n‖⁻¹ • pureQuaternion n
  have hn0 : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  refine ⟨q, ?_, fun v => ?_⟩
  · dsimp only [q]
    rw [Quaternion.normSq_smul, pureQuaternion_normSq]
    field_simp
  have hconj :
      q * pureQuaternion v * star q =
        ((‖n‖ ^ 2)⁻¹ : ℝ) • (pureQuaternion n * pureQuaternion v * star (pureQuaternion n)) := by
    dsimp only [q]
    simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two, mul_inv_rev]
  rw [hyperplaneReflection_det n hn, neg_one_smul, hconj, pureQuaternion_axial, hyperplaneReflection,
    reflection_orthogonal_apply, reflection_singleton_apply]
  rw [map_neg]
  apply congrArg Neg.neg
  simp only [map_sub, map_nsmul, map_smul, smul_sub, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hn0), one_smul]
  rw [two_nsmul, ← add_smul]
  have hscalar : inner ℝ n v / ‖n‖ ^ 2 + inner ℝ n v / ‖n‖ ^ 2 =
      (‖n‖ ^ 2)⁻¹ * (2 * inner ℝ n v) := by
    rw [div_eq_mul_inv]
    ring
  simp only [RCLike.ofReal_real_eq_id, id_eq, hscalar]

private theorem hyperplaneProduct_lift (ns : List EuclideanThreeSpace) :
    let R := (ns.map hyperplaneReflection).prod
    ∃ q : Q, Quaternion.normSq q = 1 ∧ ∀ v,
      pureQuaternion (R v) = LinearMap.det R.toLinearEquiv.toLinearMap •
        (q * pureQuaternion v * star q) := by
  induction ns with
  | nil =>
    refine ⟨1, by simp, fun v => ?_⟩
    simp [det_isometry_one]
  | cons n ns ih =>
    obtain ⟨p, hp, hpAct⟩ := hyperplaneReflection_lift n
    obtain ⟨q, hq, hqAct⟩ := ih
    let S := (ns.map hyperplaneReflection).prod
    refine ⟨p * q, by simp [map_mul, hp, hq], fun v => ?_⟩
    change pureQuaternion (hyperplaneReflection n (S v)) =
      LinearMap.det ((hyperplaneReflection n).toLinearEquiv.toLinearMap.comp
        S.toLinearEquiv.toLinearMap) • (p * q * pureQuaternion v * star (p * q))
    rw [LinearMap.det_comp, hpAct, hqAct]
    simp only [star_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, S]

/-- By the Cartan–Dieudonné theorem a rotation is a product of hyperplane reflections. Tracking their
determinant signs removes the scalar for proper rotations. -/
theorem exists_unit_quaternion_of_proper_rotation (R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace) (hR : IsProperRotation R) :
    ∃ q : Q, Quaternion.normSq q = 1 ∧
      ∀ v, pureQuaternion (R v) = q * pureQuaternion v * star q := by
  obtain ⟨ns, _, hns⟩ := R.reflections_generate_dim
  obtain ⟨q, hq, hact⟩ := hyperplaneProduct_lift ns
  have hprod : (ns.map hyperplaneReflection).prod = R := hns.symm
  rw [hprod, show LinearMap.det R.toLinearEquiv.toLinearMap = 1 from hR] at hact
  exact ⟨q, hq, by simpa only [one_smul] using hact⟩

/-- The bound on the squared real inner products of a unit quaternion with the triangle vertices gives
the bound of two on the sum of inner products `alignment` under proper rotations. -/
theorem rotation_bound_of_interference_bound (cap : InterferenceBound (Fin 4)) : RotationBound := by
  intro P hP r s hrs R hR
  obtain ⟨q, hq, hact⟩ := exists_unit_quaternion_of_proper_rotation R hR
  have hrot (u : Fin 4) :
      imaginaryCoordinates (q * ((P u).val s * qi * star ((P u).val s)) * star q) =
        R (hopfImage ((P u).val s)) := by
    have hpure : ((P u).val s * qi * star ((P u).val s)).re = 0 := by
      rw [realPart_conjugate_by_unit _ _ ((P u).property s)]
      rfl
    have h := congrArg imaginaryCoordinates (hact (hopfImage ((P u).val s)))
    rw [imaginaryCoordinates_pureQuaternion, hopfImage_eq_imaginaryCoordinates,
      pureQuaternion_imaginaryCoordinates hpure] at h
    exact h.symm
  have h := cap P hP r s hrs q hq
  simp_rw [sum_squared_vertex_overlaps_eq_hopf_alignment _ _ _ _ hq, hrot, ← Finset.mul_sum,
    Finset.sum_add_distrib] at h
  norm_num at h
  unfold alignment
  linarith

end QuaternionicMUB.DimensionThree
