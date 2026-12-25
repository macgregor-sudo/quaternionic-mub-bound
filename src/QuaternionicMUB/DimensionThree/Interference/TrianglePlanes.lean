/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Interference.QuaternionAction

@[expose] public section
noncomputable section
open QuaternionicMUB
namespace QuaternionicMUB.DimensionThree

/-- The complex subfield `ℝ + ℝi` of ℍ: the quaternions with zero j and k coordinates. -/
def phaseComplexSlice : Submodule ℝ Q :=
  Quaternion.ofComplex.toLinearMap.range

private theorem phaseComplexSlice_projection (x : Q) :
    phaseComplexSlice.starProjection x = (1 / 2 : ℝ) • (x - qi * x * qi) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨⟨x.re, x.imI⟩, ?_⟩
    change ((⟨x.re, x.imI⟩ : ℂ) : Q) = _
    ext <;> simp [qi] <;> ring
  · rintro _ ⟨z, rfl⟩
    change inner ℝ (x - (1 / 2 : ℝ) • (x - qi * x * qi)) (z : Q) = 0
    rw [Quaternion.inner_def]
    simp [qi]
    ring

/-- Two-sided multiplication by unit quaternions is a real linear isometric equivalence. -/
def twoSidedPhaseIsometry (p q : Q) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) : Q ≃ₗᵢ[ℝ] Q where
  toFun := fun x => p * x * star q
  invFun := fun x => star p * x * q
  left_inv x := by
    change star p * (p * x * star q) * q = x
    calc
      _ = (star p * p) * x * (star q * q) := by simp only [mul_assoc]
      _ = x := by rw [conjugate_mul_unit _ hp, conjugate_mul_unit _ hq, one_mul, mul_one]
  right_inv x := by
    change p * (star p * x * q) * star q = x
    calc
      _ = (p * star p) * x * (q * star q) := by simp only [mul_assoc]
      _ = x := by rw [unit_mul_conjugate _ hp, unit_mul_conjugate _ hq, one_mul, mul_one]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by simp
  norm_map' x := by
    have hnorm (z : Q) (hz : Quaternion.normSq z = 1) : ‖z‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hz, Real.sqrt_one]
    change ‖p * x * star q‖ = ‖x‖
    simp only [norm_mul, Quaternion.norm_star, hnorm p hp, hnorm q hq, one_mul, mul_one]

/-- The two-dimensional real subspace `p ℂ (star q)`, the image of the complex subfield under
`x ↦ p * x * star q` for two unit quaternions. -/
def phasePlane (p q : Q) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) : Submodule ℝ Q :=
  Submodule.map (twoSidedPhaseIsometry p q hp hq).toLinearEquiv.toLinearMap phaseComplexSlice

/-- The orthogonal projection onto `p ℂ (star q)` sends `x` to `(x - (p i (star p)) x (q i (star q))) / 2`,
for unit quaternions `p` and `q`. -/
theorem projection_onto_triangle_plane (p q x : Q) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) :
    (phasePlane p q hp hq).starProjection x =
      (1 / 2 : ℝ) • (x - (p * qi * star p) * x * (q * qi * star q)) := by
  rw [phasePlane, Submodule.starProjection_map_apply, phaseComplexSlice_projection]
  change p * ((1 / 2 : ℝ) • (star p * x * q - qi * (star p * x * q) * qi)) * star q = _
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have hcancel : p * (star p * x * q) * star q = x :=
    (twoSidedPhaseIsometry p q hp hq).apply_symm_apply x
  rw [hcancel]
  simp only [mul_assoc]

end QuaternionicMUB.DimensionThree
