/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Matrix LinearMap
namespace QuaternionicMUB.DimensionThree

/-- Column `i` of the matrix `diag(a) S`, as a vector of Euclidean three-space. -/
def gramCoordinate (a : Row → ℝ) (S : Row → Fin 4 → ℝ) (i : Fin 4) : EuclideanThreeSpace :=
  WithLp.toLp 2 (fun k => a k * S k i)

/-- For nonnegative `a`, the Euclidean length of the corresponding row of `diag(a) S`, divided by two. -/
def gramWeight (a : Row → ℝ) (S : Row → Fin 4 → ℝ) (k : Row) : ℝ :=
  a k * (Real.sqrt (∑ i, (S k i)^2) / 2)

private theorem gramWeight_sq (a : Row → ℝ) (S : Row → Fin 4 → ℝ) (k : Row) :
    (gramWeight a S k)^2 = (a k)^2 * (∑ i, (S k i)^2) / 4 := by
  have hs : 0 ≤ ∑ i, (S k i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [gramWeight, mul_pow, div_pow, Real.sq_sqrt hs]
  ring

theorem gramCoordinate_inner (a : Row → ℝ) (S : Row → Fin 4 → ℝ) (i j : Fin 4) :
    ⟪gramCoordinate a S i, gramCoordinate a S j⟫_ℝ =
      ∑ k, (a k)^2 * S k i * S k j := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  change a k * S k j * (a k * S k i) = _
  ring

theorem gramWeight_unit (X : Fin 4 → EuclideanThreeSpace) (a : Row → ℝ) (S : Row → Fin 4 → ℝ)
    (hX : ∀ i, ‖X i‖ = 1)
    (hG : ∀ i j, ⟪X i, X j⟫_ℝ = ∑ k, (a k)^2 * S k i * S k j) :
    ∑ k, (gramWeight a S k)^2 = 1 := by
  have h (i : Fin 4) : ∑ k, (a k)^2 * (S k i)^2 = 1 := by
    have hh := (hG i i).symm
    rw [real_inner_self_eq_norm_sq, hX] at hh
    simpa only [one_pow, pow_two, mul_assoc, one_mul] using hh
  have hsum : (∑ k, (a k)^2 * (∑ i, (S k i)^2)) = 4 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [h]
  simp only [gramWeight_sq, ← Finset.sum_div, hsum]
  norm_num

theorem gramWeight_mix (a b c : Row → ℝ) (S : Row → Fin 4 → ℝ) (t : ℝ)
    (h : ∀ k, (b k)^2 = t * (a k)^2 + (1 - t) * (c k)^2) (k : Row) :
    (gramWeight b S k)^2 = t * (gramWeight a S k)^2 + (1 - t) * (gramWeight c S k)^2 := by
  simp only [gramWeight_sq]
  rw [h]
  ring

private theorem diagonal_apply_coordinate (e : Row → ℝ) (x : EuclideanThreeSpace) (k : Row) :
    ((Matrix.diagonal e).toEuclideanLin x) k = e k * x k := by
  change (Matrix.diagonal e *ᵥ x.ofLp) k = _
  exact Matrix.mulVec_diagonal e _ k

private def signIsometry (e : Row → ℝ) (he : ∀ k, (e k)^2 = 1) :
    EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace := by
  let M := (Matrix.diagonal e).toEuclideanLin
  have involutive : Function.Involutive M := by
    intro x
    ext k
    change (M (M x)) k = x k
    rw [diagonal_apply_coordinate, diagonal_apply_coordinate, ← mul_assoc, ← pow_two, he, one_mul]
  let L : EuclideanThreeSpace ≃ₗ[ℝ] EuclideanThreeSpace :=
    { M with invFun := M, left_inv := involutive, right_inv := involutive }
  refine L.isometryOfInner fun x y => ?_
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  change (M y) k * (M x) k = y k * x k
  rw [diagonal_apply_coordinate, diagonal_apply_coordinate]
  calc
    _ = (e k)^2 * (y k * x k) := by ring
    _ = _ := by rw [he, one_mul]

private theorem signIsometry_apply (e : Row → ℝ) (he : ∀ k, (e k)^2 = 1)
    (x : EuclideanThreeSpace) (k : Row) : (signIsometry e he x) k = e k * x k :=
  diagonal_apply_coordinate e x k

private theorem signIsometry_det (e : Row → ℝ) (he : ∀ k, (e k)^2 = 1) :
    LinearMap.det (signIsometry e he).toLinearEquiv.toLinearMap = ∏ k, e k := by
  change LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal e)) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal]

theorem gram_isometry_det_sq (O : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace) :
    (LinearMap.det O.toLinearEquiv.toLinearMap)^2 = 1 := by
  let b := EuclideanSpace.basisFun Row ℝ
  have h := Matrix.det_of_mem_unitary (O.toMatrix_mem_unitaryGroup b b)
  rw [LinearMap.det_toMatrix] at h
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp h with hd | hd <;> rw [hd] <;> norm_num

private theorem gram_isometry_det_symm (O : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace) :
    LinearMap.det O.symm.toLinearEquiv.toLinearMap = LinearMap.det O.toLinearEquiv.toLinearMap := by
  have hh := O.toLinearEquiv.det_symm_mul_det
  have hd := gram_isometry_det_sq O
  have hne : LinearMap.det O.toLinearEquiv.toLinearMap ≠ 0 := by
    intro hz
    rw [hz] at hd
    norm_num at hd
  apply mul_right_cancel₀ hne
  change LinearMap.det O.toLinearEquiv.symm.toLinearMap * _ = _
  rw [hh, ← pow_two, hd]

/-- Conjugating a diagonal matrix of signs by the two isometries `O` and `P`
produces a proper rotation whose sum of inner products `alignment X Y R` is four times the
signed sum, over `k`, of the products
`gramWeight a S k * gramWeight b S k`. -/
theorem alignment_of_signed_rotation (X Y : Fin 4 → EuclideanThreeSpace)
    (a b : Row → ℝ) (S : Row → Fin 4 → ℝ)
    (O P : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace)
    (hO : ∀ i, O (gramCoordinate a S i) = X i)
    (hP : ∀ i, P (gramCoordinate b S i) = Y i)
    (e : Row → ℝ) (he : ∀ k, (e k)^2 = 1)
    (hpar : (∏ k, e k) = LinearMap.det O.toLinearEquiv.toLinearMap *
      LinearMap.det P.toLinearEquiv.toLinearMap) :
    ∃ R : EuclideanThreeSpace ≃ₗᵢ[ℝ] EuclideanThreeSpace, IsProperRotation R ∧
      alignment X Y R = 4 * ∑ k, e k * gramWeight a S k * gramWeight b S k := by
  let D := signIsometry e he
  let R := (P.symm.trans D).trans O
  let d := LinearMap.det O.toLinearEquiv.toLinearMap
  let f := LinearMap.det P.toLinearEquiv.toLinearMap
  refine ⟨R, ?_, ?_⟩
  · change LinearMap.det (O.toLinearEquiv.toLinearMap.comp
      (D.toLinearEquiv.toLinearMap.comp P.symm.toLinearEquiv.toLinearMap)) = 1
    rw [LinearMap.det_comp, LinearMap.det_comp, gram_isometry_det_symm, signIsometry_det, hpar]
    calc
      _ = d^2 * f^2 := by dsimp [d, f]; ring
      _ = _ := by rw [show d^2 = 1 from gram_isometry_det_sq O,
        show f^2 = 1 from gram_isometry_det_sq P, one_mul]
  · calc
      alignment X Y R = ∑ i, ∑ k, (e k * a k * b k) * (S k i)^2 := by
        unfold alignment
        apply Finset.sum_congr rfl
        intro i _
        rw [← hO i, ← hP i]
        change ⟪O (gramCoordinate a S i), O (D (P.symm (P (gramCoordinate b S i))))⟫_ℝ = _
        rw [P.symm_apply_apply, O.inner_map_map, PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro k _
        change (D (gramCoordinate b S i)) k * gramCoordinate a S i k = _
        rw [signIsometry_apply]
        change (e k * (b k * S k i)) * (a k * S k i) = _
        ring
      _ = ∑ k, ∑ i, (e k * a k * b k) * (S k i)^2 := Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum]
        have hs : 0 ≤ ∑ i, (S k i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sq_sqrt hs]
        unfold gramWeight
        ring

end QuaternionicMUB.DimensionThree
