/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

public section
noncomputable section

open scoped BigOperators Matrix

namespace QuaternionicMUB.DimensionThree.Examples

private def vec (x y z : ℝ) : EuclideanThreeSpace := WithLp.toLp 2 ![x, y, z]

private theorem inner_vec (a b c d e f : ℝ) :
    inner ℝ (vec a b c) (vec d e f) = a*d + b*e + c*f := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private def columnSign (i : Fin 4) : ℝ := ![1, 1, -1, -1] i

private theorem columnSign_sq (i : Fin 4) : columnSign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [columnSign]

private def diagonalCoordinate : ℝ := Real.sqrt 2 / 2

private theorem diagonalCoordinate_sq : diagonalCoordinate ^ 2 = 1 / 2 := by
  unfold diagonalCoordinate
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- List zero and list two consist of signed copies of the first coordinate vector. List one consists
of the normalized sums of the first coordinate vector and the second coordinate vector with signs. -/
def singularGramRows : Row → Fin 4 → EuclideanThreeSpace :=
  ![fun _ => vec 1 0 0,
    fun i => vec diagonalCoordinate (columnSign i * diagonalCoordinate) 0,
    fun i => vec (columnSign i) 0 0]

private theorem row_zero_inner (i j : Fin 4) :
    inner ℝ (singularGramRows 0 i) (singularGramRows 0 j) = 1 := by
  change inner ℝ (vec 1 0 0) (vec 1 0 0) = 1
  simp only [inner_vec, one_mul, mul_zero, add_zero]

private theorem row_one_inner (i j : Fin 4) :
    inner ℝ (singularGramRows 1 i) (singularGramRows 1 j) =
      (1 + columnSign i * columnSign j) / 2 := by
  change inner ℝ (vec diagonalCoordinate (columnSign i * diagonalCoordinate) 0)
    (vec diagonalCoordinate (columnSign j * diagonalCoordinate) 0) = _
  rw [inner_vec]
  calc
    _ = (1 + columnSign i * columnSign j) * diagonalCoordinate ^ 2 := by ring
    _ = _ := by rw [diagonalCoordinate_sq]; ring

private theorem row_two_inner (i j : Fin 4) :
    inner ℝ (singularGramRows 2 i) (singularGramRows 2 j) = columnSign i * columnSign j := by
  change inner ℝ (vec (columnSign i) 0 0) (vec (columnSign j) 0 0) = _
  simp only [inner_vec, mul_zero, add_zero]

theorem singularGramRows_unit (r : Row) (i : Fin 4) : ‖singularGramRows r i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, one_pow]
  fin_cases r
  · exact row_zero_inner i i
  · change inner ℝ (singularGramRows 1 i) (singularGramRows 1 i) = 1
    rw [row_one_inner, ← pow_two, columnSign_sq]
    norm_num
  · change inner ℝ (singularGramRows 2 i) (singularGramRows 2 i) = 1
    rw [row_two_inner, ← pow_two, columnSign_sq]

theorem singularGramRows_mix :
    Matrix.gram ℝ (singularGramRows 1) =
      (1 / 2 : ℝ) • Matrix.gram ℝ (singularGramRows 0) +
        (1 - 1 / 2 : ℝ) • Matrix.gram ℝ (singularGramRows 2) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul,
    row_zero_inner, row_one_inner, row_two_inner]
  ring

theorem singularGramRows_alignment :
    alignment (singularGramRows 0) (singularGramRows 1) (LinearIsometryEquiv.refl ℝ EuclideanThreeSpace) =
      2 * Real.sqrt 2 := by
  have entry (i : Fin 4) :
      inner ℝ (singularGramRows 0 i) (singularGramRows 1 i) = diagonalCoordinate := by
    change inner ℝ (vec 1 0 0) (vec diagonalCoordinate (columnSign i * diagonalCoordinate) 0) = _
    simp only [inner_vec, one_mul, zero_mul, mul_zero, add_zero]
  change (∑ i : Fin 4, inner ℝ (singularGramRows 0 i) (singularGramRows 1 i)) = _
  simp only [entry, Fin.sum_univ_four, diagonalCoordinate]
  ring

/-- The identity is a proper rotation for which the sum of inner products of the first two lists,
`alignment`, exceeds two. -/
theorem singularGramRows_aligns_proper :
    IsProperRotation (LinearIsometryEquiv.refl ℝ EuclideanThreeSpace) ∧
      2 < alignment (singularGramRows 0) (singularGramRows 1)
        (LinearIsometryEquiv.refl ℝ EuclideanThreeSpace) := by
  constructor
  · exact LinearMap.det_id
  · rw [singularGramRows_alignment]
    have h : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

private theorem rank_outer_self (u : Fin 4 → ℝ) (hu : u 0 = 1) :
    (Matrix.vecMulVec u u).rank = 1 := by
  let pick : Fin 1 → Fin 4 := fun _ => 0
  have hsub : (Matrix.vecMulVec u u).submatrix pick pick = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [pick, Matrix.vecMulVec_apply, hu]
  apply le_antisymm (Matrix.rank_vecMulVec_le u u)
  have h := Matrix.rank_submatrix_le (Matrix.vecMulVec u u) pick pick
  rwa [hsub, Matrix.rank_one, Fintype.card_fin] at h

/-- The Gram matrices for indices zero and two have rank one, and the one for index one, a strict convex
combination of them, has rank two. -/
theorem singularGramRows_ranks :
    (Matrix.gram ℝ (singularGramRows 0)).rank = 1 ∧
    (Matrix.gram ℝ (singularGramRows 1)).rank = 2 ∧
    (Matrix.gram ℝ (singularGramRows 2)).rank = 1 := by
  have hzero : Matrix.gram ℝ (singularGramRows 0) =
      Matrix.vecMulVec (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) := by
    ext i j
    simp only [Matrix.gram_apply, row_zero_inner, Matrix.vecMulVec_apply, one_mul]
  have htwo : Matrix.gram ℝ (singularGramRows 2) = Matrix.vecMulVec columnSign columnSign := by
    ext i j
    simp only [Matrix.gram_apply, row_two_inner, Matrix.vecMulVec_apply]
  refine ⟨hzero ▸ rank_outer_self _ rfl, ?_, htwo ▸ rank_outer_self _ rfl⟩
  let K : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 0, 1, 1]
  have hgram : Matrix.gram ℝ (singularGramRows 1) = K.transpose * K := by
    ext i j
    rw [Matrix.gram_apply, row_one_inner]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, K, columnSign]
  rw [hgram, Matrix.rank_transpose_mul_self]
  let pick : Fin 2 → Fin 4 := ![0, 2]
  have hsub : K.submatrix id pick = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K, pick, Matrix.one_apply]
  apply le_antisymm (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height K)
  have h := Matrix.rank_submatrix_le K id pick
  rwa [hsub, Matrix.rank_one, Fintype.card_fin] at h

end QuaternionicMUB.DimensionThree.Examples
