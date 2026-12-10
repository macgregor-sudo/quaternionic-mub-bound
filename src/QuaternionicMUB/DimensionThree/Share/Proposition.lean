/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Share.FamilyShare
public import QuaternionicMUB.DimensionThree.Share.ComplexQuartet

/-! Proposition 9: `σ(I, F, A(s,t)/√3) = 1 - (2/3) t^2`, and for `t ≠ 0` the
quartet `I`, `F`, `A(s,t)/√3`, `A(-s,-t)/√3` is not equivalent to the complex quartet. -/

@[expose] public section
noncomputable section
open scoped Matrix
namespace QuaternionicMUB.DimensionThree

/-! ### Equivalence of four-member families is an equivalence relation -/

theorem diagonal_mul_permMatrix (e : Fin 3 → Quaternion ℝ) (ρ : Equiv.Perm (Fin 3)) :
    Matrix.diagonal e * ρ.permMatrix (Quaternion ℝ) =
      ρ.permMatrix (Quaternion ℝ) * Matrix.diagonal (fun k => e (ρ.symm k)) := by
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, id, Matrix.diagonal_apply]
  by_cases hij : ρ i = j
  · subst hij; simp
  · have h1 : i ≠ ρ.symm j := fun h => hij (by rw [h, Equiv.apply_symm_apply])
    simp [hij, h1]

theorem isMonomialUnitary_one : IsMonomialUnitary 1 :=
  ⟨1, fun _ => 1, fun _ => by simp, by simp⟩

theorem IsMonomialUnitary.mul {M N : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)}
    (hM : IsMonomialUnitary M) (hN : IsMonomialUnitary N) : IsMonomialUnitary (M * N) := by
  obtain ⟨π, d, hd, rfl⟩ := hM
  obtain ⟨ρ, e, he, rfl⟩ := hN
  refine ⟨ρ * π, fun k => d (ρ.symm k) * e k, fun k => by simp [hd, he], ?_⟩
  rw [Matrix.permMatrix_mul, ← Matrix.diagonal_mul_diagonal,
    Matrix.mul_assoc (π.permMatrix _) (Matrix.diagonal d), ← Matrix.mul_assoc (Matrix.diagonal d),
    diagonal_mul_permMatrix]
  simp only [Matrix.mul_assoc]

theorem IsMonomialUnitary.conjTranspose {M : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)}
    (hM : IsMonomialUnitary M) : IsMonomialUnitary Mᴴ := by
  obtain ⟨π, d, hd, rfl⟩ := hM
  refine ⟨π⁻¹, fun k => star (d (π⁻¹.symm k)), fun k => by simp [hd], ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.conjTranspose_permMatrix,
    diagonal_mul_permMatrix]
  rfl

theorem IsMonomialUnitary.mul_conjTranspose {M : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)}
    (hM : IsMonomialUnitary M) : M * Mᴴ = 1 := by
  obtain ⟨π, d, hd, rfl⟩ := hM
  have hdd : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    rw [Pi.star_apply, Quaternion.self_mul_star, hd]
    rfl
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d), hdd,
    Matrix.one_mul, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

theorem quartetEquivalent_refl (B : Fin 4 → Basis) : QuartetEquivalent B B :=
  ⟨1, 1, fun _ => 1, fun _ => isMonomialUnitary_one, fun i => by simp⟩

theorem QuartetEquivalent.symm {B C : Fin 4 → Basis} (h : QuartetEquivalent B C) :
    QuartetEquivalent C B := by
  obtain ⟨G, σ, M, hM, hC⟩ := h
  refine ⟨star G, σ.symm, fun j => (M (σ.symm j))ᴴ, fun j => (hM _).conjTranspose, fun j => ?_⟩
  have hG : G.valᴴ * G.val = 1 := (Unitary.mem_iff.mp G.property).1
  have hj := hC (σ.symm j)
  rw [Equiv.apply_symm_apply] at hj
  change (B (σ.symm j)).val = G.valᴴ * (C j).val * (M (σ.symm j))ᴴ
  rw [hj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, Matrix.one_mul, Matrix.mul_assoc,
    (hM _).mul_conjTranspose, Matrix.mul_one]

theorem QuartetEquivalent.trans {B C D : Fin 4 → Basis} (h₁ : QuartetEquivalent B C)
    (h₂ : QuartetEquivalent C D) : QuartetEquivalent B D := by
  obtain ⟨G, σ, M, hM, hC⟩ := h₁
  obtain ⟨H, τ, N, hN, hD⟩ := h₂
  refine ⟨H * G, τ * σ, fun i => M i * N (σ i), fun i => (hM i).mul (hN (σ i)), fun i => ?_⟩
  change (D (τ (σ i))).val = H.val * G.val * (B i).val * (M i * N (σ i))
  rw [hD, hC]
  simp only [Matrix.mul_assoc]

/-- Equivalence of four-member families is an equivalence relation. -/
theorem quartetEquivalent_equivalence : Equivalence QuartetEquivalent :=
  ⟨quartetEquivalent_refl, QuartetEquivalent.symm, QuartetEquivalent.trans⟩

/-! ### Proposition 9 -/

/-- Proposition 9, first sentence: `σ(I, F, A(s,t)/√3) = 1 - (2/3) t^2`. -/
theorem oneParameterQuartet_share (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    share (oneParameterQuartet s t h 0) (oneParameterQuartet s t h 1) (oneParameterQuartet s t h 2) = 1 - 2 / 3 * t ^ 2 :=
  share_one_fourier_oneParameterBasis s t h

/-- Proposition 9, second sentence: for `t ≠ 0` the quartet `I`, `F`, `A(s,t)/√3`,
`A(-s,-t)/√3` is not equivalent to the complex quartet, in either order. -/
theorem oneParameterQuartet_not_equivalent (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) (ht : t ≠ 0) :
    ¬ QuartetEquivalent (oneParameterQuartet s t h) fourierQuartet ∧
      ¬ QuartetEquivalent fourierQuartet (oneParameterQuartet s t h) := by
  have hlt : share (oneParameterQuartet s t h 0) (oneParameterQuartet s t h 1) (oneParameterQuartet s t h 2) ≠ 1 := by
    rw [oneParameterQuartet_share]
    intro heq
    have : t ^ 2 = 0 := by linarith
    exact ht (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have hne {σ : Equiv.Perm (Fin 4)} {i j : Fin 4} (hij : i ≠ j) : σ i ≠ σ j :=
    fun e => hij (σ.injective e)
  refine ⟨fun ⟨G, σ, M, hM, hC⟩ => hlt ?_, fun ⟨G, σ, M, hM, hC⟩ => hlt ?_⟩
  · rw [← share_of_quartetEquivalent_data hM hC 0 1 2]
    exact fourierQuartet_share _ _ _ (hne (by decide)) (hne (by decide)) (hne (by decide))
  · have key := share_of_quartetEquivalent_data hM hC (σ.symm 0) (σ.symm 1) (σ.symm 2)
    simp only [Equiv.apply_symm_apply] at key
    rw [key]
    exact fourierQuartet_share _ _ _ (hne (by decide)) (hne (by decide)) (hne (by decide))

/-! ### Non-vacuity -/

/-- The parameter circle contains points with `t ≠ 0`, for example `s = √(1/2)`, `t = 1/2`. -/
theorem exists_oneParameter_t_ne_zero : ∃ s t : ℝ, s ^ 2 + t ^ 2 = 3 / 4 ∧ t ≠ 0 :=
  ⟨Real.sqrt (1 / 2), 1 / 2, by rw [Real.sq_sqrt (by norm_num)]; norm_num, by norm_num⟩

example : ∃ (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4),
    Pairwise (fun i j => MutuallyUnbiased (oneParameterQuartet s t h i) (oneParameterQuartet s t h j)) ∧
      ¬ QuartetEquivalent (oneParameterQuartet s t h) fourierQuartet := by
  obtain ⟨s, t, h, ht⟩ := exists_oneParameter_t_ne_zero
  exact ⟨s, t, h, oneParameterQuartet_pairwise_unbiased s t h, (oneParameterQuartet_not_equivalent s t h ht).1⟩

end QuaternionicMUB.DimensionThree
