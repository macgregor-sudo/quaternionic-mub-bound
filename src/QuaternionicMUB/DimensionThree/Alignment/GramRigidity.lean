/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-! Equal Gram matrices in a finite-dimensional real inner product space determine a finite family up to an ambient isometry. -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace Matrix
open Matrix LinearMap
namespace QuaternionicMUB.DimensionThree

/-- Two finite families in the same finite-dimensional real inner product space
with equal Gram matrices are identified by an isometry of the ambient space. -/
theorem exists_isometry_of_gram_eq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X Y : ι → E} (hG : Matrix.gram ℝ X = Matrix.gram ℝ Y) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ i, O (X i) = Y i := by
  classical
  let M := Fintype.linearCombination ℝ X
  let N := Fintype.linearCombination ℝ Y
  have inner_eq (a b : ι → ℝ) : ⟪M a, M b⟫_ℝ = ⟪N a, N b⟫_ℝ := calc
    _ = star a ⬝ᵥ Matrix.gram ℝ X *ᵥ b := (Matrix.star_dotProduct_gram_mulVec X a b).symm
    _ = star a ⬝ᵥ Matrix.gram ℝ Y *ᵥ b := by rw [hG]
    _ = _ := Matrix.star_dotProduct_gram_mulVec Y a b
  have hker : M.ker ≤ N.ker := by
    intro a ha
    change M a = 0 at ha
    change N a = 0
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by simpa [ha] using (inner_eq a a).symm)
  let F : M.range →ₗ[ℝ] E := (M.ker.liftQ N hker).comp M.quotKerEquivRange.symm.toLinearMap
  have factor_apply (a : ι → ℝ) : F ⟨M a, mem_range_self M a⟩ = N a := by
    simp [F, quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have preserves_inner (u v : M.range) : ⟪F u, F v⟫_ℝ = ⟪u, v⟫_ℝ := by
    obtain ⟨_, a, rfl⟩ := u
    obtain ⟨_, b, rfl⟩ := v
    change ⟪F ⟨M a, _⟩, F ⟨M b, _⟩⟫_ℝ = ⟪M a, M b⟫_ℝ
    rw [factor_apply, factor_apply, inner_eq]
  let L := F.isometryOfInner preserves_inner
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  let a : ι → ℝ := Pi.single i 1
  have extend_apply := L.extend_apply ⟨M a, mem_range_self M a⟩
  change L.extend (M a) = F ⟨M a, mem_range_self M a⟩ at extend_apply
  rw [factor_apply] at extend_apply
  simpa [M, N, a] using extend_apply

end QuaternionicMUB.DimensionThree
