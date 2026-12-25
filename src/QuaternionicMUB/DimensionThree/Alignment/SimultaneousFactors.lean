/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Matrix LinearMap
namespace QuaternionicMUB.DimensionThree

private abbrev Synthesis := (Fin 4 → ℝ) →ₗ[ℝ] EuclideanThreeSpace

private def synth (X : Fin 4 → EuclideanThreeSpace) : Synthesis :=
  Fintype.linearCombination ℝ X

private theorem synth_single (X : Fin 4 → EuclideanThreeSpace) (i : Fin 4) :
    synth X (Pi.single i 1) = X i := by
  simp [synth]

private theorem synth_inner (X : Fin 4 → EuclideanThreeSpace) (a b : Fin 4 → ℝ) :
    ⟪synth X a, synth X b⟫_ℝ = star a ⬝ᵥ Matrix.gram ℝ X *ᵥ b :=
  (Matrix.star_dotProduct_gram_mulVec X a b).symm

private theorem synth_mix (X : Row → Fin 4 → EuclideanThreeSpace) (t : ℝ)
    (hG : Matrix.gram ℝ (X 1) = t • Matrix.gram ℝ (X 0) + (1 - t) • Matrix.gram ℝ (X 2))
    (a b : Fin 4 → ℝ) :
    ⟪synth (X 1) a, synth (X 1) b⟫_ℝ =
      t * ⟪synth (X 0) a, synth (X 0) b⟫_ℝ +
        (1 - t) * ⟪synth (X 2) a, synth (X 2) b⟫_ℝ := by
  simp only [synth_inner]
  rw [hG, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul]
  rfl

private def factorRange (M N : Synthesis) (h : M.ker ≤ N.ker) :
    M.range →ₗ[ℝ] EuclideanThreeSpace :=
  (M.ker.liftQ N h).comp M.quotKerEquivRange.symm.toLinearMap

private theorem factorRange_apply (M N : Synthesis) (h : M.ker ≤ N.ker) (a : Fin 4 → ℝ) :
    factorRange M N h ⟨M a, mem_range_self M a⟩ = N a := by
  simp [factorRange, quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- There is a linear map that sends each vector `X 1 i` to `X 0 i` and satisfies the norm bound below;
it is built to be zero on the orthogonal complement of the span of the `X 1 i`. -/
private theorem exists_endpointFactor (X : Row → Fin 4 → EuclideanThreeSpace) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hG : Matrix.gram ℝ (X 1) = t • Matrix.gram ℝ (X 0) + (1 - t) • Matrix.gram ℝ (X 2)) :
    ∃ F : EuclideanThreeSpace →ₗ[ℝ] EuclideanThreeSpace, (∀ i, F (X 1 i) = X 0 i) ∧ (∀ x, t * ‖F x‖ ^ 2 ≤ ‖x‖ ^ 2) := by
  let M := synth (X 1)
  let N := synth (X 0)
  have hb (a : Fin 4 → ℝ) : t * ‖N a‖ ^ 2 ≤ ‖M a‖ ^ 2 := by
    have h := synth_mix X t hG a a
    simp only [real_inner_self_eq_norm_sq] at h
    change ‖M a‖ ^ 2 = t * ‖N a‖ ^ 2 + _ at h
    rw [h]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))
  have hk : M.ker ≤ N.ker := by
    intro a ha
    rw [mem_ker] at ha ⊢
    have h := hb a
    rw [ha, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  let F := (factorRange M N hk).comp M.range.orthogonalProjectionOnto.toLinearMap
  have hF (a : Fin 4 → ℝ) : F (M a) = N a := by
    change factorRange M N hk (M.range.orthogonalProjectionOnto (M a)) = N a
    rw [show M.range.orthogonalProjectionOnto (M a) = ⟨M a, mem_range_self M a⟩ from
      M.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨M a, mem_range_self M a⟩]
    exact factorRange_apply M N hk a
  refine ⟨F, fun i => ?_, fun x => ?_⟩
  · simpa [M, N, synth_single] using hF (Pi.single i 1)
  · obtain ⟨a, ha⟩ := (M.range.orthogonalProjectionOnto x).property
    have harg : (M.range.orthogonalProjectionOnto x) = ⟨M a, mem_range_self M a⟩ :=
      Subtype.ext ha.symm
    have hFx : F x = N a := by
      change factorRange M N hk (M.range.orthogonalProjectionOnto x) = N a
      rw [harg, factorRange_apply]
    rw [hFx]
    refine (hb a).trans ?_
    rw [ha]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.range.norm_orthogonalProjectionOnto_apply_le x) _

private theorem repr_inner (b : OrthonormalBasis Row ℝ EuclideanThreeSpace) (u v : EuclideanThreeSpace) :
    ⟪u, v⟫_ℝ = ∑ k, b.repr u k * b.repr v k := by
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

/-- The three Gram matrices have the form `Sᵀ D S` with one matrix `S` for all three and `D` diagonal.
The vectors `X 1 i` need not span three-space. -/
theorem exists_simultaneous_gram_factors (X : Row → Fin 4 → EuclideanThreeSpace) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hG : Matrix.gram ℝ (X 1) = t • Matrix.gram ℝ (X 0) + (1 - t) • Matrix.gram ℝ (X 2)) :
    ∃ (a : Row → Row → ℝ) (S : Row → Fin 4 → ℝ),
      (∀ r k, 0 ≤ a r k) ∧
      (∀ k, (a 1 k)^2 = t * (a 0 k)^2 + (1 - t) * (a 2 k)^2) ∧
      ∀ r i j, ⟪X r i, X r j⟫_ℝ = ∑ k, (a r k)^2 * S k i * S k j := by
  obtain ⟨F, hF, hbound⟩ := exists_endpointFactor X t ht ht' hG
  let T := F.adjoint ∘ₗ F
  let hT : T.IsSymmetric := F.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ EuclideanThreeSpace = 3 := by simp
  let b := hT.eigenvectorBasis hn
  let eig := hT.eigenvalues hn
  let βs : Row → ℝ := fun k => (1 - t * eig k) / (1 - t)
  have ht'' : 0 < 1 - t := sub_pos.mpr ht'
  have hβeq (k : Row) : (1 - t) * βs k = 1 - t * eig k := by
    dsimp [βs]
    field_simp
  have hEigNorm (k : Row) : eig k = ‖F (b k)‖ ^ 2 := by
    have he : T (b k) = eig k • b k := hT.apply_eigenvectorBasis hn k
    calc
      eig k = ⟪b k, T (b k)⟫_ℝ := by
        rw [he, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
        ring
      _ = ‖F (b k)‖ ^ 2 := by
        change ⟪b k, F.adjoint (F (b k))⟫_ℝ = _
        rw [F.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hEigNonneg (k : Row) : 0 ≤ eig k := by rw [hEigNorm]; positivity
  have hβnonneg (k : Row) : 0 ≤ βs k := by
    have h := hbound (b k)
    rw [b.norm_eq_one, ← hEigNorm] at h
    exact div_nonneg (sub_nonneg.mpr (by simpa using h)) ht''.le
  let a : Row → Row → ℝ := ![fun k => Real.sqrt (eig k), fun _ => 1, fun k => Real.sqrt (βs k)]
  let S : Row → Fin 4 → ℝ := fun k i => b.repr (X 1 i) k
  have ha0 (k : Row) : (a 0 k)^2 = eig k := Real.sq_sqrt (hEigNonneg k)
  have ha1 (k : Row) : (a 1 k)^2 = 1 := by change (1 : ℝ)^2 = 1; norm_num
  have ha2 (k : Row) : (a 2 k)^2 = βs k := Real.sq_sqrt (hβnonneg k)
  have hrow0 (i j : Fin 4) : ⟪X 0 i, X 0 j⟫_ℝ =
      ∑ k, eig k * S k i * S k j := by
    rw [← hF i, ← hF j, ← F.adjoint_inner_left]
    change ⟪T (X 1 i), X 1 j⟫_ℝ = _
    rw [repr_inner b]
    exact Finset.sum_congr rfl fun k _ => by
      change b.repr (T (X 1 i)) k * _ = _
      rw [hT.eigenvectorBasis_apply_self_apply hn]
      rfl
  have hrow1 (i j : Fin 4) :
      ⟪X 1 i, X 1 j⟫_ℝ = ∑ k, S k i * S k j := repr_inner b _ _
  have hrow2 (i j : Fin 4) : ⟪X 2 i, X 2 j⟫_ℝ =
      ∑ k, βs k * S k i * S k j := by
    have h := congrArg (fun (A : Matrix (Fin 4) (Fin 4) ℝ) => A i j) hG
    change ⟪X 1 i, X 1 j⟫_ℝ =
      t * ⟪X 0 i, X 0 j⟫_ℝ + (1 - t) * ⟪X 2 i, X 2 j⟫_ℝ at h
    have hsum : (1 - t) * (∑ k, βs k * S k i * S k j) =
        (∑ k, S k i * S k j) - t * (∑ k, eig k * S k i * S k j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc (1 - t), ← mul_assoc (1 - t), hβeq]
        ring
    rw [hrow0, hrow1] at h
    apply (mul_left_cancel₀ ht''.ne')
    linarith
  refine ⟨a, S, ?_, fun k => ?_, fun r i j => ?_⟩
  · intro r k
    fin_cases r
    · exact Real.sqrt_nonneg _
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  · rw [ha0, ha1, ha2, hβeq]
    ring
  · fin_cases r
    · change ⟪X 0 i, X 0 j⟫_ℝ = ∑ k, (a 0 k)^2 * S k i * S k j
      simpa only [ha0] using hrow0 i j
    · change ⟪X 1 i, X 1 j⟫_ℝ = ∑ k, (a 1 k)^2 * S k i * S k j
      simpa only [ha1, one_mul] using hrow1 i j
    · change ⟪X 2 i, X 2 j⟫_ℝ = ∑ k, (a 2 k)^2 * S k i * S k j
      simpa only [ha2] using hrow2 i j

end QuaternionicMUB.DimensionThree
