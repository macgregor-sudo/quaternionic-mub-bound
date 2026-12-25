/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Share.Definitions
public import QuaternionicMUB.DimensionThree.Fourier.Quartet

/-! The one-parameter family of quartets of Chterental and Đoković.

For real `s t` with `s^2 + t^2 = 3/4` the quartet with parameters `s`, `t` consists of the standard basis `I`, the
Fourier basis `F` with entries `ω^{mb}/√3`, and `A(s,t)/√3`, `A(-s,-t)/√3`, where `A(s,t)` has
diagonal entries `ζ = -1/2 + s i + t j` and off-diagonal entries `1`
(arXiv:0708.4051v1, Example 5.5 and the sentence before it, p. 27). The Fourier basis is the
member `fourierQuartet 1` of the package's complex quartet. -/

@[expose] public section
noncomputable section
open scoped Matrix
open AlbertSequential
namespace QuaternionicMUB.DimensionThree

/-- The real number `1/√3`. -/
def invRootThree : ℝ := (Real.sqrt 3)⁻¹

theorem invRootThree_sq : invRootThree ^ 2 = 1 / 3 := by
  rw [invRootThree, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]

theorem invRootThree_pow_three : invRootThree ^ 3 = invRootThree / 3 := by
  rw [pow_succ, invRootThree_sq]; ring

theorem invRootThree_pow_four : invRootThree ^ 4 = 1 / 9 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, invRootThree_sq]; norm_num

theorem invRootThree_pow_five : invRootThree ^ 5 = invRootThree / 9 := by
  rw [pow_succ, invRootThree_pow_four]; ring

theorem invRootThree_pow_six : invRootThree ^ 6 = 1 / 27 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, invRootThree_sq]; norm_num

/-- The diagonal entry `ζ = -1/2 + s i + t j`. -/
def oneParameterZeta (s t : ℝ) : Quaternion ℝ := ⟨-1 / 2, s, t, 0⟩

/-- The matrix `A(s,t)`: diagonal entries `ζ` and off-diagonal entries `1`. -/
def oneParameterMatrix (s t : ℝ) : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  fun m c => if m = c then oneParameterZeta s t else 1

theorem oneParameterScaled_conjTranspose_mul (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    (invRootThree • oneParameterMatrix s t)ᴴ * (invRootThree • oneParameterMatrix s t) = 1 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, oneParameterMatrix, oneParameterZeta] <;>
    ext <;> simp <;> ring_nf <;> simp only [invRootThree_sq] <;> ring_nf <;>
    linear_combination (1 / 3 : ℝ) * h

theorem oneParameterScaled_mul_conjTranspose (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    (invRootThree • oneParameterMatrix s t) * (invRootThree • oneParameterMatrix s t)ᴴ = 1 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, oneParameterMatrix, oneParameterZeta] <;>
    ext <;> simp <;> ring_nf <;> simp only [invRootThree_sq] <;> ring_nf <;>
    linear_combination (1 / 3 : ℝ) * h

/-- The basis `A(s,t)/√3` of the quartet, for `s^2 + t^2 = 3/4`. -/
def oneParameterBasis (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) : Basis :=
  ⟨invRootThree • oneParameterMatrix s t,
    Unitary.mem_iff.mpr ⟨oneParameterScaled_conjTranspose_mul s t h, oneParameterScaled_mul_conjTranspose s t h⟩⟩

theorem oneParameterBasis_val (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    (oneParameterBasis s t h).val = (Real.sqrt 3)⁻¹ • oneParameterMatrix s t := rfl

theorem neg_sq_add_neg_sq {s t : ℝ} (h : s ^ 2 + t ^ 2 = 3 / 4) : (-s) ^ 2 + (-t) ^ 2 = 3 / 4 := by
  rw [neg_sq, neg_sq, h]

/-- The quartet `I`, `F`, `A(s,t)/√3`, `A(-s,-t)/√3` of Chterental and Đoković. -/
def oneParameterQuartet (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) : Fin 4 → Basis :=
  ![1, fourierQuartet 1, oneParameterBasis s t h, oneParameterBasis (-s) (-t) (neg_sq_add_neg_sq h)]

/-! ### Explicit entries of the Fourier bases -/

private theorem qutritRoot_sq : qutritRoot ^ 2 = star qutritRoot := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;>
    norm_num [qutritRoot, pow_two, Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

private theorem qutritRoot_pow_three : qutritRoot ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, qutritRoot_sq]
  simpa [qutritCharacter] using qutritCharacter_unit (1 : Fin 3)

private theorem ofComplex_div_sqrt (x y : ℝ) :
    Quaternion.ofComplex (⟨x, y⟩ / (Real.sqrt 3 : ℂ)) =
      ⟨x * invRootThree, y * invRootThree, 0, 0⟩ := by
  rw [Complex.div_ofReal]
  ext <;> simp [invRootThree, div_eq_mul_inv]

/-- The entry `ω^n/√3` written in coordinates, with `ω = -1/2 + (√3/2) i`. -/
def rootPhase (n : ℕ) : Quaternion ℝ :=
  if n % 3 = 0 then ⟨invRootThree, 0, 0, 0⟩
  else if n % 3 = 1 then ⟨-invRootThree / 2, 1 / 2, 0, 0⟩
  else ⟨-invRootThree / 2, -1 / 2, 0, 0⟩

theorem ofComplex_qutritRoot_pow_div (n : ℕ) :
    Quaternion.ofComplex (qutritRoot ^ n / (Real.sqrt 3 : ℂ)) = rootPhase n := by
  have hs : Real.sqrt 3 * invRootThree = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [pow_eq_pow_mod n qutritRoot_pow_three, rootPhase]
  have hk : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  generalize n % 3 = k at *
  interval_cases k
  · rw [pow_zero, show (1 : ℂ) = ⟨1, 0⟩ from rfl, ofComplex_div_sqrt]
    ext <;> simp
  · rw [pow_one, qutritRoot, ofComplex_div_sqrt]
    ext <;> simp <;> linarith [hs]
  · rw [qutritRoot_sq, qutritRoot, Complex.star_def, show (starRingEnd ℂ)
      ⟨-1 / 2, Real.sqrt 3 / 2⟩ = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ from rfl, ofComplex_div_sqrt]
    ext <;> simp <;> linarith [hs]

theorem fourierQuartet_succ_entry (a m b : Fin 3) :
    (fourierQuartet a.succ).val m b = rootPhase (a.val * m.val ^ 2 + b.val * m.val) := by
  rw [fourierQuartet_succ_apply, ofComplex_qutritRoot_pow_div]

/-- Member 1 of the complex quartet is the Fourier basis, `F_{mb} = ω^{mb}/√3`. -/
theorem fourierQuartet_one_apply (m b : Fin 3) :
    (fourierQuartet 1).val m b =
      Quaternion.ofComplex (qutritRoot ^ (m.val * b.val) / (Real.sqrt 3 : ℂ)) := by
  have h := fourierQuartet_succ_apply 0 m b
  simp only [Fin.val_zero, zero_mul, zero_add] at h
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, h, mul_comm]

theorem fourierQuartet_one_entry (m b : Fin 3) :
    (fourierQuartet 1).val m b = rootPhase (b.val * m.val) := by
  have h := fourierQuartet_succ_entry 0 m b
  simpa using h

/-! ### The quartet is pairwise mutually unbiased -/

theorem mutuallyUnbiased_symm {U V : Basis} (h : MutuallyUnbiased U V) : MutuallyUnbiased V U := by
  intro a b
  rw [conjTranspose_mul_apply_swap, Quaternion.normSq_star]
  exact h b a

theorem one_unbiased_fourierOne : MutuallyUnbiased 1 (fourierQuartet 1) := by
  have h := fourierQuartet_pairwise_unbiased (show (0 : Fin 4) ≠ 1 by decide)
  have h0 : fourierQuartet 0 = 1 := Subtype.ext fourierQuartet_zero
  simpa [h0] using h

theorem one_unbiased_oneParameterBasis (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    MutuallyUnbiased 1 (oneParameterBasis s t h) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [oneParameterBasis, oneParameterMatrix, oneParameterZeta, Quaternion.normSq_def'] <;> ring_nf <;>
    simp only [invRootThree_sq] <;> ring_nf <;> linear_combination (1 / 3 : ℝ) * h

theorem fourierOne_unbiased_oneParameterBasis (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    MutuallyUnbiased (fourierQuartet 1) (oneParameterBasis s t h) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fourierQuartet_one_entry, rootPhase, oneParameterBasis,
      oneParameterMatrix, oneParameterZeta, Quaternion.normSq_def'] <;> ring_nf <;>
    simp only [invRootThree_sq, invRootThree_pow_four] <;> ring_nf <;>
    linear_combination (1 / 9 : ℝ) * h

theorem oneParameterBasis_overlap (s t s' t' : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) (h' : s' ^ 2 + t' ^ 2 = 3 / 4) :
    (oneParameterBasis s t h).valᴴ * (oneParameterBasis s' t' h').val =
      (invRootThree ^ 2) • ((oneParameterMatrix s t)ᴴ * oneParameterMatrix s' t') := by
  refine Matrix.ext fun a b => ?_
  change ((invRootThree • oneParameterMatrix s t)ᴴ * (invRootThree • oneParameterMatrix s' t')) a b = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Quaternion.star_smul, smul_mul_smul_comm, pow_two]

theorem oneParameterMatrix_conjTranspose_mul_neg (s t : ℝ) (a b : Fin 3) :
    ((oneParameterMatrix s t)ᴴ * oneParameterMatrix (-s) (-t)) a b =
      if a = b then ⟨9 / 4 - s ^ 2 - t ^ 2, s, t, 0⟩ else ⟨0, -2 * s, -2 * t, 0⟩ := by
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, oneParameterMatrix, oneParameterZeta] <;> ext <;> simp <;> ring

theorem oneParameterBasis_unbiased_neg (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    MutuallyUnbiased (oneParameterBasis s t h) (oneParameterBasis (-s) (-t) (neg_sq_add_neg_sq h)) := by
  intro a b
  rw [oneParameterBasis_overlap, Matrix.smul_apply, Quaternion.normSq_smul, oneParameterMatrix_conjTranspose_mul_neg,
    ← pow_mul, show 2 * 2 = 4 by rfl, invRootThree_pow_four]
  split_ifs <;> simp only [Quaternion.normSq_def'] <;> ring_nf
  · linear_combination ((4 * s ^ 2 + 4 * t ^ 2 - 11) / 36) * h
  · linear_combination (4 / 9 : ℝ) * h

/-- The four bases of the quartet are pairwise mutually unbiased. -/
theorem oneParameterQuartet_pairwise_unbiased (s t : ℝ) (h : s ^ 2 + t ^ 2 = 3 / 4) :
    Pairwise fun i j => MutuallyUnbiased (oneParameterQuartet s t h i) (oneParameterQuartet s t h j) := by
  have h' := neg_sq_add_neg_sq h
  have h01 := one_unbiased_fourierOne
  have h02 := one_unbiased_oneParameterBasis s t h
  have h03 := one_unbiased_oneParameterBasis (-s) (-t) h'
  have h12 := fourierOne_unbiased_oneParameterBasis s t h
  have h13 := fourierOne_unbiased_oneParameterBasis (-s) (-t) h'
  have h23 := oneParameterBasis_unbiased_neg s t h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [oneParameterQuartet] at hij ⊢ <;>
    first
    | assumption
    | exact mutuallyUnbiased_symm (by assumption)

end QuaternionicMUB.DimensionThree
