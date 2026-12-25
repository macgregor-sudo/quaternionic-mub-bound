/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Bases
public import QutritMutuallyUnbiasedBases

public section
noncomputable section

open scoped Matrix
open AlbertSequential

namespace QuaternionicMUB.DimensionThree

private theorem ofComplex_star (z : ℂ) :
    Quaternion.ofComplex (star z) = star (Quaternion.ofComplex z) := by
  ext <;> simp

private theorem normSq_ofComplex (z : ℂ) :
    Quaternion.normSq (Quaternion.ofComplex z) = Complex.normSq z := by
  simp [Quaternion.normSq_def', Complex.normSq_apply, pow_two]

private theorem map_identity :
    (1 : Matrix (Fin 3) (Fin 3) ℂ).map Quaternion.ofComplex = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

private theorem map_adjoint (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Aᴴ.map Quaternion.ofComplex = (A.map Quaternion.ofComplex)ᴴ :=
  Matrix.conjTranspose_map _ ofComplex_star

/-- The standard basis and the three bases with entries `ω^(a m^2 + b m)/√3`, `a = 0, 1, 2`,
`ω = e^(2πi/3)`, in the complex subfield `ℝ + ℝi` of ℍ.
This is equivalent to the complex member of Chterental and Đoković's family
(arXiv:0708.4051v1, Example 5.5) by permuting the columns, multiplying them on the right by unit
quaternions and exchanging the last two bases; this equivalence is not stated in Lean. -/
def fourierQuartet (k : Fin 4) : Basis := by
  let A := qutritBasisMatrix k
  refine ⟨A.map Quaternion.ofComplex, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩
  · change (A.map Quaternion.ofComplex)ᴴ * A.map Quaternion.ofComplex = 1
    rw [← map_adjoint, ← Matrix.map_mul, qutritBasisMatrix_orthonormal k, map_identity]
  · change A.map Quaternion.ofComplex * (A.map Quaternion.ofComplex)ᴴ = 1
    rw [← map_adjoint, ← Matrix.map_mul, qutritBasisMatrix_complete k, map_identity]

/-- Member 0 of the quartet is the standard basis. -/
theorem fourierQuartet_zero : (fourierQuartet 0).val = 1 := by
  have h : qutritBasisMatrix 0 = 1 := by
    ext m b
    change qutritStandardVector b m = _
    simp [qutritStandardVector, Pi.single_apply, Matrix.one_apply]
  change (qutritBasisMatrix 0).map Quaternion.ofComplex = _
  rw [h, map_identity]

private theorem qutritRoot_sq : qutritRoot ^ 2 = star qutritRoot := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;>
    norm_num [qutritRoot, pow_two, Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

private theorem qutritRoot_cube : qutritRoot ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, qutritRoot_sq]
  simpa [qutritCharacter] using qutritCharacter_unit (1 : Fin 3)

private theorem qutritCharacter_eq_pow (a : Fin 3) :
    qutritCharacter a = qutritRoot ^ a.val := by
  fin_cases a <;> simp [qutritCharacter, ← qutritRoot_sq]

/-- The entry in row `m` and column `b` of member `a + 1` of the quartet is
`ω^(a m^2 + b m)/√3` with `ω = qutritRoot`.
The cube root of unity `ω` is `qutritRoot = -1/2 + (√3/2)i`, and `Quaternion.ofComplex` uses the standard
complex subfield. The indices use their representatives in `{0, 1, 2}`. -/
theorem fourierQuartet_succ_apply (a m b : Fin 3) :
    (fourierQuartet a.succ).val m b =
      Quaternion.ofComplex (qutritRoot ^ (a.val * m.val ^ 2 + b.val * m.val) /
        (Real.sqrt 3 : ℂ)) := by
  change Quaternion.ofComplex
    ((Real.sqrt (1 / 3) : ℂ) * qutritRawFourierVector (qutritCharacter a) b m) = _
  apply congrArg Quaternion.ofComplex
  have hphase : qutritRawFourierVector (qutritCharacter a) b m =
      qutritRoot ^ (a.val * m.val ^ 2 + b.val * m.val) := by
    fin_cases m
    · change 1 = qutritRoot ^ (a.val * (0 : ℕ) ^ 2 + b.val * 0)
      simp
    · change qutritCharacter a * qutritCharacter b =
        qutritRoot ^ (a.val * (1 : ℕ) ^ 2 + b.val * 1)
      simp only [qutritCharacter_eq_pow, one_pow, mul_one, pow_add]
    · change qutritCharacter a * star (qutritCharacter b) =
        qutritRoot ^ (a.val * (2 : ℕ) ^ 2 + b.val * 2)
      rw [qutritCharacter_eq_pow a, qutritCharacter_eq_pow b, star_pow,
        ← qutritRoot_sq, ← pow_mul, ← pow_add,
        pow_eq_pow_mod (a.val + 2 * b.val) qutritRoot_cube,
        pow_eq_pow_mod (a.val * 2 ^ 2 + b.val * 2) qutritRoot_cube]
      congr 1
      norm_num
      omega
  rw [hphase, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Complex.ofReal_div, Complex.ofReal_one, one_div, mul_comm, ← div_eq_mul_inv]

/-- The six pairs of distinct members of the complex quartet are mutually unbiased. -/
theorem fourierQuartet_pairwise_unbiased : Pairwise (fun i j => MutuallyUnbiased (fourierQuartet i) (fourierQuartet j)) := by
  intro i j hij a b
  change Quaternion.normSq
    ((((qutritBasisMatrix i).map Quaternion.ofComplex)ᴴ *
      (qutritBasisMatrix j).map Quaternion.ofComplex) a b) = _
  rw [← map_adjoint, ← Matrix.map_mul, Matrix.map_apply, normSq_ofComplex]
  exact qutritBasisVector_unbiased i j hij a b

/-- The four bases in the complex quartet are distinct. -/
theorem fourierQuartet_injective : Function.Injective fourierQuartet := by
  intro i j heq
  by_contra hij
  have h := fourierQuartet_pairwise_unbiased hij
  change MutuallyUnbiased (fourierQuartet i) (fourierQuartet j) at h
  rw [heq] at h
  have hentry := h 0 0
  have hunit := (Unitary.mem_iff.mp (fourierQuartet j).property).1
  change (fourierQuartet j).valᴴ * (fourierQuartet j).val = 1 at hunit
  change Quaternion.normSq (((fourierQuartet j).valᴴ * (fourierQuartet j).val) 0 0) = _ at hentry
  rw [hunit, Matrix.one_apply_eq] at hentry
  norm_num at hentry

/-- Four distinct pairwise mutually unbiased orthonormal bases of quaternionic dimension three. -/
theorem exists_four_mutually_unbiased_bases :
    ∃ B : Fin 4 → Basis, Function.Injective B ∧ Pairwise (fun i j => MutuallyUnbiased (B i) (B j)) :=
  ⟨fourierQuartet, fourierQuartet_injective, fourierQuartet_pairwise_unbiased⟩

end QuaternionicMUB.DimensionThree
