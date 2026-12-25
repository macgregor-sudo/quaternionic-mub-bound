/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Bases
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The invariant `σ` of three bases, written `share` in Lean, and the equivalence of families of
four.

For three bases with columns `u_a`, `v_b`, `w_c`, `σ` is six times the sum of the squares of
the 27 numbers `re ((u_a^* v_b) (v_b^* w_c) (w_c^* u_a)) - 1/9`; for pairwise unbiased bases it is
162 times the variance of the 27 real parts. Equivalence of families is the
notion of Chterental and Đoković (arXiv:0708.4051v1, §5, p. 21): a common unitary change of
coordinates, rephasing (right multiplication by unit quaternions) and reordering the vectors of each basis, and relabelling the bases. -/

@[expose] public section
noncomputable section
open scoped Matrix
namespace QuaternionicMUB.DimensionThree

/-- The invariant `σ` of three bases: six times the sum over `a b c` of
`(re ((UᴴV)_{ab} (VᴴW)_{bc} (WᴴU)_{ca}) - 1/9)^2`. -/
def share (U V W : Basis) : ℝ :=
  6 * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    (((U.valᴴ * V.val) a b * (V.valᴴ * W.val) b c * (W.valᴴ * U.val) c a).re - 1 / 9) ^ 2

/-- A monomial unitary: a permutation matrix times a diagonal matrix of unit quaternions.
Multiplying a basis matrix on the right by it reorders and rephases the basis vectors. -/
def IsMonomialUnitary (M : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)) : Prop :=
  ∃ (π : Equiv.Perm (Fin 3)) (d : Fin 3 → Quaternion ℝ),
    (∀ k, Quaternion.normSq (d k) = 1) ∧ M = π.permMatrix (Quaternion ℝ) * Matrix.diagonal d

/-- Two families of four are equivalent when a common unitary `G`, a relabelling of the bases (the
permutation `σ`, not the invariant) and a reordering and rephasing `M i` of the vectors of each basis carry one to the other:
`C (σ i) = G * B i * M i`. -/
def QuartetEquivalent (B C : Fin 4 → Basis) : Prop :=
  ∃ (G : Basis) (σ : Equiv.Perm (Fin 4)) (M : Fin 4 → Matrix (Fin 3) (Fin 3) (Quaternion ℝ)),
    (∀ i, IsMonomialUnitary (M i)) ∧ ∀ i, (C (σ i)).val = G.val * (B i).val * M i

/-! ### Elementary quaternion facts -/

theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

theorem quaternion_re_star_mul_mul (q w : Quaternion ℝ) :
    (star q * w * q).re = Quaternion.normSq q * w.re := by
  rw [mul_assoc, quaternion_re_mul_comm, mul_assoc, Quaternion.self_mul_star]
  simp [mul_comm]

theorem conjTranspose_mul_apply_swap (A B : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)) (a b : Fin 3) :
    (Aᴴ * B) a b = star ((Bᴴ * A) b a) := by
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-! ### Invariance of `σ` -/

theorem sum_three_rotate (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, ∑ c, f c a b = ∑ a, ∑ b, ∑ c, f a b c := by
  simp only [Fin.sum_univ_three]
  ring

theorem sum_three_swap (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, ∑ c, f b a c = ∑ a, ∑ b, ∑ c, f a b c := by
  simp only [Fin.sum_univ_three]
  ring

/-- `σ` is unchanged by a cyclic permutation of its arguments. -/
theorem share_rotate (U V W : Basis) : share V W U = share U V W := by
  have hterm (a b c : Fin 3) :
      ((V.valᴴ * W.val) a b * (W.valᴴ * U.val) b c * (U.valᴴ * V.val) c a).re =
        ((U.valᴴ * V.val) c a * (V.valᴴ * W.val) a b * (W.valᴴ * U.val) b c).re := by
    rw [quaternion_re_mul_comm, ← mul_assoc]
  unfold share
  simp only [hterm]
  rw [sum_three_rotate (fun a b c =>
    (((U.valᴴ * V.val) a b * (V.valᴴ * W.val) b c * (W.valᴴ * U.val) c a).re - 1 / 9) ^ 2)]

/-- `σ` is unchanged by exchanging its first two arguments. -/
theorem share_swap (U V W : Basis) : share V U W = share U V W := by
  have hterm (a b c : Fin 3) :
      ((V.valᴴ * U.val) a b * (U.valᴴ * W.val) b c * (W.valᴴ * V.val) c a).re =
        ((U.valᴴ * V.val) b a * (V.valᴴ * W.val) a c * (W.valᴴ * U.val) c b).re := by
    rw [conjTranspose_mul_apply_swap V.val U.val, conjTranspose_mul_apply_swap U.val W.val,
      conjTranspose_mul_apply_swap W.val V.val, ← star_mul, ← star_mul, Quaternion.re_star,
      quaternion_re_mul_comm, mul_assoc]
    exact quaternion_re_mul_comm _ _
  unfold share
  simp only [hterm]
  rw [sum_three_swap (fun a b c =>
    (((U.valᴴ * V.val) a b * (V.valᴴ * W.val) b c * (W.valᴴ * U.val) c a).re - 1 / 9) ^ 2)]

/-- `σ` is unchanged by every permutation of its three arguments. -/
theorem share_perm (T : Fin 3 → Basis) (π : Equiv.Perm (Fin 3)) :
    share (T (π 0)) (T (π 1)) (T (π 2)) = share (T 0) (T 1) (T 2) := by
  have h01 : π 0 ≠ π 1 := fun h => by simpa using π.injective h
  have h02 : π 0 ≠ π 2 := fun h => by simpa using π.injective h
  have h12 : π 1 ≠ π 2 := fun h => by simpa using π.injective h
  generalize π 0 = i at *
  generalize π 1 = j at *
  generalize π 2 = k at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h01 h02 h12 ⊢
  all_goals first
    | with_reducible exact share_swap _ _ _
    | with_reducible exact share_rotate _ _ _
    | with_reducible exact (share_rotate _ _ _).symm
    | (rw [share_swap]; with_reducible exact share_rotate _ _ _)
    | (rw [share_swap]; with_reducible exact (share_rotate _ _ _).symm)

/-- `σ` is unchanged by a common unitary change of coordinates. -/
theorem share_unitary_left (G U V W : Basis) : share (G * U) (G * V) (G * W) = share U V W := by
  have key (X Y : Basis) : (G * X).valᴴ * (G * Y).val = X.valᴴ * Y.val := by
    have hG : G.valᴴ * G.val = 1 := (Unitary.mem_iff.mp G.property).1
    change (G.val * X.val)ᴴ * (G.val * Y.val) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G.valᴴ, hG,
      Matrix.one_mul]
  simp only [share, key]

theorem mul_monomial_apply (X : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)) (π : Equiv.Perm (Fin 3))
    (d : Fin 3 → Quaternion ℝ) (m a : Fin 3) :
    (X * (π.permMatrix (Quaternion ℝ) * Matrix.diagonal d)) m a = X m (π.symm a) * d a := by
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id]

theorem monomial_overlap_apply {U U' V V' : Basis} {π ρ : Equiv.Perm (Fin 3)}
    {d e : Fin 3 → Quaternion ℝ}
    (hU : U'.val = U.val * (π.permMatrix (Quaternion ℝ) * Matrix.diagonal d))
    (hV : V'.val = V.val * (ρ.permMatrix (Quaternion ℝ) * Matrix.diagonal e)) (a b : Fin 3) :
    (U'.valᴴ * V'.val) a b = star (d a) * (U.valᴴ * V.val) (π.symm a) (ρ.symm b) * e b := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hU, hV, mul_monomial_apply, star_mul, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]

/-- `σ` is unchanged by reordering and rephasing the vectors of each basis. -/
theorem share_monomial {U V W U' V' W' : Basis} {M₁ M₂ M₃ : Matrix (Fin 3) (Fin 3) (Quaternion ℝ)}
    (h₁ : IsMonomialUnitary M₁) (h₂ : IsMonomialUnitary M₂) (h₃ : IsMonomialUnitary M₃)
    (hU : U'.val = U.val * M₁) (hV : V'.val = V.val * M₂) (hW : W'.val = W.val * M₃) :
    share U' V' W' = share U V W := by
  obtain ⟨π₁, d₁, hd₁, rfl⟩ := h₁
  obtain ⟨π₂, d₂, hd₂, rfl⟩ := h₂
  obtain ⟨π₃, d₃, hd₃, rfl⟩ := h₃
  have hterm (a b c : Fin 3) :
      ((U'.valᴴ * V'.val) a b * (V'.valᴴ * W'.val) b c * (W'.valᴴ * U'.val) c a).re =
        ((U.valᴴ * V.val) (π₁.symm a) (π₂.symm b) * (V.valᴴ * W.val) (π₂.symm b) (π₃.symm c) *
          (W.valᴴ * U.val) (π₃.symm c) (π₁.symm a)).re := by
    rw [monomial_overlap_apply hU hV, monomial_overlap_apply hV hW, monomial_overlap_apply hW hU]
    set X := (U.valᴴ * V.val) (π₁.symm a) (π₂.symm b)
    set Y := (V.valᴴ * W.val) (π₂.symm b) (π₃.symm c)
    set Z := (W.valᴴ * U.val) (π₃.symm c) (π₁.symm a)
    have e₂ : d₂ b * star (d₂ b) = 1 := by
      rw [Quaternion.self_mul_star, hd₂]; rfl
    have e₃ : d₃ c * star (d₃ c) = 1 := by
      rw [Quaternion.self_mul_star, hd₃]; rfl
    calc ((star (d₁ a) * X * d₂ b) * (star (d₂ b) * Y * d₃ c) * (star (d₃ c) * Z * d₁ a)).re
        = (star (d₁ a) * (X * (d₂ b * star (d₂ b)) * Y * (d₃ c * star (d₃ c)) * Z) * d₁ a).re := by
          simp only [mul_assoc]
      _ = _ := by rw [e₂, e₃, mul_one, mul_one, quaternion_re_star_mul_mul, hd₁, one_mul]
  unfold share
  simp only [hterm]
  congr 1
  rw [← Equiv.sum_comp π₁]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp π₂]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp π₃]
  simp

/-- Equivalent families have equal values of `σ` on corresponding triples. -/
theorem share_of_quartetEquivalent_data {B C : Fin 4 → Basis} {G : Basis} {σ : Equiv.Perm (Fin 4)}
    {M : Fin 4 → Matrix (Fin 3) (Fin 3) (Quaternion ℝ)} (hM : ∀ i, IsMonomialUnitary (M i))
    (hC : ∀ i, (C (σ i)).val = G.val * (B i).val * M i) (i j k : Fin 4) :
    share (C (σ i)) (C (σ j)) (C (σ k)) = share (B i) (B j) (B k) := by
  rw [← share_unitary_left G (B i) (B j) (B k)]
  exact share_monomial (hM i) (hM j) (hM k) (hC i) (hC j) (hC k)

end QuaternionicMUB.DimensionThree
