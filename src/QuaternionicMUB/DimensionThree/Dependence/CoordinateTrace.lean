/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

@[expose] public section
noncomputable section
open scoped Matrix BigOperators
open QuaternionicMUB

namespace QuaternionicMUB.DimensionThree

private theorem sum_three (h : Row → Q) (t r s : Row) (htr : t ≠ r) (hts : t ≠ s)
    (hrs : r ≠ s) : (∑ m, h m) = h t + h r + h s := by
  fin_cases t <;> fin_cases r <;> fin_cases s <;>
    simp_all [Fin.sum_univ_three] <;> abel

private theorem twice_trace (a b c : Q)
    (ha : Quaternion.normSq a = 1/9) (hb : Quaternion.normSq b = 1/9)
    (hc : Quaternion.normSq c = 1/9) (habc : Quaternion.normSq (a+b+c) = 1/3) :
    2 * ((a+b+c)*star a).re = Quaternion.normSq (b-c) := by
  have he : a+b+c = (b+c)+a := by abel
  rw [he] at habc ⊢
  rw [Quaternion.normSq_add] at habc
  rw [add_mul, Quaternion.re_add, ← Quaternion.normSq_def]
  rw [sub_eq_add_neg, Quaternion.normSq_add, Quaternion.normSq_neg, star_neg, mul_neg, Quaternion.re_neg]
  rw [Quaternion.normSq_add] at habc
  linarith

/-- For the two rows `r`, `s` other than `t`, the squared norm of the difference of the
products `conj(v_m) w_m` at `m = r` and `m = s` is twice the real trace of the product of three
rank-one projections: vector `t` of the standard basis `QBasis.coordinate`, vector `b` of `V` (here
`v`) and vector `c` of `W` (here `w`). -/
theorem twice_coordinate_trace_eq_row_overlap_difference :
    ∀ V W : QBasis, IsUnbiasedTriple QBasis.coordinate V W → ∀ (t r s b c : Row),
  t ≠ r → t ≠ s → r ≠ s →
  let h := fun m => star (V.mat m b) * W.mat m c
  2 * traceForm (jordan (QBasis.coordinate.point t) (V.point b)) (W.point c) =
    Quaternion.normSq (h r - h s) := by
  intro V W h t r s b c htr hts hrs
  let v := V.column b
  let w := W.column c
  let f : Row → Q := fun m => star (v m) * w m
  let z := qInner v w
  have hv (i : Row) : Quaternion.normSq (v i) = 1/3 := by
    change Quaternion.normSq (V.mat i b) = _
    simpa only [coordinate_column_inner] using h.1 i b
  have hw (i : Row) : Quaternion.normSq (w i) = 1/3 := by
    change Quaternion.normSq (W.mat i c) = _
    simpa only [coordinate_column_inner] using h.2.1 i c
  have hf (i : Row) : Quaternion.normSq (f i) = 1/9 := by
    simp only [f,map_mul,Quaternion.normSq_star,hv,hw]
    norm_num
  have hsum : z = f t + f r + f s := sum_three f t r s htr hts hrs
  have hnz : Quaternion.normSq z = 1/3 := h.2.2 b c
  have htau := coordinate_tensor_projectors V.column W.column t b c
  change traceForm (jordan (QBasis.coordinate.point t) (V.point b)) (W.point c) - 1/9 =
    (v t * z * star (w t)).re - 1/9 at htau
  have hcyc : (v t * z * star (w t)).re = (z * star (f t)).re := calc
    _ = (v t * (z * star (w t))).re := by rw [mul_assoc]
    _ = ((z * star (w t)) * v t).re := quaternion_re_mul_comm _ _
    _ = _ := by simp [f,mul_assoc]
  rw [hcyc] at htau
  change 2 * traceForm (jordan (QBasis.coordinate.point t) (V.point b)) (W.point c) =
    Quaternion.normSq (f r - f s)
  have halg := twice_trace (f t) (f r) (f s) (hf t) (hf r) (hf s) (hsum ▸ hnz)
  rw [← hsum] at halg
  linarith

end QuaternionicMUB.DimensionThree
