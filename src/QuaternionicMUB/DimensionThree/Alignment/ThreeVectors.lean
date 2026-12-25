/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.Fourier.PhaseGeometry

/-! Signed sums of coordinate products for three nonnegative unit vectors in three dimensions, where
each squared coordinate of one is the same strict convex combination of those of the other two. -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace QuaternionicMUB.DimensionThree

private def score (v z : Row → ℝ) : ℝ := ∑ i, v i * z i

private theorem score_comm (v z : Row → ℝ) : score v z = score z v := by
  unfold score
  simp_rw [mul_comm]

private theorem compare_squares {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (ht' : t < 1) (h : b^2 = t*a^2 + (1-t)*c^2) (hac : a ≤ c) :
    a ≤ b ∧ b ≤ c ∧ (a < c → a < b ∧ b < c) := by
  have hd : 0 ≤ c^2-a^2 := sub_nonneg.mpr ((sq_le_sq₀ ha hc).mpr hac)
  refine ⟨(sq_le_sq₀ ha hb).mp ?_, (sq_le_sq₀ hb hc).mp ?_, ?_⟩
  · nlinarith only [h, mul_nonneg (by linarith : 0 ≤ 1-t) hd]
  · nlinarith only [h, mul_nonneg ht.le hd]
  · intro hac'
    have hpos : 0 < c^2-a^2 := sub_pos.mpr ((sq_lt_sq₀ ha hc).mpr hac')
    constructor
    · apply (sq_lt_sq₀ ha hb).mp
      nlinarith only [h, mul_pos (by linarith : 0 < 1-t) hpos]
    · apply (sq_lt_sq₀ hb hc).mp
      nlinarith only [h, mul_pos ht hpos]

private theorem unit_not_dominate (p q : Row → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hnp : ∑ i, p i ^ 2 = 1) (hnq : ∑ i, q i ^ 2 = 1) (k : Row) (hk : q k < p k) :
    ∃ j, p j < q j := by
  by_contra! hall
  have hh : (∑ i, q i ^ 2) < ∑ i, p i ^ 2 := Finset.sum_lt_sum
    (fun i _ => (sq_le_sq₀ (hq i) (hp i)).mpr (hall i))
    ⟨k, mem_univ _, (sq_lt_sq₀ (hq k) (hp k)).mpr hk⟩
  linarith

/-- When `p` exceeds `q` at only one coordinate `k`, the relation between the squares and the two given bounds
force all three inner products above one half. -/
private theorem pivot_scores (p w q : Row → ℝ) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hnp : ∑ i, p i ^ 2 = 1) (hnw : ∑ i, w i ^ 2 = 1) (hnq : ∑ i, q i ^ 2 = 1)
    (hm : ∀ i, w i ^ 2 = t * p i ^ 2 + (1-t) * q i ^ 2)
    (k : Row) (hk : q k < p k) (hrest : ∀ i, i ≠ k → p i ≤ q i)
    (hab : p k * w k ≤ 1/2) (hqw : score q w - 2 * (q k * w k) ≤ 1/2) :
    1/2 < score p q ∧ 1/2 < score p w ∧ 1/2 < score q w := by
  have hrev : w k ^ 2 = (1-t) * q k ^ 2 + (1-(1-t)) * p k ^ 2 := by rw [hm]; ring
  obtain ⟨_, _, hbet⟩ := compare_squares (hq k) (hw k) (hp k)
    (by linarith : 0 < 1-t) (by linarith : 1-t < 1) hrev hk.le
  obtain ⟨hcb, hba⟩ := hbet hk
  have hbpos := lt_of_le_of_lt (hq k) hcb
  have hapos := hbpos.trans hba
  let S := (Finset.univ : Finset Row).erase k
  have other (i : Row) (hi : i ∈ S) : p i ≤ w i ∧ w i ≤ q i ∧
      (p i < q i → p i < w i ∧ w i < q i) :=
    compare_squares (hp i) (hw i) (hq i) ht ht' (hm i) (hrest i (mem_erase.mp hi).1)
  obtain ⟨j,hj⟩ := unit_not_dominate p q hp hq hnp hnq k hk
  have hjk : j ≠ k := by intro he; subst j; linarith
  have hjS : j ∈ S := mem_erase.mpr ⟨hjk, mem_univ _⟩
  have hstrict := (other j hjS).2.2 hj
  have hsum : (∑ i ∈ S, w i ^ 2) < ∑ i ∈ S, q i * w i := by
    apply Finset.sum_lt_sum
    · intro i hi
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (other i hi).2.1 (hw i)
    · exact ⟨j, hjS, by simpa only [pow_two] using
          mul_lt_mul_of_pos_right hstrict.2 ((hp j).trans_lt hstrict.1)⟩
  have splitSum (f : Row → ℝ) : (∑ i ∈ S, f i) + f k = ∑ i, f i :=
    Finset.sum_erase_add _ _ (mem_univ k)
  have hww := splitSum (fun i => w i ^ 2)
  rw [hnw] at hww
  have hqw' : 1 - w k ^ 2 + q k * w k < score q w := by
    unfold score
    linarith [splitSum (fun i => q i * w i)]
  have hsumPos : p k < w k + q k := by
    by_contra! hneg
    nlinarith only [hqw', hqw, hab, mul_nonneg hbpos.le (sub_nonneg.mpr hneg)]
  have hgain : 1-p k*w k < 1-p k^2+p k*q k := by
    nlinarith only [mul_pos hapos (sub_pos.mpr hsumPos)]
  have lower (v : Row → ℝ) (h : ∀ i ∈ S, p i ≤ v i) :
      1 - p k^2 + p k * v k ≤ score p v := by
    have hoff : (∑ i ∈ S, p i ^ 2) ≤ ∑ i ∈ S, p i * v i :=
      Finset.sum_le_sum fun i hi => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_left (h i hi) (hp i)
    have hpp := splitSum (fun i => p i^2)
    rw [hnp] at hpp
    unfold score
    linarith [splitSum (fun i => p i * v i)]
  have hpq := lower q (fun i hi => (other i hi).1.trans (other i hi).2.1)
  have hpw := lower w (fun i hi => (other i hi).1)
  exact ⟨by linarith, by nlinarith only [hab,hgain,hpw,mul_nonneg hapos.le (sub_nonneg.mpr hcb.le)],
    by nlinarith only [hqw',hab,mul_nonneg hbpos.le (sub_nonneg.mpr hba.le),mul_nonneg (hq k) (hw k)]⟩

private theorem unit_pivot (p q : Row → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hnp : ∑ i, p i ^ 2 = 1) (hnq : ∑ i, q i ^ 2 = 1) (hne : p ≠ q) :
    (∃ k, q k < p k ∧ ∀ i, i ≠ k → p i ≤ q i) ∨
    (∃ k, p k < q k ∧ ∀ i, i ≠ k → q i ≤ p i) := by
  have large : ∃ k, q k < p k := by
    by_contra! h
    have h' : ∀ k, q k ≤ p k := by
      intro k
      by_contra! hk
      obtain ⟨j,hj⟩ := unit_not_dominate q p hq hp hnq hnp k hk
      exact (h j).not_gt hj
    exact hne (funext fun i => (h i).antisymm (h' i))
  obtain ⟨k,hk⟩ := large
  by_cases hu : ∀ i, i ≠ k → p i ≤ q i
  · exact Or.inl ⟨k,hk,hu⟩
  push Not at hu
  obtain ⟨l,hlk,hl⟩ := hu
  obtain ⟨j,hj⟩ := unit_not_dominate p q hp hq hnp hnq k hk
  have hjk : j ≠ k := by rintro rfl; linarith
  have hjl : j ≠ l := by rintro rfl; linarith
  have exhaust : ∀ a b c : Row, a ≠ b → c ≠ a → c ≠ b →
      ∀ i : Row, i = a ∨ i = b ∨ i = c := by decide
  right
  refine ⟨j,hj,fun i hij => ?_⟩
  rcases exhaust k l j hlk.symm hjk hjl i with h|h|h
  · simpa [h] using hk.le
  · simpa [h] using hl.le
  · contradiction

theorem signed_alignment_bounds_incompatible (x : Row → Row → ℝ) (d : Row → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hx : ∀ r k, 0 ≤ x r k)
    (hn : ∀ r, ∑ k, (x r k)^2 = 1)
    (hm : ∀ k, (x 1 k)^2 = t*(x 0 k)^2 + (1-t)*(x 2 k)^2)
    (hd : ∀ r, (d r)^2 = 1)
    (hcap : ∀ r s : Row, r ≠ s → ∀ e : Row → ℝ, (∀ k, (e k)^2 = 1) →
      (∏ k, e k) = d r * d s → (∑ k, e k * x r k * x s k) ≤ 1/2) : False := by
  have sign (r : Row) : d r = 1 ∨ d r = -1 := by
    have : (d r-1)*(d r+1) = 0 := by nlinarith only [hd r]
    rcases mul_eq_zero.mp this with h|h
    · left; linarith
    · right; linarith
  have plus (r s : Row) (hrs : r ≠ s) (h : d r*d s=1) : score (x r) (x s) ≤ 1/2 := by
    simpa [score] using hcap r s hrs (fun _ => 1) (by simp) (by simp [h])
  have deficit (r s : Row) (hrs : r ≠ s) (k : Row) :
      score (x r) (x s) - 2*(x r k*x s k) ≤ 1/2 := by
    by_cases h : d r*d s = 1
    · nlinarith only [plus r s hrs h, mul_nonneg (hx r k) (hx s k)]
    have hneg : d r*d s = -1 := by
      have hs : (d r * d s)^2 = 1 := by rw [mul_pow, hd, hd, one_mul]
      have hz : (d r*d s-1)*(d r*d s+1) = 0 := by nlinarith only [hs]
      rcases mul_eq_zero.mp hz with he|he
      · exact (h (by linarith only [he])).elim
      · linarith only [he]
    let e (i : Row) : ℝ := if i=k then -1 else 1
    have hsquare (i : Row) : (e i)^2 = 1 := by by_cases h : i=k <;> simp [e,h]
    have hprod : ∏ i, e i = d r*d s := by rw [hneg]; simp [e]
    have H := hcap r s hrs e hsquare hprod
    have he : (∑ i, e i * x r i * x s i) = score (x r) (x s) - 2*(x r k*x s k) := by
      fin_cases k <;> simp [e,score,Fin.sum_univ_three] <;> ring
    rwa [he] at H
  have coordinate (r s : Row) (hrs : r ≠ s) (k : Row) : x r k * x s k ≤ 1/2 := by
    have h0 := deficit r s hrs 0
    have h1 := deficit r s hrs 1
    have h2 := deficit r s hrs 2
    simp only [score,Fin.sum_univ_three] at h0 h1 h2
    have parts : ∀ j : Row, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases parts k with rfl|rfl|rfl <;> linarith only [h0,h1,h2]
  have onePlus : d 0*d 1=1 ∨ d 0*d 2=1 ∨ d 2*d 1=1 := by
    rcases sign 0 with h0|h0 <;> rcases sign 1 with h1|h1 <;> rcases sign 2 with h2|h2 <;>
      norm_num [h0,h1,h2]
  suffices H : 1/2 < score (x 0) (x 2) ∧ 1/2 < score (x 0) (x 1) ∧
      1/2 < score (x 2) (x 1) by
    rcases onePlus with h|h|h
    · exact (plus 0 1 (by decide) h).not_gt H.2.1
    · exact (plus 0 2 (by decide) h).not_gt H.1
    · exact (plus 2 1 (by decide) h).not_gt H.2.2
  by_cases heq : x 0 = x 2
  · have hm' : x 1 = x 2 := funext fun k => by
      have h := hm k
      rw [heq] at h
      exact le_antisymm ((sq_le_sq₀ (hx 1 k) (hx 2 k)).mp (by nlinarith only [h]))
        ((sq_le_sq₀ (hx 2 k) (hx 1 k)).mp (by nlinarith only [h]))
    simp only [heq,hm',score,← pow_two, hn]
    norm_num
  rcases unit_pivot (x 0) (x 2) (hx 0) (hx 2) (hn 0) (hn 2) heq with ⟨k,hk,ho⟩|⟨k,hk,ho⟩
  · exact pivot_scores _ _ _ t ht ht' (hx 0) (hx 1) (hx 2) (hn 0) (hn 1) (hn 2)
      hm k hk ho (coordinate 0 1 (by decide) k) (deficit 2 1 (by decide) k)
  · have hm' (k : Row) : x 1 k ^ 2 = (1-t)*x 2 k^2 + (1-(1-t))*x 0 k^2 := by
      rw [hm]; ring
    obtain ⟨h₁,h₂,h₃⟩ := pivot_scores _ _ _ (1-t) (by linarith) (by linarith)
      (hx 2) (hx 1) (hx 0) (hn 2) (hn 1) (hn 0) hm' k hk ho
      (coordinate 2 1 (by decide) k) (deficit 0 1 (by decide) k)
    exact ⟨(score_comm (x 2) (x 0)) ▸ h₁,h₃,h₂⟩

/-- For any three signs `d`, some pair `r`, `s` and some signs with product
`d r * d s` give a signed sum `∑ k, signs k * x r k * x s k` above one half. -/
theorem exists_signed_alignment_above_half (x : Row → Row → ℝ) (d : Row → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hx : ∀ r k, 0 ≤ x r k)
    (hn : ∀ r, ∑ k, (x r k)^2 = 1)
    (hm : ∀ k, (x 1 k)^2 = t*(x 0 k)^2 + (1-t)*(x 2 k)^2)
    (hd : ∀ r, (d r)^2 = 1) :
    ∃ r s : Row, r ≠ s ∧ ∃ signs : Row → ℝ, (∀ k, (signs k)^2 = 1) ∧
      (∏ k, signs k) = d r * d s ∧ 1/2 < ∑ k, signs k * x r k * x s k := by
  by_contra! h
  exact signed_alignment_bounds_incompatible x d t ht ht' hx hn hm hd h

end QuaternionicMUB.DimensionThree
