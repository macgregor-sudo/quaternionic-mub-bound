/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuaternionicMUB.DimensionThree.CosineTable.Definitions

/-! Of the six columns on four labels, exactly four have a repeated entry when adjacent columns
have zero signed double area, some two columns have nonzero signed double area, and the graph of
equal entries contains no triangle joined by an edge to the fourth label (a paw). -/

@[expose] public section
noncomputable section
namespace QuaternionicMUB.DimensionThree

private theorem touches_both_of_disjoint (e f k : Edge)
    (h : ¬ EdgesAdjacent e f) (he : k ≠ e) (hf : k ≠ f) : EdgesAdjacent k e ∧ EdgesAdjacent k f := by
  have fourVertices : ∀ e f k : Edge,
      ¬ EdgesAdjacent e f → k ≠ e → k ≠ f → EdgesAdjacent k e ∧ EdgesAdjacent k f := by
    simp only [EdgesAdjacent]
    decide
  exact fourVertices e f k h he hf

private theorem constant_of_two_areas {u v w : Row → ℝ}
    (huv : signedDoubleArea u v ≠ 0) (hwu : signedDoubleArea w u = 0) (hwv : signedDoubleArea w v = 0) :
    ∀ r s, w r = w s := by
  have first : (w 1 - w 0) * signedDoubleArea u v = 0 := by
    unfold signedDoubleArea at hwu hwv ⊢
    linear_combination (u 1 - u 0) * hwv - (v 1 - v 0) * hwu
  have second : (w 2 - w 0) * signedDoubleArea u v = 0 := by
    unfold signedDoubleArea at hwu hwv ⊢
    linear_combination (u 2 - u 0) * hwv - (v 2 - v 0) * hwu
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_right huv)
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_right huv)
  intro r s
  fin_cases r <;> fin_cases s <;> simp [h₁, h₂]

private def endpoint (e : Edge) (i : Fin 4) : Prop := i = e.val.1 ∨ i = e.val.2

private theorem separate_endpoints {e f : Edge} (h : ¬ EdgesAdjacent e f) {i : Fin 4}
    (he : endpoint e i) (hf : endpoint f i) : False := by
  apply h
  rcases he with rfl | rfl <;> rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr (Or.inl hf))
  · exact Or.inr (Or.inr (Or.inr hf))

private theorem edgeSetAt_of_ne (g : Edge → Row → ℝ) (r s : Row) {i j : Fin 4}
    (h : i ≠ j)
    (equal : ∀ e : Edge, (e.val = (i,j) ∨ e.val = (j,i)) → g e r = g e s) :
    equalOnRows g r s i j := by
  rcases lt_or_gt_of_ne h with hij | hji
  · exact ⟨⟨(i,j), hij⟩, Or.inl rfl, equal _ (Or.inl rfl)⟩
  · exact ⟨⟨(j,i), hji⟩, Or.inr rfl, equal _ (Or.inr rfl)⟩

private theorem edgeSetAt_swap {g : Edge → Row → ℝ} {r s : Row} {i j : Fin 4}
    (h : equalOnRows g r s i j) : equalOnRows g r s j i := by
  obtain ⟨e, he, hequal⟩ := h
  exact ⟨e, he.symm, hequal⟩

private theorem cross_edge (g : Edge → Row → ℝ) (r s : Row) {e f : Edge}
    (h : ¬ EdgesAdjacent e f)
    (equal : ∀ k : Edge, k ≠ e → k ≠ f → g k r = g k s) {i j : Fin 4}
    (hi : endpoint e i) (hj : endpoint f j) : equalOnRows g r s i j := by
  have hij : i ≠ j := fun hij => separate_endpoints h hi (hij ▸ hj)
  apply edgeSetAt_of_ne g r s hij
  intro k hk
  apply equal k
  · rintro rfl
    apply separate_endpoints h _ hj
    rcases hk with hk | hk
    · exact Or.inr (congrArg Prod.snd hk).symm
    · exact Or.inl (congrArg Prod.fst hk).symm
  · rintro rfl
    apply separate_endpoints h hi
    rcases hk with hk | hk
    · exact Or.inl (congrArg Prod.fst hk).symm
    · exact Or.inr (congrArg Prod.snd hk).symm

private theorem forbidden_diagonal {g : Edge → Row → ℝ} (forbidden : HasNoTriangleWithPendant g)
    {e f : Edge} (h : ¬ EdgesAdjacent e f)
    (equal : ∀ k : Edge, k ≠ e → k ≠ f → ∀ r s, g k r = g k s) : ¬ HasRepeatedEntry (g e) := by
  rintro ⟨r, s, hrs, he⟩
  let order : Fin 4 → Fin 4 := ![e.val.1, f.val.1, e.val.2, f.val.2]
  have he₁₂ := ne_of_lt e.property
  have hf₁₂ := ne_of_lt f.property
  have h₁₁ : e.val.1 ≠ f.val.1 := fun eq => h (Or.inl eq)
  have h₁₂ : e.val.1 ≠ f.val.2 := fun eq => h (Or.inr (Or.inl eq))
  have h₂₁ : e.val.2 ≠ f.val.1 := fun eq => h (Or.inr (Or.inr (Or.inl eq)))
  have h₂₂ : e.val.2 ≠ f.val.2 := fun eq => h (Or.inr (Or.inr (Or.inr eq)))
  have injective : Function.Injective order := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp [order] at hij
      exfalso
      first
      | exact he₁₂ hij
      | exact he₁₂ hij.symm
      | exact hf₁₂ hij
      | exact hf₁₂ hij.symm
      | exact h₁₁ hij
      | exact h₁₁ hij.symm
      | exact h₁₂ hij
      | exact h₁₂ hij.symm
      | exact h₂₁ hij
      | exact h₂₁ hij.symm
      | exact h₂₂ hij
      | exact h₂₂ hij.symm
  let σ := Equiv.ofBijective order ⟨injective, Finite.surjective_of_injective injective⟩
  apply forbidden r s hrs σ
  have cross {i j : Fin 4} (hi : endpoint e i) (hj : endpoint f j) :
      equalOnRows g r s i j := cross_edge g r s h (fun k hk₁ hk₂ => equal k hk₁ hk₂ r s) hi hj
  have h01 : equalOnRows g r s e.val.1 f.val.1 := cross (Or.inl rfl) (Or.inl rfl)
  have h12 : equalOnRows g r s f.val.1 e.val.2 := edgeSetAt_swap (cross (Or.inr rfl) (Or.inl rfl))
  have h20 : equalOnRows g r s e.val.2 e.val.1 := ⟨e, Or.inr rfl, he⟩
  have h23 : equalOnRows g r s e.val.2 f.val.2 := cross (Or.inr rfl) (Or.inr rfl)
  exact ⟨h01, h12, h20, h23⟩

/-- Two columns with nonzero signed double area belong to disjoint pairs of labels. The other four columns
are constant, and a repeated entry in either chosen column would produce a paw. -/
theorem four_repeated_pairs_of_nonzero_area_columns :
    ∀ g : Edge → Row → ℝ, (∀ e f, EdgesAdjacent e f → signedDoubleArea (g e) (g f) = 0) →
    HasNonzeroAreaColumns g → HasNoTriangleWithPendant g → repeatedPairCount g = 4 := by
  classical
  intro g adjacent witness forbidden
  obtain ⟨e, f, hef⟩ := witness
  have disjoint : ¬ EdgesAdjacent e f := fun h => hef (adjacent e f h)
  have distinct : e ≠ f := fun h => disjoint (Or.inl (congrArg (fun k : Edge => k.val.1) h))
  have equal (k : Edge) (he : k ≠ e) (hf : k ≠ f) : ∀ r s, g k r = g k s := by
    obtain ⟨hke, hkf⟩ := touches_both_of_disjoint e f k disjoint he hf
    exact constant_of_two_areas hef (adjacent k e hke) (adjacent k f hkf)
  have disjoint_rev : ¬ EdgesAdjacent f e := by
    intro h
    rcases h with h | h | h | h
    · exact disjoint (Or.inl h.symm)
    · exact disjoint (Or.inr (Or.inr (Or.inl h.symm)))
    · exact disjoint (Or.inr (Or.inl h.symm))
    · exact disjoint (Or.inr (Or.inr (Or.inr h.symm)))
  have noE := forbidden_diagonal forbidden disjoint equal
  have noF := forbidden_diagonal forbidden disjoint_rev (fun k hkf hke => equal k hke hkf)
  have repeat_iff (k : Edge) : HasRepeatedEntry (g k) ↔ k ≠ e ∧ k ≠ f := by
    constructor
    · intro h
      exact ⟨fun he => noE (he ▸ h), fun hf => noF (hf ▸ h)⟩
    · rintro ⟨he, hf⟩
      exact ⟨0, 1, by decide, equal k he hf 0 1⟩
  have filter_eq : (Finset.univ.filter fun k : Edge => HasRepeatedEntry (g k)) = Finset.univ \ {e, f} := by
    ext k
    simp [repeat_iff, not_or]
  have edge_count : Fintype.card Edge = 6 := by decide
  simp [repeatedPairCount, filter_eq, Finset.card_sdiff, edge_count, distinct]

end QuaternionicMUB.DimensionThree
