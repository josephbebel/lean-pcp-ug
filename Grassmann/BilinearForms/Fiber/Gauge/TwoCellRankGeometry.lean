import Grassmann.BilinearForms.Fiber.Gauge.TwoCellStripIntersection

/-! Actual flattening ranks along the two-cell intersection gauge. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Embed an R-vector into one fixed Q-coordinate of the flattened QR factor. -/
def coordinateRowEmbedding {q r : ℕ} (j : Fin q) :
    (Fin r → F2) →ₗ[F2] (Fin (q * r) → F2) where
  toFun z n := if (finProdFinEquiv.symm n).1 = j then
    z (finProdFinEquiv.symm n).2 else 0
  map_add' := by intros; ext n; simp; split <;> rfl
  map_smul' := by intros; ext n; simp

/-- Nonpivot rows of the first flattening are exactly an injective coordinate
copy of the original column arm, when the tensor has actual cross support. -/
theorem coordinateStrip_otherRowSpan {p q r : ℕ}
    (A : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hA : A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1)) :
    matrixOtherRowSpan (tensorFlattenU p q r A) i =
      (matrixOtherRowSpan (fun a k => A a j k) i).map (coordinateRowEmbedding j) := by
  have hzero := (mem_coordinateTensorStrip_iff A i j).mp hA
  have hrow (a : Fin p) (ha : a ≠ i) :
      (tensorFlattenU p q r A) a = coordinateRowEmbedding j (A a j) := by
    funext n
    change A a (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 =
      if (finProdFinEquiv.symm n).1 = j then A a j (finProdFinEquiv.symm n).2 else 0
    split_ifs with hb
    · rw [hb]
    · exact congrFun (hzero a _ ha hb) _
  unfold matrixOtherRowSpan
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨A a j, ⟨a, ha, rfl⟩, (hrow a ha).symm⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, hrow a ha⟩

/-- The first-cut rank is the column-arm dimension plus one whenever the
other arm is nonzero. This is an exact tensor rank statement. -/
theorem coordinateStrip_rankU_eq {p q r : ℕ}
    (A : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hA : A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1))
    (hrow : ∃ b : Fin q, b ≠ j ∧ A i b ≠ 0) :
    (tensorFlattenU p q r A).rank =
      Module.finrank F2 (matrixOtherRowSpan (fun a k => A a j k) i) + 1 := by
  let L := coordinateRowEmbedding (r := r) j
  have hL : Function.Injective L := by
    intro z w h
    funext k
    have hv := congrFun h (finProdFinEquiv (j, k))
    change (if (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1 = j then
      z (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2 else 0) =
      (if (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1 = j then
      w (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2 else 0) at hv
    simp only [Equiv.symm_apply_apply, ite_true] at hv
    exact hv
  let M := tensorFlattenU p q r A
  have hnot : M i ∉ matrixOtherRowSpan M i := by
    intro hm
    rw [coordinateStrip_otherRowSpan A i j hA] at hm
    obtain ⟨u, _, hu⟩ := hm
    obtain ⟨b, hb, hAb⟩ := hrow
    apply hAb
    funext k
    have hv := congrFun hu (finProdFinEquiv (b, k))
    change (if (finProdFinEquiv.symm (finProdFinEquiv (b, k))).1 = j then
      u (finProdFinEquiv.symm (finProdFinEquiv (b, k))).2 else 0) =
      A i (finProdFinEquiv.symm (finProdFinEquiv (b, k))).1
        (finProdFinEquiv.symm (finProdFinEquiv (b, k))).2 at hv
    simp only [Equiv.symm_apply_apply, ite_eq_right hb] at hv
    exact hv.symm
  have hrank := matrix_update_rowSpan M i (M i)
  rw [Matrix.updateRow_eq_self] at hrank
  rw [Matrix.rank_eq_finrank_span_row, hrank,
    Submodule.finrank_sup_span_singleton hnot,
    coordinateStrip_otherRowSpan A i j hA]
  congr 1
  exact (Submodule.equivMapOfInjective L hL _).finrank_eq.symm

/-- The symmetric actual second-cut identity. -/
theorem coordinateStrip_rankV_eq {p q r : ℕ}
    (A : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hA : A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1))
    (hcol : ∃ a : Fin p, a ≠ i ∧ A a j ≠ 0) :
    (tensorFlattenV p q r A).rank =
      Module.finrank F2 (matrixOtherRowSpan (fun b k => A i b k) j) + 1 := by
  have hAt : (fun b a k => A a b k) ∈ tensorStrip (Pi.single j 1) (Pi.single i 1) := by
    rw [mem_coordinateTensorStrip_iff]
    intro b a hb ha
    exact (mem_coordinateTensorStrip_iff A i j).mp hA a b ha hb
  exact coordinateStrip_rankU_eq (fun b a k => A a b k) j i hAt hcol

/-- The third flattening's exact row space is both arms plus the pivot. -/
theorem coordinateStrip_rankUV_eq {p q r : ℕ}
    (A : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hA : A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1)) :
    (tensorFlattenUV p q r A).rank = Module.finrank F2
      ↥(matrixOtherRowSpan (fun b k => A i b k) j ⊔
        matrixOtherRowSpan (fun a k => A a j k) i ⊔ Submodule.span F2 {A i j}) := by
  rw [Matrix.rank_eq_finrank_span_row]
  apply congrArg (fun S : Submodule F2 (Fin r → F2) => Module.finrank F2 S)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective n
    have he : (tensorFlattenUV p q r A).row (finProdFinEquiv (a, b)) = A a b := by
      funext k
      simp only [Matrix.row_apply, tensorFlattenUV_apply, Equiv.symm_apply_apply]
    rw [he]
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span ⟨b, hb, rfl⟩))
    · by_cases hb : b = j
      · subst b
        exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.subset_span ⟨a, ha, rfl⟩))
      · rw [(mem_coordinateTensorStrip_iff A i j).mp hA a b ha hb]
        exact Submodule.zero_mem _
  · have hmem (a : Fin p) (b : Fin q) : A a b ∈
        Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) := by
      apply Submodule.subset_span
      refine ⟨finProdFinEquiv (a, b), ?_⟩
      funext k
      simp only [Matrix.row_apply, tensorFlattenUV_apply, Equiv.symm_apply_apply]
    apply sup_le
    · apply sup_le <;> apply Submodule.span_le.mpr
      · rintro _ ⟨b, _, rfl⟩
        exact hmem i b
      · rintro _ ⟨a, _, rfl⟩
        exact hmem a j
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hmem i j

/-- Joint high flattening rank is exactly the two arm dimensions and the
dimension of their sum with the pivot. All ranks concern the actual tensor. -/
theorem coordinateStrip_highRanks_iff {p q r : ℕ}
    (A : TensorSpace p q r) (i : Fin p) (j : Fin q)
    (hA : A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1)) :
    (4 < (tensorFlattenU p q r A).rank ∧ 4 < (tensorFlattenV p q r A).rank ∧
      4 < (tensorFlattenUV p q r A).rank) ↔
    (4 ≤ Module.finrank F2 (matrixOtherRowSpan (fun a k => A a j k) i) ∧
      4 ≤ Module.finrank F2 (matrixOtherRowSpan (fun b k => A i b k) j) ∧
      5 ≤ Module.finrank F2 ↥(matrixOtherRowSpan (fun b k => A i b k) j ⊔
        matrixOtherRowSpan (fun a k => A a j k) i ⊔ Submodule.span F2 {A i j})) := by
  have hzero := (mem_coordinateTensorStrip_iff A i j).mp hA
  have hrow (hV : 4 < (tensorFlattenV p q r A).rank) :
      ∃ b : Fin q, b ≠ j ∧ A i b ≠ 0 := by
    by_contra hn
    push Not at hn
    have hAV : A = tensorOfV (Pi.single j 1) (Matrix.of (fun a k => A a j k)) := by
      ext a b k
      by_cases hb : b = j
      · subst b
        simp [tensorOfV]
      · have hab : A a b = 0 := by
          by_cases ha : a = i
          · subst a
            exact hn b hb
          · exact hzero a b ha hb
        simp [tensorOfV, hb, congrFun hab k]
    have hle : (tensorFlattenV p q r A).rank ≤ 1 := by
      rw [hAV, tensorFlattenV_tensorOfV]
      exact rank_outerProduct_le_one _ _
    omega
  have hcol (hU : 4 < (tensorFlattenU p q r A).rank) :
      ∃ a : Fin p, a ≠ i ∧ A a j ≠ 0 := by
    by_contra hn
    push Not at hn
    have hAU : A = tensorOfU (Pi.single i 1) (Matrix.of (fun b k => A i b k)) := by
      ext a b k
      by_cases ha : a = i
      · subst a
        simp [tensorOfU]
      · have hab : A a b = 0 := by
          by_cases hb : b = j
          · subst b
            exact hn a ha
          · exact hzero a b ha hb
        simp [tensorOfU, ha, congrFun hab k]
    have hle : (tensorFlattenU p q r A).rank ≤ 1 := by
      rw [hAU, tensorFlattenU_tensorOfU]
      exact rank_outerProduct_le_one _ _
    omega
  have hnonzero {m : ℕ} (M : Matrix (Fin m) (Fin r) F2) (u : Fin m)
      (h : 4 ≤ Module.finrank F2 (matrixOtherRowSpan M u)) :
      ∃ v : Fin m, v ≠ u ∧ M v ≠ 0 := by
    by_contra hn
    push Not at hn
    have hb : matrixOtherRowSpan M u = ⊥ := by
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      rw [hn v hv]
      exact Submodule.zero_mem _
    rw [hb] at h
    simp at h
  constructor
  · rintro ⟨hU, hV, hUV⟩
    have hc := hcol hU
    rw [coordinateStrip_rankU_eq A i j hA (hrow hV)] at hU
    rw [coordinateStrip_rankV_eq A i j hA hc] at hV
    rw [coordinateStrip_rankUV_eq A i j hA] at hUV
    omega
  · rintro ⟨hC, hR, hUV⟩
    rw [coordinateStrip_rankU_eq A i j hA (hnonzero _ _ hR),
      coordinateStrip_rankV_eq A i j hA (hnonzero _ _ hC),
      coordinateStrip_rankUV_eq A i j hA]
    omega

/-- The fixed row arm after excluding both the pivot and the variable cell. -/
def twoCellRowSpan {p q r : ℕ} (A : TensorSpace p q r)
    (i : Fin p) (j j' : Fin q) : Submodule F2 (Fin r → F2) :=
  Submodule.span F2 {v | ∃ b, b ≠ j ∧ b ≠ j' ∧ A i b = v}

/-- The fixed column arm after excluding both the pivot and the variable cell. -/
def twoCellColumnSpan {p q r : ℕ} (A : TensorSpace p q r)
    (i i' : Fin p) (j : Fin q) : Submodule F2 (Fin r → F2) :=
  Submodule.span F2 {v | ∃ a, a ≠ i ∧ a ≠ i' ∧ A a j = v}

/-- The fixed third-cut contribution, including the unchanged pivot. -/
def twoCellCoreSpan {p q r : ℕ} (A : TensorSpace p q r)
    (i i' : Fin p) (j j' : Fin q) : Submodule F2 (Fin r → F2) :=
  twoCellRowSpan A i j j' ⊔ twoCellColumnSpan A i i' j ⊔ Submodule.span F2 {A i j}

/-- Updating a second row leaves exactly the other fixed rows and that new
row in the nonpivot row space. -/
theorem matrixOtherRowSpan_update {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F2) (i i' : Fin m) (hi : i ≠ i')
    (v : Fin n → F2) :
    matrixOtherRowSpan (M.updateRow i' v) i =
      Submodule.span F2 {w | ∃ a, a ≠ i ∧ a ≠ i' ∧ M a = w} ⊔
        Submodule.span F2 {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    by_cases ha' : a = i'
    · subst a
      rw [Matrix.updateRow_self]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · rw [Matrix.updateRow_ne ha']
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, ha, ha', rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, ha', rfl⟩
      apply Submodule.subset_span
      exact ⟨a, ha, Matrix.updateRow_ne ha'⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      apply Submodule.subset_span
      exact ⟨i', Ne.symm hi, Matrix.updateRow_self⟩

/-- The literal high mask on a distinct-factor two-cell gauge is exactly the
three dimensions of its fixed arm spans and its two actual variable vectors. -/
theorem coordinateStrip_twoCell_highRanks_iff {p q r : ℕ}
    (A : TensorSpace p q r) (i i' : Fin p) (j j' : Fin q)
    (hi : i ≠ i') (hj : j ≠ j')
    (hA : A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1))
    (z w : Fin r → F2) :
    (4 < (tensorFlattenU p q r (A + twoCellTensorGaugeMap i i' j j' (z, w))).rank ∧
      4 < (tensorFlattenV p q r (A + twoCellTensorGaugeMap i i' j j' (z, w))).rank ∧
      4 < (tensorFlattenUV p q r (A + twoCellTensorGaugeMap i i' j j' (z, w))).rank) ↔
    (4 ≤ Module.finrank F2 ↥(twoCellColumnSpan A i i' j ⊔
        Submodule.span F2 {A i' j + w}) ∧
      4 ≤ Module.finrank F2 ↥(twoCellRowSpan A i j j' ⊔
        Submodule.span F2 {A i j' + z}) ∧
      5 ≤ Module.finrank F2 ↥(twoCellCoreSpan A i i' j j' ⊔
        Submodule.span F2 {A i j' + z} ⊔ Submodule.span F2 {A i' j + w})) := by
  let T := A + twoCellTensorGaugeMap i i' j j' (z, w)
  have hT : T ∈ tensorStrip (Pi.single i 1) (Pi.single j 1) := by
    apply Submodule.add_mem _ hA
    have hmem : twoCellTensorGaugeMap i i' j j' (z, w) ∈
        (twoCellTensorGaugeMap (r := r) i i' j j').range := ⟨(z, w), rfl⟩
    rw [twoCellTensorGaugeMap_range i i' j j' hi hj] at hmem
    exact hmem.1
  have hC : matrixOtherRowSpan (fun a k => T a j k) i =
      twoCellColumnSpan A i i' j ⊔ Submodule.span F2 {A i' j + w} := by
    have hm : Matrix.of (fun a k => T a j k) =
        Matrix.updateRow (Matrix.of (fun a k => A a j k)) i' (A i' j + w) := by
      ext a k
      by_cases ha : a = i'
      · subst a
        simp [T, twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor,
          Matrix.updateRow_apply, hj]
      · simp [T, twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor,
          Matrix.updateRow_apply, hj, ha]
    change matrixOtherRowSpan (Matrix.of (fun a k => T a j k)) i = _
    rw [hm, matrixOtherRowSpan_update _ i i' hi]
    rfl
  have hR : matrixOtherRowSpan (fun b k => T i b k) j =
      twoCellRowSpan A i j j' ⊔ Submodule.span F2 {A i j' + z} := by
    have hm : Matrix.of (fun b k => T i b k) =
        Matrix.updateRow (Matrix.of (fun b k => A i b k)) j' (A i j' + z) := by
      ext b k
      by_cases hb : b = j'
      · subst b
        simp [T, twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor,
          Matrix.updateRow_apply, hi]
      · simp [T, twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor,
          Matrix.updateRow_apply, hi, hb]
    change matrixOtherRowSpan (Matrix.of (fun b k => T i b k)) j = _
    rw [hm, matrixOtherRowSpan_update _ j j' hj]
    rfl
  have hpivot : T i j = A i j := by
    funext k
    simp [T, twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, hi, hj]
  change (4 < (tensorFlattenU p q r T).rank ∧ 4 < (tensorFlattenV p q r T).rank ∧
    4 < (tensorFlattenUV p q r T).rank) ↔ _
  rw [coordinateStrip_highRanks_iff T i j hT, hC, hR, hpivot]
  have hsum : (twoCellRowSpan A i j j' ⊔ Submodule.span F2 {A i j' + z}) ⊔
      (twoCellColumnSpan A i i' j ⊔ Submodule.span F2 {A i' j + w}) ⊔
        Submodule.span F2 {A i j} =
      twoCellCoreSpan A i i' j j' ⊔ Submodule.span F2 {A i j' + z} ⊔
        Submodule.span F2 {A i' j + w} := by
    unfold twoCellCoreSpan
    ac_rfl
  rw [hsum]

end Grassmann.BilinearForms
