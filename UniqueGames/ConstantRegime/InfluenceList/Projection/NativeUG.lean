import UniqueGames.InfluenceList.Projection.Product
import UniqueGames.LongCode.Quotient.CanonicalSlice
import Games.Unique.ConstraintList

/-!
# Native folded-query Unique Game for projection outers

This file builds the native q-ary Unique Game sampled by a
bounded-multiplicity projection outer.  An edge sample consists of an outer
edge, a right query `y`, and the projection-correlated left query `x`.  The
folded equality test is represented by the same additive unique constraint on
`ZMod q` used by the permutation route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section
open UniqueGames.BoundedMultiplicityProjectionOuter

variable {R D : ℕ} [NeZero R] (G : BoundedMultiplicityProjectionOuter R D)

/-- The additive permutation `a ↦ a - c` on the q-ary answer alphabet. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionSubValueEquiv {q : ℕ} [NeZero q] (c : LongCodeValue q) :
    Equiv.Perm (LongCodeValue q) where
  toFun z := z - c
  invFun z := z + c
  left_inv z := by
    simp [sub_eq_add_neg, add_comm]
  right_inv z := by
    simp [sub_eq_add_neg, add_comm]

@[simp]
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionSubValueEquiv_apply {q : ℕ} [NeZero q]
    (c z : LongCodeValue q) :
    nativeProjectionSubValueEquiv c z = z - c :=
  rfl

/-- Native folded-query vertices: an outer vertex and a shift-quotient long-code query. -/
abbrev _root_.UniqueGames.BoundedMultiplicityProjectionOuter.NativeProjectionFoldedVertex (q : ℕ) [NeZero q] :=
  G.V × LongCodeShiftQuotient q R

section

instance _root_.UniqueGames.BoundedMultiplicityProjectionOuter.NativeProjectionFoldedVertex.instFintype {q : ℕ} [NeZero q] :
    Fintype (G.NativeProjectionFoldedVertex q) :=
  Fintype.ofEquiv (G.V × LongCodeCanonicalSlice q R)
    ((Equiv.prodCongr (Equiv.refl G.V)
      (longCodeShiftQuotientEquivCanonicalSlice (q := q) (R := R))).symm)

end

/--
Native projection samples.  The second component is the right query `y`; the
third component is the projection-correlated left query `x`.
-/
abbrev _root_.UniqueGames.BoundedMultiplicityProjectionOuter.NativeProjectionFoldedEdge (q : ℕ) [NeZero q] :=
  G.E × LongCodePoint q R × LongCodePoint q R

/-- Source endpoint of a native projection sample. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdgeSrc
    {q : ℕ} [NeZero q] (s : G.NativeProjectionFoldedEdge q) :
    G.NativeProjectionFoldedVertex q :=
  (G.source s.1, Quotient.mk (longCodeConstShiftSetoid q R) s.2.2)

/-- Target endpoint of a native projection sample. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdgeTgt
    {q : ℕ} [NeZero q] (s : G.NativeProjectionFoldedEdge q) :
    G.NativeProjectionFoldedVertex q :=
  (G.target s.1, Quotient.mk (longCodeConstShiftSetoid q R) s.2.1)

/-- Additive offset of the unique constraint induced by a sampled equality test. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdgeOffset
    {q : ℕ} [NeZero q] (s : G.NativeProjectionFoldedEdge q) :
    LongCodeValue q :=
  longCodeLiteralConstraintOffset (q := q) (R := R) s.2.2 s.2.1

/-- Weight of one native projection folded-query sample. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdgeWeight
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeProjectionFoldedEdge q) : NNReal :=
  ⟨longCodeProjectionKernel (q := q) (R := R) ρ (G.proj s.1) s.2.2 s.2.1 *
      (Fintype.card G.E : ℝ)⁻¹ *
      (Fintype.card (LongCodePoint q R) : ℝ)⁻¹,
    by
      exact mul_nonneg
        (mul_nonneg
          (longCodeProjectionKernel_nonneg_of_unitInterval
            (q := q) (R := R) hρ (G.proj s.1) s.2.2 s.2.1)
          (inv_nonneg.mpr (by positivity)))
        (inv_nonneg.mpr (by positivity))⟩

@[simp]
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdgeWeight_coe
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeProjectionFoldedEdge q) :
    (nativeProjectionFoldedEdgeWeight (G := G) hρ s : ℝ) =
      longCodeProjectionKernel (q := q) (R := R) ρ (G.proj s.1) s.2.2 s.2.1 *
        (Fintype.card G.E : ℝ)⁻¹ *
        (Fintype.card (LongCodePoint q R) : ℝ)⁻¹ :=
  rfl

/-- The native projection edge weights are a probability distribution. -/
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdgeWeight_sum_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ s : G.NativeProjectionFoldedEdge q,
      (nativeProjectionFoldedEdgeWeight (G := G) hρ s : ℝ)) = 1 := by
  classical
  let cE : ℝ := (Fintype.card G.E : ℝ)⁻¹
  let cY : ℝ := (Fintype.card (LongCodePoint q R) : ℝ)⁻¹
  have hcardE : (Fintype.card G.E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G.E ≠ 0)
  have hcardY : (Fintype.card (LongCodePoint q R) : ℝ) ≠ 0 := by
    exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (LongCodePoint q R) ≠ 0)
  calc
    ∑ s : G.NativeProjectionFoldedEdge q,
        (nativeProjectionFoldedEdgeWeight (G := G) hρ s : ℝ)
      =
        ∑ e : G.E,
          ∑ y : LongCodePoint q R,
            ∑ x : LongCodePoint q R,
              longCodeProjectionKernel (q := q) (R := R) ρ (G.proj e) x y * cE * cY := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro e _he
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro y _hy
          apply Finset.sum_congr rfl
          intro x _hx
          rw [nativeProjectionFoldedEdgeWeight_coe]
    _ =
        ∑ e : G.E, ∑ y : LongCodePoint q R, cE * cY := by
          apply Finset.sum_congr rfl
          intro e _he
          apply Finset.sum_congr rfl
          intro y _hy
          calc
            ∑ x : LongCodePoint q R,
                longCodeProjectionKernel (q := q) (R := R) ρ (G.proj e) x y * cE * cY
              =
                (∑ x : LongCodePoint q R,
                  longCodeProjectionKernel (q := q) (R := R) ρ (G.proj e) x y) * cE * cY := by
                  rw [← Finset.sum_mul]
                  congr 1
                  rw [← Finset.sum_mul]
            _ = cE * cY := by
                  rw [sum_longCodeProjectionKernel_eq_one (q := q) (R := R) ρ (G.proj e) y]
                  ring_nf
    _ = ∑ e : G.E, cE := by
          apply Finset.sum_congr rfl
          intro e _he
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          dsimp [cY]
          field_simp [hcardY]
    _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          dsimp [cE]
          field_simp [hcardE]

/-- The native folded-query Unique Game sampled by a projection edge test. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUG
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG
      (G.NativeProjectionFoldedVertex q)
      (LongCodeValue q)
      (G.NativeProjectionFoldedEdge q) where
  src := G.nativeProjectionFoldedEdgeSrc
  tgt := G.nativeProjectionFoldedEdgeTgt
  π s := nativeProjectionSubValueEquiv (G.nativeProjectionFoldedEdgeOffset s)
  w := nativeProjectionFoldedEdgeWeight (G := G) hρ

theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUG_tot_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((G.nativeProjectionFoldedUG (q := q) hρ).tot : ℝ) = 1 := by
  dsimp [nativeProjectionFoldedUG, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  exact G.nativeProjectionFoldedEdgeWeight_sum_eq_one hρ

/-- Folded proof family induced by a native projection folded-query UG labeling. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUGLabelingToProofFamily
    {q : ℕ} [NeZero q]
    (ℓ : G.NativeProjectionFoldedVertex q → LongCodeValue q) :
    G.FoldedProofFamily q where
  table v :=
    longCodeQuotientLabelToFolded (q := q) (R := R)
      (fun z : LongCodeShiftQuotient q R => ℓ (v, z))
  folded v :=
    longCodeQuotientLabelToFolded_folded (q := q) (R := R)
      (fun z : LongCodeShiftQuotient q R => ℓ (v, z))

/-- A folded proof family restricted to native projection quotient-query variables. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.foldedProofFamilyToNativeProjectionFoldedUGLabeling
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.NativeProjectionFoldedVertex q → LongCodeValue q :=
  fun vz =>
    longCodeFoldedToQuotientLabel (q := q) (R := R)
      (F.table vz.1) (F.folded vz.1) vz.2

/-- The native labeling extracted from a folded proof reconstructs the same folded tables. -/
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUGLabelingToProofFamily_leftInverse
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    (G.nativeProjectionFoldedUGLabelingToProofFamily
        (q := q) (G.foldedProofFamilyToNativeProjectionFoldedUGLabeling (q := q) F)).table
      =
    F.table := by
  funext v
  exact longCodeQuotientLabel_leftInverse (q := q) (R := R)
    (F.table v) (F.folded v)

/--
For each sampled equality test, native projection UG satisfaction is exactly
equality of the two induced folded-table evaluations.
-/
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedEdge_accept_iff_folded_eq
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeProjectionFoldedVertex q → LongCodeValue q)
    (s : G.NativeProjectionFoldedEdge q) :
    (G.nativeProjectionFoldedUG (q := q) hρ).sat ℓ s
      ↔
    (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ).table
        (G.source s.1) s.2.2
      =
    (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ).table
        (G.target s.1) s.2.1 := by
  constructor
  · intro hsat
    have hquot :
        ℓ (G.source s.1, Quotient.mk (longCodeConstShiftSetoid q R) s.2.2)
          =
        ℓ (G.target s.1, Quotient.mk (longCodeConstShiftSetoid q R) s.2.1)
          + G.nativeProjectionFoldedEdgeOffset s := by
      dsimp [Games.Unique.UG.sat, nativeProjectionFoldedUG, nativeProjectionFoldedEdgeSrc,
        nativeProjectionFoldedEdgeTgt, nativeProjectionFoldedEdgeOffset] at hsat
      dsimp [nativeProjectionFoldedEdgeOffset]
      rw [hsat]
      abel
    exact
      (longCodeQuotientLabelToFolded_eq_iff (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.source s.1, z))
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.target s.1, z))
        s.2.2 s.2.1).2 hquot
  · intro heq
    have hquot :=
      (longCodeQuotientLabelToFolded_eq_iff (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.source s.1, z))
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.target s.1, z))
        s.2.2 s.2.1).1 heq
    dsimp [Games.Unique.UG.sat, nativeProjectionFoldedUG, nativeProjectionFoldedEdgeSrc,
      nativeProjectionFoldedEdgeTgt, nativeProjectionFoldedEdgeOffset]
    rw [hquot]
    abel

/-- Satisfaction indicator for the native projection folded-query UG. -/
def _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUGSatIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeProjectionFoldedVertex q → LongCodeValue q)
    (s : G.NativeProjectionFoldedEdge q) : ℝ := by
  classical
  exact if (G.nativeProjectionFoldedUG (q := q) hρ).sat ℓ s then 1 else 0

theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUGSatIndicator_eq_eqIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeProjectionFoldedVertex q → LongCodeValue q)
    (s : G.NativeProjectionFoldedEdge q) :
    G.nativeProjectionFoldedUGSatIndicator (q := q) hρ ℓ s
      =
    if (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ).table
          (G.source s.1) s.2.2
        =
        (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ).table
          (G.target s.1) s.2.1
      then (1 : ℝ) else 0 := by
  classical
  by_cases hsat : (G.nativeProjectionFoldedUG (q := q) hρ).sat ℓ s
  · have heq := (G.nativeProjectionFoldedEdge_accept_iff_folded_eq (q := q) hρ ℓ s).mp hsat
    simp [nativeProjectionFoldedUGSatIndicator, hsat, heq]
  · have hne :
        (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ).table
            (G.source s.1) s.2.2
          ≠
        (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ).table
            (G.target s.1) s.2.1 := by
      intro heq
      exact hsat ((G.nativeProjectionFoldedEdge_accept_iff_folded_eq
        (q := q) hρ ℓ s).mpr heq)
    simp [nativeProjectionFoldedUGSatIndicator, hsat, hne]

theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUG_satWeight_coe_eq_sum_weight_mul_indicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeProjectionFoldedVertex q → LongCodeValue q) :
    ((G.nativeProjectionFoldedUG (q := q) hρ).satWeight ℓ : ℝ)
      =
    ∑ s : G.NativeProjectionFoldedEdge q,
      ((G.nativeProjectionFoldedUG (q := q) hρ).w s : ℝ) *
        G.nativeProjectionFoldedUGSatIndicator (q := q) hρ ℓ s := by
  classical
  unfold Games.Unique.UG.satWeight nativeProjectionFoldedUGSatIndicator
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  by_cases hsat : (G.nativeProjectionFoldedUG (q := q) hρ).sat ℓ s
  · simp [hsat]
  · simp [hsat]

/--
The native projection folded-query Unique Game has exactly the same value as
the folded projection verifier average.
-/
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUG_value_eq_foldedProjectionInnerValue
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeProjectionFoldedVertex q → LongCodeValue q) :
    (G.nativeProjectionFoldedUG (q := q) hρ).val ℓ
      =
    G.foldedProjectionInnerValue (q := q) ρ
      (G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ) := by
  classical
  let H := G.nativeProjectionFoldedUG (q := q) hρ
  let F := G.nativeProjectionFoldedUGLabelingToProofFamily (q := q) ℓ
  have htot : (H.tot : ℝ) = 1 := by
    exact G.nativeProjectionFoldedUG_tot_eq_one (q := q) hρ
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  calc
    H.val ℓ
        = ((H.satWeight ℓ : ℝ) / (H.tot : ℝ)) := by
          exact Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos
    _ = (H.satWeight ℓ : ℝ) := by
          rw [htot, div_one]
    _ =
        ∑ s : G.NativeProjectionFoldedEdge q,
          (H.w s : ℝ) * G.nativeProjectionFoldedUGSatIndicator (q := q) hρ ℓ s := by
          exact G.nativeProjectionFoldedUG_satWeight_coe_eq_sum_weight_mul_indicator
            (q := q) hρ ℓ
    _ =
        ∑ s : G.NativeProjectionFoldedEdge q,
          longCodeProjectionKernel (q := q) (R := R) ρ (G.proj s.1) s.2.2 s.2.1 *
              (Fintype.card G.E : ℝ)⁻¹ *
              (Fintype.card (LongCodePoint q R) : ℝ)⁻¹ *
            (if F.table (G.source s.1) s.2.2 =
                F.table (G.target s.1) s.2.1
              then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro s _hs
          dsimp [H, nativeProjectionFoldedUG]
          rw [nativeProjectionFoldedUGSatIndicator_eq_eqIndicator (G := G) (q := q) hρ ℓ s]
    _ =
        Probability.avg fun e : G.E =>
          Probability.avg fun y : LongCodePoint q R =>
            ∑ x : LongCodePoint q R,
              longCodeProjectionKernel (q := q) (R := R) ρ (G.proj e) x y *
                if F.table (G.source e) x =
                    F.table (G.target e) y
                then (1 : ℝ) else 0 := by
          unfold Probability.avg
          simp [Fintype.sum_prod_type, div_eq_mul_inv, Finset.mul_sum,
            mul_left_comm, mul_comm]
    _ =
        G.foldedProjectionInnerValue (q := q) ρ F := by
          unfold foldedProjectionInnerValue projectionInnerValue
          symm
          apply avg_congr
          intro e
          exact longCodeProjectionPartitionCrossAcceptance_fiberPartition_eq_acceptance
            (q := q) (R := R) ρ (G.proj e)
            (F.table (G.source e)) (F.table (G.target e))

/-- Folded verifier value only depends on the folded tables, not on proof fields. -/
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.foldedProjectionInnerValue_congr_table
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (F₀ F₁ : G.FoldedProofFamily q)
    (h : F₀.table = F₁.table) :
    G.foldedProjectionInnerValue (q := q) ρ F₀ =
      G.foldedProjectionInnerValue (q := q) ρ F₁ := by
  cases F₀ with
  | mk table₀ folded₀ =>
      cases F₁ with
      | mk table₁ folded₁ =>
          dsimp at h
          subst table₁
          rfl

/--
Restricting a folded proof to native projection quotient-query labels and then
evaluating it as a native Unique Game labeling recovers the original folded
projection verifier value.
-/
theorem _root_.UniqueGames.BoundedMultiplicityProjectionOuter.nativeProjectionFoldedUG_value_of_foldedProofFamily
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : G.FoldedProofFamily q) :
    (G.nativeProjectionFoldedUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeProjectionFoldedUGLabeling (q := q) F)
      =
    G.foldedProjectionInnerValue (q := q) ρ F := by
  calc
    (G.nativeProjectionFoldedUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeProjectionFoldedUGLabeling (q := q) F)
        =
      G.foldedProjectionInnerValue (q := q) ρ
        (G.nativeProjectionFoldedUGLabelingToProofFamily
          (q := q) (G.foldedProofFamilyToNativeProjectionFoldedUGLabeling (q := q) F)) := by
          exact G.nativeProjectionFoldedUG_value_eq_foldedProjectionInnerValue
            (q := q) hρ (G.foldedProofFamilyToNativeProjectionFoldedUGLabeling (q := q) F)
    _ = G.foldedProjectionInnerValue (q := q) ρ F := by
          exact G.foldedProjectionInnerValue_congr_table
            (q := q) (ρ := ρ)
            (G.nativeProjectionFoldedUGLabelingToProofFamily
              (q := q) (G.foldedProofFamilyToNativeProjectionFoldedUGLabeling (q := q) F))
            F
            (G.nativeProjectionFoldedUGLabelingToProofFamily_leftInverse (q := q) F)

end

end

end UniqueGames.ConstantRegime
