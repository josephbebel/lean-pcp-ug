import UniqueGames.InfluenceList.Projection.LabelCoverProduct
import UniqueGames.LongCode.Quotient.CanonicalSlice
import Games.Unique.ConstraintList

/-!
# Native Unique Game for bipartite projection Label Cover

This file turns the bipartite projection long-code sampler into a genuine
q-ary Unique Game.  The outer constraint may be many-to-one, but each sampled
folded equality test induces an additive permutation on the final answer
alphabet `ZMod q`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section
open UniqueGames.ProjectionOuter

variable {RL RR D : ℕ} [NeZero RL] [NeZero RR] (G : ProjectionOuter RL RR D)

/-- The additive permutation `a ↦ a - c` on the q-ary answer alphabet. -/
def _root_.UniqueGames.ProjectionOuter.nativeSubValueEquiv {q : ℕ} [NeZero q] (c : LongCodeValue q) :
    Equiv.Perm (LongCodeValue q) where
  toFun z := z - c
  invFun z := z + c
  left_inv z := by
    simp [sub_eq_add_neg, add_comm]
  right_inv z := by
    simp [sub_eq_add_neg, add_comm]

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.nativeSubValueEquiv_apply {q : ℕ} [NeZero q]
    (c z : LongCodeValue q) :
    nativeSubValueEquiv c z = z - c :=
  rfl

/--
Cross-dimensional folded equality: the two folded evaluations are equal exactly
when the quotient labels differ by the sampled base-coordinate offset.
-/
theorem _root_.UniqueGames.ProjectionOuter.longCodeQuotientLabelToFolded_eq_iff_lr
    {q RL RR : ℕ} [NeZero q] [NeZero RL] [NeZero RR]
    (fL : LongCodeQuotientLabel q RL) (fR : LongCodeQuotientLabel q RR)
    (x : LongCodePoint q RL) (y : LongCodePoint q RR) :
    longCodeQuotientLabelToFolded (q := q) (R := RL) fL x
        =
      longCodeQuotientLabelToFolded (q := q) (R := RR) fR y
      ↔
    fL (Quotient.mk (longCodeConstShiftSetoid q RL) x)
        =
      fR (Quotient.mk (longCodeConstShiftSetoid q RR) y) + (y 0 - x 0) := by
  constructor
  · intro h
    simp [longCodeQuotientLabelToFolded] at h ⊢
    calc
      fL (Quotient.mk (longCodeConstShiftSetoid q RL) x)
          = (fL (Quotient.mk (longCodeConstShiftSetoid q RL) x) + x 0) - x 0 := by
              abel
      _ = (fR (Quotient.mk (longCodeConstShiftSetoid q RR) y) + y 0) - x 0 := by
            rw [h]
      _ = fR (Quotient.mk (longCodeConstShiftSetoid q RR) y) + (y 0 - x 0) := by
            abel
  · intro h
    simp [longCodeQuotientLabelToFolded] at h ⊢
    calc
      fL (Quotient.mk (longCodeConstShiftSetoid q RL) x) + x 0
          = (fR (Quotient.mk (longCodeConstShiftSetoid q RR) y) + (y 0 - x 0)) + x 0 := by
              rw [h]
      _ = fR (Quotient.mk (longCodeConstShiftSetoid q RR) y) + y 0 := by
            abel

/-- Left folded-query variables. -/
abbrev _root_.UniqueGames.ProjectionOuter.NativeLeftVertex (q : ℕ) [NeZero q] :=
  G.U × LongCodeShiftQuotient q RL

/-- Right folded-query variables. -/
abbrev _root_.UniqueGames.ProjectionOuter.NativeRightVertex (q : ℕ) [NeZero q] :=
  G.V × LongCodeShiftQuotient q RR

/-- Native folded-query variables for the bipartite projection verifier. -/
abbrev _root_.UniqueGames.ProjectionOuter.NativeFoldedVertex (q : ℕ) [NeZero q] :=
  G.NativeLeftVertex q ⊕ G.NativeRightVertex q

section

instance _root_.UniqueGames.ProjectionOuter.NativeFoldedVertex.instFintypeLeft {q : ℕ} [NeZero q] :
    Fintype (G.NativeLeftVertex q) :=
  Fintype.ofEquiv (G.U × LongCodeCanonicalSlice q RL)
    ((Equiv.prodCongr (Equiv.refl G.U)
      (longCodeShiftQuotientEquivCanonicalSlice (q := q) (R := RL))).symm)

instance _root_.UniqueGames.ProjectionOuter.NativeFoldedVertex.instFintypeRight {q : ℕ} [NeZero q] :
    Fintype (G.NativeRightVertex q) :=
  Fintype.ofEquiv (G.V × LongCodeCanonicalSlice q RR)
    ((Equiv.prodCongr (Equiv.refl G.V)
      (longCodeShiftQuotientEquivCanonicalSlice (q := q) (R := RR))).symm)

instance _root_.UniqueGames.ProjectionOuter.NativeFoldedVertex.instFintype {q : ℕ} [NeZero q] :
    Fintype (G.NativeFoldedVertex q) := by
  infer_instance

end

/--
Native bipartite projection samples.  The second component is the right query
`y`; the third component is the projection-correlated left query `x`.
-/
abbrev _root_.UniqueGames.ProjectionOuter.NativeFoldedEdge (q : ℕ) [NeZero q] :=
  G.E × LongCodePoint q RR × LongCodePoint q RL

/-- Source endpoint of a native bipartite projection sample. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedEdgeSrc
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    G.NativeFoldedVertex q :=
  Sum.inl (G.source s.1, Quotient.mk (longCodeConstShiftSetoid q RL) s.2.2)

/-- Target endpoint of a native bipartite projection sample. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedEdgeTgt
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    G.NativeFoldedVertex q :=
  Sum.inr (G.target s.1, Quotient.mk (longCodeConstShiftSetoid q RR) s.2.1)

/-- Additive offset of the unique constraint induced by a sampled folded equality test. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedEdgeOffset
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    LongCodeValue q :=
  s.2.1 0 - s.2.2 0

/-- Weight of one native bipartite projection folded-query sample. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedEdgeWeight
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeFoldedEdge q) : NNReal :=
  ⟨longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
      (G.proj s.1) s.2.2 s.2.1 *
      (Fintype.card G.E : ℝ)⁻¹ *
      (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹,
    by
      exact mul_nonneg
        (mul_nonneg
          (longCodeProjectionKernelLR_nonneg_of_unitInterval
            (q := q) (RL := RL) (RR := RR) hρ (G.proj s.1) s.2.2 s.2.1)
          (inv_nonneg.mpr (by positivity)))
        (inv_nonneg.mpr (by positivity))⟩

omit [NeZero RL] [NeZero RR] in
@[simp]
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedEdgeWeight_coe
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeFoldedEdge q) :
    (nativeFoldedEdgeWeight (G := G) hρ s : ℝ) =
      longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
        (G.proj s.1) s.2.2 s.2.1 *
        (Fintype.card G.E : ℝ)⁻¹ *
        (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ :=
  rfl

omit [NeZero RL] [NeZero RR] in
/-- The native bipartite projection edge weights are a probability distribution. -/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedEdgeWeight_sum_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ s : G.NativeFoldedEdge q,
      (nativeFoldedEdgeWeight (G := G) hρ s : ℝ)) = 1 := by
  classical
  let cE : ℝ := (Fintype.card G.E : ℝ)⁻¹
  let cY : ℝ := (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹
  have hcardE : (Fintype.card G.E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G.E ≠ 0)
  have hcardY : (Fintype.card (LongCodePoint q RR) : ℝ) ≠ 0 := by
    exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (LongCodePoint q RR) ≠ 0)
  calc
    ∑ s : G.NativeFoldedEdge q,
        (nativeFoldedEdgeWeight (G := G) hρ s : ℝ)
      =
        ∑ e : G.E,
          ∑ y : LongCodePoint q RR,
            ∑ x : LongCodePoint q RL,
              longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
                (G.proj e) x y * cE * cY := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro e _he
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro y _hy
          apply Finset.sum_congr rfl
          intro x _hx
          rw [nativeFoldedEdgeWeight_coe]
    _ =
        ∑ e : G.E, ∑ y : LongCodePoint q RR, cE * cY := by
          apply Finset.sum_congr rfl
          intro e _he
          apply Finset.sum_congr rfl
          intro y _hy
          calc
            ∑ x : LongCodePoint q RL,
                longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
                  (G.proj e) x y * cE * cY
              =
                (∑ x : LongCodePoint q RL,
                  longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
                    (G.proj e) x y) * cE * cY := by
                  rw [← Finset.sum_mul]
                  congr 1
                  rw [← Finset.sum_mul]
            _ = cE * cY := by
                  rw [sum_longCodeProjectionKernelLR_eq_one
                    (q := q) (RL := RL) (RR := RR) ρ (G.proj e) y]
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

/-- The native folded-query Unique Game sampled by the bipartite projection verifier. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUG
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG (G.NativeFoldedVertex q) (LongCodeValue q) (G.NativeFoldedEdge q) where
  src := G.nativeFoldedEdgeSrc
  tgt := G.nativeFoldedEdgeTgt
  π s := nativeSubValueEquiv (G.nativeFoldedEdgeOffset s)
  w := nativeFoldedEdgeWeight (G := G) hρ

theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUG_tot_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((G.nativeFoldedProjectionUG (q := q) hρ).tot : ℝ) = 1 := by
  dsimp [nativeFoldedProjectionUG, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  exact G.nativeFoldedEdgeWeight_sum_eq_one hρ

/-- Folded proof family induced by a native bipartite folded-query UG labeling. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedUGLabelingToProofFamily
    {q : ℕ} [NeZero q]
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    G.FoldedProofFamily q where
  leftTable u :=
    longCodeQuotientLabelToFolded (q := q) (R := RL)
      (fun z : LongCodeShiftQuotient q RL => ℓ (Sum.inl (u, z)))
  rightTable v :=
    longCodeQuotientLabelToFolded (q := q) (R := RR)
      (fun z : LongCodeShiftQuotient q RR => ℓ (Sum.inr (v, z)))
  leftFolded u :=
    longCodeQuotientLabelToFolded_folded (q := q) (R := RL)
      (fun z : LongCodeShiftQuotient q RL => ℓ (Sum.inl (u, z)))
  rightFolded v :=
    longCodeQuotientLabelToFolded_folded (q := q) (R := RR)
      (fun z : LongCodeShiftQuotient q RR => ℓ (Sum.inr (v, z)))

/-- A folded proof family restricted to native bipartite quotient-query variables. -/
def _root_.UniqueGames.ProjectionOuter.foldedProofFamilyToNativeFoldedUGLabeling
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.NativeFoldedVertex q → LongCodeValue q
  | Sum.inl uz =>
      longCodeFoldedToQuotientLabel (q := q) (R := RL)
        (F.leftTable uz.1) (F.leftFolded uz.1) uz.2
  | Sum.inr vz =>
      longCodeFoldedToQuotientLabel (q := q) (R := RR)
        (F.rightTable vz.1) (F.rightFolded vz.1) vz.2

omit [NeZero RL] [NeZero RR] in
/-- The native labeling extracted from a folded proof reconstructs the same left/right tables. -/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedUGLabelingToProofFamily_leftInverse
    {q : ℕ} [NeZero q] [NeZero RL] [NeZero RR] (F : G.FoldedProofFamily q) :
    (G.nativeFoldedUGLabelingToProofFamily
        (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)).leftTable
      =
    F.leftTable
    ∧
    (G.nativeFoldedUGLabelingToProofFamily
        (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)).rightTable
      =
    F.rightTable := by
  constructor
  · funext u
    exact longCodeQuotientLabel_leftInverse (q := q) (R := RL)
      (F.leftTable u) (F.leftFolded u)
  · funext v
    exact longCodeQuotientLabel_leftInverse (q := q) (R := RR)
      (F.rightTable v) (F.rightFolded v)

/--
For each sampled equality test, native UG satisfaction is exactly equality of
the induced folded-table evaluations.
-/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedEdge_accept_iff_folded_eq
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    (G.nativeFoldedProjectionUG (q := q) hρ).sat ℓ s
      ↔
    (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).leftTable
        (G.source s.1) s.2.2
      =
    (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).rightTable
        (G.target s.1) s.2.1 := by
  constructor
  · intro hsat
    have hquot :
        ℓ (Sum.inl (G.source s.1, Quotient.mk (longCodeConstShiftSetoid q RL) s.2.2))
          =
        ℓ (Sum.inr (G.target s.1, Quotient.mk (longCodeConstShiftSetoid q RR) s.2.1))
          + G.nativeFoldedEdgeOffset s := by
      dsimp [Games.Unique.UG.sat, nativeFoldedProjectionUG, nativeFoldedEdgeSrc,
        nativeFoldedEdgeTgt, nativeFoldedEdgeOffset] at hsat
      dsimp [nativeFoldedEdgeOffset]
      rw [hsat]
      abel
    exact
      (longCodeQuotientLabelToFolded_eq_iff_lr (q := q) (RL := RL) (RR := RR)
        (fun z : LongCodeShiftQuotient q RL =>
          ℓ (Sum.inl (G.source s.1, z)))
        (fun z : LongCodeShiftQuotient q RR =>
          ℓ (Sum.inr (G.target s.1, z)))
        s.2.2 s.2.1).2
        (by simpa [nativeFoldedEdgeOffset] using hquot)
  · intro heq
    have hquot :=
      (longCodeQuotientLabelToFolded_eq_iff_lr (q := q) (RL := RL) (RR := RR)
        (fun z : LongCodeShiftQuotient q RL =>
          ℓ (Sum.inl (G.source s.1, z)))
        (fun z : LongCodeShiftQuotient q RR =>
          ℓ (Sum.inr (G.target s.1, z)))
        s.2.2 s.2.1).1
        (by simpa [nativeFoldedUGLabelingToProofFamily] using heq)
    dsimp [Games.Unique.UG.sat, nativeFoldedProjectionUG, nativeFoldedEdgeSrc,
      nativeFoldedEdgeTgt, nativeFoldedEdgeOffset]
    rw [hquot]
    abel

/-- Satisfaction indicator for the native bipartite folded-query UG. -/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedUGSatIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) : ℝ := by
  classical
  exact if (G.nativeFoldedProjectionUG (q := q) hρ).sat ℓ s then 1 else 0

theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedUGSatIndicator_eq_eqIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    G.nativeFoldedUGSatIndicator (q := q) hρ ℓ s
      =
    if (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).leftTable
          (G.source s.1) s.2.2
        =
        (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).rightTable
          (G.target s.1) s.2.1
      then (1 : ℝ) else 0 := by
  classical
  by_cases hsat : (G.nativeFoldedProjectionUG (q := q) hρ).sat ℓ s
  · have heq := (G.nativeFoldedEdge_accept_iff_folded_eq (q := q) hρ ℓ s).mp hsat
    simp [nativeFoldedUGSatIndicator, hsat, heq]
  · have hne :
        (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).leftTable
            (G.source s.1) s.2.2
          ≠
        (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).rightTable
            (G.target s.1) s.2.1 := by
      intro heq
      exact hsat ((G.nativeFoldedEdge_accept_iff_folded_eq
        (q := q) hρ ℓ s).mpr heq)
    simp [nativeFoldedUGSatIndicator, hsat, hne]

theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUG_satWeight_coe_eq_sum_weight_mul_indicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    ((G.nativeFoldedProjectionUG (q := q) hρ).satWeight ℓ : ℝ)
      =
    ∑ s : G.NativeFoldedEdge q,
      ((G.nativeFoldedProjectionUG (q := q) hρ).w s : ℝ) *
        G.nativeFoldedUGSatIndicator (q := q) hρ ℓ s := by
  classical
  unfold Games.Unique.UG.satWeight nativeFoldedUGSatIndicator
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  by_cases hsat : (G.nativeFoldedProjectionUG (q := q) hρ).sat ℓ s
  · simp [hsat]
  · simp [hsat]

/--
The native bipartite projection Unique Game has exactly the same value as the
folded projection verifier average.
-/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    (G.nativeFoldedProjectionUG (q := q) hρ).val ℓ
      =
    G.foldedProjectionInnerValue (q := q) ρ
      (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ) := by
  classical
  let H := G.nativeFoldedProjectionUG (q := q) hρ
  let F := G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
  have htot : (H.tot : ℝ) = 1 := by
    exact G.nativeFoldedProjectionUG_tot_eq_one (q := q) hρ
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
        ∑ s : G.NativeFoldedEdge q,
          (H.w s : ℝ) * G.nativeFoldedUGSatIndicator (q := q) hρ ℓ s := by
          exact G.nativeFoldedProjectionUG_satWeight_coe_eq_sum_weight_mul_indicator
            (q := q) hρ ℓ
    _ =
        ∑ s : G.NativeFoldedEdge q,
          longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
              (G.proj s.1) s.2.2 s.2.1 *
              (Fintype.card G.E : ℝ)⁻¹ *
              (Fintype.card (LongCodePoint q RR) : ℝ)⁻¹ *
            (if F.leftTable (G.source s.1) s.2.2 =
                F.rightTable (G.target s.1) s.2.1
              then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro s _hs
          dsimp [H, nativeFoldedProjectionUG]
          rw [nativeFoldedUGSatIndicator_eq_eqIndicator (G := G) (q := q) hρ ℓ s]
    _ =
        Probability.avg fun e : G.E =>
          Probability.avg fun y : LongCodePoint q RR =>
            ∑ x : LongCodePoint q RL,
              longCodeProjectionKernelLR (q := q) (RL := RL) (RR := RR) ρ
                (G.proj e) x y *
                if F.leftTable (G.source e) x =
                    F.rightTable (G.target e) y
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
          exact longCodeProjectionPartitionCrossAcceptanceLR_fiberPartition_eq_acceptance
            (q := q) (RL := RL) (RR := RR) ρ (G.proj e)
            (F.leftTable (G.source e)) (F.rightTable (G.target e))

omit [NeZero RL] [NeZero RR] in
/-- Folded projection verifier value only depends on the folded tables. -/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionInnerValue_congr_tables
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (F₀ F₁ : G.FoldedProofFamily q)
    (hL : F₀.leftTable = F₁.leftTable)
    (hR : F₀.rightTable = F₁.rightTable) :
    G.foldedProjectionInnerValue (q := q) ρ F₀ =
      G.foldedProjectionInnerValue (q := q) ρ F₁ := by
  cases F₀ with
  | mk left₀ right₀ leftFold₀ rightFold₀ =>
      cases F₁ with
      | mk left₁ right₁ leftFold₁ rightFold₁ =>
          dsimp at hL hR
          subst left₁
          subst right₁
          rfl

/--
Restricting a folded proof to native quotient-query labels and evaluating it
as a native Unique Game labeling recovers the original folded verifier value.
-/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUG_value_of_foldedProofFamily
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : G.FoldedProofFamily q) :
    (G.nativeFoldedProjectionUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)
      =
    G.foldedProjectionInnerValue (q := q) ρ F := by
  have htables :=
    G.nativeFoldedUGLabelingToProofFamily_leftInverse (q := q) F
  calc
    (G.nativeFoldedProjectionUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)
        =
      G.foldedProjectionInnerValue (q := q) ρ
        (G.nativeFoldedUGLabelingToProofFamily
          (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)) := by
          exact G.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
            (q := q) hρ (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)
    _ = G.foldedProjectionInnerValue (q := q) ρ F := by
          exact G.foldedProjectionInnerValue_congr_tables
            (q := q) (ρ := ρ)
            (G.nativeFoldedUGLabelingToProofFamily
              (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F))
            F htables.1 htables.2

end

end

end UniqueGames.ConstantRegime
