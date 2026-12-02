import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ProjectionBridge
import UniqueGames.ConstantRegime.MixedGrassmann.Projection.SingletonF2
import UniqueGames.ConstantRegime.CompressedQary.ListCover.CommonIndex

/-!
# Honest-prover completeness for the auxiliary native component games

The native component games (`auxiliaryLeftConsistencyGame`, `auxiliaryRightConsistencyGame`,
`auxiliaryProjectionGame`) sample a source query and local noise, then accept by label equality
through `nativeAddValueEquiv (outputShift)`.  After averaging over those variables, the projection
surface is exactly the usual folded cross acceptance.  Thus a satisfied outer projection edge has
honest value `(1 + ρ) / 2`, not `1`.

`auxiliaryNativeMixedGrassmannHonestLabeling labU labV` is the folded dictator: at a patch vertex it
reads the outer label, decodes it through the patch's affine quotient `eval`, and evaluates the
canonical query — the honest long code of the patch-restricted outer label.

`hcompleteComponents_of_outerCompleteness` packages the three component bounds into the
`hcompleteComponents` shape consumed by `AuxiliaryFullAtlasNativeFinalOutputF2`.

The consistency games use pair-dependent common restrictions and normalized sampling.
The identity-transport `= 1` declarations below are false as stated: identity transport
does not express agreement on the common restriction. Their admitted proofs remain distinct
from the common-restriction completeness results.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge
open Boolean

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_honestCompleteness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_honestCompleteness : NeZero 2 := ⟨by decide⟩

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- **The honest folded dictator labeling** from an outer assignment.  At a left/right patch vertex,
decode the outer label through the patch's affine quotient and evaluate the canonical query. -/
def auxiliaryNativeMixedGrassmannHonestLabeling
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel :=
  fun pv =>
    match pv.1 with
    | AuxiliaryMixedGrassmannPatchVertex.left ⟨u, Q⟩ => pv.2.val (Q.eval (labU u))
    | AuxiliaryMixedGrassmannPatchVertex.right ⟨v, patch⟩ => pv.2.val (patch.eval (labV v))

/-- The folded raw table induced by the honest canonical-query labeling is the local dictator at
the patch restriction of the outer label. -/
theorem auxiliaryPatchFoldedLongCodeTable_honest
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) :
    auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) patch =
      match patch with
      | AuxiliaryMixedGrassmannPatchVertex.left p =>
          localQuotientDictator (q := 2) ιA (p.2.eval (labU p.1))
      | AuxiliaryMixedGrassmannPatchVertex.right p =>
          localQuotientDictator (q := 2) ιA (p.2.eval (labV p.1)) := by
  funext x
  rcases patch with p | p
  · simp [auxiliaryPatchFoldedLongCodeTable, auxiliaryPatchFoldedRawTable,
      auxiliaryNativeMixedGrassmannHonestLabeling, SmallQuery.foldExtend,
      SmallQuery.canonQuery, SmallQuery.canonQueryRaw, SmallQuery.queryShift,
      localQuotientDictator, longCodeDictator]
  · simp [auxiliaryPatchFoldedLongCodeTable, auxiliaryPatchFoldedRawTable,
      auxiliaryNativeMixedGrassmannHonestLabeling, SmallQuery.foldExtend,
      SmallQuery.canonQuery, SmallQuery.canonQueryRaw, SmallQuery.queryShift,
      localQuotientDictator, longCodeDictator]

/-- The honest folded raw patch table evaluates a raw query at the patch restriction of the
ambient outer label.  This raw-query form is what the overlap sampler consumes. -/
theorem auxiliaryPatchFoldedRawTable_honest
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (patch : AuxiliaryMixedGrassmannPatchVertex G r) (x : SmallQuery 2 r) :
    auxiliaryPatchFoldedRawTable (G := G) (r := r)
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) patch x =
      match patch with
      | AuxiliaryMixedGrassmannPatchVertex.left p => x (p.2.eval (labU p.1))
      | AuxiliaryMixedGrassmannPatchVertex.right p => x (p.2.eval (labV p.1)) := by
  rcases patch with p | p
  · simp [auxiliaryPatchFoldedRawTable, auxiliaryNativeMixedGrassmannHonestLabeling,
      SmallQuery.foldExtend, SmallQuery.canonQuery, SmallQuery.canonQueryRaw,
      SmallQuery.queryShift]
  · simp [auxiliaryPatchFoldedRawTable, auxiliaryNativeMixedGrassmannHonestLabeling,
      SmallQuery.foldExtend, SmallQuery.canonQuery, SmallQuery.canonQueryRaw,
      SmallQuery.queryShift]

/-- The semantic label space shared by the endpoints of one left full-atlas consistency edge.
For an inter edge it is the functional space on the actual dual intersection; for a fiber edge it
is the functional space on the named common dual image. -/
abbrev AuxiliaryLeftCommonLabel (e : AuxiliaryLeftConsistencyBaseEdge G r) : Type :=
  match e with
  | AuxiliaryLeftConsistencyBaseEdge.inter data =>
      (↥((data.2.leftPatch.dualImageF2 :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ⊓
        (data.2.rightPatch.dualImageF2 :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))) →ₗ[F2] F2)
  | AuxiliaryLeftConsistencyBaseEdge.fiber data =>
      (↥(data.2.W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) →ₗ[F2] F2)

instance instFintypeAuxiliaryLeftCommonLabel
    (e : AuxiliaryLeftConsistencyBaseEdge G r) : Fintype (AuxiliaryLeftCommonLabel e) := by
  classical
  cases e with
  | inter data =>
      simp only [AuxiliaryLeftCommonLabel]
      exact Fintype.ofInjective
        (fun f : AuxiliaryLeftCommonLabel (AuxiliaryLeftConsistencyBaseEdge.inter data) =>
          (f : _ → F2))
        (by
          intro f g h
          ext x
          exact congrFun h x)
  | fiber data =>
      simp only [AuxiliaryLeftCommonLabel]
      exact Fintype.ofInjective
        (fun f : AuxiliaryLeftCommonLabel (AuxiliaryLeftConsistencyBaseEdge.fiber data) =>
          (f : _ → F2))
        (by
          intro f g h
          ext x
          exact congrFun h x)

/-- Restrict a source-patch local label to the common functional space of a left base edge. -/
def auxiliaryLeftCommonSrcLabel (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (a : SmallLabelSpace 2 r) : AuxiliaryLeftCommonLabel e :=
  match e with
  | AuxiliaryLeftConsistencyBaseEdge.inter data =>
      {
        toFun := fun x => fullAtlasPatchLabelFunctional data.2.leftPatch a ⟨x.1, x.2.1⟩
        map_add' := by
          intro x y
          exact (fullAtlasPatchLabelFunctional data.2.leftPatch a).map_add
            ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        map_smul' := by
          intro c x
          exact (fullAtlasPatchLabelFunctional data.2.leftPatch a).map_smul c
            ⟨x.1, x.2.1⟩
      }
  | AuxiliaryLeftConsistencyBaseEdge.fiber data =>
      fullAtlasFiberLabelFunctional data.2.p1 a

/-- Restrict a target-patch local label to the common functional space of a left base edge. -/
def auxiliaryLeftCommonTgtLabel (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (a : SmallLabelSpace 2 r) : AuxiliaryLeftCommonLabel e :=
  match e with
  | AuxiliaryLeftConsistencyBaseEdge.inter data =>
      {
        toFun := fun x => fullAtlasPatchLabelFunctional data.2.rightPatch a ⟨x.1, x.2.2⟩
        map_add' := by
          intro x y
          exact (fullAtlasPatchLabelFunctional data.2.rightPatch a).map_add
            ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
        map_smul' := by
          intro c x
          exact (fullAtlasPatchLabelFunctional data.2.rightPatch a).map_smul c
            ⟨x.1, x.2.2⟩
      }
  | AuxiliaryLeftConsistencyBaseEdge.fiber data =>
      fullAtlasFiberLabelFunctional data.2.p2 a

/-- The two honest patch labels induce the same functional on the actual common dual space. -/
theorem auxiliaryLeftCommonLabel_honest_eq
    (e : AuxiliaryLeftConsistencyBaseEdge G r) (labU : G.LeftLabeling) :
    auxiliaryLeftCommonSrcLabel e
        ((AuxiliaryLeftConsistencyBaseEdge.srcPatch e).2.eval
          (labU (AuxiliaryLeftConsistencyBaseEdge.srcPatch e).1)) =
      auxiliaryLeftCommonTgtLabel e
        ((AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).2.eval
          (labU (AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).1)) := by
  rcases e with data | data
  · rcases data with ⟨u, pair⟩
    change
      auxiliaryLeftCommonSrcLabel (AuxiliaryLeftConsistencyBaseEdge.inter (u, pair))
          (pair.leftPatch.eval (labU u)) =
        auxiliaryLeftCommonTgtLabel (AuxiliaryLeftConsistencyBaseEdge.inter (u, pair))
          (pair.rightPatch.eval (labU u))
    apply LinearMap.ext
    intro x
    exact fullAtlasPatchLabelFunctional_eval_agreeOnInf
      pair.leftPatch pair.rightPatch (labU u) x.1 x.2.1 x.2.2
  · rcases data with ⟨u, pair⟩
    change
      auxiliaryLeftCommonSrcLabel (AuxiliaryLeftConsistencyBaseEdge.fiber (u, pair))
          (pair.p1.1.eval (labU u)) =
        auxiliaryLeftCommonTgtLabel (AuxiliaryLeftConsistencyBaseEdge.fiber (u, pair))
          (pair.p2.1.eval (labU u))
    exact (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p1 (labU u)).trans
      (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p2 (labU u)).symm

/-- Canonical finite coordinates for the common functional label space of one left base edge. -/
def auxiliaryLeftCommonLabelEquiv (e : AuxiliaryLeftConsistencyBaseEdge G r) :
    AuxiliaryLeftCommonLabel e ≃ Fin (Fintype.card (AuxiliaryLeftCommonLabel e)) :=
  Fintype.equivFin (AuxiliaryLeftCommonLabel e)

/-- Finite common raw queries are the ordinary long-code cube on the common functional labels. -/
def auxiliaryLeftCommonQueryEquiv (e : AuxiliaryLeftConsistencyBaseEdge G r) :
    (AuxiliaryLeftCommonLabel e → F2) ≃
      LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel e)) where
  toFun x i := x ((auxiliaryLeftCommonLabelEquiv e).symm i)
  invFun x a := x (auxiliaryLeftCommonLabelEquiv e a)
  left_inv x := by
    funext a
    simp
  right_inv x := by
    funext i
    simp

/-- Pull a common raw query back to the source patch's complete local label space. -/
def auxiliaryLeftCommonSrcQuery (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (x : AuxiliaryLeftCommonLabel e → F2) : SmallQuery 2 r :=
  fun a => x (auxiliaryLeftCommonSrcLabel e a)

/-- Pull a common raw query back to the target patch's complete local label space. -/
def auxiliaryLeftCommonTgtQuery (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (x : AuxiliaryLeftCommonLabel e → F2) : SmallQuery 2 r :=
  fun a => x (auxiliaryLeftCommonTgtLabel e a)

/-- Pair-dependent common-query pullback preserves the honest table value before noise. -/
theorem auxiliaryLeftCommonQuery_honest_agrees
    (e : AuxiliaryLeftConsistencyBaseEdge G r) (labU : G.LeftLabeling)
    (x : AuxiliaryLeftCommonLabel e → F2) :
    auxiliaryLeftCommonSrcQuery e x
        ((AuxiliaryLeftConsistencyBaseEdge.srcPatch e).2.eval
          (labU (AuxiliaryLeftConsistencyBaseEdge.srcPatch e).1)) =
      auxiliaryLeftCommonTgtQuery e x
        ((AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).2.eval
          (labU (AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).1)) := by
  exact congrArg x (auxiliaryLeftCommonLabel_honest_eq e labU)

/-- The source patch table, viewed only through queries pulled back from the common functional
space.  This is the corrected left sampled-edge source table. -/
def auxiliaryLeftCommonSrcTable
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFunc 2 (Fintype.card (AuxiliaryLeftCommonLabel e)) :=
  fun x =>
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
      (auxiliaryLeftPatchVertex (G := G) (r := r)
        (AuxiliaryLeftConsistencyBaseEdge.srcPatch e).2)
      (auxiliaryLeftCommonSrcQuery e ((auxiliaryLeftCommonQueryEquiv e).symm x))

/-- The target patch table, viewed only through queries pulled back from the common functional
space.  This is the corrected left sampled-edge target table. -/
def auxiliaryLeftCommonTgtTable
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFunc 2 (Fintype.card (AuxiliaryLeftCommonLabel e)) :=
  fun x =>
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
      (auxiliaryLeftPatchVertex (G := G) (r := r)
        (AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).2)
      (auxiliaryLeftCommonTgtQuery e ((auxiliaryLeftCommonQueryEquiv e).symm x))

/-- Corrected local left consistency value: apply the ordinary noisy cross test only after both
patch tables have been restricted to the pair's common functional label space. -/
def auxiliaryLeftCommonRestrictionLocalValue
    (e : AuxiliaryLeftConsistencyBaseEdge G r) (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  localQuotientCrossAcceptance (q := 2) (auxiliaryLeftCommonLabelEquiv e)
    (Equiv.refl (AuxiliaryLeftCommonLabel e)) ρ
    (auxiliaryLeftCommonSrcTable e ℓ) (auxiliaryLeftCommonTgtTable e ℓ)

/-- Normalized aggregate value of the corrected left common-restriction consistency surface. -/
def auxiliaryLeftCommonRestrictionValue
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal) (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
    (baseWeight e : ℝ) * auxiliaryLeftCommonRestrictionLocalValue e ρ ℓ

/-- On the honest labeling, the corrected source table is the dictator indexed by the source
patch label restricted to the common functional space. -/
theorem auxiliaryLeftCommonSrcTable_honest
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryLeftCommonSrcTable e
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      localQuotientDictator (q := 2) (auxiliaryLeftCommonLabelEquiv e)
        (auxiliaryLeftCommonSrcLabel e
          ((AuxiliaryLeftConsistencyBaseEdge.srcPatch e).2.eval
            (labU (AuxiliaryLeftConsistencyBaseEdge.srcPatch e).1))) := by
  funext x
  rw [show auxiliaryLeftCommonSrcTable e
      (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) x =
        auxiliaryPatchFoldedRawTable (G := G) (r := r)
          (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV)
          (auxiliaryLeftPatchVertex (G := G) (r := r)
            (AuxiliaryLeftConsistencyBaseEdge.srcPatch e).2)
          (auxiliaryLeftCommonSrcQuery e ((auxiliaryLeftCommonQueryEquiv e).symm x)) by rfl]
  rw [auxiliaryPatchFoldedRawTable_honest]
  rfl

/-- On the honest labeling, the corrected target table is the dictator indexed by the target
patch label restricted to the same common functional space. -/
theorem auxiliaryLeftCommonTgtTable_honest
    (e : AuxiliaryLeftConsistencyBaseEdge G r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryLeftCommonTgtTable e
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      localQuotientDictator (q := 2) (auxiliaryLeftCommonLabelEquiv e)
        (auxiliaryLeftCommonTgtLabel e
          ((AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).2.eval
            (labU (AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).1))) := by
  funext x
  rw [show auxiliaryLeftCommonTgtTable e
      (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) x =
        auxiliaryPatchFoldedRawTable (G := G) (r := r)
          (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV)
          (auxiliaryLeftPatchVertex (G := G) (r := r)
            (AuxiliaryLeftConsistencyBaseEdge.tgtPatch e).2)
          (auxiliaryLeftCommonTgtQuery e ((auxiliaryLeftCommonQueryEquiv e).symm x)) by rfl]
  rw [auxiliaryPatchFoldedRawTable_honest]
  rfl

/-- After restriction to the common dual functional space,
one honest left consistency edge has exactly the binary noisy-dictator acceptance value. -/
theorem auxiliaryLeftCommonRestrictionLocalValue_honest_eq
    (e : AuxiliaryLeftConsistencyBaseEdge G r) (ρ : ℝ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryLeftCommonRestrictionLocalValue e ρ
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
  rw [auxiliaryLeftCommonRestrictionLocalValue,
    auxiliaryLeftCommonSrcTable_honest, auxiliaryLeftCommonTgtTable_honest,
    auxiliaryLeftCommonLabel_honest_eq]
  exact localQuotientCrossAcceptance_honest_dictators_eq
    (q := 2) (auxiliaryLeftCommonLabelEquiv e)
      (Equiv.refl (AuxiliaryLeftCommonLabel e)) ρ _

/-- Normalizing the left full-atlas base distribution preserves
the exact honest binary noisy-dictator value; the complete base-edge average is retained. -/
theorem auxiliaryLeftCommonRestrictionValue_honest_eq
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    (ρ : ℝ) (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryLeftCommonRestrictionValue baseWeight ρ
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
  classical
  unfold auxiliaryLeftCommonRestrictionValue
  simp_rw [auxiliaryLeftCommonRestrictionLocalValue_honest_eq]
  calc
    (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
        (baseWeight e : ℝ) *
          ((1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ))) =
        ((1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ)) *
          ∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _he
            ring
    _ = (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
          rw [hbase]
          ring

/-- The paper's `1 - epsilon_loc` left completeness endpoint follows from the exact binary local
noise value, with no pointwise identification of the two complete patch label spaces. -/
theorem auxiliaryLeftCommonRestrictionValue_honest_ge
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    {ρ εloc : ℝ} (hlocal : (1 - ρ) / 2 ≤ εloc)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    1 - εloc ≤
      auxiliaryLeftCommonRestrictionValue baseWeight ρ
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) := by
  rw [auxiliaryLeftCommonRestrictionValue_honest_eq baseWeight hbase ρ labU labV]
  norm_num at hlocal ⊢
  linarith

/-- The nonnegative long-code kernel mass used by the common-restriction component games. -/
def auxiliaryLongCodeKernelWeight {R : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (x y : LongCodePoint 2 R) : NNReal :=
  ⟨longCodeKernel (q := 2) (R := R) ρ x y,
    longCodeKernel_nonneg_of_unitInterval hρ x y⟩

/-- A left common-restriction edge retains its base edge and the exact correlated query pair on
that edge's dependent common functional label space. -/
abbrev AuxiliaryLeftCommonSampledEdge
    (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  Σ e : AuxiliaryLeftConsistencyBaseEdge G r,
    LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel e)) ×
      LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel e))

/-- Pull the sampled left query back from the common label space to the source patch. -/
def auxiliaryLeftCommonSampledSrcRaw
    (e : AuxiliaryLeftCommonSampledEdge G r) : SmallQuery 2 r :=
  auxiliaryLeftCommonSrcQuery e.1
    ((auxiliaryLeftCommonQueryEquiv e.1).symm e.2.1)

/-- Pull the sampled right query back from the common label space to the target patch. -/
def auxiliaryLeftCommonSampledTgtRaw
    (e : AuxiliaryLeftCommonSampledEdge G r) : SmallQuery 2 r :=
  auxiliaryLeftCommonTgtQuery e.1
    ((auxiliaryLeftCommonQueryEquiv e.1).symm e.2.2)

/-- Source native vertex of a left common-restriction sampled edge. -/
def auxiliaryLeftCommonSampledSrc
    (e : AuxiliaryLeftCommonSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  (auxiliaryLeftPatchVertex (G := G) (r := r)
      (AuxiliaryLeftConsistencyBaseEdge.srcPatch e.1).2,
    SmallQuery.canonQuery (auxiliaryLeftCommonSampledSrcRaw e))

/-- Target native vertex of a left common-restriction sampled edge. -/
def auxiliaryLeftCommonSampledTgt
    (e : AuxiliaryLeftCommonSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  (auxiliaryLeftPatchVertex (G := G) (r := r)
      (AuxiliaryLeftConsistencyBaseEdge.tgtPatch e.1).2,
    SmallQuery.canonQuery (auxiliaryLeftCommonSampledTgtRaw e))

/-- Fold shift that converts equality of raw restricted-table values into the native constraint. -/
def auxiliaryLeftCommonSampledOutputShift
    (e : AuxiliaryLeftCommonSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannLabel :=
  SmallQuery.queryShift (auxiliaryLeftCommonSampledSrcRaw e) -
    SmallQuery.queryShift (auxiliaryLeftCommonSampledTgtRaw e)

/-- Joint base/query/kernel weight of one left common-restriction sampled edge. -/
def auxiliaryLeftCommonSampledWeight
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (e : AuxiliaryLeftCommonSampledEdge G r) : NNReal :=
  baseWeight e.1 * uniformObservationWeight e.2.1 *
    auxiliaryLongCodeKernelWeight hρ e.2.1 e.2.2

/-- The genuine auxiliary left consistency game on pair-dependent common restrictions. -/
def auxiliaryLeftCommonRestrictionGame
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (LeftConsistencyEdge (AuxiliaryLeftCommonSampledEdge G r)) where
  src e := auxiliaryLeftCommonSampledSrc e.edge
  tgt e := auxiliaryLeftCommonSampledTgt e.edge
  π e := nativeAddValueEquiv (auxiliaryLeftCommonSampledOutputShift e.edge)
  w e := auxiliaryLeftCommonSampledWeight hρ baseWeight e.edge

/-- The complete dependent query-pair mass reduces exactly to the left base-edge mass. -/
theorem auxiliaryLeftCommonSampledWeight_sum_eq_baseWeight_sum
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal) :
    (∑ e : AuxiliaryLeftCommonSampledEdge G r,
      (auxiliaryLeftCommonSampledWeight hρ baseWeight e : ℝ)) =
      ∑ base : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight base : ℝ) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro base _hbase
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
        ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
          (auxiliaryLeftCommonSampledWeight hρ baseWeight ⟨base, x, y⟩ : ℝ)) =
        ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
          ((baseWeight base : ℝ) * (uniformObservationWeight x : ℝ)) *
            ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
              longCodeKernel (q := 2) ρ x y := by
          apply Finset.sum_congr rfl
          intro x _hx
          change
            (∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
              (baseWeight base : ℝ) * (uniformObservationWeight x : ℝ) *
                longCodeKernel (q := 2) ρ x y) =
              ((baseWeight base : ℝ) * (uniformObservationWeight x : ℝ)) *
                ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
                  longCodeKernel (q := 2) ρ x y
          rw [Finset.mul_sum]
    _ = ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
          (baseWeight base : ℝ) * (uniformObservationWeight x : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [sum_longCodeKernel_eq_one]
          ring
    _ = (baseWeight base : ℝ) *
        ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
          (uniformObservationWeight x : ℝ) := by
          rw [Finset.mul_sum]
    _ = (baseWeight base : ℝ) := by
          rw [uniformObservationWeight_sum_eq_one]
          ring

/-- A normalized left base distribution makes the common-restriction game have total mass one. -/
theorem auxiliaryLeftCommonRestrictionGame_tot_eq_one
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1) :
    ((auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ baseWeight).tot : ℝ) = 1 := by
  classical
  dsimp [auxiliaryLeftCommonRestrictionGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : LeftConsistencyEdge (AuxiliaryLeftCommonSampledEdge G r),
          (auxiliaryLeftCommonSampledWeight hρ baseWeight e.edge : ℝ)) =
        ∑ e : AuxiliaryLeftCommonSampledEdge G r,
          (auxiliaryLeftCommonSampledWeight hρ baseWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyEdge.equiv (AuxiliaryLeftCommonSampledEdge G r))
      (fun e : LeftConsistencyEdge (AuxiliaryLeftCommonSampledEdge G r) =>
        (auxiliaryLeftCommonSampledWeight hρ baseWeight e.edge : ℝ))
      (fun e : AuxiliaryLeftCommonSampledEdge G r =>
        (auxiliaryLeftCommonSampledWeight hρ baseWeight e : ℝ))
      (by intro e; rfl)
  rw [hwrap, auxiliaryLeftCommonSampledWeight_sum_eq_baseWeight_sum hρ baseWeight, hbase]

/-- Satisfaction of a sampled left common-restriction edge is exactly equality of the two
restricted folded-table entries at its correlated query pair. -/
theorem auxiliaryLeftCommonRestrictionGame_sat_iff_table_eq
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryLeftCommonSampledEdge G r) :
    (auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ baseWeight).sat ℓ
        ({edge := e}) ↔
      auxiliaryLeftCommonSrcTable e.1 ℓ e.2.1 =
        auxiliaryLeftCommonTgtTable e.1 ℓ e.2.2 := by
  simp only [Games.Unique.UG.sat, auxiliaryLeftCommonRestrictionGame,
    auxiliaryLeftCommonSampledSrc, auxiliaryLeftCommonSampledTgt,
    auxiliaryLeftCommonSampledOutputShift, auxiliaryLeftCommonSampledSrcRaw,
    auxiliaryLeftCommonSampledTgtRaw, nativeAddValueEquiv, Equiv.coe_fn_mk]
  unfold auxiliaryLeftCommonSrcTable auxiliaryLeftCommonTgtTable
  unfold auxiliaryPatchFoldedRawTable
  simp only [SmallQuery.foldExtend]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    linear_combination -h

/-- The weighted equality indicators of the sampled left game are exactly the compiled local
cross-acceptance aggregate. -/
theorem auxiliaryLeftCommonWeightedIndicator_eq_restrictionValue
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (∑ e : AuxiliaryLeftCommonSampledEdge G r,
      (auxiliaryLeftCommonSampledWeight hρ baseWeight e : ℝ) *
        if auxiliaryLeftCommonSrcTable e.1 ℓ e.2.1 =
            auxiliaryLeftCommonTgtTable e.1 ℓ e.2.2 then 1 else 0) =
      auxiliaryLeftCommonRestrictionValue baseWeight ρ ℓ := by
  classical
  unfold auxiliaryLeftCommonRestrictionValue
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro base _hbase
  rw [Fintype.sum_prod_type]
  unfold auxiliaryLeftCommonRestrictionLocalValue
  rw [localQuotientCrossAcceptance_eq_avg_kernel_eqIndicator]
  have htransport :
      localQuotientTransportTable (q := 2) (auxiliaryLeftCommonLabelEquiv base)
          (Equiv.refl (AuxiliaryLeftCommonLabel base))
          (auxiliaryLeftCommonTgtTable base ℓ) =
        auxiliaryLeftCommonTgtTable base ℓ := by
    funext y
    unfold localQuotientTransportTable
    congr 1
    funext i
    simp [longCodePermutePoint, localQuotientTransportFin]
  rw [htransport]
  unfold Probability.avg auxiliaryLeftCommonSampledWeight uniformObservationWeight
    auxiliaryLongCodeKernelWeight
  change
    (∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
      ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
        (baseWeight base : ℝ) *
          (Fintype.card
            (LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base))) : ℝ)⁻¹ *
          longCodeKernel (q := 2) ρ x y *
          if auxiliaryLeftCommonSrcTable base ℓ x =
              auxiliaryLeftCommonTgtTable base ℓ y then 1 else 0) =
      (baseWeight base : ℝ) *
        ((∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
          ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
            longCodeKernel (q := 2) ρ x y *
              if auxiliaryLeftCommonSrcTable base ℓ x =
                  auxiliaryLeftCommonTgtTable base ℓ y then 1 else 0) /
          (Fintype.card
            (LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base))) : ℝ))
  rw [div_eq_mul_inv]
  calc
    _ = ((baseWeight base : ℝ) *
          (Fintype.card
            (LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base))) : ℝ)⁻¹) *
          ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
            ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryLeftCommonLabel base)),
              longCodeKernel (q := 2) ρ x y *
                if auxiliaryLeftCommonSrcTable base ℓ x =
                    auxiliaryLeftCommonTgtTable base ℓ y then 1 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _hy
          ring
    _ = _ := by ring

/-- The satisfied mass of the left common-restriction game is its cross-acceptance aggregate. -/
theorem auxiliaryLeftCommonRestrictionGame_satWeight_eq_restrictionValue
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ((auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ baseWeight).satWeight ℓ : ℝ) =
      auxiliaryLeftCommonRestrictionValue baseWeight ρ ℓ := by
  classical
  let game := auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ baseWeight
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : LeftConsistencyEdge (AuxiliaryLeftCommonSampledEdge G r),
          (((if game.sat ℓ e then game.w e else 0) : NNReal) : ℝ)) =
        ∑ e : AuxiliaryLeftCommonSampledEdge G r,
          (((if game.sat ℓ ({edge := e}) then game.w ({edge := e}) else 0) : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyEdge.equiv (AuxiliaryLeftCommonSampledEdge G r))
      (fun e : LeftConsistencyEdge (AuxiliaryLeftCommonSampledEdge G r) =>
        (((if game.sat ℓ e then game.w e else 0) : NNReal) : ℝ))
      (fun e : AuxiliaryLeftCommonSampledEdge G r =>
        (((if game.sat ℓ ({edge := e}) then game.w ({edge := e}) else 0) : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  rw [← auxiliaryLeftCommonWeightedIndicator_eq_restrictionValue hρ baseWeight ℓ]
  apply Finset.sum_congr rfl
  intro e _he
  -- Rewriting under `ite` must also update `Games.Unique.UG.satDecidable`: this
  -- instance mentions the proposition being rewritten, so the motive is ill-typed.
  -- `if_congr` rewrites the condition together with its `Decidable` argument.
  rw [if_congr (auxiliaryLeftCommonRestrictionGame_sat_iff_table_eq hρ baseWeight ℓ e) rfl rfl]
  by_cases h :
      auxiliaryLeftCommonSrcTable e.1 ℓ e.2.1 =
        auxiliaryLeftCommonTgtTable e.1 ℓ e.2.2
  · simp [h]
    rfl
  · simp [h]

/-- The normalized left common-restriction UG has the common-restriction aggregate as its value. -/
theorem auxiliaryLeftCommonRestrictionGame_value_eq_restrictionValue
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ baseWeight).val ℓ =
      auxiliaryLeftCommonRestrictionValue baseWeight ρ ℓ := by
  let game := auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ baseWeight
  have htot : (game.tot : ℝ) = 1 :=
    auxiliaryLeftCommonRestrictionGame_tot_eq_one hρ baseWeight hbase
  have hpos : 0 < (game.tot : ℝ) := by
    rw [htot]
    norm_num
  rw [Games.Unique.UG.val_eq_div_of_tot_pos game ℓ hpos, htot, div_one]
  exact auxiliaryLeftCommonRestrictionGame_satWeight_eq_restrictionValue hρ baseWeight ℓ

/-- The semantic label space shared by the endpoints of one right full-atlas consistency edge.
For an inter edge it is the functional space on the actual dual intersection; for a fiber edge it
is the functional space on the named common dual image. -/
abbrev AuxiliaryRightCommonLabel (e : AuxiliaryRightConsistencyBaseEdge G r) : Type :=
  match e with
  | AuxiliaryRightConsistencyBaseEdge.inter data =>
      (↥((data.2.leftPatch.dualImageF2 :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b))) ⊓
        (data.2.rightPatch.dualImageF2 :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))) →ₗ[F2] F2)
  | AuxiliaryRightConsistencyBaseEdge.fiber data =>
      (↥(data.2.W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b))) →ₗ[F2] F2)

instance instFintypeAuxiliaryRightCommonLabel
    (e : AuxiliaryRightConsistencyBaseEdge G r) : Fintype (AuxiliaryRightCommonLabel e) := by
  classical
  cases e with
  | inter data =>
      simp only [AuxiliaryRightCommonLabel]
      exact Fintype.ofInjective
        (fun f : AuxiliaryRightCommonLabel (AuxiliaryRightConsistencyBaseEdge.inter data) =>
          (f : _ → F2))
        (by
          intro f g h
          ext x
          exact congrFun h x)
  | fiber data =>
      simp only [AuxiliaryRightCommonLabel]
      exact Fintype.ofInjective
        (fun f : AuxiliaryRightCommonLabel (AuxiliaryRightConsistencyBaseEdge.fiber data) =>
          (f : _ → F2))
        (by
          intro f g h
          ext x
          exact congrFun h x)

/-- Restrict a source-patch local label to the common functional space of a right base edge. -/
def auxiliaryRightCommonSrcLabel (e : AuxiliaryRightConsistencyBaseEdge G r)
    (a : SmallLabelSpace 2 r) : AuxiliaryRightCommonLabel e :=
  match e with
  | AuxiliaryRightConsistencyBaseEdge.inter data =>
      {
        toFun := fun x => fullAtlasPatchLabelFunctional data.2.leftPatch a ⟨x.1, x.2.1⟩
        map_add' := by
          intro x y
          exact (fullAtlasPatchLabelFunctional data.2.leftPatch a).map_add
            ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        map_smul' := by
          intro c x
          exact (fullAtlasPatchLabelFunctional data.2.leftPatch a).map_smul c
            ⟨x.1, x.2.1⟩
      }
  | AuxiliaryRightConsistencyBaseEdge.fiber data =>
      fullAtlasFiberLabelFunctional data.2.p1 a

/-- Restrict a target-patch local label to the common functional space of a right base edge. -/
def auxiliaryRightCommonTgtLabel (e : AuxiliaryRightConsistencyBaseEdge G r)
    (a : SmallLabelSpace 2 r) : AuxiliaryRightCommonLabel e :=
  match e with
  | AuxiliaryRightConsistencyBaseEdge.inter data =>
      {
        toFun := fun x => fullAtlasPatchLabelFunctional data.2.rightPatch a ⟨x.1, x.2.2⟩
        map_add' := by
          intro x y
          exact (fullAtlasPatchLabelFunctional data.2.rightPatch a).map_add
            ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
        map_smul' := by
          intro c x
          exact (fullAtlasPatchLabelFunctional data.2.rightPatch a).map_smul c
            ⟨x.1, x.2.2⟩
      }
  | AuxiliaryRightConsistencyBaseEdge.fiber data =>
      fullAtlasFiberLabelFunctional data.2.p2 a

/-- The two honest right patch labels induce the same functional on their common dual space. -/
theorem auxiliaryRightCommonLabel_honest_eq
    (e : AuxiliaryRightConsistencyBaseEdge G r) (labV : G.RightLabeling) :
    auxiliaryRightCommonSrcLabel e
        ((AuxiliaryRightConsistencyBaseEdge.srcPatch e).2.eval
          (labV (AuxiliaryRightConsistencyBaseEdge.srcPatch e).1)) =
      auxiliaryRightCommonTgtLabel e
        ((AuxiliaryRightConsistencyBaseEdge.tgtPatch e).2.eval
          (labV (AuxiliaryRightConsistencyBaseEdge.tgtPatch e).1)) := by
  rcases e with data | data
  · rcases data with ⟨v, pair⟩
    change
      auxiliaryRightCommonSrcLabel (AuxiliaryRightConsistencyBaseEdge.inter (v, pair))
          (pair.leftPatch.eval (labV v)) =
        auxiliaryRightCommonTgtLabel (AuxiliaryRightConsistencyBaseEdge.inter (v, pair))
          (pair.rightPatch.eval (labV v))
    apply LinearMap.ext
    intro x
    exact fullAtlasPatchLabelFunctional_eval_agreeOnInf
      pair.leftPatch pair.rightPatch (labV v) x.1 x.2.1 x.2.2
  · rcases data with ⟨v, pair⟩
    change
      auxiliaryRightCommonSrcLabel (AuxiliaryRightConsistencyBaseEdge.fiber (v, pair))
          (pair.p1.1.eval (labV v)) =
        auxiliaryRightCommonTgtLabel (AuxiliaryRightConsistencyBaseEdge.fiber (v, pair))
          (pair.p2.1.eval (labV v))
    exact (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p1 (labV v)).trans
      (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p2 (labV v)).symm

/-- Canonical finite coordinates for the common functional label space of one right base edge. -/
def auxiliaryRightCommonLabelEquiv (e : AuxiliaryRightConsistencyBaseEdge G r) :
    AuxiliaryRightCommonLabel e ≃ Fin (Fintype.card (AuxiliaryRightCommonLabel e)) :=
  Fintype.equivFin (AuxiliaryRightCommonLabel e)

/-- Finite common raw queries are the ordinary long-code cube on the right common labels. -/
def auxiliaryRightCommonQueryEquiv (e : AuxiliaryRightConsistencyBaseEdge G r) :
    (AuxiliaryRightCommonLabel e → F2) ≃
      LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel e)) where
  toFun x i := x ((auxiliaryRightCommonLabelEquiv e).symm i)
  invFun x a := x (auxiliaryRightCommonLabelEquiv e a)
  left_inv x := by
    funext a
    simp
  right_inv x := by
    funext i
    simp

/-- Pull a common raw query back to the source right patch's complete local label space. -/
def auxiliaryRightCommonSrcQuery (e : AuxiliaryRightConsistencyBaseEdge G r)
    (x : AuxiliaryRightCommonLabel e → F2) : SmallQuery 2 r :=
  fun a => x (auxiliaryRightCommonSrcLabel e a)

/-- Pull a common raw query back to the target right patch's complete local label space. -/
def auxiliaryRightCommonTgtQuery (e : AuxiliaryRightConsistencyBaseEdge G r)
    (x : AuxiliaryRightCommonLabel e → F2) : SmallQuery 2 r :=
  fun a => x (auxiliaryRightCommonTgtLabel e a)

/-- Pair-dependent right common-query pullback preserves the honest table value before noise. -/
theorem auxiliaryRightCommonQuery_honest_agrees
    (e : AuxiliaryRightConsistencyBaseEdge G r) (labV : G.RightLabeling)
    (x : AuxiliaryRightCommonLabel e → F2) :
    auxiliaryRightCommonSrcQuery e x
        ((AuxiliaryRightConsistencyBaseEdge.srcPatch e).2.eval
          (labV (AuxiliaryRightConsistencyBaseEdge.srcPatch e).1)) =
      auxiliaryRightCommonTgtQuery e x
        ((AuxiliaryRightConsistencyBaseEdge.tgtPatch e).2.eval
          (labV (AuxiliaryRightConsistencyBaseEdge.tgtPatch e).1)) := by
  exact congrArg x (auxiliaryRightCommonLabel_honest_eq e labV)

/-- The right source patch table, restricted to queries from the common functional space. -/
def auxiliaryRightCommonSrcTable
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFunc 2 (Fintype.card (AuxiliaryRightCommonLabel e)) :=
  fun x =>
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
      (auxiliaryRightPatchVertex (G := G) (r := r)
        (AuxiliaryRightConsistencyBaseEdge.srcPatch e).2)
      (auxiliaryRightCommonSrcQuery e ((auxiliaryRightCommonQueryEquiv e).symm x))

/-- The right target patch table, restricted to queries from the common functional space. -/
def auxiliaryRightCommonTgtTable
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    LongCodeFunc 2 (Fintype.card (AuxiliaryRightCommonLabel e)) :=
  fun x =>
    auxiliaryPatchFoldedRawTable (G := G) (r := r) ℓ
      (auxiliaryRightPatchVertex (G := G) (r := r)
        (AuxiliaryRightConsistencyBaseEdge.tgtPatch e).2)
      (auxiliaryRightCommonTgtQuery e ((auxiliaryRightCommonQueryEquiv e).symm x))

/-- Corrected local right consistency value after restricting to the common functional space. -/
def auxiliaryRightCommonRestrictionLocalValue
    (e : AuxiliaryRightConsistencyBaseEdge G r) (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  localQuotientCrossAcceptance (q := 2) (auxiliaryRightCommonLabelEquiv e)
    (Equiv.refl (AuxiliaryRightCommonLabel e)) ρ
    (auxiliaryRightCommonSrcTable e ℓ) (auxiliaryRightCommonTgtTable e ℓ)

/-- Normalized aggregate value of the corrected right common-restriction consistency surface. -/
def auxiliaryRightCommonRestrictionValue
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal) (ρ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : AuxiliaryRightConsistencyBaseEdge G r,
    (baseWeight e : ℝ) * auxiliaryRightCommonRestrictionLocalValue e ρ ℓ

/-- On the honest labeling, the corrected right source table is the appropriate dictator. -/
theorem auxiliaryRightCommonSrcTable_honest
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryRightCommonSrcTable e
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      localQuotientDictator (q := 2) (auxiliaryRightCommonLabelEquiv e)
        (auxiliaryRightCommonSrcLabel e
          ((AuxiliaryRightConsistencyBaseEdge.srcPatch e).2.eval
            (labV (AuxiliaryRightConsistencyBaseEdge.srcPatch e).1))) := by
  funext x
  rw [show auxiliaryRightCommonSrcTable e
      (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) x =
        auxiliaryPatchFoldedRawTable (G := G) (r := r)
          (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV)
          (auxiliaryRightPatchVertex (G := G) (r := r)
            (AuxiliaryRightConsistencyBaseEdge.srcPatch e).2)
          (auxiliaryRightCommonSrcQuery e ((auxiliaryRightCommonQueryEquiv e).symm x)) by rfl]
  rw [auxiliaryPatchFoldedRawTable_honest]
  rfl

/-- On the honest labeling, the corrected right target table is the same restricted dictator. -/
theorem auxiliaryRightCommonTgtTable_honest
    (e : AuxiliaryRightConsistencyBaseEdge G r)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryRightCommonTgtTable e
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      localQuotientDictator (q := 2) (auxiliaryRightCommonLabelEquiv e)
        (auxiliaryRightCommonTgtLabel e
          ((AuxiliaryRightConsistencyBaseEdge.tgtPatch e).2.eval
            (labV (AuxiliaryRightConsistencyBaseEdge.tgtPatch e).1))) := by
  funext x
  rw [show auxiliaryRightCommonTgtTable e
      (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) x =
        auxiliaryPatchFoldedRawTable (G := G) (r := r)
          (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV)
          (auxiliaryRightPatchVertex (G := G) (r := r)
            (AuxiliaryRightConsistencyBaseEdge.tgtPatch e).2)
          (auxiliaryRightCommonTgtQuery e ((auxiliaryRightCommonQueryEquiv e).symm x)) by rfl]
  rw [auxiliaryPatchFoldedRawTable_honest]
  rfl

/-- The common-restricted honest right edge has the exact binary
noisy-dictator acceptance value. -/
theorem auxiliaryRightCommonRestrictionLocalValue_honest_eq
    (e : AuxiliaryRightConsistencyBaseEdge G r) (ρ : ℝ)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryRightCommonRestrictionLocalValue e ρ
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
  rw [auxiliaryRightCommonRestrictionLocalValue,
    auxiliaryRightCommonSrcTable_honest, auxiliaryRightCommonTgtTable_honest,
    auxiliaryRightCommonLabel_honest_eq]
  exact localQuotientCrossAcceptance_honest_dictators_eq
    (q := 2) (auxiliaryRightCommonLabelEquiv e)
      (Equiv.refl (AuxiliaryRightCommonLabel e)) ρ _

/-- The normalized right base average preserves the exact
honest binary noisy-dictator value. -/
theorem auxiliaryRightCommonRestrictionValue_honest_eq
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    (ρ : ℝ) (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    auxiliaryRightCommonRestrictionValue baseWeight ρ
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) =
      (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
  classical
  unfold auxiliaryRightCommonRestrictionValue
  simp_rw [auxiliaryRightCommonRestrictionLocalValue_honest_eq]
  calc
    (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
        (baseWeight e : ℝ) *
          ((1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ))) =
        ((1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ)) *
          ∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _he
            ring
    _ = (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
          rw [hbase]
          ring

/-- The paper's `1 - epsilon_loc` right completeness endpoint follows from the exact local value. -/
theorem auxiliaryRightCommonRestrictionValue_honest_ge
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    {ρ εloc : ℝ} (hlocal : (1 - ρ) / 2 ≤ εloc)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    1 - εloc ≤
      auxiliaryRightCommonRestrictionValue baseWeight ρ
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) := by
  rw [auxiliaryRightCommonRestrictionValue_honest_eq baseWeight hbase ρ labU labV]
  norm_num at hlocal ⊢
  linarith

/-- A right common-restriction edge retains its base edge and the exact correlated query pair on
that edge's dependent common functional label space. -/
abbrev AuxiliaryRightCommonSampledEdge
    (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  Σ e : AuxiliaryRightConsistencyBaseEdge G r,
    LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel e)) ×
      LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel e))

/-- Pull the sampled query back from the common label space to the source right patch. -/
def auxiliaryRightCommonSampledSrcRaw
    (e : AuxiliaryRightCommonSampledEdge G r) : SmallQuery 2 r :=
  auxiliaryRightCommonSrcQuery e.1
    ((auxiliaryRightCommonQueryEquiv e.1).symm e.2.1)

/-- Pull the sampled query back from the common label space to the target right patch. -/
def auxiliaryRightCommonSampledTgtRaw
    (e : AuxiliaryRightCommonSampledEdge G r) : SmallQuery 2 r :=
  auxiliaryRightCommonTgtQuery e.1
    ((auxiliaryRightCommonQueryEquiv e.1).symm e.2.2)

/-- Source native vertex of a right common-restriction sampled edge. -/
def auxiliaryRightCommonSampledSrc
    (e : AuxiliaryRightCommonSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  (auxiliaryRightPatchVertex (G := G) (r := r)
      (AuxiliaryRightConsistencyBaseEdge.srcPatch e.1).2,
    SmallQuery.canonQuery (auxiliaryRightCommonSampledSrcRaw e))

/-- Target native vertex of a right common-restriction sampled edge. -/
def auxiliaryRightCommonSampledTgt
    (e : AuxiliaryRightCommonSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  (auxiliaryRightPatchVertex (G := G) (r := r)
      (AuxiliaryRightConsistencyBaseEdge.tgtPatch e.1).2,
    SmallQuery.canonQuery (auxiliaryRightCommonSampledTgtRaw e))

/-- Fold shift that converts equality of raw restricted-table values into the native constraint. -/
def auxiliaryRightCommonSampledOutputShift
    (e : AuxiliaryRightCommonSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannLabel :=
  SmallQuery.queryShift (auxiliaryRightCommonSampledSrcRaw e) -
    SmallQuery.queryShift (auxiliaryRightCommonSampledTgtRaw e)

/-- Joint base/query/kernel weight of one right common-restriction sampled edge. -/
def auxiliaryRightCommonSampledWeight
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (e : AuxiliaryRightCommonSampledEdge G r) : NNReal :=
  baseWeight e.1 * uniformObservationWeight e.2.1 *
    auxiliaryLongCodeKernelWeight hρ e.2.1 e.2.2

/-- The genuine auxiliary right consistency game on pair-dependent common restrictions. -/
def auxiliaryRightCommonRestrictionGame
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (RightConsistencyEdge (AuxiliaryRightCommonSampledEdge G r)) where
  src e := auxiliaryRightCommonSampledSrc e.edge
  tgt e := auxiliaryRightCommonSampledTgt e.edge
  π e := nativeAddValueEquiv (auxiliaryRightCommonSampledOutputShift e.edge)
  w e := auxiliaryRightCommonSampledWeight hρ baseWeight e.edge

/-- The complete dependent right query-pair mass reduces exactly to the base-edge mass. -/
theorem auxiliaryRightCommonSampledWeight_sum_eq_baseWeight_sum
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal) :
    (∑ e : AuxiliaryRightCommonSampledEdge G r,
      (auxiliaryRightCommonSampledWeight hρ baseWeight e : ℝ)) =
      ∑ base : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight base : ℝ) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro base _hbase
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
        ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
          (auxiliaryRightCommonSampledWeight hρ baseWeight ⟨base, x, y⟩ : ℝ)) =
        ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
          ((baseWeight base : ℝ) * (uniformObservationWeight x : ℝ)) *
            ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
              longCodeKernel (q := 2) ρ x y := by
          apply Finset.sum_congr rfl
          intro x _hx
          change
            (∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
              (baseWeight base : ℝ) * (uniformObservationWeight x : ℝ) *
                longCodeKernel (q := 2) ρ x y) =
              ((baseWeight base : ℝ) * (uniformObservationWeight x : ℝ)) *
                ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
                  longCodeKernel (q := 2) ρ x y
          rw [Finset.mul_sum]
    _ = ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
          (baseWeight base : ℝ) * (uniformObservationWeight x : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [sum_longCodeKernel_eq_one]
          ring
    _ = (baseWeight base : ℝ) *
        ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
          (uniformObservationWeight x : ℝ) := by
          rw [Finset.mul_sum]
    _ = (baseWeight base : ℝ) := by
          rw [uniformObservationWeight_sum_eq_one]
          ring

/-- A normalized right base distribution makes the common-restriction game have total mass one. -/
theorem auxiliaryRightCommonRestrictionGame_tot_eq_one
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1) :
    ((auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ baseWeight).tot : ℝ) = 1 := by
  classical
  dsimp [auxiliaryRightCommonRestrictionGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : RightConsistencyEdge (AuxiliaryRightCommonSampledEdge G r),
          (auxiliaryRightCommonSampledWeight hρ baseWeight e.edge : ℝ)) =
        ∑ e : AuxiliaryRightCommonSampledEdge G r,
          (auxiliaryRightCommonSampledWeight hρ baseWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyEdge.equiv (AuxiliaryRightCommonSampledEdge G r))
      (fun e : RightConsistencyEdge (AuxiliaryRightCommonSampledEdge G r) =>
        (auxiliaryRightCommonSampledWeight hρ baseWeight e.edge : ℝ))
      (fun e : AuxiliaryRightCommonSampledEdge G r =>
        (auxiliaryRightCommonSampledWeight hρ baseWeight e : ℝ))
      (by intro e; rfl)
  rw [hwrap, auxiliaryRightCommonSampledWeight_sum_eq_baseWeight_sum hρ baseWeight, hbase]

/-- Satisfaction of a sampled right common-restriction edge is exactly equality of the two
restricted folded-table entries at its correlated query pair. -/
theorem auxiliaryRightCommonRestrictionGame_sat_iff_table_eq
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryRightCommonSampledEdge G r) :
    (auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ baseWeight).sat ℓ
        ({edge := e}) ↔
      auxiliaryRightCommonSrcTable e.1 ℓ e.2.1 =
        auxiliaryRightCommonTgtTable e.1 ℓ e.2.2 := by
  simp only [Games.Unique.UG.sat, auxiliaryRightCommonRestrictionGame,
    auxiliaryRightCommonSampledSrc, auxiliaryRightCommonSampledTgt,
    auxiliaryRightCommonSampledOutputShift, auxiliaryRightCommonSampledSrcRaw,
    auxiliaryRightCommonSampledTgtRaw, nativeAddValueEquiv, Equiv.coe_fn_mk]
  unfold auxiliaryRightCommonSrcTable auxiliaryRightCommonTgtTable
  unfold auxiliaryPatchFoldedRawTable
  simp only [SmallQuery.foldExtend]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    linear_combination -h

/-- The weighted equality indicators of the sampled right game are exactly the compiled local
cross-acceptance aggregate. -/
theorem auxiliaryRightCommonWeightedIndicator_eq_restrictionValue
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (∑ e : AuxiliaryRightCommonSampledEdge G r,
      (auxiliaryRightCommonSampledWeight hρ baseWeight e : ℝ) *
        if auxiliaryRightCommonSrcTable e.1 ℓ e.2.1 =
            auxiliaryRightCommonTgtTable e.1 ℓ e.2.2 then 1 else 0) =
      auxiliaryRightCommonRestrictionValue baseWeight ρ ℓ := by
  classical
  unfold auxiliaryRightCommonRestrictionValue
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro base _hbase
  rw [Fintype.sum_prod_type]
  unfold auxiliaryRightCommonRestrictionLocalValue
  rw [localQuotientCrossAcceptance_eq_avg_kernel_eqIndicator]
  have htransport :
      localQuotientTransportTable (q := 2) (auxiliaryRightCommonLabelEquiv base)
          (Equiv.refl (AuxiliaryRightCommonLabel base))
          (auxiliaryRightCommonTgtTable base ℓ) =
        auxiliaryRightCommonTgtTable base ℓ := by
    funext y
    unfold localQuotientTransportTable
    congr 1
    funext i
    simp [longCodePermutePoint, localQuotientTransportFin]
  rw [htransport]
  unfold Probability.avg auxiliaryRightCommonSampledWeight uniformObservationWeight
    auxiliaryLongCodeKernelWeight
  change
    (∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
      ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
        (baseWeight base : ℝ) *
          (Fintype.card
            (LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base))) : ℝ)⁻¹ *
          longCodeKernel (q := 2) ρ x y *
          if auxiliaryRightCommonSrcTable base ℓ x =
              auxiliaryRightCommonTgtTable base ℓ y then 1 else 0) =
      (baseWeight base : ℝ) *
        ((∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
          ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
            longCodeKernel (q := 2) ρ x y *
              if auxiliaryRightCommonSrcTable base ℓ x =
                  auxiliaryRightCommonTgtTable base ℓ y then 1 else 0) /
          (Fintype.card
            (LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base))) : ℝ))
  rw [div_eq_mul_inv]
  calc
    _ = ((baseWeight base : ℝ) *
          (Fintype.card
            (LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base))) : ℝ)⁻¹) *
          ∑ x : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
            ∑ y : LongCodePoint 2 (Fintype.card (AuxiliaryRightCommonLabel base)),
              longCodeKernel (q := 2) ρ x y *
                if auxiliaryRightCommonSrcTable base ℓ x =
                    auxiliaryRightCommonTgtTable base ℓ y then 1 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _hy
          ring
    _ = _ := by ring

/-- The satisfied mass of the right common-restriction game is its cross-acceptance aggregate. -/
theorem auxiliaryRightCommonRestrictionGame_satWeight_eq_restrictionValue
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ((auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ baseWeight).satWeight ℓ : ℝ) =
      auxiliaryRightCommonRestrictionValue baseWeight ρ ℓ := by
  classical
  let game := auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ baseWeight
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : RightConsistencyEdge (AuxiliaryRightCommonSampledEdge G r),
          (((if game.sat ℓ e then game.w e else 0) : NNReal) : ℝ)) =
        ∑ e : AuxiliaryRightCommonSampledEdge G r,
          (((if game.sat ℓ ({edge := e}) then game.w ({edge := e}) else 0) : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyEdge.equiv (AuxiliaryRightCommonSampledEdge G r))
      (fun e : RightConsistencyEdge (AuxiliaryRightCommonSampledEdge G r) =>
        (((if game.sat ℓ e then game.w e else 0) : NNReal) : ℝ))
      (fun e : AuxiliaryRightCommonSampledEdge G r =>
        (((if game.sat ℓ ({edge := e}) then game.w ({edge := e}) else 0) : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  rw [← auxiliaryRightCommonWeightedIndicator_eq_restrictionValue hρ baseWeight ℓ]
  apply Finset.sum_congr rfl
  intro e _he
  -- Rewriting under `ite` must also update `Games.Unique.UG.satDecidable`: this
  -- instance mentions the proposition being rewritten, so the motive is ill-typed.
  -- `if_congr` rewrites the condition together with its `Decidable` argument.
  rw [if_congr (auxiliaryRightCommonRestrictionGame_sat_iff_table_eq hρ baseWeight ℓ e) rfl rfl]
  by_cases h :
      auxiliaryRightCommonSrcTable e.1 ℓ e.2.1 =
        auxiliaryRightCommonTgtTable e.1 ℓ e.2.2
  · simp [h]
    rfl
  · simp [h]

/-- The normalized right common-restriction UG has the common-restriction aggregate as its value. -/
theorem auxiliaryRightCommonRestrictionGame_value_eq_restrictionValue
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ baseWeight).val ℓ =
      auxiliaryRightCommonRestrictionValue baseWeight ρ ℓ := by
  let game := auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ baseWeight
  have htot : (game.tot : ℝ) = 1 :=
    auxiliaryRightCommonRestrictionGame_tot_eq_one hρ baseWeight hbase
  have hpos : 0 < (game.tot : ℝ) := by
    rw [htot]
    norm_num
  rw [Games.Unique.UG.val_eq_div_of_tot_pos game ℓ hpos, htot, div_one]
  exact auxiliaryRightCommonRestrictionGame_satWeight_eq_restrictionValue hρ baseWeight ℓ

/-- **Projection completeness with the binary local-noise loss.**  On each satisfied outer edge,
the two endpoint tables are the same local dictator and hence have folded cross value
`(1 + ρ) / 2`.  Averaging over the satisfied outer-edge mass and applying the union bound gives
`1 - (εout + εloc)` whenever `(1 - ρ) / 2 ≤ εloc`. -/
theorem auxiliaryProjectionGame_honest_val_ge
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {εout εloc : ℝ}
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (hlocal : (1 - ρ) / 2 ≤ εloc)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (houter : 1 - εout ≤ G.value labU labV) :
    1 - (εout + εloc) ≤
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val
        (auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV) := by
  classical
  let edge : AffineProjectionQuotientEdge G r := Classical.choice inferInstance
  let _ : Nonempty (QuotientPatch 2 G.b r) := ⟨edge.patch⟩
  let ℓ := auxiliaryNativeMixedGrassmannHonestLabeling
    (G := G) (r := r) labU labV
  let Good : AffineProjectionQuotientEdge G r → Prop := singletonOuterSat labU labV
  let localValue : AffineProjectionQuotientEdge G r → ℝ := fun e =>
    localQuotientCrossAcceptance (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
      (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
        (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
          (baseRepEdge (G := G) (r := r) e)))
      (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA ℓ
        (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
          (baseRepEdge (G := G) (r := r) e)))
  have hgood : 1 - εout ≤
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r)) Good := by
    rw [show CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r)) Good = G.value labU labV by
      exact singletonOuterSat_mass_eq_outerValue (G := G) (r := r) labU labV]
    exact houter
  have hlocal' :
      1 - εloc ≤ (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
    norm_num
    linarith
  have hlocalEdge : ∀ e, Good e → 1 - εloc ≤ localValue e := by
    intro e he
    have heq :
        (projectionLeftPatch (G := G) (r := r) e).eval (labU e.u) =
          (projectionRightPatch (G := G) (r := r) e).eval
            (labV (G.edgeVertex e.u e.k)) := by
      rw [projectionLeftPatch_eval, projectionRightPatch_eval]
      exact congrArg e.patch.eval he
    rw [show localValue e =
        localQuotientCrossAcceptance (q := 2) ιA
          (Equiv.refl (SmallLabelSpace 2 r)) ρ
          (localQuotientDictator (q := 2) ιA
            ((projectionLeftPatch (G := G) (r := r) e).eval (labU e.u)))
          (localQuotientDictator (q := 2) ιA
            ((projectionRightPatch (G := G) (r := r) e).eval
              (labV (G.edgeVertex e.u e.k)))) by
      simp [localValue, ℓ, auxiliaryProjectionSampledSrcPatch,
        auxiliaryProjectionSampledTgtPatch, auxiliaryProjectionSrc,
        auxiliaryProjectionTgt, baseRepEdge, auxiliaryPatchFoldedLongCodeTable_honest,
        auxiliaryLeftPatchVertex, auxiliaryRightPatchVertex]]
    rw [heq]
    have hdict :
        localQuotientCrossAcceptance (q := 2) ιA
            (Equiv.refl (SmallLabelSpace 2 r)) ρ
            (localQuotientDictator (q := 2) ιA
              ((projectionRightPatch (G := G) (r := r) e).eval
                (labV (G.edgeVertex e.u e.k))))
            (localQuotientDictator (q := 2) ιA
              ((projectionRightPatch (G := G) (r := r) e).eval
                (labV (G.edgeVertex e.u e.k)))) =
          (1 / (2 : ℕ) : ℝ) + ρ * (1 - 1 / (2 : ℕ) : ℝ) := by
      simpa using localQuotientCrossAcceptance_honest_dictators_eq
        (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ
        ((projectionRightPatch (G := G) (r := r) e).eval
          (labV (G.edgeVertex e.u e.k)))
    rw [hdict]
    exact hlocal'
  have hnonneg : ∀ e, 0 ≤ localValue e := by
    intro e
    exact localQuotientCrossAcceptance_nonneg
      (q := 2) ιA (Equiv.refl (SmallLabelSpace 2 r)) ρ _ _ hρ
  have hcomplete :=
    compressedCompleteness_of_outerCompleteness_and_localCompleteness
      (w := uniformEdgeWeight (G := G) (r := r))
      (Good := Good) (localValue := localValue)
      hεout0 hεloc0 hεloc1 hgood hlocalEdge hnonneg
  rw [show 1 - (εout + εloc) = 1 - εout - εloc by ring,
    auxiliaryProjectionGame_value_eq_sampledMass (G := G) (r := r) ιA hρ ℓ,
    auxiliaryProjectionWeightedMass_eq_baseSumCrossAcc
      (G := G) (r := r) ιA hρ ℓ]
  simpa [CompatibleEdgeMass.weightedValue, localValue] using hcomplete

/-- Component completeness for the two pair-dependent common-restriction UGs and the projection
game, including the binary local-noise loss `(1 - ρ) / 2`. -/
theorem hcompleteComponents_of_outerCompleteness
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase : (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    {εout εloc : ℝ}
    (hεout : 0 ≤ εout) (hεloc : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (hlocal : (1 - ρ) / 2 ≤ εloc)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (houter : 1 - εout ≤ G.value labU labV) :
    ∃ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
      1 - εloc ≤
        (auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ leftBaseWeight).val ℓ ∧
      1 - εloc ≤
        (auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ rightBaseWeight).val ℓ ∧
      1 - (εout + εloc) ≤ (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val ℓ := by
  refine ⟨auxiliaryNativeMixedGrassmannHonestLabeling (G := G) (r := r) labU labV, ?_, ?_, ?_⟩
  · rw [auxiliaryLeftCommonRestrictionGame_value_eq_restrictionValue
      hρ leftBaseWeight hleftBase]
    exact auxiliaryLeftCommonRestrictionValue_honest_ge
      leftBaseWeight hleftBase hlocal labU labV
  · rw [auxiliaryRightCommonRestrictionGame_value_eq_restrictionValue
      hρ rightBaseWeight hrightBase]
    exact auxiliaryRightCommonRestrictionValue_honest_ge
      rightBaseWeight hrightBase hlocal labU labV
  · exact auxiliaryProjectionGame_honest_val_ge (G := G) (r := r) ιA hρ
      hεout hεloc hεloc1 hlocal labU labV houter

/-- The chosen-weight auxiliary mixed game built from the two genuine common-restriction
consistency games and the existing projection game. -/
def auxiliaryCommonRestrictionMixedGrassmannChosenUG
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {K ρ : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (MixedGrassmannEdge
        (AuxiliaryLeftCommonSampledEdge G r)
        (AuxiliaryRightCommonSampledEdge G r)
        (ProjectionSampledEdge G r)) :=
  nativeMixedGrassmannChosenUG K hK0
    (auxiliaryLeftCommonRestrictionGame (G := G) (r := r) hρ leftBaseWeight)
    (auxiliaryRightCommonRestrictionGame (G := G) (r := r) hρ rightBaseWeight)
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ)

/-- The actual repaired auxiliary mixed UG has exactly the chosen weighted sum of its three
component values. -/
theorem auxiliaryCommonRestrictionMixedGrassmannChosenUG_value_eq_chosenWeights
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {K ρ : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryCommonRestrictionMixedGrassmannChosenUG
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ =
      (mixedGrassmannUGChosenWeights K
        (auxiliaryLeftCommonRestrictionGame
          (G := G) (r := r) hρ leftBaseWeight).val
        (auxiliaryRightCommonRestrictionGame
          (G := G) (r := r) hρ rightBaseWeight).val
        (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).value ℓ := by
  exact nativeMixedGrassmannChosenUG_value_eq_chosenWeights
    (hK0 := hK0)
    (hleftTot := auxiliaryLeftCommonRestrictionGame_tot_eq_one
      (G := G) (r := r) hρ leftBaseWeight hleftBase)
    (hrightTot := auxiliaryRightCommonRestrictionGame_tot_eq_one
      (G := G) (r := r) hρ rightBaseWeight hrightBase)
    (hprojectionTot := auxiliaryProjectionGame_tot_eq_one
      (G := G) (r := r) ιA hρ)
    ℓ

/-- A sufficiently good outer assignment induces a labeling whose value in the chosen-weight
common-restriction auxiliary mixed UG exceeds `1 - ε`. -/
theorem exists_auxiliaryCommonRestrictionMixedGrassmannChosenUG_honest_completeness
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {K ε εout εloc ρ : ℝ}
    (hK0 : 0 ≤ K)
    (hεout : 0 ≤ εout) (hεloc : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (hbudget : εout + εloc < ε)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (hlocal : (1 - ρ) / 2 ≤ εloc)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (houter : 1 - εout ≤ G.value labU labV) :
    ∃ ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel,
      1 - ε <
        (auxiliaryCommonRestrictionMixedGrassmannChosenUG
          (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ := by
  apply exists_nativeMixedGrassmannChosenUG_completeness
    (hK0 := hK0) (hεout0 := hεout) (hbudget := hbudget)
    (hleftTot := auxiliaryLeftCommonRestrictionGame_tot_eq_one
      (G := G) (r := r) hρ leftBaseWeight hleftBase)
    (hrightTot := auxiliaryRightCommonRestrictionGame_tot_eq_one
      (G := G) (r := r) hρ rightBaseWeight hrightBase)
    (hprojectionTot := auxiliaryProjectionGame_tot_eq_one
      (G := G) (r := r) ιA hρ)
  exact hcompleteComponents_of_outerCompleteness
    (G := G) (r := r) ιA hρ
    leftBaseWeight rightBaseWeight hleftBase hrightBase
    hεout hεloc hεloc1 hlocal labU labV houter

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
