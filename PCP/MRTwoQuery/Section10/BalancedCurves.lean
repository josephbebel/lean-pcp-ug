import PCP.MRAlmostLinear.Statements

/-!
# Section 10 balanced curves for the Reed-Muller left-reader construction

The balancing-curve lemma (Lemma 10.1 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant
Error"), used in Lemma 8.2 for the Reed-Muller left reader (RM-LR) construction, and the
vertex, label and edge types of Construction 2 with their cardinalities and degrees.  The
probabilistic-method proof is `PCP.MRAlmostLinear.lemma71_balancing_curves` (Lemma 7.1 of
Moshkovitz–Raz, "Sub-constant error probabilistically checkable proof of almost-linear size");
here it is restated in the Section 10 indexing, with curves indexed by `Fin N × Fin C`.
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

open scoped BigOperators
open Probability

/-- The interpolation nodes of the Section 10 balanced curve indexed by `(i,j)`: node `l < k`
is the `l`-th point of tuple `i`, and node `k` is the anchor point `anchorPoint i j`. -/
def section10BalancedNodePoint
    {F : Type*} {m k N C : ℕ}
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (anchorPoint : Fin N → Fin C → Fin m → F)
    (ij : Fin N × Fin C) :
    Fin (k + 1) → Fin m → F :=
  fun node =>
    if hnode : (node : ℕ) < k then
      tuplePoint ij.1 ⟨node, hnode⟩
    else
      anchorPoint ij.1 ij.2

/-- The Section 10 balanced curve indexed by `(i,j)`: the curve interpolating, at the parameters
`scalars`, the `k` points of tuple `i` and the anchor point `anchorPoint i j`. -/
def section10BalancedCurve
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ}
    (scalars : Fin (k + 1) → F)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (anchorPoint : Fin N → Fin C → Fin m → F)
    (ij : Fin N × Fin C) (t : F) : Fin m → F :=
  PCP.MRAlmostLinear.ppcptoInterpolatingCurve
    (Finset.univ : Finset (Fin (k + 1))) scalars
    (section10BalancedNodePoint tuplePoint anchorPoint ij) t

/--
The deterministic balanced-curve family promised by Lemma 10.1, in the Section 10
`Fin N × Fin C` indexing shape.
-/
structure Section10BalancedCurveFamily
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m k N C : ℕ)
    (scalars : Fin (k + 1) → F)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (ε : ℝ) where
  /-- The deterministic anchor for each tuple/curve index. -/
  anchorPoint : Fin N → Fin C → Fin m → F
  /-- The induced curve-point marginal is `ε`-close to uniform in `l₁`. -/
  balanced :
    PCP.MRAlmostLinear.l1DistanceToUniform (fun x : Fin m → F =>
      eventProb (fun sample :
          (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        section10BalancedCurve scalars tuplePoint anchorPoint sample.1 sample.2.1 = x)) ≤ ε

/-- Balanced curves pass through their forced tuple nodes. -/
theorem section10BalancedCurve_eval_tupleNode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (anchorPoint : Fin N → Fin C → Fin m → F)
    (ij : Fin N × Fin C) (j : Fin k) :
    section10BalancedCurve scalars tuplePoint anchorPoint ij (scalars j.castSucc) =
      tuplePoint ij.1 j := by
  classical
  have hmem : j.castSucc ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
  have hkey :=
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve_eval_node
      (Finset.univ : Finset (Fin (k + 1))) scalars
      (section10BalancedNodePoint tuplePoint anchorPoint ij)
      (hscalars.injOn) hmem
  simp [section10BalancedCurve, section10BalancedNodePoint, hkey, j.2]

/--
Existence of Section 10 balanced curves, obtained by flattening `(i,j)` into one
index and applying `PCP.MRAlmostLinear.lemma71_balancing_curves`.
-/
theorem exists_section10BalancedCurveFamily
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    {ε : ℝ}
    (hk_card : k < Fintype.card F)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hNC : ((Fintype.card (Fin m → F) : ℕ) : ℝ) / ε ^ (2 : ℕ) ≤
      ((N * C : ℕ) : ℝ)) :
    Nonempty (Section10BalancedCurveFamily F m k N C scalars tuplePoint ε) := by
  classical
  let flatTuple : Fin (N * C) → Fin k → Fin m → F :=
    fun r j => tuplePoint (finProdFinEquiv.symm r).1 j
  obtain ⟨flatAnchor, hflat⟩ :=
    PCP.MRAlmostLinear.lemma71_balancing_curves
      (F := F) (m := m) (k := k) (N := N * C)
      scalars hscalars flatTuple hk_card hε_pos hε_le_one hNC
  let anchorPoint : Fin N → Fin C → Fin m → F :=
    fun i j => flatAnchor (finProdFinEquiv (i, j))
  refine ⟨{ anchorPoint := anchorPoint, balanced := ?_ }⟩
  have hprob : ∀ x : Fin m → F,
      eventProb (fun sample :
          (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        section10BalancedCurve scalars tuplePoint anchorPoint sample.1 sample.2.1 = x) =
      eventProb (fun sample :
          Fin (N * C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        PCP.MRAlmostLinear.ppcptoInterpolatingCurve
            (Finset.univ : Finset (Fin (k + 1))) scalars
            (PCP.MRAlmostLinear.ppcptoBalancedNodePoint flatTuple flatAnchor sample.1)
            sample.2.1 =
          x) := by
    intro x
    refine eventProb_equiv
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))
      (fun sample :
          (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        section10BalancedCurve scalars tuplePoint anchorPoint sample.1 sample.2.1 = x)
      (fun sample :
          Fin (N * C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        PCP.MRAlmostLinear.ppcptoInterpolatingCurve
            (Finset.univ : Finset (Fin (k + 1))) scalars
            (PCP.MRAlmostLinear.ppcptoBalancedNodePoint flatTuple flatAnchor sample.1)
            sample.2.1 =
          x) ?_
    intro sample
    cases sample with
    | mk ij t =>
      have hround : finProdFinEquiv.symm (finProdFinEquiv ij) = ij :=
        Equiv.symm_apply_apply finProdFinEquiv ij
      have hdiv : (finProdFinEquiv ij).divNat = ij.1 := by
        have := congrArg Prod.fst hround
        rw [finProdFinEquiv_symm_apply] at this
        exact this
      have hmod : (finProdFinEquiv ij).modNat = ij.2 := by
        have := congrArg Prod.snd hround
        rw [finProdFinEquiv_symm_apply] at this
        exact this
      have hnodes :
          section10BalancedNodePoint tuplePoint anchorPoint ij =
            PCP.MRAlmostLinear.ppcptoBalancedNodePoint flatTuple flatAnchor (finProdFinEquiv ij) := by
        funext node s
        by_cases hnode : (node : ℕ) < k
        · simp [section10BalancedNodePoint, PCP.MRAlmostLinear.ppcptoBalancedNodePoint, hnode,
            flatTuple, hdiv]
        · simp [section10BalancedNodePoint, PCP.MRAlmostLinear.ppcptoBalancedNodePoint, hnode,
            anchorPoint]
      simp [section10BalancedCurve, hnodes]
  have hl1 :
      PCP.MRAlmostLinear.l1DistanceToUniform (fun x : Fin m → F =>
        eventProb (fun sample :
            (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
          section10BalancedCurve scalars tuplePoint anchorPoint sample.1 sample.2.1 = x)) =
      PCP.MRAlmostLinear.l1DistanceToUniform (fun x : Fin m → F =>
        eventProb (fun sample :
            Fin (N * C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
          PCP.MRAlmostLinear.ppcptoInterpolatingCurve
              (Finset.univ : Finset (Fin (k + 1))) scalars
              (PCP.MRAlmostLinear.ppcptoBalancedNodePoint flatTuple flatAnchor sample.1)
              sample.2.1 =
            x)) := by
    apply congrArg
    funext x
    exact hprob x
  rw [hl1]
  exact hflat

/-! ## Tuple-indexed balanced curve choices -/

/--
A deterministic Section 10 balancing-curve choice for every possible tuple input.

Construction 2 is an algorithm: for each input table of tuples it chooses the
anchors produced by Lemma 10.1.  The field `familyOf` is that choice function: it assigns to
each tuple table a `Section10BalancedCurveFamily`.  The structure asserts nothing about
right-regularity of the resulting RM-LR graph.
-/
structure Section10BalancedCurveChoice
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m k N C : ℕ)
    (scalars : Fin (k + 1) → F) (ε : ℝ) where
  familyOf :
    ∀ tuplePoint : Fin N → Fin k → Fin m → F,
      Section10BalancedCurveFamily F m k N C scalars tuplePoint ε

namespace Section10BalancedCurveChoice

/-- The chosen anchor point for tuple input `tuplePoint`, tuple index `i`, curve index `j`. -/
def anchorPoint
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F) :
    Fin N → Fin C → Fin m → F :=
  (choice.familyOf tuplePoint).anchorPoint

/-- The balanced curve selected by the deterministic choice function. -/
def curve
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (ij : Fin N × Fin C) (t : F) : Fin m → F :=
  section10BalancedCurve scalars tuplePoint (choice.anchorPoint tuplePoint) ij t

/-- The selected curves retain the Lemma 10.1 marginal balance guarantee. -/
theorem balanced
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F) :
    PCP.MRAlmostLinear.l1DistanceToUniform (fun x : Fin m → F =>
      eventProb (fun sample :
          (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        choice.curve tuplePoint sample.1 sample.2.1 = x)) ≤ ε :=
  (choice.familyOf tuplePoint).balanced

/-- The selected balanced curves pass through their forced tuple nodes. -/
theorem curve_eval_tupleNode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (hscalars : Function.Injective scalars)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (ij : Fin N × Fin C) (j : Fin k) :
    choice.curve tuplePoint ij (scalars j.castSucc) = tuplePoint ij.1 j := by
  exact section10BalancedCurve_eval_tupleNode scalars hscalars tuplePoint
    (choice.anchorPoint tuplePoint) ij j

end Section10BalancedCurveChoice

/--
Existence of a deterministic balanced-curve choice for all tuple inputs, by
choosing the Lemma 10.1 family independently for each finite tuple table.
-/
theorem exists_section10BalancedCurveChoice
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    {ε : ℝ}
    (hk_card : k < Fintype.card F)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hNC : ((Fintype.card (Fin m → F) : ℕ) : ℝ) / ε ^ (2 : ℕ) ≤
      ((N * C : ℕ) : ℝ)) :
    Nonempty (Section10BalancedCurveChoice F m k N C scalars ε) := by
  classical
  refine ⟨{ familyOf := fun tuplePoint => ?_ }⟩
  exact Classical.choice
    (exists_section10BalancedCurveFamily scalars hscalars tuplePoint
      hk_card hε_pos hε_le_one hNC)

/-! ## The Construction 2 graph: vertices, labels and edges -/

/-- Construction 2 left vertices `⟨i,j,y₁,y₂⟩`, with directions sampled from `K^m`. -/
abbrev Section10BalancedLeft (K : Type*) (m N C : ℕ) :=
  Fin N × Fin C × (Fin m → K) × (Fin m → K)

/-- Construction 2 right vertices are ambient points in `F^m`. -/
abbrev Section10BalancedRight (F : Type*) (m : ℕ) :=
  Fin m → F

/-- Construction 2 labels `(t,t₀,t₁,t₂)` with `t₀ ≠ 0`. -/
abbrev Section10BalancedLabel (F : Type*) [Zero F] :=
  F × {t₀ : F // t₀ ≠ 0} × F × F

/-- Labels whose curve scalar avoids the forced tuple nodes. -/
def Section10BalancedConstrainedLabel
    {F : Type*} [DecidableEq F] [Zero F] {k : ℕ}
    (scalars : Fin (k + 1) → F) :=
  {label : Section10BalancedLabel F //
    label.1 ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}

instance section10BalancedConstrainedLabel_fintype
    {F : Type*} [Fintype F] [DecidableEq F] [Zero F] {k : ℕ}
    (scalars : Fin (k + 1) → F) :
    Fintype (Section10BalancedConstrainedLabel scalars) := by
  unfold Section10BalancedConstrainedLabel
  infer_instance

/-- Construction 2 edges: a left vertex paired with a constrained label. -/
abbrev Section10BalancedEdge
    (K F : Type*) [Zero F] [DecidableEq F] (m N C : ℕ) {k : ℕ}
    (scalars : Fin (k + 1) → F) :=
  Section10BalancedLeft K m N C × Section10BalancedConstrainedLabel scalars

/-- Embed a `K^m` direction into the ambient `F^m`. -/
def section10BalancedEmbedDirection
    {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
    (y : Fin m → K) : Fin m → F :=
  fun s => algebraMap K F (y s)

/-- Tuple index attached to a Construction 2 left vertex. -/
def section10BalancedTupleIndex
    {K : Type*} {m N C : ℕ} (a : Section10BalancedLeft K m N C) : Fin N :=
  a.1

/-- Curve index attached to a Construction 2 left vertex. -/
def section10BalancedCurveIndex
    {K : Type*} {m N C : ℕ} (a : Section10BalancedLeft K m N C) : Fin C :=
  a.2.1

/-- First subfield direction attached to a Construction 2 left vertex. -/
def section10BalancedDirection₁
    {K : Type*} {m N C : ℕ} (a : Section10BalancedLeft K m N C) : Fin m → K :=
  a.2.2.1

/-- Second subfield direction attached to a Construction 2 left vertex. -/
def section10BalancedDirection₂
    {K : Type*} {m N C : ℕ} (a : Section10BalancedLeft K m N C) : Fin m → K :=
  a.2.2.2

/-- The left endpoint of a Construction 2 edge. -/
def section10BalancedEdgeLeft
    {K F : Type*} [Zero F] [DecidableEq F] {m N C k : ℕ}
    {scalars : Fin (k + 1) → F}
    (e : Section10BalancedEdge K F m N C scalars) : Section10BalancedLeft K m N C :=
  e.1

/-- The label of a Construction 2 edge. -/
def section10BalancedEdgeLabel
    {K F : Type*} [Zero F] [DecidableEq F] {m N C k : ℕ}
    {scalars : Fin (k + 1) → F}
    (e : Section10BalancedEdge K F m N C scalars) :
    Section10BalancedConstrainedLabel scalars :=
  e.2

/-- The left degree of the balanced Construction 2 graph. -/
def section10BalancedLeftDegree
    {F : Type*} [Fintype F] [DecidableEq F] [Zero F] {k : ℕ}
    (scalars : Fin (k + 1) → F) : ℕ :=
  Fintype.card (Section10BalancedConstrainedLabel scalars)

/-- Edges leaving a fixed left vertex are exactly the constrained labels. -/
def section10BalancedEdgeFiberEquiv
    {K F : Type*} [Zero F] [DecidableEq F] {m N C k : ℕ}
    (scalars : Fin (k + 1) → F) (a : Section10BalancedLeft K m N C) :
    {e : Section10BalancedEdge K F m N C scalars // section10BalancedEdgeLeft e = a} ≃
      Section10BalancedConstrainedLabel scalars where
  toFun e := e.1.2
  invFun label := ⟨(a, label), rfl⟩
  left_inv := by
    intro e
    rcases e with ⟨⟨a', label⟩, hleft⟩
    dsimp [section10BalancedEdgeLeft] at hleft
    cases hleft
    rfl
  right_inv := by
    intro label
    rfl

/-- The balanced Construction 2 graph is left regular with the constrained-label degree. -/
theorem section10Balanced_leftDegree_card
    {K F : Type*} [Zero F] [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq F]
    {m N C k : ℕ} (scalars : Fin (k + 1) → F)
    (a : Section10BalancedLeft K m N C) :
    Fintype.card {e : Section10BalancedEdge K F m N C scalars //
        section10BalancedEdgeLeft e = a} =
      section10BalancedLeftDegree scalars := by
  exact Fintype.card_congr (section10BalancedEdgeFiberEquiv scalars a)

/-- The constrained-label left degree is positive under the paper's scalar hypothesis. -/
theorem section10BalancedLeftDegree_pos
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hk_card : k < Fintype.card F) :
    0 < section10BalancedLeftDegree scalars := by
  classical
  rcases PCP.MRAlmostLinear.ppcptoNonForcedScalars_nonempty scalars hscalars hk_card with ⟨t⟩
  unfold section10BalancedLeftDegree
  exact Fintype.card_pos_iff.mpr ⟨⟨(t.1, ⟨1, one_ne_zero⟩, 0, 0), t.2⟩⟩

/--
The Construction 2 manifold point
`t₀ * c_{i,j}(t) + t₁ * y₁ + t₂ * y₂`.
-/
def section10BalancedManifoldPoint
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (a : Section10BalancedLeft K m N C)
    (label : Section10BalancedLabel F) : Fin m → F :=
  fun s =>
    label.2.1.1 *
        choice.curve tuplePoint (section10BalancedTupleIndex a,
          section10BalancedCurveIndex a) label.1 s +
      label.2.2.1 * section10BalancedEmbedDirection (section10BalancedDirection₁ a) s +
        label.2.2.2 * section10BalancedEmbedDirection (section10BalancedDirection₂ a) s

/-- The right endpoint of a Construction 2 edge. -/
def section10BalancedEdgeRight
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (e : Section10BalancedEdge K F m N C scalars) : Section10BalancedRight F m :=
  section10BalancedManifoldPoint choice tuplePoint e.1 e.2.1

/-- The Construction 2 manifold passes through the tuple node at `(q_j,1,0,0)`. -/
theorem section10BalancedManifold_eval_tupleNode
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (hscalars : Function.Injective scalars)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (a : Section10BalancedLeft K m N C) (j : Fin k) :
    section10BalancedManifoldPoint choice tuplePoint a
        (scalars j.castSucc, ⟨1, one_ne_zero⟩, 0, 0) =
      tuplePoint (section10BalancedTupleIndex a) j := by
  classical
  funext s
  simp [section10BalancedManifoldPoint,
    Section10BalancedCurveChoice.curve_eval_tupleNode choice hscalars tuplePoint
      (section10BalancedTupleIndex a, section10BalancedCurveIndex a) j]

/-- The Construction 2 left-side cardinality `N * C * |K|^(2m)`. -/
@[simp]
theorem section10BalancedLeft_card
    {K : Type*} [Fintype K] {m N C : ℕ} :
    Fintype.card (Section10BalancedLeft K m N C) =
      N * C * Fintype.card K ^ (2 * m) := by
  classical
  simp only [Section10BalancedLeft, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun]
  rw [show 2 * m = m + m by ring, pow_add]
  ring

/-- The cardinality of nonzero field elements is `|F| - 1`. -/
theorem section10Balanced_nonzeroScalar_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {t₀ : F // t₀ ≠ 0} = Fintype.card F - 1 := by
  classical
  have hzero : Fintype.card {t₀ : F // t₀ = 0} = 1 :=
    Fintype.card_subtype_eq (0 : F)
  rw [show Fintype.card {t₀ : F // t₀ ≠ 0} =
      Fintype.card F - Fintype.card {t₀ : F // t₀ = 0} from
    Fintype.card_subtype_compl (p := fun t₀ : F => t₀ = 0)]
  rw [hzero]

/-- The unconstrained Construction 2 label-set cardinality. -/
@[simp]
theorem section10BalancedLabel_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Section10BalancedLabel F) =
      Fintype.card F * (Fintype.card F - 1) * Fintype.card F * Fintype.card F := by
  classical
  simp only [Section10BalancedLabel, Fintype.card_prod, section10Balanced_nonzeroScalar_card]
  ring

/-- The constrained label set is no larger than the unconstrained label set. -/
theorem section10BalancedConstrainedLabel_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) :
    Fintype.card (Section10BalancedConstrainedLabel scalars) ≤
      Fintype.card (Section10BalancedLabel F) :=
  Fintype.card_subtype_le
    (fun label : Section10BalancedLabel F =>
      label.1 ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars)

/-- The Construction 2 edge cardinality. -/
@[simp]
theorem section10BalancedEdge_card
    {K F : Type*} [Zero F] [Fintype K] [Fintype F] [DecidableEq F]
    {m N C k : ℕ} (scalars : Fin (k + 1) → F) :
    Fintype.card (Section10BalancedEdge K F m N C scalars) =
      Fintype.card (Section10BalancedLeft K m N C) *
        Fintype.card (Section10BalancedConstrainedLabel scalars) := by
  simp [Section10BalancedEdge]

/--
The exact right-degree profile of the balanced Construction 2 graph for one
tuple input: the number of edges whose right endpoint is a given point.  It depends on the
tuple table; the paper does not claim the almost-linear RM-LR output is right regular.
-/
def section10BalancedRightDegreeProfile
    (K : Type*) {F : Type*} [Field K] [Field F] [Fintype K] [Fintype F]
    [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (b : Section10BalancedRight F m) : ℕ :=
  Fintype.card {e : Section10BalancedEdge K F m N C scalars //
    section10BalancedEdgeRight choice tuplePoint e = b}

/-- The right degree at any point is bounded by the total number of edges. -/
theorem section10BalancedRightDegreeProfile_le_edges
    {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (b : Section10BalancedRight F m) :
    section10BalancedRightDegreeProfile K choice tuplePoint b ≤
      Fintype.card (Section10BalancedEdge K F m N C scalars) :=
  Fintype.card_subtype_le
    (fun e : Section10BalancedEdge K F m N C scalars =>
      section10BalancedEdgeRight choice tuplePoint e = b)

/--
The Construction 2 graph size.  This is the size quantity that bounds the
non-right-regular degree parameter in Lemma 8.2.
-/
def section10BalancedGraphSize
    (K F : Type*) [Zero F] [Fintype K] [Fintype F] [DecidableEq F]
    (m N C : ℕ) {k : ℕ} (scalars : Fin (k + 1) → F) : ℕ :=
  Fintype.card (Section10BalancedLeft K m N C) +
    Fintype.card (Section10BalancedRight F m) +
      Fintype.card (Section10BalancedEdge K F m N C scalars)

/-- Every Construction 2 right-degree profile entry is bounded by graph size. -/
theorem section10BalancedRightDegreeProfile_le_graphSize
    {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (b : Section10BalancedRight F m) :
    section10BalancedRightDegreeProfile K choice tuplePoint b ≤
      section10BalancedGraphSize K F m N C scalars := by
  have h := section10BalancedRightDegreeProfile_le_edges (K := K) choice tuplePoint b
  unfold section10BalancedGraphSize
  omega

/--
The inequality used for
`MaxDegreeRMLeftReaderConstructionAlgorithm.rightDegreeProfile_le`: any
Construction 2 `degRight` parameter bounding the graph size bounds every
tuple-dependent right-degree profile entry.
-/
theorem section10BalancedRightDegreeProfile_le_of_graphSize_le
    {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    (b : Section10BalancedRight F m) {degRight : ℕ}
    (hgraph : section10BalancedGraphSize K F m N C scalars ≤ degRight) :
    section10BalancedRightDegreeProfile K choice tuplePoint b ≤ degRight :=
  le_trans (section10BalancedRightDegreeProfile_le_graphSize choice tuplePoint b) hgraph

end

end
end PCP.MRTwoQuery
