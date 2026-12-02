import UniqueGames.ConstantRegime.MixedGrassmann.GlobalMissF2
import UniqueGames.ConstantRegime.CompressedQary.Canonical.Query

/-!
# Auxiliary full quotient atlas for the binary mixed-Grassmann route

The left consistency atlas is the full quotient-patch atlas over each left vertex, while
projection edges use the actual pullback patches. The finite domination estimate transfers auxiliary left
atlas miss to projection-left miss.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryAtlas :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryAtlas : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Auxiliary left atlas patch: all quotient patches over the left label space. -/
abbrev LeftAtlasPatch (G : AffineProjectionOuter 2 D) (r : ℕ) (_u : G.U) :=
  QuotientPatch 2 G.a r

/-- Auxiliary right atlas patch: all quotient patches over the right label space. -/
abbrev RightAtlasPatch (G : AffineProjectionOuter 2 D) (r : ℕ) (_v : G.V) :=
  QuotientPatch 2 G.b r

/-- Auxiliary patch vertices before adding the canonical local query. -/
inductive AuxiliaryMixedGrassmannPatchVertex (G : AffineProjectionOuter 2 D) (r : ℕ) where
  | left : (Σ u : G.U, LeftAtlasPatch G r u) →
      AuxiliaryMixedGrassmannPatchVertex G r
  | right : (Σ v : G.V, RightAtlasPatch G r v) →
      AuxiliaryMixedGrassmannPatchVertex G r

namespace AuxiliaryMixedGrassmannPatchVertex

/-- Product/sum representation of auxiliary patch vertices. -/
def equivSum :
    AuxiliaryMixedGrassmannPatchVertex G r ≃
      Sum
        (Σ u : G.U, LeftAtlasPatch G r u)
        (Σ v : G.V, RightAtlasPatch G r v) where
  toFun
    | left p => Sum.inl p
    | right p => Sum.inr p
  invFun
    | Sum.inl p => left p
    | Sum.inr p => right p
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    cases x <;> rfl

instance instFintype : Fintype (AuxiliaryMixedGrassmannPatchVertex G r) := by
  classical
  exact Fintype.ofEquiv _ (equivSum (G := G) (r := r)).symm

end AuxiliaryMixedGrassmannPatchVertex

/-- Auxiliary native vertices: a full-atlas patch vertex plus a canonical local query. -/
abbrev AuxiliaryNativeMixedGrassmannVertex (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  AuxiliaryMixedGrassmannPatchVertex G r × SmallQuery.CanonQuery 2 r

/-- Binary auxiliary native mixed-Grassmann labels. -/
abbrev AuxiliaryNativeMixedGrassmannLabel :=
  LongCodeValue 2

/-- Decoded quotient label on each auxiliary patch vertex. -/
abbrev AuxiliaryPatchDecoded (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  AuxiliaryMixedGrassmannPatchVertex G r → SmallLabelSpace 2 r

/-- Auxiliary left patch vertex constructor. -/
def auxiliaryLeftPatchVertex {u : G.U} (Q : LeftAtlasPatch G r u) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  AuxiliaryMixedGrassmannPatchVertex.left ⟨u, Q⟩

/-- Auxiliary right patch vertex constructor. -/
def auxiliaryRightPatchVertex {v : G.V} (patch : RightAtlasPatch G r v) :
    AuxiliaryMixedGrassmannPatchVertex G r :=
  AuxiliaryMixedGrassmannPatchVertex.right ⟨v, patch⟩

/-- Projection-left endpoint patch, viewed as an auxiliary left-atlas patch. -/
def projectionLeftPatch (e : AffineProjectionQuotientEdge G r) :
    LeftAtlasPatch G r e.u :=
  e.leftPatch

/-- Projection-right endpoint patch, viewed as an auxiliary right-atlas patch. -/
def projectionRightPatch (e : AffineProjectionQuotientEdge G r) :
    RightAtlasPatch G r (G.edgeVertex e.u e.k) :=
  e.rightPatch

@[simp]
theorem projectionLeftPatch_eval
    (e : AffineProjectionQuotientEdge G r)
    (x : AffineLabelSpace 2 G.a) :
    (projectionLeftPatch (G := G) (r := r) e).eval x =
      e.patch.eval ((G.proj e.u e.k).eval x) := by
  exact e.leftPatch_eval x

/-- The projection-left pullback patch is a genuine surjective left quotient patch. -/
theorem projectionLeftPatch_comp_surj
    (e : AffineProjectionQuotientEdge G r) :
    Function.Surjective
      (projectionLeftPatch (G := G) (r := r) e).data.eval :=
  (projectionLeftPatch (G := G) (r := r) e).surj

@[simp]
theorem projectionRightPatch_eval
    (e : AffineProjectionQuotientEdge G r)
    (x : AffineLabelSpace 2 G.b) :
    (projectionRightPatch (G := G) (r := r) e).eval x = e.patch.eval x := by
  rfl

/-- Decode the projection-left endpoint by reading the auxiliary left atlas vertex. -/
def auxiliaryProjectionLeftDecoded
    (decoded : AuxiliaryPatchDecoded G r)
    (e : AffineProjectionQuotientEdge G r) : SmallLabelSpace 2 r :=
  decoded
    (auxiliaryLeftPatchVertex (G := G) (r := r) (u := e.u)
      (projectionLeftPatch (G := G) (r := r) e))

/-- Decode the projection-right endpoint by reading the auxiliary right atlas vertex. -/
def auxiliaryProjectionRightDecoded
    (decoded : AuxiliaryPatchDecoded G r)
    (e : AffineProjectionQuotientEdge G r) : SmallLabelSpace 2 r :=
  decoded
    (auxiliaryRightPatchVertex (G := G) (r := r) (v := G.edgeVertex e.u e.k)
      (projectionRightPatch (G := G) (r := r) e))

namespace AuxiliaryFiniteDomination

/-- Uniform averages of indicators are nonnegative. -/
theorem avg_indicator_nonneg
    {α : Type*} [Fintype α] (pred : α → Prop) [DecidablePred pred] :
    0 ≤ Probability.avg (fun a : α => if pred a then (1 : ℝ) else 0) := by
  unfold Probability.avg
  exact div_nonneg
    (Finset.sum_nonneg (fun a _ => by by_cases h : pred a <;> simp [h]))
    (by positivity)

/-- Uniform averages of indicators are at most one, with the repository's empty-average convention. -/
theorem avg_indicator_le_one
    {α : Type*} [Fintype α] (pred : α → Prop) [DecidablePred pred] :
    Probability.avg (fun a : α => if pred a then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hα : Nonempty α
  · have hcard_pos : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr hα)
    have hsum_le :
        (∑ a : α, if pred a then (1 : ℝ) else 0) ≤
          ∑ _a : α, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h : pred a <;> simp [h]
    unfold Probability.avg
    rw [div_le_iff₀ hcard_pos]
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

/-- A nonempty bad set has uniform mass at least one over the ambient cardinality. -/
theorem one_le_card_mul_avg_indicator_of_exists
    {β : Type*} [Fintype β] [Nonempty β]
    (pred : β → Prop) [DecidablePred pred]
    (hpred : ∃ b : β, pred b) :
    1 ≤
      (Fintype.card β : ℝ) *
        Probability.avg (fun b : β => if pred b then (1 : ℝ) else 0) := by
  classical
  let indicator : β → ℝ := fun b => if pred b then (1 : ℝ) else 0
  have hcard_ne : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
  have hmul :
      (Fintype.card β : ℝ) * Probability.avg indicator =
        ∑ b : β, indicator b := by
    unfold Probability.avg
    change (Fintype.card β : ℝ) *
        ((∑ b : β, indicator b) / (Fintype.card β : ℝ)) =
      ∑ b : β, indicator b
    exact mul_div_cancel₀ _ hcard_ne
  rcases hpred with ⟨b, hb⟩
  have hnonneg :
      ∀ x ∈ (Finset.univ : Finset β), 0 ≤ indicator x := by
    intro x _
    by_cases hx : pred x <;> simp [indicator, hx]
  have hsingle_le :
      indicator b ≤ ∑ x : β, indicator x := by
    exact Finset.single_le_sum hnonneg (by simp)
  have hsingle : indicator b = 1 := by
    simp [indicator, hb]
  rw [hmul]
  linarith

/--
Crude finite domination: the push-forward of any finite distribution dominated only by support is
bounded by `|β|` times uniform mass on `β`.
-/
theorem uniform_preimage_weightedMass_le_card_mul_uniform_weightedMass
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → β) (pred : β → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (fun a : α => uniformObservationWeight a)
        (fun a : α => pred (f a))
      ≤
    (Fintype.card β : ℝ) *
      CompatibleEdgeMass.weightedMass
        (fun b : β => uniformObservationWeight b)
        pred := by
  classical
  rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg,
    CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
  by_cases hpred : ∃ b : β, pred b
  · exact le_trans
      (avg_indicator_le_one (fun a : α => pred (f a)))
      (one_le_card_mul_avg_indicator_of_exists pred hpred)
  · have hnone : ∀ a : α, ¬ pred (f a) := by
      intro a
      exact (not_exists.mp hpred) (f a)
    have hleft :
        Probability.avg (fun a : α => if pred (f a) then (1 : ℝ) else 0) = 0 := by
      simp [Probability.avg, hnone]
    have hright_nonneg :
        0 ≤
          (Fintype.card β : ℝ) *
            Probability.avg (fun b : β => if pred b then (1 : ℝ) else 0) := by
      exact mul_nonneg (by positivity) (avg_indicator_nonneg pred)
    rw [hleft]
    exact hright_nonneg

end AuxiliaryFiniteDomination

/-- Local auxiliary left-atlas miss mass at one left vertex. -/
def leftAtlasLocalMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) (u : G.U) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun Q : QuotientPatch 2 G.a r => uniformObservationWeight Q)
    (fun Q : QuotientPatch 2 G.a r =>
      decoded (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) Q) ≠
        Q.eval (labU u))

/-- Local projection-left miss mass over quotient projection edges leaving one left vertex. -/
def projectionLeftLocalMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) (u : G.U) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun data : Fin D × QuotientPatch 2 G.b r => uniformObservationWeight data)
    (fun data : Fin D × QuotientPatch 2 G.b r =>
      let e : AffineProjectionQuotientEdge G r := ⟨u, data.1, data.2⟩
      decoded
          (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u)
            (projectionLeftPatch (G := G) (r := r) e)) ≠
        (projectionLeftPatch (G := G) (r := r) e).eval (labU u))

/--
The local projection-left miss distribution is dominated by the uniform full left atlas with the
crude finite constant `|QuotientPatch 2 G.a r|`.
-/
theorem projectionLeftLocalMiss_le_card_mul_leftAtlasLocalMiss
    [Nonempty (QuotientPatch 2 G.a r)]
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) (u : G.U) :
    projectionLeftLocalMissMass (G := G) (r := r) decoded labU u
      ≤
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
      leftAtlasLocalMissMass (G := G) (r := r) decoded labU u := by
  classical
  let toLeftPatch : Fin D × QuotientPatch 2 G.b r → QuotientPatch 2 G.a r :=
    fun data =>
      projectionLeftPatch (G := G) (r := r)
        (⟨u, data.1, data.2⟩ : AffineProjectionQuotientEdge G r)
  let bad : QuotientPatch 2 G.a r → Prop :=
    fun Q =>
      decoded (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) Q) ≠
        Q.eval (labU u)
  exact
    AuxiliaryFiniteDomination.uniform_preimage_weightedMass_le_card_mul_uniform_weightedMass
      toLeftPatch bad

/--
The local auxiliary projection-left miss mass is the ordinary singleton-left miss mass on the
quotient-edge fiber over the same left vertex.
-/
theorem projectionLeftLocalMissMass_eq_localSingletonLeftMiss
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) (u : G.U) :
    projectionLeftLocalMissMass (G := G) (r := r) decoded labU u =
      CompatibleEdgeMass.weightedMass
        (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
          uniformObservationWeight edge)
        (fun edge =>
          singletonLeftMiss
            (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded) labU edge.1) := by
  classical
  unfold projectionLeftLocalMissMass
  rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg,
    CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
  exact avg_equiv
    (leftVertexFiberEquiv (G := G) (r := r) u).symm
    (fun data : Fin D × QuotientPatch 2 G.b r =>
      let e : AffineProjectionQuotientEdge G r := ⟨u, data.1, data.2⟩
      if decoded
            (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u)
              (projectionLeftPatch (G := G) (r := r) e)) ≠
          (projectionLeftPatch (G := G) (r := r) e).eval (labU u) then
        (1 : ℝ)
      else
        0)
    (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
      if singletonLeftMiss
          (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded) labU edge.1 then
        (1 : ℝ)
      else
        0)
    (fun data => by
      rcases data with ⟨k, patch⟩
      simp [singletonLeftMiss, auxiliaryProjectionLeftDecoded, leftVertexFiberEquiv,
        projectionLeftPatch, ne_comm])

/-- Global auxiliary left-atlas miss mass, using the projection-left uniform vertex marginal. -/
def leftAtlasMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) : ℝ :=
  CompatibleEdgeMass.weightedValue
    (fun u : G.U => uniformObservationWeight u)
    (fun u => leftAtlasLocalMissMass (G := G) (r := r) decoded labU u)

/-- Global projection-left miss mass, decomposed by the same uniform left vertex marginal. -/
def projectionLeftMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) : ℝ :=
  CompatibleEdgeMass.weightedValue
    (fun u : G.U => uniformObservationWeight u)
    (fun u => projectionLeftLocalMissMass (G := G) (r := r) decoded labU u)

/--
Projection-left miss is dominated by auxiliary full-atlas miss with the finite quotient-patch
cardinality constant.
-/
theorem projectionLeftMiss_le_card_mul_leftAtlasMiss
    [Nonempty (QuotientPatch 2 G.a r)]
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) :
    projectionLeftMissMass (G := G) (r := r) decoded labU
      ≤
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
      leftAtlasMissMass (G := G) (r := r) decoded labU := by
  classical
  unfold projectionLeftMissMass leftAtlasMissMass CompatibleEdgeMass.weightedValue
  calc
    (∑ u : G.U,
        (uniformObservationWeight u : ℝ) *
          projectionLeftLocalMissMass (G := G) (r := r) decoded labU u)
        ≤
      ∑ u : G.U,
        (uniformObservationWeight u : ℝ) *
          ((Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
            leftAtlasLocalMissMass (G := G) (r := r) decoded labU u) := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_left
            (projectionLeftLocalMiss_le_card_mul_leftAtlasLocalMiss
              (G := G) (r := r) decoded labU u)
            (NNReal.coe_nonneg _)
    _ =
      (Fintype.card (QuotientPatch 2 G.a r) : ℝ) *
        ∑ u : G.U,
          (uniformObservationWeight u : ℝ) *
            leftAtlasLocalMissMass (G := G) (r := r) decoded labU u := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring

/--
The decomposed auxiliary projection-left miss mass is exactly the canonical uniform quotient-edge
singleton-left miss mass for the induced edge decoder.
-/
theorem projectionLeftMissMass_eq_uniformEdgeWeight_singletonLeftMiss
    (decoded : AuxiliaryPatchDecoded G r)
    (labU : G.LeftLabeling) :
    projectionLeftMissMass (G := G) (r := r) decoded labU =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss
          (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded) labU) := by
  classical
  calc
    projectionLeftMissMass (G := G) (r := r) decoded labU
        =
      Probability.avg (fun u : G.U =>
        CompatibleEdgeMass.weightedMass
          (fun edge : {edge : AffineProjectionQuotientEdge G r // edge.u = u} =>
            uniformObservationWeight edge)
          (fun edge =>
            singletonLeftMiss
              (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded) labU edge.1)) := by
          unfold projectionLeftMissMass
          rw [CompatibleEdgeMass.weightedValue_uniformObservationWeight_eq_avg]
          apply avg_congr
          intro u
          exact projectionLeftLocalMissMass_eq_localSingletonLeftMiss
            (G := G) (r := r) decoded labU u
    _ =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonLeftMiss
          (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded) labU) := by
          rw [uniformEdgeWeight_singletonLeftMiss_eq_avg_localSingletonLeftMiss]

/-- Local auxiliary right-atlas miss mass at one right vertex. -/
def rightAtlasLocalMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) (v : G.V) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 G.b r => uniformObservationWeight patch)
    (fun patch : QuotientPatch 2 G.b r =>
      decoded (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) ≠
        patch.eval (labV v))

/-- Projection-right miss mass under the canonical uniform projection-edge sampler. -/
def projectionRightMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (uniformEdgeWeight (G := G) (r := r))
    (fun e : AffineProjectionQuotientEdge G r =>
      decoded
          (auxiliaryRightPatchVertex (G := G) (r := r)
            (v := G.edgeVertex e.u e.k)
            (projectionRightPatch (G := G) (r := r) e)) ≠
        (projectionRightPatch (G := G) (r := r) e).eval
          (labV (G.edgeVertex e.u e.k)))

/--
The auxiliary projection-right miss mass is exactly the canonical uniform quotient-edge
singleton-right miss mass for the induced edge decoder.
-/
theorem projectionRightMissMass_eq_uniformEdgeWeight_singletonRightMiss
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) :
    projectionRightMissMass (G := G) (r := r) decoded labV =
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonRightMiss
          (auxiliaryProjectionRightDecoded (G := G) (r := r) decoded) labV) := by
  classical
  unfold projectionRightMissMass CompatibleEdgeMass.weightedMass
    CompatibleEdgeMass.weightedValue singletonRightMiss auxiliaryProjectionRightDecoded
  apply Finset.sum_congr rfl
  intro e _
  by_cases h :
      decoded (auxiliaryRightPatchVertex (G := G) (v := G.edgeVertex e.u e.k) e.rightPatch) =
        e.patch.eval (labV (G.edgeVertex e.u e.k))
  · simp [projectionRightPatch, h]
  · have h' :
        e.patch.eval (labV (G.edgeVertex e.u e.k)) ≠
          decoded
            (auxiliaryRightPatchVertex (G := G) (v := G.edgeVertex e.u e.k)
              e.rightPatch) :=
      Ne.symm h
    simp [projectionRightPatch, h, h']

/-- Auxiliary right-atlas miss mass using the projection-induced right vertex marginal. -/
def rightAtlasMissMass
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) : ℝ :=
  ∑ v : G.V,
    (rightVertexEdgeMarginalWeight (G := G) (r := r) v : ℝ) *
      rightAtlasLocalMissMass (G := G) (r := r) decoded labV v

/-- Averaging over an unused nonempty left product coordinate does not change a finite average. -/
theorem auxiliary_avg_prod_ignore_left
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (F : β → ℝ) :
    Probability.avg (fun p : α × β => F p.2) = Probability.avg F := by
  calc
    Probability.avg (fun p : α × β => F p.2)
        =
      Probability.avg (fun p : β × α => F p.1) := by
        exact avg_equiv (Equiv.prodComm α β)
          (fun p : α × β => F p.2)
          (fun p : β × α => F p.1)
          (fun _ => rfl)
    _ = Probability.avg F := by
        exact avg_prod_ignore_right F

/-- Conditioned on a fixed right vertex, projection-right miss is uniform right-patch miss. -/
theorem projectionRightLocalMiss_eq_rightAtlasLocalMiss
    [Nonempty (QuotientPatch 2 G.b r)]
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) (v : G.V)
    [Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}] :
    CompatibleEdgeMass.weightedMass
        (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
          uniformObservationWeight edge)
        (fun edge =>
          decoded
              (auxiliaryRightPatchVertex (G := G) (r := r)
                (v := G.edgeVertex edge.1.u edge.1.k)
                (projectionRightPatch (G := G) (r := r) edge.1)) ≠
            (projectionRightPatch (G := G) (r := r) edge.1).eval
              (labV (G.edgeVertex edge.1.u edge.1.k)))
      =
    rightAtlasLocalMissMass (G := G) (r := r) decoded labV v := by
  classical
  unfold rightAtlasLocalMissMass
  rw [CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg,
    CompatibleEdgeMass.weightedMass_uniformObservationWeight_eq_avg]
  let localIndicator :
      {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v} × QuotientPatch 2 G.b r →
        ℝ :=
    fun data =>
      if decoded
            (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) data.2) ≠
          data.2.eval (labV v) then
        (1 : ℝ)
      else
        0
  have hfiber :
      Probability.avg
          (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
            if decoded
                  (auxiliaryRightPatchVertex (G := G) (r := r)
                    (v := G.edgeVertex edge.1.u edge.1.k)
                    (projectionRightPatch (G := G) (r := r) edge.1)) ≠
                (projectionRightPatch (G := G) (r := r) edge.1).eval
                  (labV (G.edgeVertex edge.1.u edge.1.k)) then
              (1 : ℝ)
            else
              0)
        =
      Probability.avg localIndicator := by
    exact avg_equiv
      (rightVertexFiberEquiv (G := G) (r := r) v)
      (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
        if decoded
              (auxiliaryRightPatchVertex (G := G) (r := r)
                (v := G.edgeVertex edge.1.u edge.1.k)
                (projectionRightPatch (G := G) (r := r) edge.1)) ≠
            (projectionRightPatch (G := G) (r := r) edge.1).eval
              (labV (G.edgeVertex edge.1.u edge.1.k)) then
          (1 : ℝ)
        else
          0)
      localIndicator
      (fun edge => by
        rcases edge with ⟨⟨u, k, patch⟩, hv⟩
        cases hv
        rfl)
  calc
    Probability.avg
        (fun edge : rightVertexEdgeFiber (G := G) (r := r) v =>
          if decoded
                (auxiliaryRightPatchVertex (G := G) (r := r)
                  (v := G.edgeVertex edge.1.u edge.1.k)
                  (projectionRightPatch (G := G) (r := r) edge.1)) ≠
              (projectionRightPatch (G := G) (r := r) edge.1).eval
                (labV (G.edgeVertex edge.1.u edge.1.k)) then
            (1 : ℝ)
          else
            0)
        =
      Probability.avg localIndicator := hfiber
    _ =
      Probability.avg
        (fun patch : QuotientPatch 2 G.b r =>
          if decoded (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) ≠
              patch.eval (labV v) then
            (1 : ℝ)
          else
            0) := by
          exact auxiliary_avg_prod_ignore_left
            (fun patch : QuotientPatch 2 G.b r =>
              if decoded
                    (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch) ≠
                  patch.eval (labV v) then
                (1 : ℝ)
              else
                0)

/--
Projection-right miss equals auxiliary right-atlas miss when the auxiliary right atlas uses the
projection-induced right vertex marginal.
-/
theorem projectionRightMiss_eq_rightAtlasMiss
    [Nonempty (QuotientPatch 2 G.b r)]
    [∀ v : G.V, Nonempty (rightVertexEdgeFiber (G := G) (r := r) v)]
    [∀ v : G.V, Nonempty {uk : G.U × Fin D // G.edgeVertex uk.1 uk.2 = v}]
    (decoded : AuxiliaryPatchDecoded G r)
    (labV : G.RightLabeling) :
    projectionRightMissMass (G := G) (r := r) decoded labV =
      rightAtlasMissMass (G := G) (r := r) decoded labV := by
  classical
  unfold projectionRightMissMass rightAtlasMissMass
  rw [uniformEdgeWeight_weightedMass_eq_rightVertexWeightedLocalMass]
  apply Finset.sum_congr rfl
  intro v _
  rw [projectionRightLocalMiss_eq_rightAtlasLocalMiss
    (G := G) (r := r) decoded labV v]

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
