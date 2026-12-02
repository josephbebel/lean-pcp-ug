import UniqueGames.ConstantRegime.MixedGrassmann.QuotientCollisionF2

/-!
# List-valued projection stitching for the binary mixed-Grassmann route

This is the projection-composition endpoint needed after switching the auxiliary full-atlas route
from singleton labels to bounded global label lists.  The key distinction is that projection
composition needs endpoint lists to cover the compatible local value, not merely hit some local
candidate.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

universe u v

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}

/-- The endpoint candidate lists contain a common quotient value on a projection edge. -/
def listProjectionCompatible
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  ∃ a, a ∈ leftValue e ∧ a ∈ rightValue e

/-- The selected left global list realizes every local candidate on this edge. -/
def listLeftCover
    (leftValue : AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  ∀ a ∈ leftValue e, ∃ lamU ∈ LU e.u, e.leftPatch.eval lamU = a

/-- The selected right global list realizes every local candidate on this edge. -/
def listRightCover
    (rightValue : AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  ∀ a ∈ rightValue e,
    ∃ lamV ∈ LV (G.edgeVertex e.u e.k), e.rightPatch.eval lamV = a

/-- Left endpoint non-cover event for projection composition. -/
def listLeftNoncover
    (leftValue : AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  ¬ listLeftCover leftValue LU e

/-- Right endpoint non-cover event for projection composition. -/
def listRightNoncover
    (rightValue : AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  ¬ listRightCover rightValue LV e

/-- A pair of listed outer labels collides under the quotient patch but fails the outer edge. -/
def listFalseCollision
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  ∃ lamU ∈ LU e.u,
  ∃ lamV ∈ LV (G.edgeVertex e.u e.k),
    e.patch.eval ((G.proj e.u e.k).eval lamU) = e.patch.eval lamV ∧
      (G.proj e.u e.k).eval lamU ≠ lamV

/-- The listed outer labels satisfy the underlying outer projection edge. -/
def listOuterSat
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (e : AffineProjectionQuotientEdge G r) : Prop :=
  G.listSatisfied LU LV e.u e.k

/--
Pointwise decomposition of a list-compatible projection edge.

Endpoint cover is intentionally stronger than endpoint hit: it lets both endpoint global lists
realize the same compatible quotient value.
-/
theorem listProjectionCompatible_cover
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (e : AffineProjectionQuotientEdge G r)
    (hcompat : listProjectionCompatible leftValue rightValue e) :
    listLeftNoncover leftValue LU e ∨
      listRightNoncover rightValue LV e ∨
        listFalseCollision LU LV e ∨
          listOuterSat LU LV e := by
  classical
  by_cases hleft : listLeftNoncover leftValue LU e
  · exact Or.inl hleft
  by_cases hright : listRightNoncover rightValue LV e
  · exact Or.inr (Or.inl hright)
  rcases hcompat with ⟨a, haL, haR⟩
  have hleftCover : listLeftCover leftValue LU e := not_not.mp hleft
  have hrightCover : listRightCover rightValue LV e := not_not.mp hright
  rcases hleftCover a haL with ⟨lamU, hlamU, hlamU_eval⟩
  rcases hrightCover a haR with ⟨lamV, hlamV, hlamV_eval⟩
  have hpatch_eq :
      e.patch.eval ((G.proj e.u e.k).eval lamU) = e.patch.eval lamV := by
    calc
      e.patch.eval ((G.proj e.u e.k).eval lamU)
          = e.leftPatch.eval lamU := by
            exact (leftPatch_eval e lamU).symm
      _ = a := hlamU_eval
      _ = e.rightPatch.eval lamV := hlamV_eval.symm
      _ = e.patch.eval lamV := by
            rw [rightPatch_eval]
  by_cases hsat : listOuterSat LU LV e
  · exact Or.inr (Or.inr (Or.inr hsat))
  · refine Or.inr (Or.inr (Or.inl ?_))
    refine ⟨lamU, hlamU, lamV, hlamV, hpatch_eq, ?_⟩
    intro hproj
    unfold listOuterSat AffineProjectionOuter.listSatisfied at hsat
    exact hsat ⟨lamU, hlamU, lamV, hlamV, hproj⟩

/-- Under uniform quotient-edge weights, list outer satisfaction has exactly outer list value. -/
theorem listOuterSat_mass_eq_outerListValue
    [Nonempty (QuotientPatch 2 G.b r)]
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b)) :
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (listOuterSat (G := G) (r := r) LU LV) =
      G.listValue LU LV := by
  classical
  let pred : G.U → Fin D → Prop :=
    fun u k => G.listSatisfied LU LV u k
  have hmass_congr :
      CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
          (listOuterSat (G := G) (r := r) LU LV) =
        CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
          (fun e : AffineProjectionQuotientEdge G r => pred e.u e.k) := by
    exact CompatibleEdgeMass.weightedMass_congr
      (uniformEdgeWeight (G := G) (r := r)) (fun e => by rfl)
  calc
    CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (listOuterSat (G := G) (r := r) LU LV)
        =
      CompatibleEdgeMass.weightedMass (uniformEdgeWeight (G := G) (r := r))
        (fun e : AffineProjectionQuotientEdge G r => pred e.u e.k) := hmass_congr
    _ = Probability.avg (fun uk : G.U × Fin D => if pred uk.1 uk.2 then (1 : ℝ) else 0) := by
          rw [uniformEdgeWeight_incidenceMarginal_eq_outerUniform
            (G := G) (r := r) (pred := pred)]
    _ = G.listValue LU LV := by
          simp [pred, AffineProjectionOuter.listValue]

/--
Union bound for a fixed finite pair of right-label lists under one random quotient patch.

This is the local per-incidence collision statement needed by list-valued projection stitching:
it uses the fixed-pair quotient-patch collision theorem, not the weaker averaged singleton
outer-label collision interface.
-/
theorem quotientPatchPairListCollisionMass_le_card_mul
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    {χ : ℝ}
    (H : QuotientPatchPairCollisionBound 2 r χ)
    (S T : Finset (AffineLabelSpace 2 m)) :
    Probability.avg (fun patch : QuotientPatch 2 m r =>
      if ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y then
        (1 : ℝ)
      else
        0)
      ≤ (S.card : ℝ) * (T.card : ℝ) * χ := by
  classical
  let Pair := {p : AffineLabelSpace 2 m × AffineLabelSpace 2 m // p ∈ S.product T}
  let pairIndicator : Pair → QuotientPatch 2 m r → ℝ :=
    fun p patch =>
      if patch.eval p.1.1 = patch.eval p.1.2 ∧ p.1.1 ≠ p.1.2 then
        (1 : ℝ)
      else
        0
  have hpoint :
      ∀ patch : QuotientPatch 2 m r,
        (if ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y then
            (1 : ℝ)
          else
            0)
          ≤ ∑ p : Pair, pairIndicator p patch := by
    intro patch
    by_cases h :
        ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y
    · rcases h with ⟨x, hx, y, hy, hxy, hne⟩
      let p : Pair := ⟨(x, y), by simp [hx, hy]⟩
      have hexists :
          ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y :=
        ⟨x, hx, y, hy, hxy, hne⟩
      have hpterm : pairIndicator p patch = 1 := by
        simp [pairIndicator, p, hxy, hne]
      have hnonneg : ∀ q ∈ (Finset.univ : Finset Pair), 0 ≤ pairIndicator q patch := by
        intro q _hq
        by_cases hq :
            patch.eval q.1.1 = patch.eval q.1.2 ∧ q.1.1 ≠ q.1.2 <;>
          simp [pairIndicator, hq]
      have hone_le :
          (1 : ℝ) ≤ ∑ q : Pair, pairIndicator q patch := by
        have hp_le :=
          Finset.single_le_sum hnonneg (Finset.mem_univ p)
        simpa [hpterm] using hp_le
      simpa [hexists] using hone_le
    · have hsum_nonneg : 0 ≤ ∑ p : Pair, pairIndicator p patch := by
        apply Finset.sum_nonneg
        intro p _hp
        by_cases hp :
            patch.eval p.1.1 = patch.eval p.1.2 ∧ p.1.1 ≠ p.1.2 <;>
          simp [pairIndicator, hp]
      simp [h, hsum_nonneg]
  have havg_le :=
    projectionAvg_le_avg_of_mono (α := QuotientPatch 2 m r) hpoint
  have havg_sum :
      Probability.avg (fun patch : QuotientPatch 2 m r =>
          ∑ p : Pair, pairIndicator p patch) =
        ∑ p : Pair, Probability.avg (fun patch : QuotientPatch 2 m r =>
          pairIndicator p patch) := by
    exact projectionAvg_sum_comm
      (α := QuotientPatch 2 m r) (β := Pair)
      (fun patch p => pairIndicator p patch)
  have hpair :
      ∀ p : Pair,
        Probability.avg (fun patch : QuotientPatch 2 m r => pairIndicator p patch) ≤ χ := by
    intro p
    by_cases hxy : p.1.1 = p.1.2
    · have hzero :
          Probability.avg (fun patch : QuotientPatch 2 m r => pairIndicator p patch) = 0 := by
        calc
          Probability.avg (fun patch : QuotientPatch 2 m r => pairIndicator p patch)
              = Probability.avg (fun _patch : QuotientPatch 2 m r => (0 : ℝ)) := by
                apply avg_congr
                intro patch
                simp [pairIndicator, hxy]
          _ = 0 := by
                exact avg_const 0
      rw [hzero]
      exact H.nonneg
    · have heq :
          Probability.avg (fun patch : QuotientPatch 2 m r => pairIndicator p patch) =
            quotientPatchPairCollisionMass 2 m r p.1.1 p.1.2 := by
        unfold quotientPatchPairCollisionMass
        apply avg_congr
        intro patch
        simp [pairIndicator, hxy]
      rw [heq]
      exact H.pairCollisionMass_le hxy
  have hsum_le :
      (∑ p : Pair,
        Probability.avg (fun patch : QuotientPatch 2 m r => pairIndicator p patch))
        ≤ ∑ _p : Pair, χ := by
    apply Finset.sum_le_sum
    intro p _hp
    exact hpair p
  have hcardPair : Fintype.card Pair = S.card * T.card := by
    simpa [Pair] using (Fintype.card_coe (S.product T))
  calc
    Probability.avg (fun patch : QuotientPatch 2 m r =>
      if ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y then
        (1 : ℝ)
      else
        0)
        ≤ Probability.avg (fun patch : QuotientPatch 2 m r =>
            ∑ p : Pair, pairIndicator p patch) := havg_le
    _ = ∑ p : Pair, Probability.avg (fun patch : QuotientPatch 2 m r =>
          pairIndicator p patch) := havg_sum
    _ ≤ ∑ _p : Pair, χ := hsum_le
    _ = (Fintype.card Pair : ℝ) * χ := by
          simp [nsmul_eq_mul]
    _ = ((S.card * T.card : ℕ) : ℝ) * χ := by
          rw [hcardPair]
    _ = (S.card : ℝ) * (T.card : ℝ) * χ := by
          rw [Nat.cast_mul]

/--
List false-collision mass is bounded by `NU * NV` times the fixed-pair quotient-patch collision
budget.

This is the derived list-collision input needed by the final list projection route.  The proof is
conditional on the fixed-pair collision interface because the older singleton collision interface
averages over fixed global labelings and is too weak for edge-dependent list choices.
-/
theorem listFalseCollision_mass_le_card_mul_pairCollision
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {χ : ℝ}
    (H : QuotientPatchPairCollisionBound 2 r χ)
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (hLU : ∀ u, (LU u).card ≤ NU)
    (hLV : ∀ v, (LV v).card ≤ NV) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listFalseCollision (G := G) (r := r) LU LV)
      ≤ (NU : ℝ) * (NV : ℝ) * χ := by
  classical
  let Q := QuotientPatch 2 G.b r
  let localPred : (G.U × Fin D) → Q → Prop := fun uk patch =>
    ∃ lamU ∈ LU uk.1,
    ∃ lamV ∈ LV (G.edgeVertex uk.1 uk.2),
      patch.eval ((G.proj uk.1 uk.2).eval lamU) = patch.eval lamV ∧
        (G.proj uk.1 uk.2).eval lamU ≠ lamV
  have hmass_avg :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r) LU LV) =
        Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
          if listFalseCollision (G := G) (r := r) LU LV e then (1 : ℝ) else 0) := by
    exact uniformEdgeWeight_weightedMass_eq_avg
      (G := G) (r := r)
      (pred := listFalseCollision (G := G) (r := r) LU LV)
  have havg_equiv :
      Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
          if listFalseCollision (G := G) (r := r) LU LV e then (1 : ℝ) else 0) =
        Probability.avg (fun p : (G.U × Fin D) × Q =>
          if localPred p.1 p.2 then (1 : ℝ) else 0) := by
    refine avg_equiv
      (quotientOuterPatchEquiv (G := G) (r := r))
      (fun e : AffineProjectionQuotientEdge G r =>
        if listFalseCollision (G := G) (r := r) LU LV e then (1 : ℝ) else 0)
      (fun p : (G.U × Fin D) × Q =>
        if localPred p.1 p.2 then (1 : ℝ) else 0)
      ?_
    rintro ⟨u, k, patch⟩
    have hiff :
        listFalseCollision (G := G) (r := r) LU LV ⟨u, k, patch⟩ ↔
          localPred (u, k) patch := by
      simp [localPred, listFalseCollision]
    by_cases h : localPred (u, k) patch
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left (by
        simpa [quotientOuterPatchEquiv, equivProd] using h)]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right (by
        simpa [quotientOuterPatchEquiv, equivProd] using h)]
  have hχList_nonneg : 0 ≤ (NU : ℝ) * (NV : ℝ) * χ := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) H.nonneg
  have hright :
      ∀ uk : G.U × Fin D,
        Probability.avg (fun patch : Q =>
          if localPred uk patch then (1 : ℝ) else 0)
        ≤ (NU : ℝ) * (NV : ℝ) * χ := by
    intro uk
    let S : Finset (AffineLabelSpace 2 G.b) :=
      (LU uk.1).image (G.proj uk.1 uk.2).eval
    let T : Finset (AffineLabelSpace 2 G.b) :=
      LV (G.edgeVertex uk.1 uk.2)
    have hevent :
        Probability.avg (fun patch : Q =>
            if localPred uk patch then (1 : ℝ) else 0) =
          Probability.avg (fun patch : Q =>
            if ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y then
              (1 : ℝ)
            else
              0) := by
      apply avg_congr
      intro patch
      have hiff :
          localPred uk patch ↔
            ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y := by
        constructor
        · rintro ⟨lamU, hlamU, lamV, hlamV, hcol, hne⟩
          refine ⟨(G.proj uk.1 uk.2).eval lamU, ?_, lamV, ?_, hcol, hne⟩
          · exact Finset.mem_image.mpr ⟨lamU, hlamU, rfl⟩
          · exact hlamV
        · rintro ⟨x, hx, y, hy, hcol, hne⟩
          rcases Finset.mem_image.mp hx with ⟨lamU, hlamU, rfl⟩
          exact ⟨lamU, hlamU, y, hy, hcol, hne⟩
      by_cases hlocal : localPred uk patch
      · have hlist : ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y :=
          hiff.1 hlocal
        simp [hlocal, hlist]
      · have hlist : ¬ ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y := by
          intro hlist
          exact hlocal (hiff.2 hlist)
        simp [hlocal, hlist]
    have hlocal :=
      quotientPatchPairListCollisionMass_le_card_mul
        (m := G.b) (r := r) H S T
    have hS : (S.card : ℝ) ≤ NU := by
      exact_mod_cast (le_trans Finset.card_image_le (hLU uk.1))
    have hT : (T.card : ℝ) ≤ NV := by
      exact_mod_cast hLV (G.edgeVertex uk.1 uk.2)
    have hmul :
        (S.card : ℝ) * (T.card : ℝ) * χ ≤ (NU : ℝ) * (NV : ℝ) * χ := by
      have hT0 : 0 ≤ (T.card : ℝ) := by positivity
      have hNU0 : 0 ≤ (NU : ℝ) := by positivity
      have hST_le_NUT :
          (S.card : ℝ) * (T.card : ℝ) ≤ (NU : ℝ) * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_right hS hT0
      have hNUT_le_NUNV :
          (NU : ℝ) * (T.card : ℝ) ≤ (NU : ℝ) * (NV : ℝ) :=
        mul_le_mul_of_nonneg_left hT hNU0
      have hprod : (S.card : ℝ) * (T.card : ℝ) ≤ (NU : ℝ) * (NV : ℝ) :=
        le_trans hST_le_NUT hNUT_le_NUNV
      exact mul_le_mul_of_nonneg_right hprod H.nonneg
    calc
      Probability.avg (fun patch : Q =>
          if localPred uk patch then (1 : ℝ) else 0)
          =
        Probability.avg (fun patch : Q =>
          if ∃ x ∈ S, ∃ y ∈ T, patch.eval x = patch.eval y ∧ x ≠ y then
            (1 : ℝ)
          else
            0) := hevent
      _ ≤ (S.card : ℝ) * (T.card : ℝ) * χ := hlocal
      _ ≤ (NU : ℝ) * (NV : ℝ) * χ := hmul
  calc
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listFalseCollision (G := G) (r := r) LU LV)
        =
      Probability.avg (fun e : AffineProjectionQuotientEdge G r =>
        if listFalseCollision (G := G) (r := r) LU LV e then (1 : ℝ) else 0) := hmass_avg
    _ =
      Probability.avg (fun p : (G.U × Fin D) × Q =>
        if localPred p.1 p.2 then (1 : ℝ) else 0) := havg_equiv
    _ ≤ (NU : ℝ) * (NV : ℝ) * χ :=
      mixedGrassmann_avg_prod_le_of_right_avg_le hχList_nonneg hright

/-- List-compatible projection mass is controlled by non-cover, collision, and outer list value. -/
theorem projectionCompatibleMass_le_noncover_add_collision_add_outerListValue_list
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ sList : ℝ}
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r) LU LV) ≤ χ)
    (houter : G.listValue LU LV ≤ sList) :
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listProjectionCompatible leftValue rightValue)
      ≤
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listLeftNoncover leftValue LU)
      +
    CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (listRightNoncover rightValue LV)
      +
    χ
      +
    sList := by
  classical
  let w : AffineProjectionQuotientEdge G r → NNReal :=
    uniformEdgeWeight (G := G) (r := r)
  let Compatible : AffineProjectionQuotientEdge G r → Prop :=
    listProjectionCompatible leftValue rightValue
  let LeftMiss : AffineProjectionQuotientEdge G r → Prop :=
    listLeftNoncover leftValue LU
  let RightMiss : AffineProjectionQuotientEdge G r → Prop :=
    listRightNoncover rightValue LV
  let FalseCollision : AffineProjectionQuotientEdge G r → Prop :=
    listFalseCollision (G := G) (r := r) LU LV
  let OuterSat : AffineProjectionQuotientEdge G r → Prop :=
    listOuterSat (G := G) (r := r) LU LV
  have hpoint :
      ∀ e : AffineProjectionQuotientEdge G r, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterSat e := by
    intro e hcompat
    exact listProjectionCompatible_cover leftValue rightValue LU LV e hcompat
  have houter_mass :
      CompatibleEdgeMass.weightedMass w OuterSat ≤ sList := by
    exact le_trans
      (le_of_eq (listOuterSat_mass_eq_outerListValue (G := G) (r := r) LU LV))
      houter
  have hstitch :=
    projectionCompatibleMass_le_outerListValue_of_vertexwiseStitching
      w Compatible LeftMiss RightMiss FalseCollision OuterSat hpoint
      (le_refl (CompatibleEdgeMass.weightedMass w LeftMiss))
      (le_refl (CompatibleEdgeMass.weightedMass w RightMiss))
      hcollision houter_mass
  exact hstitch

/-- Projection value bound from list-valued endpoint cover and outer list soundness. -/
theorem projectionValue_le_tau_add_consistencyDeficits_list
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ sList τP K projectionValue leftConsistencyValue rightConsistencyValue : ℝ}
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (hτP1 : τP ≤ 1)
    (hprojection :
      projectionValue ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible leftValue rightValue))
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r) LU LV) ≤ χ)
    (houterSound : G.listValue LU LV ≤ sList)
    (hmissL :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listLeftNoncover leftValue LU)
        ≤ K * (1 - leftConsistencyValue))
    (hmissR :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listRightNoncover rightValue LV)
        ≤ K * (1 - rightConsistencyValue)) :
    projectionValue ≤
      τP + (1 - τP) *
        (K * (1 - leftConsistencyValue) +
          K * (1 - rightConsistencyValue) + χ + sList) := by
  let w := uniformEdgeWeight (G := G) (r := r)
  let Compatible := listProjectionCompatible leftValue rightValue
  let LeftMiss := listLeftNoncover leftValue LU
  let RightMiss := listRightNoncover rightValue LV
  have hcompatible_raw :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        CompatibleEdgeMass.weightedMass w LeftMiss +
          CompatibleEdgeMass.weightedMass w RightMiss + χ + sList := by
    exact projectionCompatibleMass_le_noncover_add_collision_add_outerListValue_list
      (G := G) (r := r) leftValue rightValue LU LV hcollision houterSound
  have hcompatible :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        K * (1 - leftConsistencyValue) +
          K * (1 - rightConsistencyValue) + χ + sList := by
    nlinarith
  have hcoef : 0 ≤ 1 - τP := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcompatible hcoef
  nlinarith

/-- Scalar chosen-weight endpoint for list-valued projection composition. -/
theorem mixedValue_le_constantGap_of_listProjection_chosenWeights
    [Nonempty (QuotientPatch 2 G.b r)]
    {χ sList τP K γ leftConsistencyValue rightConsistencyValue projectionValue : ℝ}
    (leftValue rightValue :
      AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r))
    (LU : G.U → Finset (AffineLabelSpace 2 G.a))
    (LV : G.V → Finset (AffineLabelSpace 2 G.b))
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + sList ≤ 1 / 4)
    (hleftOne : leftConsistencyValue ≤ 1)
    (hrightOne : rightConsistencyValue ≤ 1)
    (hprojection :
      projectionValue ≤
        τP + (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (listProjectionCompatible leftValue rightValue))
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r) LU LV) ≤ χ)
    (houterSound : G.listValue LU LV ≤ sList)
    (hmissL :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listLeftNoncover leftValue LU)
        ≤ K * (1 - leftConsistencyValue))
    (hmissR :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listRightNoncover rightValue LV)
        ≤ K * (1 - rightConsistencyValue)) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 16 := by
  have hVP_bound :
      projectionValue ≤
        τP + (1 - τP) *
          (K * (1 - leftConsistencyValue) +
            K * (1 - rightConsistencyValue) + χ + sList) :=
    projectionValue_le_tau_add_consistencyDeficits_list
      (G := G) (r := r) leftValue rightValue LU LV
      hτP1 hprojection hcollision houterSound hmissL hmissR
  exact mixedValue_le_constantGap_of_projectionTradeoff_chosenWeights
    (K := K) (τ := τP) (χ := χ) (s := sList) (γ := γ)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hτP0 hτP1 hτgap hγ hχs hleftOne hrightOne hVP_bound

end AffineProjectionQuotientEdge

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level constant-gap theorem for list-valued projection composition.

The caller supplies bounded global outer lists through `hdecoded`; outer list soundness is used
directly rather than converting to singleton labels.
-/
theorem value_le_constantGap_of_listProjection_chosenWeights_of_listSound
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {χ sList τP K γ : ℝ}
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : χ + sList ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterListSound : G.ListSound NU NV sList)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftValue rightValue :
          AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r),
        ∃ LU : G.U → Finset (AffineLabelSpace 2 G.a),
        ∃ LV : G.V → Finset (AffineLabelSpace 2 G.b),
          (∀ u, (LU u).card ≤ NU) ∧
          (∀ v, (LV v).card ≤ NV) ∧
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.listProjectionCompatible
                    leftValue rightValue)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listFalseCollision (G := G) (r := r) LU LV)
            ≤ χ
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
            ≤ K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
            ≤ K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  intro ℓ
  rcases hdecoded ℓ with
    ⟨leftValue, rightValue, LU, LV, hLU, hLV, hprojection, hcollision, hmissL, hmissR⟩
  have houter : G.listValue LU LV ≤ sList :=
    houterListSound LU LV hLU hLV
  have hscalar :=
    AffineProjectionQuotientEdge.mixedValue_le_constantGap_of_listProjection_chosenWeights
      (G := G) (r := r)
      leftValue rightValue LU LV hK0 hτP0 hτP1 hτgap hγ hχs
      (hleftOne ℓ) (hrightOne ℓ) hprojection hcollision houter hmissL hmissR
  simpa [MixedGrassmannUG.value, hwL, hwR, hwP] using hscalar

/--
Object-level list projection theorem with the list false-collision bound derived from the
fixed-pair quotient-patch collision interface.

This removes the explicit `listFalseCollision` mass hypothesis from callers.  The collision budget
is multiplied by the left and right list-size bounds.
-/
theorem value_le_constantGap_of_listProjection_chosenWeights_of_pairCollision_listSound
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {χ sList τP K γ : ℝ}
    (hCollision : QuotientPatchPairCollisionBound 2 r χ)
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : (NU : ℝ) * (NV : ℝ) * χ + sList ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterListSound : G.ListSound NU NV sList)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftValue rightValue :
          AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r),
        ∃ LU : G.U → Finset (AffineLabelSpace 2 G.a),
        ∃ LV : G.V → Finset (AffineLabelSpace 2 G.b),
          (∀ u, (LU u).card ≤ NU) ∧
          (∀ v, (LV v).card ≤ NV) ∧
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.listProjectionCompatible
                    leftValue rightValue)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
            ≤ K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
            ≤ K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  refine
    M.value_le_constantGap_of_listProjection_chosenWeights_of_listSound
      (G := G) (r := r) (NU := NU) (NV := NV)
      (χ := (NU : ℝ) * (NV : ℝ) * χ) (sList := sList)
      hwP hwL hwR hK0 hτP0 hτP1 hτgap hγ hχs
      hleftOne hrightOne houterListSound ?_
  intro ℓ
  rcases hdecoded ℓ with
    ⟨leftValue, rightValue, LU, LV, hLU, hLV, hprojection, hmissL, hmissR⟩
  refine ⟨leftValue, rightValue, LU, LV, hLU, hLV, hprojection, ?_, hmissL, hmissR⟩
  exact AffineProjectionQuotientEdge.listFalseCollision_mass_le_card_mul_pairCollision
    (G := G) (r := r) hCollision LU LV hLU hLV

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
