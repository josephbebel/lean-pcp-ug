import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P1P5UniformClean

/-!
# McKay--Wormald: lifting a fixed-`D` bound on `Y₂ ∩ Y₃(P₁P₅)` to the class

This file lifts a bound for each double-link graph `D` on the count of reverse choices in `Y₂`
and the `{p1,p5}` case of raw `Y₃` (McKay--Wormald Lemma 4.4) to the whole configuration class,
weighting each `D` by the size of its double-link fiber.  The bound is additive, a main term
`Q D` plus an error `E D`, as in the paper's signed-error form: the source-moment main term and
the collision error are kept separate until they are estimated.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The factorial weight `(d-2)!² d!^(n-2)` of one fixed-`D` profile term. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor
    {n d : ℕ} : ℝ :=
  (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ)

/-- The class normalization constant `(d-2)!² d!^(n-2) / d!^n`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization
    {n d : ℕ} : ℝ :=
  mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor (n := n) (d := d) /
    ((Nat.factorial d) ^ n : ℕ)

/-- For a double-link graph `D`, the number of triples (clean residual graph `S`, pairing `p` of
the class with double-link graph `D` and residual graph `S`, reverse choice in `Y₂` and in the
`{p1,p5}` case of raw `Y₃` for `p`). -/
def mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) : ℕ :=
  ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
    ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}

/-- The proposition that the additive bound `Q D + E D` holds for every double-link graph `D` with
`δ` edges and at least one clean residual graph: the coloured count
`mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D`, divided by the number of
clean residual graphs, is at most `(d-2)!² d!^(n-2) (Q D + E D)`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (Q E : SimpleGraph (Fin n) → ℝ) : Prop :=
  ∀ (D : SimpleGraph (Fin n)),
    (i.2.1.1 : ℕ) = D.edgeFinset.card →
    0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
    ((mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
      mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor (n := n) (d := d) *
        (Q D + E D)

/-- The proposition that the class aggregate of `Y₂ ∩ Y₃(P₁P₅)` choices is at most
`(d-2)!² d!^(n-2) / d!^n · ∑_D |fiber(D)| (Q D + E D)`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5ClassAggregateAdditiveBound
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (Q E : SimpleGraph (Fin n) → ℝ) : Prop :=
  ((∑ q : mckayWormaldConfigurationClass i,
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) : ℝ) ≤
    mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization (n := n) (d := d) *
      (∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          (Q D + E D))

set_option linter.constructorNameAsVariable false in
/-- For a fixed double-link graph `D`, the sum over all residual graphs equals the sum over clean
residual graphs. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_sum_cleanFixedD_fibre_eq
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ S : SimpleGraph (Fin n),
      ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z} := by
  let e :
      (Σ S : SimpleGraph (Fin n),
        mckayWormaldDoubleLinkSingleLinkFiber i D S) ≃
        (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1) := by
    let toFun :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) →
          (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1) :=
      fun z =>
        ⟨⟨z.1,
            mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D z.1 z.2,
            fun v =>
              mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
                i D z.1 hiell hit z.2 v⟩,
          z.2⟩
    let invFun :
        (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1) →
          (Σ S : SimpleGraph (Fin n),
            mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
      fun z => ⟨z.1.1, z.2⟩
    refine
      { toFun := toFun
        invFun := invFun
        left_inv := ?_
        right_inv := ?_ }
    · intro z
      cases z
      rfl
    · intro z
      cases z
      rfl
  let a :
      (Σ S : SimpleGraph (Fin n),
        mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw z.2.1.1.1.1 u}
  let b :
      (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw z.2.1.1.1.1 u}
  have hab : ∀ z, a z = b (e z) := by
    intro z
    dsimp [a, b, e]
  calc
    (∑ S : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) =
        ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), a z := by
      rw [Fintype.sum_sigma]
    _ = ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1), b z :=
      Fintype.sum_equiv e a b hab
    _ = _ := by
      rw [Fintype.sum_sigma]

set_option linter.constructorNameAsVariable false in
/-- The class aggregate of `Y₂ ∩ Y₃(P₁P₅)` choices, reindexed by double-link graphs and clean
residual graphs. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_eq_cleanFixedD_fibreSum
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z} := by
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z} :=
      mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_eq_fixedDResidualFiberSum i
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D hD
      exact mckayWormaldDSwitchingReverseY2Y3P1P5_sum_cleanFixedD_fibre_eq
        D hiell hit

set_option linter.constructorNameAsVariable false in
/-- Under the fixed-`D` additive bound, the count for one double-link graph `D` is at most the class
normalization constant times `|fiber(D)| (Q D + E D)`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_cleanFixedDCellCount_le_normalizedAdditive
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (Q E : SimpleGraph (Fin n) → ℝ)
    (hfixed :
      mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound i Q E)
    (D : SimpleGraph (Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ) ≤
      mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization (n := n) (d := d) *
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * (Q D + E D)) := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let P : ℕ := (Nat.factorial d) ^ n
  have hFzero (hzero : Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D = 0 := by
    have hEmpty : IsEmpty (mckayWormaldCleanResidualGraph (d := d) D) :=
      Fintype.card_eq_zero_iff.mp hzero
    unfold mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount
    apply Finset.sum_eq_zero
    intro S hS
    exact False.elim (hEmpty.false S)
  have hFzero_of_not_match
      (hmatch : ¬ ((i.2.1.1 : ℕ) = D.edgeFinset.card)) :
      mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D = 0 := by
    unfold mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount
    apply Finset.sum_eq_zero
    intro S hS
    apply Finset.sum_eq_zero
    intro p hp
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    exact (hmatch (hcountClass.symm.trans hcountGraph.symm)).elim
  have hFiberZero_of_not_match
      (hmatch : ¬ ((i.2.1.1 : ℕ) = D.edgeFinset.card)) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨?_⟩
    intro p
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    exact hmatch (hcountClass.symm.trans hcountGraph.symm)
  have hFiberZero
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hzero : Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    have hfactor :=
      mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
        i D hiell hmatch hit
    have hprod : Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        2 ^ D.edgeFinset.card = 0 := by
      rw [hfactor, hzero]
      simp
    rcases Nat.mul_eq_zero.mp hprod with h | h
    · exact h
    · have hpow : 0 < 2 ^ D.edgeFinset.card := by
        positivity
      omega
  have hratio
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card) :
      ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
        ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) =
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ)) := by
    have hfactor :=
      mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
        i D hiell hmatch hit
    have hfactorR :
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((2 ^ D.edgeFinset.card : ℕ) : ℝ) =
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) *
            ((Nat.factorial d) ^ n : ℕ) := by
      exact_mod_cast hfactor
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact hfactorR.symm
  by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
  · by_cases hD : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
    · have hDreal :
          0 < (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
        exact_mod_cast hD
      have hpowreal : 0 < ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
        positivity
      have hA :
          (mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) =
            (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ) *
              ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
        change ((mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D *
          2 ^ D.edgeFinset.card : ℕ) : ℝ) = _
        simp only [Nat.cast_mul]
      have hraw :
          (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ) =
            (mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
              ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
        rw [hA]
        apply (eq_div_iff (ne_of_gt hpowreal)).2
        ring
      have hmain :
          ((mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
            (K : ℝ) * (Q D + E D) := by
        simpa [K, mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor] using
          hfixed D hmatch hD
      calc
        (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ) =
            (mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
              ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := hraw
        _ =
            ((mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberCardMulColorFactor i D : ℝ) /
              (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) *
              ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
                ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hDreal, ne_of_gt hpowreal]
        _ ≤ ((K : ℝ) * (Q D + E D)) *
              ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
                ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
          have hcard_nonneg :
              (0 : ℝ) ≤ Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
            exact_mod_cast (Nat.zero_le (Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) D)))
          exact mul_le_mul_of_nonneg_right hmain
            (div_nonneg hcard_nonneg (le_of_lt hpowreal))
        _ = mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization
              (n := n) (d := d) *
            ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * (Q D + E D)) := by
          rw [hratio hmatch]
          dsimp [P, mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization,
            mckayWormaldDSwitchingReverseY2Y3P1P5ClassFactor]
          ring
    · have hzero := Nat.eq_zero_of_not_pos hD
      rw [hFzero hzero, hFiberZero hmatch hzero]
      simp
  · rw [hFzero_of_not_match hmatch, hFiberZero_of_not_match hmatch]
    simp

set_option linter.constructorNameAsVariable false in
/-- The fixed-`D` additive bound `mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound`
implies the class bound `mckayWormaldDSwitchingReverseY2Y3P1P5ClassAggregateAdditiveBound`, for a
class with no loops and no triple links. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_lift_fixedD_pointwiseError
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (Q E : SimpleGraph (Fin n) → ℝ)
    (hfixed :
      mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound i Q E) :
    mckayWormaldDSwitchingReverseY2Y3P1P5ClassAggregateAdditiveBound i Q E := by
  dsimp only [mckayWormaldDSwitchingReverseY2Y3P1P5ClassAggregateAdditiveBound]
  have hclass :
      (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) =
        ∑ D : SimpleGraph (Fin n),
          mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D := by
    rw [mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_eq_cleanFixedD_fibreSum
      hiell hit]
    apply Finset.sum_congr rfl
    intro D hD
    simp [mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount]
  have hclassReal :
      ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) : ℝ) =
        ∑ D : SimpleGraph (Fin n),
          (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ) := by
    exact_mod_cast hclass
  have hsum :
      (∑ D : SimpleGraph (Fin n),
        (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ)) ≤
        mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization (n := n) (d := d) *
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              (Q D + E D) := by
    calc
      (∑ D : SimpleGraph (Fin n),
          (mckayWormaldDSwitchingReverseY2Y3P1P5CleanFixedDCellCount i D : ℝ)) ≤
          ∑ D : SimpleGraph (Fin n),
            mckayWormaldDSwitchingReverseY2Y3P1P5ClassNormalization
              (n := n) (d := d) *
              ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
                (Q D + E D)) := by
        apply Finset.sum_le_sum
        intro D hD
        exact
          mckayWormaldDSwitchingReverseY2Y3P1P5_cleanFixedDCellCount_le_normalizedAdditive
            hiell hit Q E hfixed D
      _ = _ := by
        rw [Finset.mul_sum]
  rw [hclassReal]
  exact hsum

end
end
end Games.FeigeKilian
