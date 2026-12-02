import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8Probability
import Games.FeigeKilian.McKayWormald.ReverseY3.UniformClean

/-!
# McKay--Wormald: uniform clean `P₄P₈` class fiber

This file performs the fixed-`D` class-fiber normalization by the color factor `2 ^ |E(D)|`, the
lift through the exact predecessor-class partition, and the specialization to one global finite
scale, for the `Y₂`--`Y₃(P₄P₈)` case of the reverse switching. The prescribed-carrier probability
and relative-error estimates come from the other `P4P8` files of this directory; the
endpoint-pair swap is used only to transport the collision-scale bound from the `P₁P₅` case.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The colored clean class fiber for the raw `P₄P₈` case: the number of pairs (clean residual
graph `S`, double-link/single-link fiber element `p`) together with an initial choice satisfying
`Y₂` and the raw `Y₃(P₄P₈)` condition at `p`, multiplied by the color factor `2 ^ |E(D)|`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) : ℕ :=
  (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
    ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
    2 ^ D.edgeFinset.card

set_option linter.constructorNameAsVariable false in
/-- With no loops and no triple edges in the class index, and `|E(D)|` double edges, the colored
`P₄P₈` class fiber equals the corresponding sum over clean residual graphs and port
assignments. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_classFiberCardMulColorFactor_eq_portAssignmentCard
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z} := by
  unfold mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  exact
    mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_eq_portAssignment
      (i := i) (D := D) (S := S.1) hiell hidouble hit S.2.1

set_option linter.constructorNameAsVariable false in
/-- Fixed-`D` `P₄P₈` main-term bound in the class fiber. Under a uniform relative-error bound
`|r z e| ≤ B` on the prescribed-carrier probabilities, the colored class fiber divided by the
number of clean residual graphs is at most `(d-2)!² · d!^(n-2)` times the `P₄P₈` main-term
aggregate times `1 + R`, for some `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_classFiber_conditional_le_mainTerm_of_relativeError
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B) :
    ∃ R : ℝ,
      ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) ∧
      |R| ≤ B := by
  have hmain :=
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalFixedD_sixCellMainTerm_of_relativeError
      D hcard r hr B hrBound hB
  rcases hmain with ⟨R, hR, hRbound⟩
  refine ⟨R, ?_, hRbound⟩
  rw [mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_classFiberCardMulColorFactor_eq_portAssignmentCard
    D hiell hidouble hit]
  exact hR

set_option linter.constructorNameAsVariable false in
/-- The sum of the predecessor fiber over all graphs `S` equals the sum over clean residual
graphs only: the other graphs contribute nothing. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_cleanFiber_sum_eq_allFiber_sum
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ S : SimpleGraph (Fin n),
      ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z} := by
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
        mckayWormaldDSwitchingReverseY3P4P8Raw z.2.1.1.1.1 u}
  let b :
      (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw z.2.1.1.1.1 u}
  have hab : ∀ z, a z = b (e z) := by
    intro z
    dsimp [a, b, e]
  calc
    (∑ S : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) =
        ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), a z := by
      rw [Fintype.sum_sigma]
    _ = ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1), b z :=
      Fintype.sum_equiv e a b hab
    _ = (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) := by
      rw [Fintype.sum_sigma]

set_option linter.constructorNameAsVariable false in
/-- Lift of a fixed-`D` `P₄P₈` class-fiber estimate through the exact predecessor-class
partition: if every `D` with the class's double-edge count satisfies the fixed-`D` bound with
moment `Q D` and error at most `B`, then the number of `Y₂`--`Y₃(P₄P₈)` initial choices summed
over the configuration class is at most
`(d-2)!² · d!^(n-2) / d!^n · ∑_D |fiber D| · Q D · (1 + R)` with `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_lift_fixedD
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (Q : SimpleGraph (Fin n) → ℝ)
    (hQ : ∀ D, 0 ≤ Q D)
    (B : ℝ)
    (hB : 0 ≤ B)
    (hfixed : ∀ (D : SimpleGraph (Fin n)),
      (i.2.1.1 : ℕ) = D.edgeFinset.card →
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
            Q D * (1 + R) ∧
        |R| ≤ B) :
    ∃ R : ℝ,
      ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) : ℝ) ≤
        ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
          (1 + R) ∧
      |R| ≤ B := by
  let F : SimpleGraph (Fin n) → ℕ := fun D =>
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let P : ℕ := (Nat.factorial d) ^ n
  have hclass :
      (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) =
        ∑ D : SimpleGraph (Fin n), F D := by
    calc
      (∑ q : mckayWormaldConfigurationClass i,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) =
          ∑ D : SimpleGraph (Fin n),
            ∑ S : SimpleGraph (Fin n),
              ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
                Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                  mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
                    mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z} :=
        mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_eq_fixedDResidualFiberSum i
      _ = ∑ D : SimpleGraph (Fin n), F D := by
        apply Finset.sum_congr rfl
        intro D hD
        simpa [F] using
          (mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_cleanFiber_sum_eq_allFiber_sum
            D hiell hit)
  have hclassReal :
      ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) : ℝ) =
        ∑ D : SimpleGraph (Fin n), (F D : ℝ) := by
    exact_mod_cast hclass
  have hFzero (D : SimpleGraph (Fin n))
      (hzero : Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      F D = 0 := by
    have hEmpty : IsEmpty (mckayWormaldCleanResidualGraph (d := d) D) :=
      Fintype.card_eq_zero_iff.mp hzero
    dsimp [F]
    apply Finset.sum_eq_zero
    intro S hS
    exact False.elim (hEmpty.false S)
  have hFzero_of_not_match (D : SimpleGraph (Fin n))
      (hmatch : ¬ ((i.2.1.1 : ℕ) = D.edgeFinset.card)) :
      F D = 0 := by
    dsimp [F]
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
  have hFiberZero_of_not_match (D : SimpleGraph (Fin n))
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
  have hFiberZero (D : SimpleGraph (Fin n))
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
  have hratio (D : SimpleGraph (Fin n))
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
  let r : SimpleGraph (Fin n) → ℝ := fun D =>
    if hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card then
      if hclean : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) then
        Classical.choose (hfixed D hmatch hclean)
      else 0
    else 0
  have hrSpec (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hD : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
      ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (K : ℝ) * Q D * (1 + r D) ∧
        |r D| ≤ B := by
    dsimp [r]
    rw [dite_eq_left hmatch, dite_eq_left hD]
    simpa [K] using Classical.choose_spec (hfixed D hmatch hD)
  have hpoint (D : SimpleGraph (Fin n)) :
      (F D : ℝ) ≤
        ((K : ℝ) / (P : ℝ)) *
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
            (1 + r D)) := by
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hD : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
      · have hDreal :
            0 < (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
          exact_mod_cast hD
        have hpowreal : 0 < ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          positivity
        have hA :
            (mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) =
              (F D : ℝ) * ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          change ((F D * 2 ^ D.edgeFinset.card : ℕ) : ℝ) =
            (F D : ℝ) * ((2 ^ D.edgeFinset.card : ℕ) : ℝ)
          simp only [Nat.cast_mul]
        have hraw :
            (F D : ℝ) =
              (mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
                ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          rw [hA]
          apply (eq_div_iff (ne_of_gt hpowreal)).2
          ring
        have hmain := (hrSpec D hmatch hD).1
        have hcleanPowNonneg :
            0 ≤ (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
              ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          have hcardNonneg :
              0 ≤ (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) :=
            Nat.cast_nonneg _
          have hpowPos : 0 < ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
            positivity
          exact div_nonneg hcardNonneg (le_of_lt hpowPos)
        calc
          (F D : ℝ) =
              (mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
                ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := hraw
          _ =
              ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) *
                ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
                  ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
            let a :=
              (mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ)
            let b := ((2 ^ D.edgeFinset.card : ℕ) : ℝ)
            let c := (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)
            have hb : b ≠ 0 := by
              dsimp [b]
              exact ne_of_gt hpowreal
            have hc : c ≠ 0 := by
              dsimp [c]
              exact ne_of_gt hDreal
            have hab : a / b = (a / c) * (c / b) := by
              field_simp [hb, hc]
            simpa [a, b, c] using hab
          _ ≤ ((K : ℝ) * Q D * (1 + r D)) *
                ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
                  ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hmain hcleanPowNonneg
          _ = ((K : ℝ) / (P : ℝ)) *
                ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
                  (1 + r D)) := by
            rw [hratio D hmatch]
            dsimp [P]
            ring
      · have hzero := Nat.eq_zero_of_not_pos hD
        have hzeroF := hFzero D hzero
        have hzeroFiber := hFiberZero D hmatch hzero
        have hrzero : r D = 0 := by
          dsimp [r]
          rw [dite_eq_left hmatch, dite_eq_right hD]
        rw [hzeroF, hzeroFiber, hrzero]
        simp
    · have hzeroF := hFzero_of_not_match D hmatch
      have hzeroFiber := hFiberZero_of_not_match D hmatch
      have hrzero : r D = 0 := by
        dsimp [r]
        rw [dite_eq_right hmatch]
      rw [hzeroF, hzeroFiber, hrzero]
      simp
  have hB_all : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), |r D| ≤ B := by
    intro D hD
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hclean :
          0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
      · exact (hrSpec D hmatch hclean).2
      · have hrzero : r D = 0 := by
          dsimp [r]
          rw [dite_eq_left hmatch, dite_eq_right hclean]
        rw [hrzero, abs_zero]
        exact hB
    · have hrzero : r D = 0 := by
        dsimp [r]
        rw [dite_eq_right hmatch]
      rw [hrzero, abs_zero]
      exact hB
  have hnonneg : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      0 ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D := by
    intro D hD
    have hcard : (0 : ℝ) ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
      exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i D)))
    exact mul_nonneg hcard (hQ D)
  obtain ⟨R, hRsum, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists
      (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
      (a := fun D => (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D)
      (r := r) (B := B) hnonneg hB_all hB
  have hsum :
      (∑ D : SimpleGraph (Fin n), (F D : ℝ)) ≤
        ((K : ℝ) / (P : ℝ)) *
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
              (1 + r D) := by
    calc
      (∑ D : SimpleGraph (Fin n), (F D : ℝ)) ≤
          ∑ D : SimpleGraph (Fin n),
            ((K : ℝ) / (P : ℝ)) *
              ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
                (1 + r D)) := by
        apply Finset.sum_le_sum
        intro D hD
        exact hpoint D
      _ = _ := by
        rw [Finset.mul_sum]
  refine ⟨R, ?_, hRbound⟩
  rw [hclassReal]
  calc
    (∑ D : SimpleGraph (Fin n), (F D : ℝ)) ≤
        ((K : ℝ) / (P : ℝ)) *
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
              (1 + r D) := hsum
    _ = ((K : ℝ) / (P : ℝ)) *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
          (1 + R) := by
      have hRsum' :
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
              (1 + r D)) =
              (∑ D : SimpleGraph (Fin n),
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
              (1 + R) := by
        exact hRsum
      rw [hRsum']
      ring
    _ = _ := by
      rfl

/-- The `P₄P₈` class-fiber estimate under one global finite scale: when
`512 · (double-edge count) + 4096 · g · (g + d + 2) + 24 ≤ 2M`, every `D` in the class satisfies
the fixed-`D` source-moment bound with `Γ = 8 g (g + d + 2)` and `B = 1920 g (g + d + 2) / M`,
where `g` is the maximum degree and `M = (∑ d)/2`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_classFiber_conditional_le_sourceMoments_of_global_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2)) :
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let q : ℕ := g * (g + (d + 2))
    let Gamma : ℕ := 8 * q
    let B : ℝ := 1920 * (q : ℝ) /
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)
    ∀ (D : SimpleGraph (Fin n)),
      (i.2.1.1 : ℕ) = D.edgeFinset.card →
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
      let Q : ℝ :=
        ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
            ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) *
              ((n : ℝ) * ((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 2) ^ 2 +
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
            (4 * (D.edgeFinset.card : ℝ) *
              ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
              ((n : ℝ) * ((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4) +
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
            (2 * (D.edgeFinset.card : ℝ) *
              ((n : ℝ) * ((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4)
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) * Q *
            (1 + R) ∧
        |R| ≤ B := by
  dsimp only
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let q : ℕ := g * (g + (d + 2))
  let Gamma : ℕ := 8 * q
  let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
  have hMpos : 0 < M := by
    simpa [M] using hM
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hg : 1 ≤ g := by
    dsimp [g]
    by_contra h
    have hz : mckayWormaldDegreeMaximum (fun _ : Fin n => d) = 0 := by
      omega
    have hzero : ∑ _v : Fin n, d = 0 := Finset.sum_eq_zero (fun v hv => by
      have hvmax := mckayWormaldDegree_le_maximum
        (fun _ : Fin n => d) v
      omega)
    have hsumpos : 0 < ∑ _v : Fin n, d := by
      dsimp [M] at hMpos
      omega
    omega
  have hqone : 1 ≤ q := by
    dsimp [q]
    nlinarith
  have hscale' : 512 * (i.2.1.1 : ℕ) + 4096 * q + 24 ≤ 2 * M := by
    simpa [M, q, g] using hscale
  have hHglobal : 512 * (i.2.1.1 : ℕ) ≤ 2 * M := by
    omega
  have hqglobal : 4096 * q ≤ 2 * M := by
    omega
  have hGamma : g ^ 2 ≤ Gamma := by
    dsimp [Gamma, q]
    nlinarith
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hBlt : B < 1 := by
    have hqglobalR : (4096 : ℝ) * (q : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast hqglobal
    dsimp [B]
    apply (div_lt_iff₀ hMreal).2
    nlinarith [hqglobalR]
  intro D hmatch hclean
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp hclean
  have hdeg : ∀ v : Fin n, D.degree v ≤ d :=
    mckayWormaldCleanResidualGraph_degree_le_profile S
  have hdeg_g : ∀ v : Fin n, D.degree v ≤ g := by
    intro v
    have hmax := mckayWormaldDegree_le_maximum
      (fun _ : Fin n => d) v
    have hmax' : d ≤ g := by
      simpa [g] using hmax
    exact (hdeg v).trans hmax'
  have hsupport :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D) ≤ d + 2 :=
    mckayWormaldCleanResidualGraph_loopedSupportDegreeMaximum_le_degree S
  have hH_D : 256 * mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M := by
    have hH_i : 512 * (i.2.1.1 : ℕ) ≤ 2 * M := hHglobal
    calc
      256 * mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) = 512 * D.edgeFinset.card := by
            rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
            ring
      _ ≤ 2 * M := by simpa [hmatch] using hH_i
  have hq_D : 4096 *
      (g * (g + mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M := by
    have hadd := Nat.add_le_add_left hsupport g
    have hmul := Nat.mul_le_mul_left g hadd
    have hmul' := Nat.mul_le_mul_left 4096 hmul
    simpa [q] using hmul'.trans hqglobal
  have hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M := by
    simpa [M] using
      (mckayWormaldCleanResidualGraph_port_card_eq_twice_half_sum_of_card_pos D hclean)
  have hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤ M := by
    intro z e hcells
    have hcarrier :=
      mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_edgeFinset_card_le_six
        D z e
    have hscaleD : 256 * D.edgeFinset.card + 4096 * q + 24 ≤ 2 * M := by
      omega
    dsimp [Gamma]
    omega
  have hprob (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      ∃ r : ℝ,
        ((Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
          (if 0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) then
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r)
          else 0) ∧
        |r| ≤ 40 *
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
            (fun _ : Fin n => d) : ℝ) *
            ((mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
            (M : ℝ) := by
    let G := mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e
    let gamma := mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (fun _ : Fin n => d)
    have hG : G.edgeFinset.card ≤ 6 := by
      simpa [G] using
        mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_edgeFinset_card_le_six
          D z e
    have hgamma_local : gamma ≤ 8 * (g * (g +
        mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D))) := by
      let e' := mckayWormaldDSwitchingReverseY3SwapEndpointCells e
      have hcar :
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e' = G := by
        simpa [e', G] using
          mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8 D z e
      dsimp [gamma]
      rw [← hcar]
      simpa [g, Nat.mul_assoc] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_collisionScale_le_eight_mul
          D z e' hg)
    have hlocal : g * (g + mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D)) ≤ q := by
      dsimp [q]
      exact Nat.mul_le_mul_left g (Nat.add_le_add_left hsupport g)
    have hgamma : gamma ≤ 8 * q := by
      calc
        gamma ≤ 8 * (g * (g + mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D))) := hgamma_local
        _ ≤ 8 * q := Nat.mul_le_mul_left 8 hlocal
    have hproduct : 2 * gamma * G.edgeFinset.card ≤ M := by
      calc
        2 * gamma * G.edgeFinset.card ≤ 2 * (8 * q) * 6 := by
          gcongr
        _ ≤ M := by omega
    have hprod : gamma * G.edgeFinset.card ≤ 48 * q := by
      calc
        gamma * G.edgeFinset.card ≤ (8 * q) * G.edgeFinset.card := by
          gcongr
        _ ≤ (8 * q) * 6 := by
          gcongr
        _ = 48 * q := by ring
    have hprodR : (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤ 48 * (q : ℝ) := by
      exact_mod_cast hprod
    have hsmall :
        ((gamma : ℝ) * (G.edgeFinset.card : ℝ)) / (M : ℝ) ≤ 1 / 32 := by
      apply (div_le_iff₀ hMreal).2
      have hqglobalR : (4096 : ℝ) * (q : ℝ) ≤ 2 * (M : ℝ) := by
        exact_mod_cast hqglobal
      nlinarith [hprodR, hqglobalR]
    have hmassProb :
        2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) + gamma + G.edgeFinset.card) ≤ M := by
      omega
    simpa [G, gamma, M] using
      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
        D z e (by simpa [G, gamma, M] using hmassProb)
          (by simpa [G, gamma, M] using hproduct) (by simpa [G, gamma, M] using hsmall)
          (by simpa [M] using hport) hg)
  let r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ := fun z e =>
    Classical.choose (hprob z e)
  have hr (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0) := by
    dsimp [r]
    exact (Classical.choose_spec (hprob z e)).1
  have hrBound (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      |r z e| ≤ B := by
    let G := mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e
    let gamma := mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (fun _ : Fin n => d)
    have hG : G.edgeFinset.card ≤ 6 := by
      simpa [G] using
        mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_edgeFinset_card_le_six
          D z e
    have hgamma_local : gamma ≤ 8 * (g * (g +
        mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D))) := by
      let e' := mckayWormaldDSwitchingReverseY3SwapEndpointCells e
      have hcar :
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e' = G := by
        simpa [e', G] using
          mckayWormaldDSwitchingReverseY2Y3P1P5_carrier_swap_eq_P4P8 D z e
      dsimp [gamma]
      rw [← hcar]
      simpa [g, Nat.mul_assoc] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_collisionScale_le_eight_mul
          D z e' hg)
    have hlocal : g * (g + mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D)) ≤ q := by
      dsimp [q]
      exact Nat.mul_le_mul_left g (Nat.add_le_add_left hsupport g)
    have hgamma : gamma ≤ 8 * q := by
      calc
        gamma ≤ 8 * (g * (g + mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D))) := hgamma_local
        _ ≤ 8 * q := Nat.mul_le_mul_left 8 hlocal
    have hgammaR : (gamma : ℝ) ≤ 8 * (q : ℝ) := by
      exact_mod_cast hgamma
    have hprod : (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤ 48 * (q : ℝ) := by
      calc
        (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤
            (8 * (q : ℝ)) * (G.edgeFinset.card : ℝ) := by
          exact mul_le_mul_of_nonneg_right hgammaR (by positivity)
        _ ≤ (8 * (q : ℝ)) * 6 := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hG) (by positivity)
        _ = 48 * (q : ℝ) := by ring
    calc
      |r z e| ≤ 40 * ((gamma : ℝ) * (G.edgeFinset.card : ℝ)) / (M : ℝ) := by
        have hs := Classical.choose_spec (hprob z e)
        simpa [r, G, gamma] using hs.2
      _ ≤ 1920 * (q : ℝ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right
        · nlinarith [hprod]
        · exact le_of_lt hMreal
      _ = B := by rfl
  have hendpoint :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_classFiber_conditional_le_mainTerm_of_relativeError
      D hiell hmatch hit hclean r hr B hrBound hB
  rcases hendpoint with ⟨R, hR, hRbound⟩
  have hmainBound :=
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate_le_sourceMoments
      D hM hGamma hmass hdeg_g
  have hRnonneg : 0 ≤ 1 + R := by
    have hlower : -B ≤ R := (abs_le.mp hRbound).1
    linarith
  refine ⟨R, ?_, hRbound⟩
  calc
    ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) := hR
    _ ≤ (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          (((Gamma : ℝ) / (M : ℝ)) ^ 2 *
            ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) * ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 2) ^ 2 +
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
            (4 * (D.edgeFinset.card : ℝ) * ((Gamma : ℝ) / (M : ℝ)) *
              ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 4) +
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
            (2 * (D.edgeFinset.card : ℝ) *
              ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 4)) * (1 + R) := by
      gcongr
    _ = (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          (let Q : ℝ :=
            ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
              ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
              ((n : ℝ) * ((n : ℝ) * ((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 2) ^ 2 +
            ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
              (4 * (D.edgeFinset.card : ℝ) *
                ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
                ((n : ℝ) * ((Gamma : ℝ) /
                  (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4) +
            ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
              (2 * (D.edgeFinset.card : ℝ) *
                ((n : ℝ) * ((Gamma : ℝ) /
                  (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4)
           Q) * (1 + R) := by
      rfl

/-- The three-stratum `P₄P₈` source moment as a function of the double-edge count `δ`, with
scale parameters `Γ`, `g` and edge count `M`: writing `y = n Γ/M + 2g`, it is
`(d (d - 1))² · ((Γ/M)² (n y²)² + 4 δ (Γ/M) y⁴ + 2 δ y⁴)`, the sum of the bounds for the
support strata `s = 0, 1, 2`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
    {n d Gamma g M : ℕ} (delta : ℕ) : ℝ :=
  ((Gamma : ℝ) / (M : ℝ)) ^ 2 *
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
      ((n : ℝ) * ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 2) ^ 2 +
    ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
      (4 * (delta : ℝ) * ((Gamma : ℝ) / (M : ℝ)) *
        ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 4) +
    ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
      (2 * (delta : ℝ) *
        ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 4)

/-- The three-stratum `P₄P₈` source moment of `D`: the value of
`mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt` at `|E(D)|`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
    {n d Gamma g M : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
    (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D.edgeFinset.card

/-- Class-aggregate `P₄P₈` bound under the global scale hypothesis: the fixed-`D` estimate
lifted through the exact class partition, with
`Q = mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ` and error
`|R| ≤ 1920 g (g + d + 2) / M`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_exists_relativeError_of_global_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2)) :
    let M : ℕ := (∑ _v : Fin n, d) / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let q : ℕ := g * (g + (d + 2))
    let Gamma : ℕ := 8 * q
    let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
    let Q : SimpleGraph (Fin n) → ℝ := fun D =>
      mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
        (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
    ∃ R : ℝ,
      ((∑ q' : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q'.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q'.1.1 z}) : ℝ) ≤
        ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
          (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let q : ℕ := g * (g + (d + 2))
  let Gamma : ℕ := 8 * q
  let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
  let Q : SimpleGraph (Fin n) → ℝ := fun D =>
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
      (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
  have hMpos : 0 < M := by
    simpa [M] using hM
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hQ : ∀ D, 0 ≤ Q D := by
    intro D
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMreal
    dsimp [Q, mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ,
      mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt]
    positivity
  have hfixed : ∀ (D : SimpleGraph (Fin n)),
      (i.2.1.1 : ℕ) = D.edgeFinset.card →
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingReverseY2Y3P4P8ClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
            Q D * (1 + R) ∧
        |R| ≤ B := by
    intro D hmatch hclean
    have h :=
      mckayWormaldDSwitchingReverseY2Y3P4P8_fixedD_classFiber_conditional_le_sourceMoments_of_global_scale
        hiell hit hM hscale D hmatch hclean
    simpa [Q, B, g, q, Gamma, M,
      mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ,
      mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt] using h
  have hresult :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_lift_fixedD
      hiell hit Q hQ B hB hfixed
  exact hresult

/-- The `P₄P₈` source moment depends on `D` only through its double-edge count, so on the
fiber of a class index it equals the value at the index's double-edge count. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ_eq_at_doubleLinkCount
    {n d Gamma g M : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card) :
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
        (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D =
      mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
        (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
  simp [mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ,
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt, hmatch]

/-- The fiber-weighted sum of the `P₄P₈` source moment over `D` equals the configuration-class
cardinality times the moment at the class's double-edge count. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ_weightedFiber_sum_eq_classCard_mul
    {n d Gamma g M : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ D : SimpleGraph (Fin n),
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
        mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D) =
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
  have hFiberZero_of_not_match (D : SimpleGraph (Fin n))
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
  have hQmatch (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card) :
      mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D =
        mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 :=
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ_eq_at_doubleLinkCount
      i D hmatch
  calc
    (∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D) =
        ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
              (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
      apply Finset.sum_congr rfl
      intro D hD
      by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
      · rw [hQmatch D hmatch]
      · have hzero := hFiberZero_of_not_match D hmatch
        simp [hzero]
    _ = (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) *
          mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
      rw [Finset.sum_mul]
    _ = (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
      have hcard := mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers i
      have hcardR :
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) =
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
        exact_mod_cast hcard.symm
      rw [hcardR]

/-- Scalar form of the global-scale `P₄P₈` class-aggregate bound: the number of
`Y₂`--`Y₃(P₄P₈)` initial choices over the configuration class is at most
`(d-2)!² · d!^(n-2) / d!^n · |class| · Q(δ) · (1 + R)` with `|R| ≤ 1920 g (g + d + 2) / M`, where
`δ` is the class's double-edge count. This is the main result of the file. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_exists_relativeError_of_global_scale_scalar
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2)) :
    let M : ℕ := (∑ _v : Fin n, d) / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let q : ℕ := g * (g + (d + 2))
    let Gamma : ℕ := 8 * q
    let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
    ∃ R : ℝ,
      ((∑ q' : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q'.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q'.1.1 z}) : ℝ) ≤
        ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 *
          (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let q : ℕ := g * (g + (d + 2))
  let Gamma : ℕ := 8 * q
  let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
  let Q : SimpleGraph (Fin n) → ℝ := fun D =>
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ
      (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
  have hglobal :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_exists_relativeError_of_global_scale
      hiell hit hM hscale
  dsimp only at hglobal
  rcases hglobal with ⟨R, hR, hRbound⟩
  have hcollapse :=
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQ_weightedFiber_sum_eq_classCard_mul
      (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i
  have hcollapse' :
      (∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) =
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
    simpa only [Q] using hcollapse
  refine ⟨R, ?_, ?_⟩
  · calc
      (∑ q' : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q'.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q'.1.1 z} : ℝ) ≤
          ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
            ((Nat.factorial d) ^ n : ℕ) : ℝ) *
            (∑ D : SimpleGraph (Fin n),
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
            (1 + R) := by
        simpa only [Q] using hR
      _ = ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
            ((Nat.factorial d) ^ n : ℕ) : ℝ) *
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
              (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 *
            (1 + R) := by
        rw [hcollapse']
        ring
  · simpa [B] using hRbound

end
end
end Games.FeigeKilian
