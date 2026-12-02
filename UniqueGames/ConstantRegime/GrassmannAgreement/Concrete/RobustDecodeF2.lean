import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.LiftGoodF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.OneStepDescentF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LineChecksFailureF2
import UniqueGames.ConstantRegime.GrassmannAgreement.RobustErrorWithBaseF2

/-!
# Concrete robust binary Grassmann decoding from an explicit chain

This file constructs `ConcreteDescentLiftChainF2` by iterated binary plurality descent from a top
Grassmann family and its pair-agreement bound.  The chain records incidence bounds and error
recurrences for descent to planes and lifting a singleton explanation back to the top dimension.
The robust-error arithmetic bounds the final miss.

The endpoint with a parameterized planar base constant takes a planar singleton decoder as an
input.  The concrete `14`-base endpoint supplies that decoder over a dual ambient space, under
the stated dimension and nondegenerate-pairing hypotheses, and constructs the chain internally.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

local instance instFactNatPrimeTwo_concreteRobustDecode : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_concreteRobustDecode : NeZero 2 :=
  ⟨by decide⟩

/-- The numerical mass does not depend on which decidability instance is used. -/
theorem grassmannPatchExplainedMass_decidable_irrel
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {k : ℕ} [Fintype (GrassmannSubspace 𝔽 V k)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (Λ : Finset (V →ₗ[𝔽] 𝔽))
    (d₁ d₂ : DecidablePred (grassmannPatchExplainedByList f Λ)) :
    @grassmannPatchExplainedMass 𝔽 V _ _ _ k _ f Λ d₁ =
      @grassmannPatchExplainedMass 𝔽 V _ _ _ k _ f Λ d₂ := by
  unfold grassmannPatchExplainedMass finitePredicateMass
  apply Probability.avg_eq_of_const
  intro W
  by_cases hW : grassmannPatchExplainedByList f Λ W <;> simp [hW]

/-- Congruence for `grassmannPatchExplainedMass`, also ignoring decidability witnesses. -/
theorem grassmannPatchExplainedMass_congr_family
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {k : ℕ} [Fintype (GrassmannSubspace 𝔽 V k)]
    {f g : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W}
    (Λ : Finset (V →ₗ[𝔽] 𝔽))
    (hfg : f = g)
    (d₁ : DecidablePred (grassmannPatchExplainedByList f Λ))
    (d₂ : DecidablePred (grassmannPatchExplainedByList g Λ)) :
    @grassmannPatchExplainedMass 𝔽 V _ _ _ k _ f Λ d₁ =
      @grassmannPatchExplainedMass 𝔽 V _ _ _ k _ g Λ d₂ := by
  cases hfg
  exact grassmannPatchExplainedMass_decidable_irrel f Λ d₁ d₂

/-- Transport a lower bound for explained mass across equal families and decidability witnesses. -/
theorem le_grassmannPatchExplainedMass_congr_family
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {k : ℕ} [Fintype (GrassmannSubspace 𝔽 V k)]
    {f g : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W}
    (Λ : Finset (V →ₗ[𝔽] 𝔽))
    (hfg : f = g)
    [DecidablePred (grassmannPatchExplainedByList f Λ)]
    [DecidablePred (grassmannPatchExplainedByList g Λ)]
    {a : ℝ}
    (h : a ≤ grassmannPatchExplainedMass f Λ) :
    a ≤ grassmannPatchExplainedMass g Λ := by
  exact le_trans h
    (le_of_eq (grassmannPatchExplainedMass_congr_family Λ hfg inferInstance inferInstance))

/-- The exact descent-error sequence produced by iterating the binary one-step theorem. -/
def concreteDescentErrorF2 (r : ℕ) (ξ : ℝ) : ℕ → ℝ
  | 0 => ξ
  | t + 1 =>
      highConsistencyDescentError
        (grassmannDiagonalMass 2 (r - t)) (concreteDescentErrorF2 r ξ t)

lemma highConsistencyDescentError_nonneg {diag ε : ℝ}
    (hdiag_lt_one : diag < 1) (hε0 : 0 ≤ ε) :
    0 ≤ highConsistencyDescentError diag ε := by
  unfold highConsistencyDescentError
  have hden : 0 ≤ 1 - diag := by linarith
  positivity

lemma highConsistencyLiftError_nonneg {diag ε μ : ℝ}
    (hdiag_lt_one : diag < 1) (hε0 : 0 ≤ ε) (hμ0 : 0 ≤ μ) :
    0 ≤ highConsistencyLiftError diag ε μ := by
  unfold highConsistencyLiftError
  have hden : 0 ≤ 1 - diag := by linarith
  positivity

lemma concreteDescentErrorF2_nonneg {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    ∀ t, t ≤ r - 2 → 0 ≤ concreteDescentErrorF2 r ξ t := by
  intro t ht
  induction t with
  | zero =>
      simpa [concreteDescentErrorF2] using hξ0
  | succ t ih =>
      have ht_prev : t ≤ r - 2 := Nat.le_trans (Nat.le_succ t) ht
      have hprev := ih ht_prev
      have hdim : 2 ≤ r - t := by omega
      have hdiag_lt_one : grassmannDiagonalMass 2 (r - t) < 1 :=
        grassmannDiagonalMass_lt_one (q := 2) (k := r - t) (by norm_num) hdim
      simpa [concreteDescentErrorF2] using
        highConsistencyDescentError_nonneg hdiag_lt_one hprev

lemma concreteDescentErrorF2_dim {r t : ℕ} (ht : t < r - 2) :
    2 ≤ r - t := by
  omega

lemma concreteDescentErrorF2_bound {r t : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (ht : t ≤ r - 2) :
    concreteDescentErrorF2 r ξ t ≤ (3 : ℝ) ^ (r - 2) * ξ := by
  have hchain := descentErrorChain_le_pow_three
    (ε := concreteDescentErrorF2 r ξ)
    (j := fun t => r - t)
    (steps := r - 2)
    (ξ := ξ)
    (by rfl)
    (concreteDescentErrorF2_nonneg hξ0)
    (fun t ht => concreteDescentErrorF2_dim ht)
    (fun t _ht => by rfl)
    t ht
  have hpow : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (r - 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) ht
  exact le_trans hchain (mul_le_mul_of_nonneg_right hpow hξ0)

/--
The actual descended plurality family after `t` concrete binary descent steps from a top
`r`-family.  At step `t` it lives on `(r - t)`-subspaces.
-/
noncomputable def concreteDescendedFamilyF2
    {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W) :
    (t : ℕ) → t ≤ r - 2 →
      ∀ W : GrassmannSubspace F2 X (r - t), GrassmannFunctional F2 X W
  | 0, _ => by
      simpa using f
  | t + 1, ht => by
      have ht_prev : t ≤ r - 2 := Nat.le_trans (Nat.le_succ t) ht
      have hdim : r - (t + 1) = (r - t) - 1 := by omega
      let prev := concreteDescendedFamilyF2 hr f t ht_prev
      exact hdim ▸ (grassmannPlurality F2 X prev)

/--
Every iterated concrete descent step preserves a pair-agreement lower bound with the exact
`highConsistencyDescentError` recurrence.
-/
theorem concreteDescendedFamilyF2_pair_bound
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r) (hrdim : r ≤ Module.finrank F2 X)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    {ξ : ℝ}
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 X (r := r - 1) f) :
    ∀ t (ht : t ≤ r - 2),
      1 - concreteDescentErrorF2 r ξ t ≤
        grassmannPairAgreement F2 X (r := (r - t) - 1)
          (concreteDescendedFamilyF2 hr f t ht) := by
  intro t ht
  induction t with
  | zero =>
      simpa [concreteDescentErrorF2, concreteDescendedFamilyF2] using hpair
  | succ t ih =>
      have ht_prev : t ≤ r - 2 := Nat.le_trans (Nat.le_succ t) ht
      have hm2 : 2 ≤ r - t := by omega
      have hmdim : r - t ≤ Module.finrank F2 X := le_trans (Nat.sub_le r t) hrdim
      have hprev := ih ht_prev
      have hstep :=
        pairAgreement_descend_high_F2_to_lowerPairAgreement_of_finiteDimensional
          (V := X) (k := r - t) hm2 hmdim
          (concreteDescendedFamilyF2 hr f t ht_prev)
          hprev
      have hdim_family : r - (t + 1) = (r - t) - 1 := by omega
      have hdim_pair : (r - (t + 1)) - 1 = (r - t) - 2 := by omega
      simpa [concreteDescentErrorF2, concreteDescendedFamilyF2, hdim_family,
        hdim_pair] using hstep

/--
The same concrete descent sequence supplies the incidence-agreement bounds used when lifting a
planar explanation back up the chain.
-/
theorem concreteDescendedFamilyF2_incidence_bound
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r) (hrdim : r ≤ Module.finrank F2 X)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    {ξ : ℝ}
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 X (r := r - 1) f) :
    ∀ t (ht : t < r - 2),
      1 - concreteDescentErrorF2 r ξ t ≤
        grassmannIncidenceAgreement F2 X (r := (r - t) - 1)
          (concreteDescendedFamilyF2 hr f t (Nat.le_of_lt ht))
          (concreteDescendedFamilyF2 hr f (t + 1) (Nat.succ_le_of_lt ht)) := by
  intro t ht
  have hpair_t := concreteDescendedFamilyF2_pair_bound hr hrdim f hpair t (Nat.le_of_lt ht)
  have hm_dim : r - t ≤ Module.finrank F2 X := le_trans (Nat.sub_le r t) hrdim
  have hlower_dim : (r - t) - 1 ≤ Module.finrank F2 X :=
    le_trans (Nat.sub_le (r - t) 1) hm_dim
  have : Nonempty (GrassmannSubspace F2 X ((r - t) - 1)) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := X) hlower_dim
  have : ∀ S : GrassmannSubspace F2 X ((r - t) - 1),
      Nonempty (GrassmannPatchOver F2 X (k := r - t) S) := by
    intro S
    exact grassmannPatchOver_nonempty_of_le (𝔽 := F2) (V := X) S
      (Nat.sub_le (r - t) 1) hm_dim
  have hplurality :=
    grassmannPlurality_incidenceAgreement_ge_pairAgreement (𝔽 := F2) (V := X)
      (r := (r - t) - 1) (k := r - t)
      (concreteDescendedFamilyF2 hr f t (Nat.le_of_lt ht))
  have hinc := le_trans hpair_t hplurality
  have hdim_family : r - (t + 1) = (r - t) - 1 := by omega
  simpa [concreteDescendedFamilyF2, hdim_family] using hinc

/--
The same concrete plurality descent, indexed by the live dimension rather than by the number of
descent steps already taken.  This avoids transporting the `t`-indexed family across arithmetic
equalities such as `r - (r - j) = j` inside `grassmannPairAgreement`.
-/
noncomputable def concreteFamilyByDimF2
    {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    (j : ℕ) (hj2 : 2 ≤ j) (hjr : j ≤ r) :
      ∀ W : GrassmannSubspace F2 X j, GrassmannFunctional F2 X W := by
  by_cases htop : j = r
  · subst htop
    exact f
  · have hjlt : j < r := lt_of_le_of_ne hjr htop
    let upper := concreteFamilyByDimF2 hr f (j + 1) (by omega) (Nat.succ_le_of_lt hjlt)
    have hdim : j = (j + 1) - 1 := by omega
    exact hdim ▸ grassmannPlurality F2 X upper
termination_by r - j

theorem concreteFamilyByDimF2_top
    {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W) :
    concreteFamilyByDimF2 hr f r hr le_rfl = f := by
  rw [concreteFamilyByDimF2.eq_def]
  simp

theorem concreteFamilyByDimF2_step
    {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < r) :
    concreteFamilyByDimF2 hr f j hj2 (le_of_lt hjlt) =
      (by
        let upper :=
          concreteFamilyByDimF2 hr f (j + 1) (by omega) (Nat.succ_le_of_lt hjlt)
        have hdim : j = (j + 1) - 1 := by omega
        exact hdim ▸ grassmannPlurality F2 X upper) := by
  rw [concreteFamilyByDimF2.eq_def]
  simp [ne_of_lt hjlt]

/--
Dimension-indexed pair-agreement bound for the actual concrete descent sequence.

Compared with `concreteDescendedFamilyF2_pair_bound`, this statement avoids any final dependent
cast when it is consumed at a concrete dimension `j`.
-/
theorem concreteFamilyByDimF2_pair_bound
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r) (hrdim : r ≤ Module.finrank F2 X)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    {ξ : ℝ}
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 X (r := r - 1) f) :
    ∀ j (hj2 : 2 ≤ j) (hjr : j ≤ r),
      1 - concreteDescentErrorF2 r ξ (r - j) ≤
        grassmannPairAgreement F2 X (r := j - 1)
          (concreteFamilyByDimF2 hr f j hj2 hjr) := by
  intro j hj2 hjr
  refine Nat.decreasingInduction'
    (m := j) (n := r)
    (motive := fun k => ∀ (hk2 : 2 ≤ k) (hkr : k ≤ r),
      1 - concreteDescentErrorF2 r ξ (r - k) ≤
        grassmannPairAgreement F2 X (r := k - 1)
          (concreteFamilyByDimF2 hr f k hk2 hkr))
    ?step hjr ?base hj2 hjr
  · intro k hklt _hjk ih hk2 _hkr
    have hk2' : 2 ≤ k + 1 := by omega
    have hkr' : k + 1 ≤ r := Nat.succ_le_of_lt hklt
    have hkdim : k + 1 ≤ Module.finrank F2 X := le_trans hkr' hrdim
    have hupper := ih hk2' hkr'
    have hstep :=
      pairAgreement_descend_high_F2_to_lowerPairAgreement_of_finiteDimensional
        (V := X) (k := k + 1) hk2' hkdim
        (concreteFamilyByDimF2 hr f (k + 1) hk2' hkr')
        hupper
    have hfam := concreteFamilyByDimF2_step hr f hk2 hklt
    have herr : concreteDescentErrorF2 r ξ (r - k) =
        highConsistencyDescentError
          (grassmannDiagonalMass 2 (k + 1))
          (concreteDescentErrorF2 r ξ (r - (k + 1))) := by
      have hs : r - k = (r - (k + 1)) + 1 := by omega
      rw [hs]
      simp [concreteDescentErrorF2]
      have hdim : r - (r - (k + 1)) = k + 1 := by omega
      rw [hdim]
    have hpairdim : k - 1 = (k + 1) - 2 := by omega
    rw [herr, hpairdim]
    rw [hfam]
    exact hstep
  · intro _hk2 _hkr
    rw [Nat.sub_self, concreteDescentErrorF2]
    rw [concreteFamilyByDimF2_top]
    exact hpair

/--
Dimension-indexed incidence-agreement bound for adjacent descended families.  This is the field
shape needed by the lift-back endpoint.
-/
theorem concreteFamilyByDimF2_incidence_bound
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r) (hrdim : r ≤ Module.finrank F2 X)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    {ξ : ℝ}
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 X (r := r - 1) f) :
    ∀ j (hj2 : 2 ≤ j) (hjlt : j < r),
      1 - concreteDescentErrorF2 r ξ (r - (j + 1)) ≤
        grassmannIncidenceAgreement F2 X (r := j)
          (concreteFamilyByDimF2 hr f (j + 1) (by omega) (Nat.succ_le_of_lt hjlt))
          (concreteFamilyByDimF2 hr f j hj2 (le_of_lt hjlt)) := by
  intro j hj2 hjlt
  have hj1dim : j + 1 ≤ Module.finrank F2 X := le_trans (Nat.succ_le_of_lt hjlt) hrdim
  have hjdim : j ≤ Module.finrank F2 X := le_trans (le_of_lt hjlt) hrdim
  have : Nonempty (GrassmannSubspace F2 X j) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := X) hjdim
  have : ∀ S : GrassmannSubspace F2 X j,
      Nonempty (GrassmannPatchOver F2 X (k := j + 1) S) := by
    intro S
    exact grassmannPatchOver_nonempty_of_le (𝔽 := F2) (V := X) S (by omega) hj1dim
  have hpair_j := concreteFamilyByDimF2_pair_bound hr hrdim f hpair
    (j + 1) (by omega) (Nat.succ_le_of_lt hjlt)
  have hplurality :=
    grassmannPlurality_incidenceAgreement_ge_pairAgreement (𝔽 := F2) (V := X)
      (r := j) (k := j + 1)
      (concreteFamilyByDimF2 hr f (j + 1) (by omega) (Nat.succ_le_of_lt hjlt))
  have hinc := le_trans hpair_j hplurality
  have hfam := concreteFamilyByDimF2_step hr f hj2 hjlt
  rw [hfam]
  exact hinc

/--
Lift-step incidence errors read from the descent sequence in bottom-up order: lift step `t`
goes from dimension `t + 2` to `t + 3`, so it uses the descent error from the earlier step
`r - (t + 3)`.
-/
def concreteLiftErrorF2 (r : ℕ) (ξ : ℝ) (t : ℕ) : ℝ :=
  concreteDescentErrorF2 r ξ (r - (t + 3))

/-- The exact lift-miss recurrence initialized by the planar base loss. -/
def concreteLiftMissF2 (B : ℝ) (r : ℕ) (ξ : ℝ) : ℕ → ℝ
  | 0 => B * concreteDescentErrorF2 r ξ (r - 2)
  | t + 1 =>
      highConsistencyLiftError (grassmannDiagonalMass 2 (t + 3))
        (concreteLiftErrorF2 r ξ t) (concreteLiftMissF2 B r ξ t)

lemma concreteLiftErrorF2_nonneg {r t : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    0 ≤ concreteLiftErrorF2 r ξ t := by
  unfold concreteLiftErrorF2
  exact concreteDescentErrorF2_nonneg hξ0 _ (by omega)

lemma concreteLiftErrorF2_bound {r t : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    concreteLiftErrorF2 r ξ t ≤ (3 : ℝ) ^ (r - 2) * ξ := by
  unfold concreteLiftErrorF2
  exact concreteDescentErrorF2_bound hξ0 (by omega)

lemma concreteLiftMissF2_nonneg {B : ℝ} (hB0 : 0 ≤ B)
    {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    ∀ t, t ≤ r - 2 → 0 ≤ concreteLiftMissF2 B r ξ t := by
  intro t ht
  induction t with
  | zero =>
      simp [concreteLiftMissF2]
      exact mul_nonneg hB0 (concreteDescentErrorF2_nonneg hξ0 _ le_rfl)
  | succ t ih =>
      have ht_prev : t ≤ r - 2 := Nat.le_trans (Nat.le_succ t) ht
      have hprev := ih ht_prev
      have hdim : 2 ≤ t + 3 := by omega
      have hdiag_lt_one : grassmannDiagonalMass 2 (t + 3) < 1 :=
        grassmannDiagonalMass_lt_one (q := 2) (k := t + 3) (by norm_num) hdim
      simpa [concreteLiftMissF2] using
        highConsistencyLiftError_nonneg hdiag_lt_one
          (concreteLiftErrorF2_nonneg hξ0) hprev

/--
The concrete lift-miss recurrence built from the actual descent errors is absorbed by the public
base-parameterized robust Grassmann budget.  This is the arithmetic endpoint for the concrete
`t`-indexed sequence, independent of the older by-dimension chain record.
-/
theorem concreteLiftMissF2_final_le_robustGrassmannErrorF2WithBase
    {B : ℝ} (hB_ge_two : 2 ≤ B) {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    concreteLiftMissF2 B r ξ (r - 2) ≤ robustGrassmannErrorF2WithBase B r ξ := by
  have hB0 : 0 ≤ B := by nlinarith
  refine
    descent_and_lift_error_chains_endpoint_le_robustGrassmannErrorF2WithBase
      (B := B) hB_ge_two
      (r := r) (descentSteps := r - 2) (liftSteps := r - 2)
      (ξ := ξ) (ε₂ := concreteDescentErrorF2 r ξ (r - 2))
      (concreteDescentErrorF2 r ξ) (fun t => r - t)
      (concreteLiftMissF2 B r ξ) (concreteLiftErrorF2 r ξ) (fun t => t + 3)
      hξ0
      (by rfl)
      (concreteDescentErrorF2_nonneg hξ0)
      (fun t ht => concreteDescentErrorF2_dim ht)
      (fun t _ht => by rfl)
      le_rfl
      (by rfl)
      ?_
      (fun t _ht => concreteLiftErrorF2_bound hξ0)
      ?_
      ?_
      le_rfl le_rfl
  · intro t _ht
    simp
  · intro t ht
    exact add_nonneg (concreteLiftErrorF2_nonneg hξ0)
      (concreteLiftMissF2_nonneg hB0 hξ0 t (Nat.le_of_lt ht))
  · intro t _ht
    rfl

/--
The explicit data needed by the concrete robust Grassmann endpoint.

For a top `r`-family, `family j` is the descended family at dimension `j`.  The chain stores the
descent error recurrence down to planes, the planar/lift miss recurrence back to the top
dimension, and the incidence bounds needed by each lift step.  The fields are stated in the same
indexing as the arithmetic theorem: descent step `t` moves from dimension `r - t` to
`r - t - 1`, while lift step `t` moves from dimension `t + 2` to `t + 3`.
-/
structure ConcreteDescentLiftChainF2
    (X : Type*) [AddCommGroup X] [Module F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    (r : ℕ) (hr : 2 ≤ r)
    (topFamily :
      ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    (B ξ : ℝ) where
  family :
    (j : ℕ) → 2 ≤ j → j ≤ r →
      ∀ W : GrassmannSubspace F2 X j, GrassmannFunctional F2 X W
  descentError : ℕ → ℝ
  liftError : ℕ → ℝ
  liftMiss : ℕ → ℝ
  top_eq : family r hr le_rfl = topFamily
  descent_base : descentError 0 ≤ ξ
  descent_nonneg : ∀ t, t ≤ r - 2 → 0 ≤ descentError t
  descent_dim : ∀ t, t < r - 2 → 2 ≤ r - t
  descent_step :
    ∀ t, t < r - 2 →
      descentError (t + 1) ≤
        highConsistencyDescentError
          (grassmannDiagonalMass 2 (r - t)) (descentError t)
  plane_pair_bound :
    1 - descentError (r - 2) ≤
      grassmannPairAgreement F2 X (r := 1) (family 2 (by norm_num) hr)
  liftError_nonneg : ∀ t, t < r - 2 → 0 ≤ liftError t
  liftError_bound :
    ∀ t, t < r - 2 → liftError t ≤ (3 : ℝ) ^ (r - 2) * ξ
  incidence_bound :
    ∀ (j) (hj2 : 2 ≤ j) (hjlt : j < r),
      1 - liftError (j - 2) ≤
        grassmannIncidenceAgreement F2 X (r := j)
          (family (Nat.succ j) (by omega) (by omega))
          (family j hj2 (le_of_lt hjlt))
  liftMiss_base : liftMiss 0 = B * descentError (r - 2)
  liftMiss_nonneg : ∀ t, t ≤ r - 2 → 0 ≤ liftMiss t
  liftMiss_step :
    ∀ (j), 2 ≤ j → j < r →
      liftMiss ((j + 1) - 2) =
        highConsistencyLiftError
          (grassmannDiagonalMass 2 (Nat.succ j)) (liftError (j - 2)) (liftMiss (j - 2))

namespace ConcreteDescentLiftChainF2

/--
The error arithmetic endpoint for an explicit concrete descent/lift chain.

This arithmetic bound depends only on the chain fields.  It bounds the final top-level miss by
the base-parameterized robust Grassmann budget; the concrete chain is constructed below.
-/
theorem final_miss_le_robustGrassmannErrorF2WithBase
    {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} {hr : 2 ≤ r}
    {topFamily : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W}
    {B ξ : ℝ} (hB_ge_two : 2 ≤ B) (hξ0 : 0 ≤ ξ)
    (C : ConcreteDescentLiftChainF2 X r hr topFamily B ξ) :
    C.liftMiss (r - 2) ≤ robustGrassmannErrorF2WithBase B r ξ := by
  refine
    descent_and_lift_error_chains_endpoint_le_robustGrassmannErrorF2WithBase
      hB_ge_two
      C.descentError (fun t => r - t)
      C.liftMiss C.liftError (fun t => Nat.succ (t + 2))
      hξ0
      C.descent_base
      C.descent_nonneg
      C.descent_dim
      C.descent_step
      le_rfl
      (by simp [C.liftMiss_base])
      ?_
      C.liftError_bound
      ?_
      ?_
      le_rfl le_rfl
  · intro t _ht
    exact le_trans (Nat.le_add_left 2 t) (Nat.le_succ (t + 2))
  · intro t ht
    exact add_nonneg (C.liftError_nonneg t ht) (C.liftMiss_nonneg t (Nat.le_of_lt ht))
  · intro t ht
    have hstep := C.liftMiss_step (t + 2) (by omega) (by omega)
    exact le_of_eq (by simpa using hstep)

end ConcreteDescentLiftChainF2

/--
The actual concrete descent/lift chain produced by iterated binary plurality descent.

This packages the dimension-indexed family and the exact descent/lift recurrences into the
chain-consuming endpoint below, so callers no longer need to supply chain data by hand.
-/
noncomputable def concreteDescentLiftChainF2
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X] [Fintype X]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r) (hrdim : r ≤ Module.finrank F2 X)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    {B ξ : ℝ} (hB0 : 0 ≤ B) (hξ0 : 0 ≤ ξ)
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 X (r := r - 1) f) :
    ConcreteDescentLiftChainF2 X r hr f B ξ where
  family := concreteFamilyByDimF2 hr f
  descentError := concreteDescentErrorF2 r ξ
  liftError := concreteLiftErrorF2 r ξ
  liftMiss := concreteLiftMissF2 B r ξ
  top_eq := concreteFamilyByDimF2_top hr f
  descent_base := by simp [concreteDescentErrorF2]
  descent_nonneg := concreteDescentErrorF2_nonneg hξ0
  descent_dim := fun _t ht => concreteDescentErrorF2_dim ht
  descent_step := by
    intro t _ht
    simp [concreteDescentErrorF2]
  plane_pair_bound := by
    exact concreteFamilyByDimF2_pair_bound hr hrdim f hpair 2 (by norm_num) hr
  liftError_nonneg := by
    intro _t _ht
    exact concreteLiftErrorF2_nonneg hξ0
  liftError_bound := by
    intro _t _ht
    exact concreteLiftErrorF2_bound hξ0
  incidence_bound := by
    intro j hj2 hjlt
    have hinc := concreteFamilyByDimF2_incidence_bound hr hrdim f hpair j hj2 hjlt
    have herr : concreteLiftErrorF2 r ξ (j - 2) =
        concreteDescentErrorF2 r ξ (r - (j + 1)) := by
      simp [concreteLiftErrorF2]
      have hidx : r - (j - 2 + 3) = r - (j + 1) := by omega
      rw [hidx]
    rw [herr]
    exact hinc
  liftMiss_base := by rfl
  liftMiss_nonneg := concreteLiftMissF2_nonneg hB0 hξ0
  liftMiss_step := by
    intro j hj2 _hjlt
    have hidx : (j + 1) - 2 = (j - 2) + 1 := by omega
    rw [hidx]
    simp [concreteLiftMissF2]
    have hdim : j - 2 + 3 = Nat.succ j := by omega
    rw [hdim]

/--
Robust vertexwise decoding from an explicit concrete descent/lift chain, with a parameterized
planar base constant.

The theorem is still chain-consuming: it does not construct the descended families.  It applies
the supplied planar singleton decoder to the `2`-family, lifts that singleton explanation through
the explicit incidence bounds, and then uses the packaged robust-error arithmetic.
-/
theorem robustVertexwiseGrassmannLabelDecode_F2_of_concreteChain_withBase
    {X Label : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
    [Fintype X] [DecidableEq (X →ₗ[F2] F2)]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (hrdim : r ≤ Module.finrank F2 X)
    {B ξ : ℝ} (hB_ge_two : 2 ≤ B) (hξ0 : 0 ≤ ξ)
    (labelLinear : Label → X →ₗ[F2] F2)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    [∀ ell : X →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)))]
    (C : ConcreteDescentLiftChainF2 X r hr f B ξ)
    (hPlane :
      ∀ (f2 : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
        [∀ ell : X →ₗ[F2] F2,
          DecidablePred
            (grassmannPatchExplainedByList f2
              ({ell} : Finset (X →ₗ[F2] F2)))],
        {ε : ℝ} →
          0 ≤ ε →
          1 - ε ≤ grassmannPairAgreement F2 X (r := 1) f2 →
            ∃ label : Label,
              1 - B * ε ≤
                grassmannPatchExplainedMass f2
                  ({labelLinear label} : Finset (X →ₗ[F2] F2))) :
    ∃ label : Label,
      1 - robustGrassmannErrorF2WithBase B r ξ ≤
        grassmannPatchExplainedMass f
          ({labelLinear label} : Finset (X →ₗ[F2] F2)) := by
  classical
  have hplaneError_nonneg : 0 ≤ C.descentError (r - 2) :=
    C.descent_nonneg (r - 2) le_rfl
  let f2 : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P :=
    C.family 2 (by norm_num) hr
  have :
      ∀ ell : X →ₗ[F2] F2,
        DecidablePred
          (grassmannPatchExplainedByList f2
            ({ell} : Finset (X →ₗ[F2] F2))) := by
    intro ell
    infer_instance
  have hplane_pair_bound : 1 - C.descentError (r - 2) ≤
      grassmannPairAgreement F2 X (r := 1) f2 := by
    simp [f2, C.plane_pair_bound]
  rcases hPlane f2 hplaneError_nonneg hplane_pair_bound with
    ⟨label, hplane_mass⟩
  let ell : X →ₗ[F2] F2 := labelLinear label
  have hplane_mass_ell :
      1 - B * C.descentError (r - 2) ≤
        grassmannPatchExplainedMass f2
          ({ell} : Finset (X →ₗ[F2] F2)) := by
    simpa [ell] using hplane_mass
  have hlift_dim :
      ∀ j (hj2 : 2 ≤ j) (hjr : j ≤ r),
        1 - C.liftMiss (j - 2) ≤
          grassmannPatchExplainedMass
            (C.family j hj2 hjr)
            ({ell} : Finset (X →ₗ[F2] F2)) := by
    refine Nat.le_induction (m := 2)
      (motive := fun j hj2 =>
        ∀ hjr : j ≤ r,
          1 - C.liftMiss (j - 2) ≤
            grassmannPatchExplainedMass
              (C.family j hj2 hjr)
              ({ell} : Finset (X →ₗ[F2] F2))) ?base ?step
    · intro h2r
      let dF2 : DecidablePred
          (grassmannPatchExplainedByList f2
            ({ell} : Finset (X →ₗ[F2] F2))) := inferInstance
      let dTarget : DecidablePred
          (grassmannPatchExplainedByList
            (C.family 2 (by norm_num) h2r)
            ({ell} : Finset (X →ₗ[F2] F2))) :=
        fun W => Classical.propDecidable _
      have hbase :
          1 - C.liftMiss (2 - 2) ≤
            @grassmannPatchExplainedMass F2 X _ _ _ 2 _ f2
              ({ell} : Finset (X →ₗ[F2] F2)) dF2 := by
        simpa [C.liftMiss_base] using hplane_mass_ell
      have hfam :
          f2 = C.family 2 (by norm_num) h2r := by
        dsimp [f2]
      exact
        @le_grassmannPatchExplainedMass_congr_family F2 X _ _ _ 2 _
          f2 (C.family 2 (by norm_num) h2r)
          ({ell} : Finset (X →ₗ[F2] F2)) hfam dF2 dTarget
          (1 - C.liftMiss (2 - 2)) hbase
    · intro j hj2 ih hsucc_le
      have hjlt : j < r := Nat.lt_of_succ_le hsucc_le
      have hjle : j ≤ r := le_of_lt hjlt
      have hsucc2 : 2 ≤ Nat.succ j := Nat.le.step hj2
      have hupper_dim : Nat.succ j ≤ Module.finrank F2 X :=
        le_trans hsucc_le hrdim
      have hlower_dim : j ≤ Module.finrank F2 X :=
        le_trans hjle hrdim
      have : Nonempty (GrassmannSubspace F2 X j) :=
        nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := X) hlower_dim
      have : Nonempty (GrassmannSubspace F2 X (Nat.succ j)) :=
        nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := X) hupper_dim
      have : Nonempty (GrassmannSubspace F2 X (Nat.succ j - 1)) := by
        change Nonempty (GrassmannSubspace F2 X j)
        infer_instance
      have :
          ∀ S : GrassmannSubspace F2 X j,
            Nonempty (GrassmannPatchOver F2 X (k := Nat.succ j) S) := by
        intro S
        exact grassmannPatchOver_nonempty_of_le (𝔽 := F2) (V := X) S
          (by omega) hupper_dim
      have :
          ∀ S : GrassmannSubspace F2 X (Nat.succ j - 1),
            Nonempty (GrassmannPatchOver F2 X (k := Nat.succ j) S) := by
        change ∀ S : GrassmannSubspace F2 X j,
          Nonempty (GrassmannPatchOver F2 X (k := Nat.succ j) S)
        infer_instance
      have :
          ∀ W : GrassmannSubspace F2 X (Nat.succ j),
            Nonempty (GrassmannFaceUnder F2 X (r := Nat.succ j - 1) W) := by
        intro W
        exact grassmannFaceUnder_nonempty_of_le (𝔽 := F2) (V := X) W (by omega)
      have :
          ∀ W : GrassmannSubspace F2 X (Nat.succ j),
            DecidableEq (GrassmannFaceUnder F2 X (r := Nat.succ j - 1) W) := by
        intro W
        infer_instance
      have hdecLower :
          DecidablePred
            (grassmannPatchExplainedByList
              (C.family j hj2 hjle)
              ({ell} : Finset (X →ₗ[F2] F2))) := by
        infer_instance
      have hdecSucc :
          DecidablePred
            (grassmannPatchExplainedByList
              (C.family (Nat.succ j) hsucc2 hsucc_le)
              ({ell} : Finset (X →ₗ[F2] F2))) := by
        infer_instance
      have :
          ∀ W S,
            Decidable
              (grassmannGoodFace F2 X (r := Nat.succ j - 1) (k := Nat.succ j)
                (C.family (Nat.succ j) hsucc2 hsucc_le)
                (C.family j hj2 hjle) W S) := by
        intro W S
        infer_instance
      have :
          DecidablePred
            (grassmannOffDiagLiftGood
              (C.family (Nat.succ j) hsucc2 hsucc_le)
              (C.family j hj2 hjle)) := by
        infer_instance
      have hih :
          1 - C.liftMiss (j - 2) ≤
            grassmannPatchExplainedMass
              (C.family j hj2 hjle)
              ({ell} : Finset (X →ₗ[F2] F2)) := by
        have hih' := ih hjle
        unfold grassmannPatchExplainedMass finitePredicateMass Probability.avg at hih' ⊢
        convert hih' using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x _hx
        by_cases hP :
            grassmannPatchExplainedByList (C.family j hj2 hjle) {ell} x
        · rw [ite_eq_left hP, ite_eq_left hP]
        · rw [ite_eq_right hP, ite_eq_right hP]
      have hstep :
          1 -
              highConsistencyLiftError
                (grassmannDiagonalMass 2 (Nat.succ j))
                (C.liftError (j - 2)) (C.liftMiss (j - 2)) ≤
            grassmannPatchExplainedMass
              (C.family (Nat.succ j) hsucc2 hsucc_le)
              ({ell} : Finset (X →ₗ[F2] F2)) :=
        lift_explainedMass_one_dimension_of_incidenceAgreement_oldError
          (V := X) (k := Nat.succ j) hsucc2
          (C.family (Nat.succ j) hsucc2 hsucc_le)
          (C.family j hj2 hjle)
          ell
          (C.liftError_nonneg (j - 2) (by omega))
          (C.liftMiss_nonneg (j - 2) (by omega))
          (C.incidence_bound j hj2 hjlt)
          hih
      have hrec :
          1 - C.liftMiss ((Nat.succ j) - 2) ≤
            grassmannPatchExplainedMass
              (C.family (Nat.succ j) hsucc2 hsucc_le)
              ({ell} : Finset (X →ₗ[F2] F2)) := by
        calc
          1 - C.liftMiss ((Nat.succ j) - 2)
              =
            1 -
              highConsistencyLiftError
                (grassmannDiagonalMass 2 (Nat.succ j))
                (C.liftError (j - 2)) (C.liftMiss (j - 2)) := by
              rw [C.liftMiss_step j hj2 hjlt]
          _ ≤ grassmannPatchExplainedMass
                (C.family (Nat.succ j) hsucc2 hsucc_le)
                ({ell} : Finset (X →ₗ[F2] F2)) := hstep
      let dTarget : DecidablePred
          (grassmannPatchExplainedByList
            (C.family (j + 1) (Nat.le.step hj2) hsucc_le)
            ({ell} : Finset (X →ₗ[F2] F2))) :=
        fun W => Classical.propDecidable _
      exact
        @le_grassmannPatchExplainedMass_congr_family F2 X _ _ _ (Nat.succ j) _
          (C.family (Nat.succ j) hsucc2 hsucc_le)
          (C.family (j + 1) (Nat.le.step hj2) hsucc_le)
          ({ell} : Finset (X →ₗ[F2] F2)) (by rfl)
          hdecSucc dTarget
          (1 - C.liftMiss ((Nat.succ j) - 2)) hrec
  have htop_mass := hlift_dim r hr le_rfl
  have htop_mass' :
      1 - C.liftMiss (r - 2) ≤
        grassmannPatchExplainedMass f ({ell} : Finset (X →ₗ[F2] F2)) := by
    simpa [C.top_eq] using htop_mass
  have hmiss_bound :
      C.liftMiss (r - 2) ≤ robustGrassmannErrorF2WithBase B r ξ :=
    C.final_miss_le_robustGrassmannErrorF2WithBase hB_ge_two hξ0
  refine ⟨label, ?_⟩
  have hleft :
      1 - robustGrassmannErrorF2WithBase B r ξ ≤
        1 - C.liftMiss (r - 2) := by
    linarith
  simpa [ell] using le_trans hleft htop_mass'

/-- Linear-functional-list specialization of the label-preserving chain endpoint. -/
theorem robustVertexwiseGrassmannListDecode_F2_of_concreteChain_withBase
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
    [Fintype X] [DecidableEq (X →ₗ[F2] F2)]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (hrdim : r ≤ Module.finrank F2 X)
    {B ξ : ℝ} (hB_ge_two : 2 ≤ B) (hξ0 : 0 ≤ ξ)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    [∀ ell : X →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)))]
    (C : ConcreteDescentLiftChainF2 X r hr f B ξ)
    (hPlane :
      ∀ (f2 : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
        [∀ ell : X →ₗ[F2] F2,
          DecidablePred
            (grassmannPatchExplainedByList f2
              ({ell} : Finset (X →ₗ[F2] F2)))],
        {ε : ℝ} →
          0 ≤ ε →
          1 - ε ≤ grassmannPairAgreement F2 X (r := 1) f2 →
            ∃ ell : X →ₗ[F2] F2,
              1 - B * ε ≤
                grassmannPatchExplainedMass f2
                  ({ell} : Finset (X →ₗ[F2] F2))) :
    ∃ ell : X →ₗ[F2] F2,
      1 - robustGrassmannErrorF2WithBase B r ξ ≤
        grassmannPatchExplainedMass f ({ell} : Finset (X →ₗ[F2] F2)) := by
  exact
    robustVertexwiseGrassmannLabelDecode_F2_of_concreteChain_withBase
      (X := X) (Label := X →ₗ[F2] F2) hr hrdim hB_ge_two hξ0
      (fun ell => ell) f C hPlane

/--
Concrete robust vertexwise Grassmann list decoding with a parameterized planar base constant.

This is the chain-free endpoint: the descent chain is the actual iterated binary plurality
sequence constructed above.
-/
theorem robustVertexwiseGrassmannListDecode_F2_concrete_withBase
    {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
    [Fintype X] [DecidableEq (X →ₗ[F2] F2)]
    [∀ j (S : GrassmannSubspace F2 X j), DecidableEq (GrassmannFunctional F2 X S)]
    {r : ℕ} (hr : 2 ≤ r)
    (hrdim : r ≤ Module.finrank F2 X)
    {B ξ : ℝ} (hB_ge_two : 2 ≤ B) (hξ0 : 0 ≤ ξ)
    (f : ∀ W : GrassmannSubspace F2 X r, GrassmannFunctional F2 X W)
    [∀ ell : X →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)))]
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 X (r := r - 1) f)
    (hPlane :
      ∀ (f2 : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
        [∀ ell : X →ₗ[F2] F2,
          DecidablePred
            (grassmannPatchExplainedByList f2
              ({ell} : Finset (X →ₗ[F2] F2)))],
        {ε : ℝ} →
          0 ≤ ε →
          1 - ε ≤ grassmannPairAgreement F2 X (r := 1) f2 →
            ∃ ell : X →ₗ[F2] F2,
              1 - B * ε ≤
                grassmannPatchExplainedMass f2
                  ({ell} : Finset (X →ₗ[F2] F2))) :
    ∃ ell : X →ₗ[F2] F2,
      1 - robustGrassmannErrorF2WithBase B r ξ ≤
        grassmannPatchExplainedMass f ({ell} : Finset (X →ₗ[F2] F2)) := by
  have hB0 : 0 ≤ B := by linarith
  exact
    robustVertexwiseGrassmannListDecode_F2_of_concreteChain_withBase
      (X := X) hr hrdim hB_ge_two hξ0 f
      (concreteDescentLiftChainF2 hr hrdim f hB0 hξ0 hpair)
      hPlane

/--
Concrete `14`-base chain-consuming endpoint over a dual ambient space.

The planar base theorem returns labels as ambient vectors `v`; the label-parametric chain theorem
preserves that label type through all lift steps.
-/
theorem robustVertexwiseGrassmannDecode_F2_of_concreteChain_14
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]
    [DecidableEq (Module.Dual F2 V →ₗ[F2] F2)]
    [∀ j (S : GrassmannSubspace F2 (Module.Dual F2 V) j),
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) S)]
    {r : ℕ} (hr : 2 ≤ r)
    (hrdim : r ≤ Module.finrank F2 (Module.Dual F2 V))
    {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (Bpair : Pairing (Module.Dual F2 V)) (hBpair : Bpair.flip.Nondegenerate)
    (f : ∀ W : GrassmannSubspace F2 (Module.Dual F2 V) r,
      GrassmannFunctional F2 (Module.Dual F2 V) W)
    [∀ ell : Module.Dual F2 V →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f
          ({ell} : Finset (Module.Dual F2 V →ₗ[F2] F2)))]
    (C : ConcreteDescentLiftChainF2 (Module.Dual F2 V) r hr f 14 ξ) :
    ∃ v : V,
      1 - robustGrassmannErrorF2WithBase 14 r ξ ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  have hdim_two : 2 ≤ Module.finrank F2 X := le_trans hr hrdim
  refine
    robustVertexwiseGrassmannLabelDecode_F2_of_concreteChain_withBase
      (X := X) (Label := V) hr hrdim (by norm_num : (2 : ℝ) ≤ 14) hξ0
      (fun v : V => dualEvalLinearF2 v) f C ?_
  intro f2 _hdec ε _hε0 hpair
  exact grassmannPlaneListDecode_highConsistency_F2_concrete_14_of_finiteDimensional
    (V := V) hdim_two Bpair hBpair f2 hpair

/--
Concrete `14`-base robust Grassmann decoding over a dual ambient space, with the actual
plurality descent/lift chain constructed internally.
-/
theorem robustVertexwiseGrassmannDecode_F2_concrete_14
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]
    [DecidableEq (Module.Dual F2 V →ₗ[F2] F2)]
    [∀ j (S : GrassmannSubspace F2 (Module.Dual F2 V) j),
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) S)]
    {r : ℕ} (hr : 2 ≤ r)
    (hrdim : r ≤ Module.finrank F2 (Module.Dual F2 V))
    {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (Bpair : Pairing (Module.Dual F2 V)) (hBpair : Bpair.flip.Nondegenerate)
    (f : ∀ W : GrassmannSubspace F2 (Module.Dual F2 V) r,
      GrassmannFunctional F2 (Module.Dual F2 V) W)
    [∀ ell : Module.Dual F2 V →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f
          ({ell} : Finset (Module.Dual F2 V →ₗ[F2] F2)))]
    (hpair : 1 - ξ ≤ grassmannPairAgreement F2 (Module.Dual F2 V) (r := r - 1) f) :
    ∃ v : V,
      1 - robustGrassmannErrorF2WithBase 14 r ξ ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  have hB0 : 0 ≤ (14 : ℝ) := by norm_num
  exact
    robustVertexwiseGrassmannDecode_F2_of_concreteChain_14
      hr hrdim hξ0 Bpair hBpair f
      (concreteDescentLiftChainF2 hr hrdim f hB0 hξ0 hpair)

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
