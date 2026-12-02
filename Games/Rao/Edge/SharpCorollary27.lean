import Games.Rao.Edge.SmallSupport

/-!
# Rao's Corollary 27 with the constant `3β`

This file proves sharper constants in the public-fiber estimates of Corollary 27 of Anup Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*, for the full-public
Alice-heavy event in an edge-sampled game. The module `Games.Rao.Edge.SmallSupport` proves the
averaged TV bound `12β` (`edgeRaoFullAlice_publicFiber_kernel_tv_avg_le_of_fiber`); the same
argument gives `3β`, because the posterior log-cost is at most `(3β)² m`, where `m` is the
number of coordinates outside `S`. The Claim 30 estimates in `Games.Rao.Edge.Claim30.Sharp` use
these versions.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

local instance _root_.Games.EdgeProjectionGame.edgeRaoSharpSourceRawWinsDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (fun rv : (Fin n → E) × (Fin n → Bool) => G.rawWinsOn n σ S rv.1) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoSharpFullAliceHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred (G.edgeRaoFullAliceHeavy n σ S τ) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoSharpFullAliceHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- For `0 < β < 1/18`, if the number `m` of coordinates outside `S` satisfies
`log₂ (5β²)⁻¹ / (2β²) ≤ m` and the winning probability `p` on `S` is at least `2^(-β² m)`, then
`log₂ (5β² p)⁻¹ + (β² m + 1) ≤ (3β)² m`.

This sharpens `edgeRaoFullAlice_publicFiber_logBudget_le`, which has `(12β)²`. The proof combines
`log₂ p⁻¹ ≤ β² m`, `log₂ (5β²)⁻¹ ≤ 2β² m` and `1 ≤ β² m`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_logBudget_le_three
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) +
        (β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1) ≤
      (3 * β) ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
  classical
  let m : ℝ := ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)
  let p : ℝ := G.rawWinsOnProb n σ S
  have hp_pos : 0 < p := by
    dsimp [p]
    exact G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hβsq_pos : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hfive_pos : 0 < 5 * β ^ 2 := by positivity
  have hden_pos : 0 < 2 * β ^ 2 := by positivity
  have hlogp :
      log2 p⁻¹ ≤ β ^ 2 * m := by
    dsimp [p, m]
    exact log2_inv_le_of_pow2_neg_le
      (G.rawWinsOnProb_pos_of_ne_zero n σ S hS)
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hdense)
  have hlog_mul :
      log2 ((5 * β ^ 2 * p)⁻¹) =
        log2 ((5 * β ^ 2)⁻¹) + log2 p⁻¹ := by
    rw [log2_inv, log2_inv, log2_inv]
    rw [log2_mul (ne_of_gt hfive_pos) (ne_of_gt hp_pos)]
    ring
  have hlog_size :
      log2 ((5 * β ^ 2)⁻¹) ≤ 2 * β ^ 2 * m := by
    have hmul :=
      mul_le_mul_of_nonneg_right (by simpa [m] using hsize) (le_of_lt hden_pos)
    have hleft :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) * (2 * β ^ 2) =
          log2 ((5 * β ^ 2)⁻¹) := by
      field_simp [ne_of_gt hden_pos]
    nlinarith
  have hlog_support :
      log2 ((5 * β ^ 2 * p)⁻¹) ≤ 3 * β ^ 2 * m := by
    rw [hlog_mul]
    nlinarith
  have hquarter : 5 * β ^ 2 < (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (β - (1 : ℝ) / 18)]
  have hfour_lt_inv : (4 : ℝ) < (5 * β ^ 2)⁻¹ := by
    have hmul : 4 * (5 * β ^ 2) < 1 := by nlinarith
    calc
      (4 : ℝ) = 4 * (5 * β ^ 2) / (5 * β ^ 2) := by
        field_simp [ne_of_gt hfive_pos]
      _ < 1 / (5 * β ^ 2) := by
        exact div_lt_div_of_pos_right hmul hfive_pos
      _ = (5 * β ^ 2)⁻¹ := by ring
  have hlog_ge_two : (2 : ℝ) ≤ log2 ((5 * β ^ 2)⁻¹) := by
    have hpow2_two : pow2 2 = (4 : ℝ) := by norm_num [pow2]
    calc
      (2 : ℝ) = log2 (pow2 2) := by simp
      _ ≤ log2 ((5 * β ^ 2)⁻¹) := by
        exact log2_le_log2 (pow2_pos 2) (by rw [hpow2_two]; exact le_of_lt hfour_lt_inv)
  have hβm_ge_one : 1 ≤ β ^ 2 * m := by
    have htwo_le : (2 : ℝ) ≤ 2 * β ^ 2 * m :=
      le_trans hlog_ge_two hlog_size
    nlinarith
  calc
    log2 ((5 * β ^ 2 * p)⁻¹) + (β ^ 2 * m + 1)
        ≤ 3 * β ^ 2 * m + (β ^ 2 * m + 1) := by
          linarith
    _ ≤ (3 * β) ^ 2 * m := by
          have hmain : 3 * β ^ 2 * m + (β ^ 2 * m + 1) ≤ 9 * β ^ 2 * m := by
            nlinarith
          have hsq : (3 * β) ^ 2 * m = 9 * β ^ 2 * m := by ring
          rw [hsq]
          exact hmain

/-- Under the hypotheses of `edgeRaoFullAlice_publicFiber_logBudget_le_three`, the public-fiber
posterior log-cost of the full-public Alice-heavy event (winning on `S`, and Alice's answers on `S`
having conditional probability at least `5β² p` given the full public variable) is at most
`(3β)² m`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiberPosteriorLogCost_le_three
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    FDist.publicFiberPosteriorLogCost
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)) ≤
      (3 * β) ^ 2 *
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv =>
      G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  let hcost : ℝ := log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹)
  let d : ℝ :=
    β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1
  have hm : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar W r a
  have hsupport :
      ∀ r : EdgeRaoFullR G n,
        (Fintype.card {a : Fin n → Option A // mH r a ≠ 0} : ℝ) ≤ pow2 hcost := by
    intro r
    change
      (Fintype.card
        {a : Fin n → Option A //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            r a ≠ 0} : ℝ) ≤
        pow2 (log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹))
    exact
      G.edgeRaoFullAlice_publicEventFiberMass_support_card_le_pow2_log2_inv
        n σ S hβ hS r
  have hprob :
      pow2 (-d) ≤ FDist.publicFiberEventMass η mH := by
    simpa [η, Rvar, Avar, W, mH, d, mul_comm, mul_left_comm, mul_assoc] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge_pow2_density
        n σ S hβ hsmall hS hdense
  have hEpos : 0 < FDist.publicFiberEventMass η mH :=
    lt_of_lt_of_le (pow2_pos (-d)) hprob
  have hlog :
      FDist.publicFiberPosteriorLogCost η mH ≤ hcost + d :=
    FDist.publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower
      η mH hm hEpos hsupport hprob
  have hbudget :
      hcost + d ≤
        (3 * β) ^ 2 *
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    change
      log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) +
          (β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1) ≤
        (3 * β) ^ 2 *
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)
    exact
      G.edgeRaoFullAlice_publicFiber_logBudget_le_three
        n σ S hβ hsmall hS hsize hdense
  exact le_trans (by simpa [η, Rvar, Avar, W, mH] using hlog) hbudget

/-- Public-fiber tensorization for the full-public Alice-heavy event with constant `3β`: if, on
every positive fiber `x`, the kernels `K x` and `L x` satisfy
`∑ᵢ TV(K x i, L x i) ≤ √(m · log₂ (mass of x)⁻¹)` over the coordinates `i ∉ S`, then the TV
distance between the posterior-averaged joint laws, averaged over these `m` coordinates, is at
most `3β`.

The module `Games.Rao.Edge.SmallSupport` proves this with `12β`; the sharper log-cost bound
`edgeRaoFullAlice_publicFiberPosteriorLogCost_le_three` gives `3β`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_kernel_tv_avg_le_of_fiber_three
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    {α : Type*} [Fintype α]
    (K L :
      {x : EdgeRaoFullR G n × (Fin n → Option A) //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
          x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (hfiber :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
              log2
                (((FDist.publicEventFiberMass
                  (G.edgeRaoSource n)
                  (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
                  (G.edgeRaoSelectedAlice n σ S)
                  (fun rv =>
                    G.rawWinsOn n σ S rv.1 ∧
                      G.edgeRaoFullAliceHeavy n σ S
                        (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    ((∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
      FDist.tv
        ((FDist.publicFiberPosterior
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (K x i).map fun a => (x, a))
        ((FDist.publicFiberPosterior
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (L x i).map fun a => (x, a))) /
        (Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ)) ≤
      3 * β := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv =>
      G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hE : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
        n σ S hβ hsmall hS
  have hm : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar W r a
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hcardNat :
      Fintype.card I = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simpa [I] using Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
  have hIne : Fintype.card I ≠ 0 := by
    have hpos : 0 < Fintype.card I := by
      rw [hcardNat]
      exact hout.card_pos
    exact Nat.ne_of_gt hpos
  have hcard :
      (Fintype.card I : ℝ) =
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hβ3 : 0 ≤ 3 * β := by
    nlinarith
  have hbudget :
      FDist.publicFiberPosteriorLogCost η mH ≤ (3 * β) ^ 2 * (Fintype.card I : ℝ) := by
    rw [hcard]
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicFiberPosteriorLogCost_le_three n σ S hβ hsmall hS hsize hdense
  have hmain :=
    FDist.mixed_publicFiber_kernel_tv_avg_le_of_posteriorLogCost_fintype
      (η := η) (m := mH) hE hm (K := K) (L := L)
      (hι := hIne) (hβ := hβ3) hfiber hbudget
  simpa [η, Rvar, Avar, W, mH, I] using hmain

/-- Full-support version of
`edgeRaoFullAlice_publicFiber_kernel_tv_avg_le_of_fiber_three`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_fiber_three
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    {α : Type*} [Fintype α]
    (K L :
      {x : EdgeRaoFullR G n × (Fin n → Option A) //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
          x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull :
      EdgeRaoFullR G n × (Fin n → Option A) →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (hK :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        ∀ i, Kfull x.1 i = K x i)
    (hL :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        ∀ i, Lfull x.1 i = L x i)
    (hfiber :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
              log2
                (((FDist.publicEventFiberMass
                  (G.edgeRaoSource n)
                  (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
                  (G.edgeRaoSelectedAlice n σ S)
                  (fun rv =>
                    G.rawWinsOn n σ S rv.1 ∧
                      G.edgeRaoFullAliceHeavy n σ S
                        (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    ((∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
      FDist.tv
        ((FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (Kfull x i).map fun a => (x, a))
        ((FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (Lfull x i).map fun a => (x, a))) /
        (Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ)) ≤
      3 * β := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv =>
      G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hE : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
        n σ S hβ hsmall hS
  have hm : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar W r a
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hcardNat :
      Fintype.card I = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simpa [I] using Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
  have hIne : Fintype.card I ≠ 0 := by
    have hpos : 0 < Fintype.card I := by
      rw [hcardNat]
      exact hout.card_pos
    exact Nat.ne_of_gt hpos
  have hcard :
      (Fintype.card I : ℝ) =
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hβ3 : 0 ≤ 3 * β := by
    nlinarith
  have hbudget :
      FDist.publicFiberPosteriorLogCost η mH ≤ (3 * β) ^ 2 * (Fintype.card I : ℝ) := by
    rw [hcard]
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicFiberPosteriorLogCost_le_three n σ S hβ hsmall hS hsize hdense
  have hmain :=
    FDist.mixed_publicFiber_full_kernel_tv_avg_le_of_posteriorLogCost_fintype
      (η := η) (m := mH) hE hm (K := K) (L := L)
      (Kfull := Kfull) (Lfull := Lfull) hK hL
      (hι := hIne) (hβ := hβ3) hfiber hbudget
  simpa [η, Rvar, Avar, W, mH, I] using hmain

end

end

end Games.Rao
