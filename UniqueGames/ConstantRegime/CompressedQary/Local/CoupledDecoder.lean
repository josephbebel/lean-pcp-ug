import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder

/-!
# Coupled local decoders

The DHK-style local output is a short-supported coupling on the two endpoint label lists, not an
independent product distribution on endpoint labels.  This file records that corrected local
surface and proves the finite reduction from a coupled decoder to the ordinary pair-list decoder
used by the compressed quotient route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Threshold obtained by normalizing a local error `δ` before a base threshold `τ₀`. -/
def normalizedCoupledTau (δ τ0 : ℝ) : ℝ :=
  δ + (1 - δ) * τ0

lemma normalizedCoupledTau_nonneg
    {δ τ0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hτ0 : 0 ≤ τ0) :
    0 ≤ normalizedCoupledTau δ τ0 := by
  unfold normalizedCoupledTau
  exact add_nonneg hδ0 (mul_nonneg (by linarith) hτ0)

lemma normalizedCoupledTau_lt_one
    {δ τ0 : ℝ} (hδ1 : δ < 1) (hτ1 : τ0 < 1) :
    normalizedCoupledTau δ τ0 < 1 := by
  unfold normalizedCoupledTau
  have hcoef_pos : 0 < 1 - δ := by linarith
  have hmul : (1 - δ) * τ0 < (1 - δ) * 1 :=
    mul_lt_mul_of_pos_left hτ1 hcoef_pos
  nlinarith

lemma one_sub_normalizedCoupledTau
    (δ τ0 : ℝ) :
    1 - normalizedCoupledTau δ τ0 = (1 - δ) * (1 - τ0) := by
  unfold normalizedCoupledTau
  ring

/--
If an edge first pays local error `f ≤ δ` and then the base coupled bound with threshold `τ₀`,
the result is bounded by the normalized threshold.
-/
lemma localError_add_baseBound_le_normalizedCoupledTau
    {δ τ0 lam f : ℝ}
    (hfδ : f ≤ δ) (hτ1 : τ0 ≤ 1) (hlam1 : lam ≤ 1) :
    f + (1 - f) * (τ0 + (1 - τ0) * lam) ≤
      normalizedCoupledTau δ τ0 + (1 - normalizedCoupledTau δ τ0) * lam := by
  have hprod_nonneg : 0 ≤ (δ - f) * (1 - τ0) * (1 - lam) := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hdiff :
      normalizedCoupledTau δ τ0 + (1 - normalizedCoupledTau δ τ0) * lam -
          (f + (1 - f) * (τ0 + (1 - τ0) * lam)) =
        (δ - f) * (1 - τ0) * (1 - lam) := by
    unfold normalizedCoupledTau
    ring
  nlinarith

/--
Short-supported normalized coupled local decoder.

For every edge and pair of endpoint tables, `coupling e t0 t1` is a probability distribution on
label pairs, supported on the decoded endpoint lists.  The local soundness inequality measures
the coupled mass assigned to compatible pairs `(a, θ_e a)`.
-/
structure SmallLocalCoupledDecoder
    (A Table Edge : Type*) [Fintype A] [DecidableEq A] where
  M : ℕ
  M_pos : 0 < M
  tau : ℝ
  tau_nonneg : 0 ≤ tau
  tau_lt_one : tau < 1
  decode : Table → Finset A
  decode_card : ∀ t, (decode t).card ≤ M
  theta : Edge → Equiv.Perm A
  localValue : Edge → Table → Table → ℝ
  localValue_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1
  localValue_le_one : ∀ e t0 t1, localValue e t0 t1 ≤ 1
  coupling : Edge → Table → Table → A → A → ℝ
  coupling_nonneg : ∀ e t0 t1 a b, 0 ≤ coupling e t0 t1 a b
  coupling_sum : ∀ e t0 t1, (∑ a : A, ∑ b : A, coupling e t0 t1 a b) = 1
  coupling_left_support :
    ∀ e t0 t1 a b, a ∉ decode t0 → coupling e t0 t1 a b = 0
  coupling_right_support :
    ∀ e t0 t1 a b, b ∉ decode t1 → coupling e t0 t1 a b = 0
  sound :
    ∀ e t0 t1,
      localValue e t0 t1 ≤
        tau + (1 - tau) *
          (∑ a : A, coupling e t0 t1 a (theta e a))

namespace SmallLocalCoupledDecoder

variable {A Table Edge : Type*} [Fintype A] [DecidableEq A]

/-- Coupled mass assigned to compatible pairs on one edge/table pair. -/
def compatibleCoupledMass
    (D : SmallLocalCoupledDecoder A Table Edge)
    (e : Edge) (t0 t1 : Table) : ℝ :=
  ∑ a : A, D.coupling e t0 t1 a (D.theta e a)

lemma compatibleCoupledMass_nonneg
    (D : SmallLocalCoupledDecoder A Table Edge)
    (e : Edge) (t0 t1 : Table) :
    0 ≤ D.compatibleCoupledMass e t0 t1 := by
  classical
  unfold compatibleCoupledMass
  exact Finset.sum_nonneg (fun a _ha => D.coupling_nonneg e t0 t1 a (D.theta e a))

lemma compatibleCoupledMass_le_one
    (D : SmallLocalCoupledDecoder A Table Edge)
    (e : Edge) (t0 t1 : Table) :
    D.compatibleCoupledMass e t0 t1 ≤ 1 := by
  classical
  unfold compatibleCoupledMass
  calc
    (∑ a : A, D.coupling e t0 t1 a (D.theta e a))
        ≤ ∑ a : A, ∑ b : A, D.coupling e t0 t1 a b := by
          apply Finset.sum_le_sum
          intro a _ha
          exact Finset.single_le_sum
            (fun b _hb => D.coupling_nonneg e t0 t1 a b)
            (Finset.mem_univ (D.theta e a))
    _ = 1 := D.coupling_sum e t0 t1

/-- If endpoint lists have no compatible pair, the compatible coupled mass is zero. -/
lemma compatibleCoupledMass_eq_zero_of_no_compatible
    (D : SmallLocalCoupledDecoder A Table Edge)
    (e : Edge) (t0 t1 : Table)
    (hno : ¬ ∃ a ∈ D.decode t0, D.theta e a ∈ D.decode t1) :
    D.compatibleCoupledMass e t0 t1 = 0 := by
  classical
  unfold compatibleCoupledMass
  refine Finset.sum_eq_zero ?_
  intro a _ha
  by_cases ha0 : a ∈ D.decode t0
  · have hbnot : D.theta e a ∉ D.decode t1 := by
      intro hb
      exact hno ⟨a, ha0, hb⟩
    exact D.coupling_right_support e t0 t1 a (D.theta e a) hbnot
  · exact D.coupling_left_support e t0 t1 a (D.theta e a) ha0

/-- A coupled decoder gives the ordinary compatible-pair list decoder. -/
def toPairListDecoder
    (D : SmallLocalCoupledDecoder A Table Edge) :
    SmallLocalPairListDecoder A Table Edge where
  M := D.M
  M_pos := D.M_pos
  tau := D.tau
  tau_nonneg := D.tau_nonneg
  tau_lt_one := D.tau_lt_one
  decode := D.decode
  decode_card := D.decode_card
  theta := D.theta
  localValue := D.localValue
  localValue_nonneg := D.localValue_nonneg
  localValue_le_one := D.localValue_le_one
  sound := by
    classical
    intro e t0 t1
    by_cases hcompat : ∃ a ∈ D.decode t0, D.theta e a ∈ D.decode t1
    · rw [ite_eq_left hcompat]
      nlinarith [D.localValue_le_one e t0 t1, D.tau_nonneg, D.tau_lt_one]
    · have hmass_zero :=
        D.compatibleCoupledMass_eq_zero_of_no_compatible e t0 t1 hcompat
      have hsound := D.sound e t0 t1
      rw [ite_eq_right hcompat]
      unfold compatibleCoupledMass at hmass_zero
      rw [hmass_zero] at hsound
      nlinarith

end SmallLocalCoupledDecoder

end

end UniqueGames.ConstantRegime
