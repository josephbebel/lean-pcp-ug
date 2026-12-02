import PCP.MRLowDegree.Section8.FiniteGeometrySteps
import PCP.LDT.Sampling
import PCP.Polynomial.SchwartzZippel

/-!
# §8.2 neighbour existence: finite-probability lemmas

This file collects the general finite-probability lemmas used in the neighbour-existence
argument of the §8.2 Hyperplane vs. Point Lemma (Lemma 8.2) of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*, separately from the affine-geometry incidence
content.

## Main results

* **Averaging step** (`le_avg_of_forall_ge`, `eventProb_mul_le_avg`): the lower bounds used to
  pass from "the verifier accepts with probability `≥ γ`" to "the expected fiber consistency is
  `≥ γ`".

* **Lemma 8.1 counting** (`lemma81_counting_avg`, `lemma81_counting_eventProb`): convexity
  (`E[I]² ≤ E[I²]`) and the diagonal correction (`− 1/|Ω|`), giving the `γ² − 1/|Ω|`
  pairwise-consistency bound on codimension-two flats.

* **List decoding, Schwartz–Zippel subtraction and witness extraction**
  (`exists_index_eventProb_ge_of_sum_ge`, `exists_index_event_of_sum_pos`,
  `eventProb_and_not_szBad_ge`, `lemma82_listDecode_explained`,
  `lemma82_exists_explained_pair`): the `t ≤ 4/δ` pigeonhole, the removal of a small bad event,
  and the positive-mass witness.

`PCP.MRLowDegree.Section8.Lemma82.Engine` combines these lemmas, the equation (5)
decomposition, and the distributional-oracle selector into the conclusion of Lemma 8.2.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Probability

noncomputable section

/-! ## Markov / conditional-averaging step -/

/--
**Averaging lower bound.**  If an observable `Z` (here: a fiber acceptance probability) is at
least `γ` everywhere, then its average is at least `γ`.

In §8.2 this is used with the verifier's global acceptance, which is the average over flats of
the per-flat acceptance.
-/
theorem le_avg_of_forall_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {γ : ℝ} (h : ∀ ω : Ω, γ ≤ Z ω) :
    γ ≤ Probability.avg Z := by
  classical
  unfold Probability.avg
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Ω)
  rw [le_div_iff₀ hcard_pos]
  calc
    γ * (Fintype.card Ω : ℝ) = ∑ _ω : Ω, γ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω : Ω, Z ω := Finset.sum_le_sum fun ω _ => h ω

/--
**Conditional Markov, eventProb form.**  If on the event `E` the observable `Z`
is at least `r ≥ 0`, then `eventProb E · r ≤ avg Z`.  (Restatement of
`eventProb_mul_le_avg_of_event_imp_le`.)
-/
theorem eventProb_mul_le_avg {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) (Z : Ω → ℝ) {r : ℝ}
    (hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω)
    (hpoint : ∀ ω : Ω, E ω → r ≤ Z ω) :
    eventProb E * r ≤ Probability.avg Z :=
  eventProb_mul_le_avg_of_event_imp_le E Z hZ_nonneg hpoint

/-! ## Lemma 8.1 counting (convexity + diagonal correction) -/

/--
**Lemma 8.1 counting, averaged form.**  Let `Z : Ω → ℝ` be a `[0,1]`-bounded
per-flat acceptance probability with `γ ≤ avg Z` and `0 ≤ γ`.  Then the average
of `Z²` is at least `γ²`.

This is the convexity half of Lemma 8.1: `E[I]² ≤ E[I²]`, applied to
the conditional acceptance `Z = p(a, ·)`.  (Restatement of
`sq_le_avg_sq_of_le_avg` in `^2` notation.)
-/
theorem lemma81_counting_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ Probability.avg Z) :
    γ ^ 2 ≤ Probability.avg (fun ω : Ω => Z ω ^ 2) := by
  have h := sq_le_avg_sq_of_le_avg Z hγ_nonneg hγ
  simpa using h

/--
**Lemma 8.1 counting, pairwise-event form with diagonal correction.**  If a
one-sample event `E` over the flat sample space `Ω` has `γ ≤ Pr[E]` and
`0 ≤ γ`, then two *distinct* independent samples both satisfy `E` with
probability at least `γ² − 1/|Ω|`.

This is Lemma 8.1: the convexity bound `γ² ≤ Pr[E(s₁) ∧ E(s₂)]` minus the diagonal mass `1/|Ω|`
of the `s₁ = s₂` coincidence.  (Restatement of
`sq_sub_inv_card_le_eventProb_prod_same_event_and_ne_of_le_eventProb`.)
-/
theorem lemma81_counting_eventProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (E : Ω → Prop) {γ : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E) :
    γ ^ 2 - 1 / (Fintype.card Ω : ℝ) ≤
      eventProb (fun p : Ω × Ω => E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) :=
  sq_sub_inv_card_le_eventProb_prod_same_event_and_ne_of_le_eventProb
    E hγ_nonneg hγ

/-! ## Pigeonhole / list-decoding witness extraction -/

/--
**Pigeonhole over a finite index.**  If the *sum* of `t` event probabilities is
at least `s`, then some index has probability at least `s / t`.  This is the
list-decoding pigeonhole: the union of `t ≤ 4/δ` explained-pair events carries
mass `≥ γ² − 3δ`, so one of them carries `≥ (γ² − 3δ)/t`.
-/
theorem exists_index_eventProb_ge_of_sum_ge {Ω ι : Type*} [Fintype Ω]
    [Fintype ι] [Nonempty ι] (E : ι → Ω → Prop) {s : ℝ}
    (hsum : s ≤ ∑ i : ι, eventProb (E i)) :
    ∃ i : ι, s / (Fintype.card ι : ℝ) ≤ eventProb (E i) := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card ι)
  -- Every term is strictly below `s / |ι|`, so the sum is strictly below `s`.
  have hlt :
      (∑ i : ι, eventProb (E i)) < ∑ _i : ι, s / (Fintype.card ι : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty
    · intro i _hi
      exact hcon i
  have hsum_const :
      (∑ _i : ι, s / (Fintype.card ι : ℝ)) = s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hsum_const] at hlt
  linarith

/--
**Existence of a positive-mass index witness.**  If the sum of `t` event
probabilities is at least `s > 0`, then there is an index `i` and a
witness `ω` with `E i ω`.  This combines the pigeonhole bound with
`exists_event_of_pos_le_eventProb`.
-/
theorem exists_index_event_of_sum_pos {Ω ι : Type*} [Fintype Ω]
    [Fintype ι] [Nonempty ι] (E : ι → Ω → Prop) {s : ℝ}
    (hs_pos : 0 < s) (hsum : s ≤ ∑ i : ι, eventProb (E i)) :
    ∃ (i : ι) (ω : Ω), E i ω := by
  obtain ⟨i, hi⟩ := exists_index_eventProb_ge_of_sum_ge E hsum
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card ι)
  have hpos : 0 < s / (Fintype.card ι : ℝ) := div_pos hs_pos hcard_pos
  obtain ⟨ω, hω⟩ := exists_event_of_pos_le_eventProb (E i) hpos hi
  exact ⟨i, ω, hω⟩

/-! ## Schwartz–Zippel subtraction step (list-decode bad-event removal) -/

/--
**Schwartz–Zippel removal of the agreement-failure event.**  Let `E` be the
"explained pair" event with `γ ≤ Pr[E]`, and let the decoded polynomial differ
from the table only on the Schwartz–Zippel bad set, whose probability is at most
`δ` (in the application `d/|K|`).  Then `Pr[E ∧ ¬Bad] ≥ γ − δ`.

This is `sub_le_eventProb_and_not_of_le_of_eventProb_le`, in the form used for eq.(5).
-/
theorem eventProb_and_not_szBad_ge {Ω : Type*} [Fintype Ω]
    (E Bad : Ω → Prop) {γ δ : ℝ}
    (hE : γ ≤ eventProb E) (hBad : eventProb Bad ≤ δ) :
    γ - δ ≤ eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) :=
  sub_le_eventProb_and_not_of_le_of_eventProb_le E Bad hE hBad

/--
**Schwartz–Zippel bad-set probability.**  For a nonzero degree-`≤ d` multivariate
polynomial difference `q`, the event `eval x q = 0` (the "wrong agreement"
coincidence) has probability at most `d/|K|`.  Direct restatement of
`mvPolynomial_zero_eventProb_le_degree_div_card`.
-/
theorem szBad_eventProb_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (q : MvPolynomial (Fin n) K) (hq : q ≠ 0)
    (hdeg : q.totalDegree ≤ d) :
    eventProb (fun x : Fin n → K => MvPolynomial.eval x q = 0) ≤
      (d : ℝ) / (Fintype.card K : ℝ) :=
  mvPolynomial_zero_eventProb_le_degree_div_card q hq hdeg

/-! ## Combined Lemma 8.2 list-decode → explained-pair lower bound -/

/--
**Lemma 8.2 list-decode explained-pair bound.**  Combining Lemma 8.1 (`γ² − 1/|Ω|` pairwise
consistency) with an event `Bad` of probability `≤ δ` containing the unexplained pairs, the
pairs of distinct samples that both satisfy `E` and avoid `Bad` have mass at least
`γ² − 1/|Ω| − δ`.  This is the lower bound of equation (5) used by `lemma82_engine`.
-/
theorem lemma82_listDecode_explained {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (E : Ω → Prop) {γ : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E)
    (Bad : (Ω × Ω) → Prop) {δ : ℝ} (hBad : eventProb Bad ≤ δ) :
    γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ ≤
      eventProb (fun p : Ω × Ω =>
        (E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) ∧ ¬ Bad p) := by
  have h81 := lemma81_counting_eventProb E hγ_nonneg hγ
  have hstep :=
    sub_le_eventProb_and_not_of_le_of_eventProb_le
      (Ω := Ω × Ω)
      (fun p : Ω × Ω => E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) Bad h81 hBad
  have heq : γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ =
      (γ ^ 2 - 1 / (Fintype.card Ω : ℝ)) - δ := by ring
  rw [heq]
  exact hstep

/--
**Lemma 8.2 positive-mass witness.**  Under the hypotheses of `lemma82_listDecode_explained`,
if `0 < γ² − 1/|Ω| − δ`, then there is a pair of distinct samples that both satisfy `E` and
avoid `Bad`.
-/
theorem lemma82_exists_explained_pair {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (E : Ω → Prop) {γ : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E)
    (Bad : (Ω × Ω) → Prop) {δ : ℝ} (hBad : eventProb Bad ≤ δ)
    (hpos : 0 < γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ) :
    ∃ p : Ω × Ω, (E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) ∧ ¬ Bad p := by
  have hge := lemma82_listDecode_explained E hγ_nonneg hγ Bad hBad
  exact exists_event_of_pos_le_eventProb _ hpos hge

end

end
end PCP.MRLowDegree
