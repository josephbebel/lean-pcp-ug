import PCP.HarshaSudan.AroraSudan.CurveReparam
import PCP.HarshaSudan.Inner.DecodedProver

/-!
# Arora–Sudan §B.2: assembling the five-case soundness bound

Arora–Sudan (*Improved low degree testing and its applications*), §B.2, bounds the soundness of the
composed verifier of Lemma 31. Its soundness analysis fixes the outer verifier `V₁`'s random
string `R`, splits acceptance into five cases according to whether the tested point is explained
by a heavy polynomial `f^{(j)}`, whether the curve is consistent with `f^{(j)}`, whether `f^{(j)}`
explains every block oracle, and whether `f^{(j)}` satisfies `𝒞`; it then sums the five estimates
and takes expectations over `R`.

The five estimates themselves are proved in module `PCP.HarshaSudan.AroraSudan.Composition`
(`case1_le`, `case3_le`, `case4_le`, `case5_le`) and module
`PCP.HarshaSudan.AroraSudan.CurveReparam` (`case2_le`). This file puts each of them into the
canonical `Acc ∧ Agrees ∧ Consistent ∧ Heavy ∧ Sat` shape that
`eventProb_le_of_fiveCases_canonical` takes, obtaining the per-`R` bound
`composedAcceptanceProb_perR_le`, and averages it over `R` with
`composedAcceptanceProb_le_of_perRandomString` (the composite is
`composedAcceptanceProb_le_of_decoder`).
It then instantiates the average with the decoded provers, drawn from the padded heavy lists
`padList`, to get `composedAcceptanceProb_le`, the bound
`ρ + (4/ρ)(kd/(|F|−k) + ρ² + e₂ + e(2/ρ²)^p)`, and the closing bound
`composedAcceptanceProb_le_closing`, `(13 + 4·2^p)·e^{1/(2p+2)}`.

It is a separate module because `case2_le` is proved in `PCP.HarshaSudan.AroraSudan.CurveReparam`,
which imports `PCP.HarshaSudan.AroraSudan.Composition`.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

section Assembly

variable {F : Type} [Field F] {Stmt Q : Type*} {m d p a₂ r r₂ : ℕ}

/-! ## Matching the five estimates to the canonical shapes

`eventProb_le_of_fiveCases_canonical` takes the five events in the uniform shape
`Acc ∧ Agrees ∧ Consistent ∧ Heavy ∧ Sat` (with the last conjunct negated in cases 2–4).  Each
case lemma is stated on the event that case naturally produces, so each needs a short
`Probability.eventProb_mono` step; cases 3 and 4 additionally split on their own defining condition,
since when it *holds* the canonical event is empty.

Throughout, the `NonDegenerate` side condition that cases 3 and 4 carry is discharged by
`curveCoord_injOn` — step 2 of the composed verifier samples `t₁` off the forced nodes, and
`InnerSample.t₁_nonForced` records that, so nondegeneracy is free. -/

omit [Field F] in
/-- An event that never occurs is below every nonnegative bound. -/
theorem eventProb_le_of_empty {Ω : Type*} [Fintype Ω] (E : Ω → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ω, E ω → False) : Probability.eventProb E ≤ b := by
  have hmono := Probability.eventProb_mono h
  have hf : Probability.eventProb (fun _ : Ω => False) = 0 := Probability.eventProb_false
  linarith [hmono, hf.le, hf.ge]

/-- **Case 2 in canonical form.**  Acceptance's step 6(b) conjunct — the point answer equals the
curve's value at the anchor — is literally the first conjunct of `case2_le`'s event, since
`(t.toComposed R).outer = R` and `(t.toComposed R).t₁ = t.t₁` hold by `rfl`. -/
theorem case2_canonical_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (j : MvPolynomial (Fin m) F) (t₀ : NonForcedParam F (a₂ + p))
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (forced : Fin (a₂ + p) → (Fin m → F)) (t : NonForcedParam F (a₂ + p))
      (w : Fin m → F), (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (hjdeg : j.totalDegree ≤ d) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        π.point R (t.toComposed R).ldtPoint =
          MvPolynomial.eval ((t.toComposed R).ldtPoint) j ∧
        ¬ CurveConsistent V₂ ρ circuit π R j t) ≤
      ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by
  refine (Probability.eventProb_mono ?_).trans
    (case2_le V₂ ρ circuit π R j t₀ hforced hgdeg hjdeg)
  rintro t ⟨hAcc, hagree, hncons⟩
  exact ⟨hAcc.2.1, hagree, hncons⟩

/-- **Case 3 in canonical form.**  If `f^{(j)}` *does* explain every block oracle the canonical
event is empty; otherwise the failing coordinate hands `case3_le` its agreement bound. -/
theorem case3_canonical_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (j : MvPolynomial (Fin m) F) (hdegj : j.totalDegree ≤ d) (rho : ℝ)
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F))
    (hLb : ∀ i q, PCP.HarshaSudan.IsHeavyList (π.block i q) d (rho ^ 2) (Lb i q))
    (Agrees : InnerSample F m r₂ p a₂ → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Agrees t ∧
        CurveConsistent V₂ ρ circuit π R j t ∧
        ¬ (∀ i, ρ.pullback i j ∈ Lb i (question R i))) ≤ rho ^ 2 := by
  classical
  by_cases hheavy : ∀ i, ρ.pullback i j ∈ Lb i (question R i)
  · exact eventProb_le_of_empty _ (sq_nonneg rho) fun t ht => ht.2.2.2 hheavy
  · obtain ⟨i, hnotmem⟩ := not_forall.mp hheavy
    have hagree := agreementFraction_le_of_notMem_heavyList (hLb i (question R i))
      ((ρ.totalDegree_pullback_le i j).trans hdegj) hnotmem
    refine (Probability.eventProb_mono ?_).trans
      (case3_le V₂ ρ question circuit π R j i rho hagree (fun _ => True))
    rintro t ⟨hAcc, -, hcons, -⟩
    exact ⟨hAcc, hcons, curveCoord_injOn hforced ⟨t.t₁, t.t₁_nonForced⟩, trivial⟩

/-- **Case 4 in canonical form.**  If `f^{(j)}` *does* satisfy `𝒞` the canonical event is empty;
otherwise `case4_le` applies verbatim. -/
theorem case4_canonical_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] {e₂ : ℝ}
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) (hV₂ : V₂.Spec d e₂) (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (j : MvPolynomial (Fin m) F) (hdegj : j.totalDegree ≤ d)
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (Agrees : InnerSample F m r₂ p a₂ → Prop) (Heavy : Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Agrees t ∧
        CurveConsistent V₂ ρ circuit π R j t ∧ Heavy ∧
        ¬ V₂.Satisfies (circuit R) j) ≤ e₂ := by
  classical
  by_cases hsat : V₂.Satisfies (circuit R) j
  · exact eventProb_le_of_empty _ he₂ fun t ht => ht.2.2.2.2 hsat
  · refine (Probability.eventProb_mono ?_).trans
      (case4_le V₂ hV₂ ρ question circuit π R j hdegj hsat (fun _ => True))
    rintro t ⟨hAcc, -, hcons, -, -⟩
    exact ⟨hAcc, hcons, curveCoord_injOn hforced ⟨t.t₁, t.t₁_nonForced⟩, trivial⟩

/-- **Case 5 in canonical form.**  `case5_le` already ignores everything but acceptance and the
two conditions naming the case. -/
theorem case5_canonical_le [Fintype F] [DecidableEq F] [Nonempty F]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (rho eR : ℝ) (hrho : 0 < rho) (heR : 0 ≤ eR) (Heavy Sat : Prop)
    (hinvert : Heavy → Sat → (rho ^ 2 / 2) ^ p ≤ eR)
    (Agrees Consistent : InnerSample F m r₂ p a₂ → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Agrees t ∧ Consistent t ∧
        Heavy ∧ Sat) ≤ eR * (2 / rho ^ 2) ^ p := by
  classical
  refine (Probability.eventProb_mono ?_).trans
    ((case5_le V₂ ρ question circuit π R rho eR hrho heR Heavy Sat hinvert
      (fun _ => True)).trans_eq (mul_comm _ _))
  rintro t ⟨hAcc, -, -, hH, hS⟩
  exact ⟨hAcc, hH, hS, trivial⟩

/-- **The five-case bound of §B.2's soundness analysis, for a fixed outer random string `R`.**

"*Fix a random string `R` … summing up over all cases*": the five estimates, matched to the
canonical shapes above and combined by `eventProb_le_of_fiveCases_canonical` with the multiplier
`|L| ≤ 4/ρ` of `heavyList_card_le_four_div`.

`eR` is the paper's `e_R` — the decoded prover's acceptance probability on `R` — entering through
`hinvert`, which is case 5's "inverting this probability" (`PCP/HarshaSudan/ERRATA.md` E215: the lower bound is
`(ρ²/2)^p`).  Nothing here is assumed about `eR` beyond nonnegativity and that inversion. -/
theorem composedAcceptanceProb_perR_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂) (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p)
    (rho : ℝ) (hrho : 0 < rho)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (Lpt : RandTape r → Finset (MvPolynomial (Fin m) F))
    (hLpt : ∀ R, PCP.HarshaSudan.IsHeavyList (π.point R) d (rho / 2) (Lpt R))
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho / 2) ^ 2)
    (hldt : ∀ R, Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) (Lpt R)) ≤ rho)
    (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F))
    (hLb : ∀ i q, PCP.HarshaSudan.IsHeavyList (π.block i q) d (rho ^ 2) (Lb i q))
    (eR : RandTape r → ℝ) (heR : ∀ R, 0 ≤ eR R)
    (hinvert : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈ Lb i (question R i)) → V₂.Satisfies (circuit R) j →
      (rho ^ 2 / 2) ^ p ≤ eR R)
    (kd qk : ℝ)
    (hkd : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ kd / qk)
    (hkdnn : 0 ≤ kd / qk) (R : RandTape r) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R)) ≤
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + eR R * (2 / rho ^ 2) ^ p) := by
  classical
  have hpowpos : (0 : ℝ) ≤ (2 / rho ^ 2) ^ p :=
    pow_nonneg (div_nonneg (by norm_num) (sq_nonneg rho)) p
  refine eventProb_le_of_fiveCases_canonical
    (fun t : InnerSample F m r₂ p a₂ => composedAccept V₂ ρ question circuit π (t.toComposed R))
    (Lpt R)
    (fun j t => π.point R (t.toComposed R).ldtPoint =
      MvPolynomial.eval ((t.toComposed R).ldtPoint) j)
    (fun j t => CurveConsistent V₂ ρ circuit π R j t)
    (fun j _t => ∀ i, ρ.pullback i j ∈ Lb i (question R i))
    (fun j _t => V₂.Satisfies (circuit R) j)
    rho (kd / qk) (rho ^ 2) e₂ (eR R * (2 / rho ^ 2) ^ p) (4 / rho)
    (case1_le V₂ ρ question circuit π R (Lpt R) rho (hldt R))
    (fun j hj => (case2_canonical_le V₂ ρ question circuit π R j t₀ hforced (hgdeg R)
      ((hLpt R j).1 hj).1).trans hkd)
    (fun j hj => case3_canonical_le V₂ ρ question circuit π R j ((hLpt R j).1 hj).1 rho
      hforced Lb hLb _)
    (fun j hj => case4_canonical_le V₂ hV₂ he₂ ρ question circuit π R j ((hLpt R j).1 hj).1
      hforced _ _)
    (fun j _hj => case5_canonical_le V₂ ρ question circuit π R rho (eR R) hrho (heR R) _ _
      (hinvert R j) _ _)
    ?_
    (heavyList_card_le_four_div (π.point R) rho (Lpt R) (hLpt R) hrho hβ)
  have := mul_nonneg (heR R) hpowpos
  nlinarith [sq_nonneg rho, hkdnn, he₂]

/-- **"Taking expectations over all `R`"** (§B.2's soundness analysis), with the five-case bound of
`composedAcceptanceProb_perR_le` supplying the per-`R` estimate.

This is the whole soundness analysis for an *abstract* `e_R`; `composedAcceptanceProb_le` below
instantiates `e_R` at the decoded prover's acceptance probability. -/
theorem composedAcceptanceProb_le_of_decoder [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂) (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p)
    (rho : ℝ) (hrho : 0 < rho)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (Lpt : RandTape r → Finset (MvPolynomial (Fin m) F))
    (hLpt : ∀ R, PCP.HarshaSudan.IsHeavyList (π.point R) d (rho / 2) (Lpt R))
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho / 2) ^ 2)
    (hldt : ∀ R, Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) (Lpt R)) ≤ rho)
    (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F))
    (hLb : ∀ i q, PCP.HarshaSudan.IsHeavyList (π.block i q) d (rho ^ 2) (Lb i q))
    (eR : RandTape r → ℝ) (heR : ∀ R, 0 ≤ eR R)
    (hinvert : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈ Lb i (question R i)) → V₂.Satisfies (circuit R) j →
      (rho ^ 2 / 2) ^ p ≤ eR R)
    (kd qk : ℝ)
    (hkd : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ kd / qk)
    (hkdnn : 0 ≤ kd / qk) (e : ℝ) (hmean : Probability.avg eR ≤ e) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + e * (2 / rho ^ 2) ^ p) :=
  composedAcceptanceProb_le_of_perRandomString V₂ ρ question circuit π rho kd qk e₂ e eR
    (composedAcceptanceProb_perR_le V₂ hV₂ he₂ ρ question circuit π rho hrho t₀ hforced
      hgdeg Lpt hLpt hβ hldt Lb hLb eR heR hinvert kd qk hkd hkdnn)
    hmean
    (mul_nonneg (div_nonneg (by norm_num) hrho.le)
      (pow_nonneg (div_nonneg (by norm_num) (sq_nonneg rho)) p))

/-! ## The "*if `lᵢ > 0`*" clause of the decoded provers

A block oracle need not have any degree-`d` polynomial of agreement `ρ²`, so its heavy list can
be empty and a hypothesis `∀ i q, (Lb i q).Nonempty` would be false in general.  The
paper accounts for this — "*If `lᵢ > 0`, `πᵢ` picks a random `j`*" — and the remedy
is the paper's own: the decoded prover draws from the *padded* family, which falls back on a
default answer where the heavy list is empty.

The padding does not affect the analysis.  It is used in exactly two places: in
`decodedProver_avg_le`, which needs a nonempty list to draw from, and in case 5's inversion,
which applies only under `∀ i, ρ.pullback i j ∈ Lb i (question R i)`; that hypothesis shows every
list involved is nonempty, so there the padded list is the heavy list itself. -/

/-- The padded family of the decoded provers: the heavy list where it is nonempty, `{0}` elsewhere.
-/
def padList (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F)) :
    Fin p → Q → Finset (MvPolynomial (Fin m) F) :=
  fun i q => if (Lb i q).Nonempty then Lb i q else {0}

theorem padList_nonempty (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F)) (i : Fin p) (q : Q) :
    (padList Lb i q).Nonempty := by
  unfold padList
  split
  · assumption
  · exact ⟨0, Finset.mem_singleton_self 0⟩

theorem padList_eq_of_nonempty {Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F)} {i : Fin p}
    {q : Q} (h : (Lb i q).Nonempty) : padList Lb i q = Lb i q := by
  unfold padList
  simp [h]

theorem mem_padList {Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F)} {i : Fin p} {q : Q}
    {P : MvPolynomial (Fin m) F} (hP : P ∈ Lb i q) : P ∈ padList Lb i q := by
  rw [padList_eq_of_nonempty ⟨P, hP⟩]
  exact hP

/-- **The five-case bound of §B.2's soundness analysis.**

"*Summing up over all cases and taking expectations over all `R` we find that the expected
acceptance probability of the verifier `V` is bounded by
`ρ + (4/ρ)(kd/(|F|−k) + ρ² + e₂ + e(2/ρ²)^p)`*", where `e` is the acceptance probability of `V₁`
on the provers decoded from `π'₁, …, π'_p` by the `ρ²`-heavy-list rule.

The five cases are: the low-degree test accepting off the heavy list (`ρ`, from Theorem 17); the
curve disagreeing with `f^{(j)}` (`kd/(|F|−k)`); some block oracle unexplained (`ρ²`); `V₂`
accepting although `f^{(j)}` does not satisfy `𝒞` (`e₂`); and all checks passing, which inverts
to `(2/ρ²)^p · e_R`.

**The two inputs about `V₁`.**  `houter` is `V₁`'s soundness ("`V₁` is the verifier that places
NP in `MIP[p, r, a, e]`"), quantified over all outer prover strategies, so `e` cannot be taken to
`0` unless `V₁` rejects every strategy with probability one.  `harith` links `V₂`'s
`Satisfies` predicate to the outer verdict: `𝒞` is `V₁`'s decision predicate, arithmetized
(step 1 of the composed verifier, "generate questions `q₁, …, q_p` and circuit `𝒞` … according to
the verifier `V₁`"), so "`f^{(j)}` satisfies `𝒞`" must mean that `V₁` accepts the answers decoded
from `f^{(j)}`.  That is a property of `V₁`'s arithmetization, as documented at
`invert_of_heavy_and_sat`.

**The proof.**  The five probability estimates are `case1_le` (Theorem 17's low-degree test),
`case2_le` (the curve root count, with its change of variables), `case3_le` (an unexplained block
oracle), `case4_le` (`V₂`'s own soundness) and `case5_le` together with `decodedProver_accept_ge`
(the "inverting this probability" step, `PCP/HarshaSudan/ERRATA.md` E215: `(ρ²/2)^p`, not `(ρ²)^p`).
They are combined as follows:

* `composedAcceptanceProb_eq_avg` conditions on `R` (the paper's "fix a random string `R`");
* `fiveCases_cover` is the case split, `eventProb_le_of_fiveCases` the union bound over the heavy
  list, and `eventProb_le_of_fiveCases_canonical` the two together;
* `heavyList_card_le_four_div` supplies the multiplier `|L| ≤ 4/ρ`;
* `composedAcceptanceProb_perR_le` matches the five estimates to those canonical shapes and is
  the per-`R` bound;
* `composedAcceptanceProb_le_of_perRandomString` averages it over `R`, replacing `e_R` by its
  mean;
* `composedAcceptanceProb_le_of_decoder` is the two composed, and this theorem applies it with
  `e_R` the acceptance probability of the provers decoded from `padList Lb`, using
  `invert_of_heavy_and_sat` for case 5.

`decodedProver_avg_le` (module `PCP.HarshaSudan.Inner.DecodedProver`) supplies the last step: the
decoded prover's acceptance probability `e_R` averages over `R` to at most `V₁`'s soundness error
`e`. That is a Fubini swap together with the observation that the decoder must be indexed by
prover and question — `i ↦ (i, question R i)` is then injective, and marginalizing along it
collapses the global choice function to the `p` answers actually read. -/
theorem composedAcceptanceProb_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] [Fintype Q] [DecidableEq Q]
    {A : Type*} (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂)
    (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ)
    (houter : ∀ σ : Fin p → Q → A,
      Probability.eventProb
        (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e)
    (π : ComposedProvers F Q m r a₂ p) (rho : ℝ) (hrho : 0 < rho)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (Lpt : RandTape r → Finset (MvPolynomial (Fin m) F))
    (hLpt : ∀ R, PCP.HarshaSudan.IsHeavyList (π.point R) d (rho / 2) (Lpt R))
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho / 2) ^ 2)
    (hldt : ∀ R, Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) (Lpt R)) ≤ rho)
    (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F))
    (hLb : ∀ i q, PCP.HarshaSudan.IsHeavyList (π.block i q) d (rho ^ 2) (Lb i q))
    (hβb : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho ^ 2) ^ 2)
    (decode : Fin p → MvPolynomial (Fin m) F → A)
    (harith : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈ Lb i (question R i)) → V₂.Satisfies (circuit R) j →
      outerAccept R (fun i => decode i (ρ.pullback i j)) = true)
    (kd qk : ℝ)
    (hkd : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ kd / qk)
    (hkdnn : 0 ≤ kd / qk) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + e * (2 / rho ^ 2) ^ p) :=
  composedAcceptanceProb_le_of_decoder V₂ hV₂ he₂ ρ question circuit π rho hrho t₀ hforced
    hgdeg Lpt hLpt hβ hldt Lb hLb
    (fun R => Probability.eventProb
      (fun c : (i : Fin p) → {x // x ∈ padList Lb i (question R i)} =>
        outerAccept R (fun i => decode i (c i)) = true))
    (fun _R => Probability.eventProb_nonneg _)
    (fun R j hheavy hsat => invert_of_heavy_and_sat
      (fun i => padList Lb i (question R i)) decode (outerAccept R) ρ j rho hrho
      (fun i => by
        rw [padList_eq_of_nonempty ⟨_, hheavy i⟩]
        exact PCP.HarshaSudan.heavyList_card_le (π.block i (question R i)) (rho ^ 2)
          (Lb i (question R i)) (hLb i (question R i)) (pow_pos hrho 2) hβb)
      (fun i => mem_padList (hheavy i)) (harith R j hheavy hsat))
    kd qk hkd hkdnn e
    (decodedProver_avg_le (padList Lb) (padList_nonempty Lb) decode question outerAccept e houter)

/-- **Lemma 31's closing bound**, `(13 + 4·2^p)·ρ` at `ρ = e^{1/(2p+2)}`, for `0 < e`.

`composedAcceptanceProb_le` at `ρ = e^{1/(2p+2)}`, composed with `aroraSudan_case_sum`, under the
additional hypotheses `kd/qk ≤ ρ²` (`hcurve`) and `e₂ ≤ ρ²` (`hinner`).  The arithmetic includes
the factor `4/ρ` the paper drops in front of the last summand (`PCP/HarshaSudan/ERRATA.md` E213).
The other hypotheses are those of `composedAcceptanceProb_le`: `hV₂` (Arora–Safra's Theorem 3.5
verifier), `houter` (`V₁`'s soundness), `hldt` (Theorem 17's low-degree test) and `harith` (`V₁`'s
arithmetization), with the heavy lists and field-size conditions at this `ρ`. -/
theorem composedAcceptanceProb_le_closing [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] [Fintype Q] [DecidableEq Q]
    {A : Type*} (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂)
    (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ) (he : 0 < e)
    (houter : ∀ σ : Fin p → Q → A,
      Probability.eventProb
        (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e)
    (π : ComposedProvers F Q m r a₂ p)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (Lpt : RandTape r → Finset (MvPolynomial (Fin m) F))
    (hLpt : ∀ R, PCP.HarshaSudan.IsHeavyList (π.point R) d
      (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) (Lpt R))
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤
      (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) ^ 2)
    (hldt : ∀ R, Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) (Lpt R)) ≤
        e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)))
    (Lb : Fin p → Q → Finset (MvPolynomial (Fin m) F))
    (hLb : ∀ i q, PCP.HarshaSudan.IsHeavyList (π.block i q) d
      ((e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) (Lb i q))
    (hβb : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤
      ((e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) ^ 2)
    (decode : Fin p → MvPolynomial (Fin m) F → A)
    (harith : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈ Lb i (question R i)) → V₂.Satisfies (circuit R) j →
      outerAccept R (fun i => decode i (ρ.pullback i j)) = true)
    (kd qk : ℝ)
    (hkd : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ kd / qk)
    (hkdnn : 0 ≤ kd / qk)
    (hcurve : kd / qk ≤ (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2)
    (hinner : e₂ ≤ (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      (13 + 4 * 2 ^ p) * e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) :=
  (composedAcceptanceProb_le (A := A) V₂ hV₂ he₂ ρ question circuit outerAccept e houter π
    (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) (Real.rpow_pos_of_pos he _) t₀ hforced hgdeg
    Lpt hLpt hβ hldt Lb hLb hβb decode harith kd qk hkd hkdnn).trans
    (aroraSudan_case_sum p e kd qk e₂ he hcurve hinner)

end Assembly

end

end AroraSudan
end
end PCP.HarshaSudan
