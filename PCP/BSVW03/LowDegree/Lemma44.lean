import PCP.BSVW03.LowDegree.Correction
import PCP.BSVW03.LowDegree.PlaneBivariate

/-!
# BSVW Lemma 4.4 — one round of correction

This file proves **Lemma 4.4** of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03)

(§4.4) from three results proved in other files of this component:

* **item 1** — Markov's inequality, `card_lowRate_ge_of_avg_le`
  (`PCP.BSVW03.LowDegree.OneRoundCorrection`), composed with the Fubini decomposition
  `subRejectionProb_eq_avg_directionRejectionRate` (`PCP.BSVW03.LowDegree.Correction`);
* **item 2** — `tableDistance_correctedTable_le_of_subset` (`PCP.BSVW03.LowDegree.Correction`);
* **item 3** — `subRejectionProb_correctedTable_le_collision` (`PCP.BSVW03.LowDegree.Correction`)
  followed by the bivariate testing bound `eventProb_originDisagreement_le`
  (`PCP.BSVW03.LowDegree.PlaneBivariate`).

## How the statement below differs from BSVW's printed Lemma 4.4

Every deviation is listed in the docstring of `exists_oneRoundCorrection` with its reason; several
follow App. A.3 of Guruswami, Lin, Ren, Sun, Wu (GLRSW), *Almost Optimal Time Lower Bound for
Approximating Parameterized Clique, CSP, and More, under ETH* (ECCC TR24-075), which writes out a
proof of this lemma.  In brief: the universal constant is instantiated at `c = 2^40`; item 2 carries
`2δ/(1-γ)` (errata **E27**) with the `4δ` corollary `exists_oneRoundCorrection_four_mul` under
`γ ≤ 1/2`; the degree threshold is `5·d ≤ |𝔽|` rather than `3·d ≤ |𝔽|`; `δ' ≤ 2^{-20}` rather than
`δ' ≤ 1/60`; and the paper's conventions that lines are canonically parametrized and that `f_𝕃` is
the closest-polynomial oracle are explicit hypotheses.
-/

namespace PCP.BSVW03
section

open DHK
open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] {direction : Y → (Fin m → F)}

/-! ### Remark: the two ways of saying "`g` is the maximum-agreement oracle `f_𝕃`"

`IsMaxAgreementOracle` (in `PCP.BSVW03.LowDegree.OneRoundCorrection`) phrases the paper's `f_𝕃`
(§4) by *counting* agreements on a line; `IsClosestPolynomialOracle` (in
`PCP.BSVW03.LowDegree.PlaneBivariate`) phrases it by *minimizing the disagreement probability* on
a line.  Over a fixed line these are the same condition, since the two fibers of the agreement
predicate partition `𝔽`. -/

omit [Fintype Y] [Nonempty Y] in
/-- `IsMaxAgreementOracle` implies `IsClosestPolynomialOracle`: maximizing the agreement count on
each line is the same as minimizing the disagreement probability on each line. -/
theorem isClosestPolynomialOracle_of_isMaxAgreementOracle (L : LineSystem direction) {d : ℕ}
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (h : IsMaxAgreementOracle L d f g) :
    IsClosestPolynomialOracle L g f d := by
  classical
  intro ℓ p hp
  have hcount := h.2 ℓ p hp
  have key : ∀ q : Polynomial F,
      eventProb (fun t : F => q.eval t ≠ f (L.point ℓ t)) =
        1 - eventProb (fun t : F => q.eval t = f (L.point ℓ t)) :=
    fun q => eventProb_not_eq_one_sub _
  have hle : eventProb (fun t : F => p.eval t = f (L.point ℓ t)) ≤
      eventProb (fun t : F => (g ℓ).eval t = f (L.point ℓ t)) := by
    rw [eventProb_eq_filter_card_div, eventProb_eq_filter_card_div,
      Finset.filter_congr_decidable, Finset.filter_congr_decidable]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (by convert hcount using 3)
  rw [key (g ℓ), key p]
  linarith

/-! ### Transporting a subtype filter to a `Finset` filter -/

/-- Filtering the subtype `{y // y ∈ T}` by a predicate on `Y` counts the same elements as
filtering `T` itself. -/
theorem card_filter_subtype_val {Y : Type*} (T : Finset Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun z : {y : Y // y ∈ T} => P z.1)).card = (T.filter P).card := by
  classical
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact Finset.mem_filter.mpr ⟨z.2, hz⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

/-! ### Item 1: the good directions are a `1 - γ` fraction of `T` -/

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- **Lemma 4.4, item 1** (§4.4).

If the test over `T` rejects with probability at most `γδ'`, then at least a `1 - γ` fraction of
the directions in `T` have per-direction rejection rate at most `δ'`.  This is
`card_lowRate_ge_of_avg_le` (Markov) run on the subtype `{y // y ∈ T}`, whose average rate is the
test's rejection probability by `subRejectionProb_eq_avg_directionRejectionRate`. -/
theorem card_goodDirections_ge (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) {T : Finset Y} (hT : T.Nonempty) {γ δ' : ℝ} (hδ' : 0 < δ')
    (hrej : ldTestRejectionProbOn L T f g ≤ γ * δ') :
    (1 - γ) * (T.card : ℝ) ≤
      ((T.filter (fun y => directionRejectionRate L f g y ≤ δ')).card : ℝ) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hT
  have : Nonempty {y : Y // y ∈ T} := ⟨⟨y₀, hy₀⟩⟩
  have havg : Probability.avg (fun z : {y : Y // y ∈ T} => directionRejectionRate L f g z.1) ≤ γ * δ' := by
    rw [← subRejectionProb_eq_avg_directionRejectionRate L f g (Subtype.val),
      subRejectionProb_subtype_val]
    exact hrej
  have hmain := card_lowRate_ge_of_avg_le
    (fun z : {y : Y // y ∈ T} => directionRejectionRate L f g z.1)
    (fun _ => eventProb_nonneg _) hδ' havg
  rw [Fintype.card_coe] at hmain
  have htrans : ((Finset.univ.filter (fun z : {y : Y // y ∈ T} =>
      directionRejectionRate L f g z.1 ≤ δ')).card : ℝ) =
      ((T.filter (fun y => directionRejectionRate L f g y ≤ δ')).card : ℝ) := by
    exact_mod_cast card_filter_subtype_val T (fun y => directionRejectionRate L f g y ≤ δ')
  exact hmain.trans (le_of_eq htrans)

/-! ### Size estimates for the bivariate testing step -/

/-- The arithmetic behind `hcardT` of `eventProb_originDisagreement_le`: from `|Y| ≤ 2|T|`,
`|T'| ≥ (1-γ)|T|` and `γ ≤ 1/2` one gets `|Y| ≤ 4|T'|`. -/
theorem card_le_four_mul_of_le_two_mul {cy tc tc' γ : ℝ} (hγ : γ ≤ 1 / 2) (htc : 0 ≤ tc)
    (h2 : cy ≤ 2 * tc) (h1 : (1 - γ) * tc ≤ tc') : cy ≤ 4 * tc' := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - γ) htc]

/-- `T` is nonempty as soon as `|Y| ≤ 2|T|` and `Y` is nonempty. -/
theorem nonempty_of_card_le_two_mul {T : Finset Y}
    (hcard : (Fintype.card Y : ℝ) ≤ 2 * (T.card : ℝ)) : T.Nonempty := by
  refine nonempty_of_card_le_four_mul (T := T) ?_
  have : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### Item 3: the corrected table passes the test over `T'` -/

/-- **Lemma 4.4, item 3** (§4.4), in rejection form and with the constant `c = 2^40`
made explicit.

`subRejectionProb_correctedTable_le_collision` reduces the corrected table's rejection probability
to the two-direction origin-collision probability (the paper's "we notice that …"), and
`eventProb_originDisagreement_le` bounds that collision probability. -/
theorem ldTestRejectionProbOn_correctedTable_le
    (L : LineSystem direction) (hL : IsCanonicalLineSystem L) (g : L.Line → Polynomial F)
    (f : (Fin m → F) → F) {d : ℕ} (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hd : 5 * d ≤ Fintype.card F) (hclosest : IsClosestPolynomialOracle L g f d)
    {lambda δ' : ℝ} (hbias : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (T' : Finset Y) [Nonempty {y : Y // y ∈ T'}]
    (hdir : ∀ w ∈ T', direction w ≠ 0)
    (hcardT : (Fintype.card Y : ℝ) ≤ 4 * (T'.card : ℝ))
    (hgood : ∀ y ∈ T', directionRejectionRate L f g y ≤ δ')
    (hδ' : 0 < δ') (hδ'le : δ' ≤ 1 / 2 ^ 20) :
    ldTestRejectionProbOn L T'
        (correctedTable L g (Subtype.val : {y : Y // y ∈ T'} → Y)) g ≤
      2 ^ 40 * (lambda + 1 / (Fintype.card F : ℝ)) * δ' := by
  classical
  have hcol := subRejectionProb_correctedTable_le_collision
    (Z := {y : Y // y ∈ T'}) L g (Subtype.val)
  have hplane := eventProb_originDisagreement_le L hL g f hdeg hd hclosest hbias hlambda T'
    hdir hcardT hgood hδ' hδ'le
  simp only [subLineValue] at hcol
  rw [← subRejectionProb_subtype_val]
  have hchain := hcol.trans hplane
  have hring : (2 : ℝ) ^ 40 * δ' * (1 / (Fintype.card F : ℝ) + lambda) =
      2 ^ 40 * (lambda + 1 / (Fintype.card F : ℝ)) * δ' := by ring
  linarith [hchain, hring]

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4** (§4.4).

> There exists a universal constant `c > 0` such that the following holds.  Suppose `d ≤ |𝔽|/3`,
> `S` is a `λ`-biased subset of `𝔽^m`, and `T ⊆ S` s.t. `|T| ≥ |S|/2`.  If
> `Pr[LDTest_T^{f,f_𝕃} accepts] ≥ 1 - δ`, then for any `γ, δ' > 0` such that `γδ' = δ` and
> `δ' ≤ 1/60`, there exists `f' : 𝔽^m → 𝔽` and `T' ⊂ T` with the properties:
> 1. `|T'| ≥ (1-γ)|T|`;  2. `Δ(f', f) ≤ 2δ`;
> 3. `Pr[LDTest_{T'}^{f', f_𝕃} accepts] ≥ 1 - c(λ + 1/|𝔽|)·δ'`.

`f'` is the plurality of `f_𝕃(ℓ_{x,y})(x)` over the good directions `y ∈ T'` (`correctedTable`),
and `T'` is the paper's set of directions whose per-direction rejection rate is at most `δ'`.

## Differences from the printed statement, and why

1. **`c = 2^40` is instantiated.**  BSVW leave `c` existential; the bivariate testing bound
   `eventProb_originDisagreement_le` produces the explicit `2^40`, which is also the constant
   GLRSW print (App. A.3).  The `∃ c` shape is kept.
2. **Item 2 reads `2δ/(1-γ)`, not `2δ`** — this is errata **E27** (`ERRATA.md`).  `f'` is a
   plurality over `T'` while `δ` bounds only the `T`-average, so passing from `T` to `T'` costs
   the factor `|T|/|T'| ≤ 1/(1-γ)`.  Under `γ ≤ 1/2` this is at most `4δ`, which is exactly
   GLRSW's item 2 (App. A.3); see `exists_oneRoundCorrection_four_mul`.
3. **`5 * d ≤ |𝔽|` in place of `3 * d ≤ |𝔽|`.**  This comes from the Polishchuk–Spielman input
   used here (`exists_planeCommonPolynomial`, via
   `PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem`). The sharper `3·d` version is
   `exists_planeCommonPolynomial_of_three_mul` (in `PCP.BSVW03.LowDegree.PlaneBivariate`).
   BSVW "do not try to optimize constants" (§4.1).
4. **`δ' ≤ 1/2^20` in place of `δ' ≤ 1/60`.**  Required by `eventProb_originDisagreement_le`;
   GLRSW use the same `2^{-20}` (App. A.3).
5. **`S` is modelled as the whole index type `Y` of directions**, so the paper's `T ⊆ S`,
   `|T| ≥ |S|/2` becomes `(|Y| : ℝ) ≤ 2·|T|`.  This is the shape `eventProb_originDisagreement_le`
   uses, and `λ`-biasedness is a property of `direction : Y → 𝔽^m` in this development.
6. **`γ ≤ 1/2` is assumed.**  It is the range the paper itself uses (item 1 is only informative for
   `γ < 1`), and GLRSW assume it outright via `|T'| ≥ |T|/2`.  It is what turns `|Y| ≤ 2|T|` into
   the `|Y| ≤ 4|T'|` that item 3's core needs.

## Extra hypotheses on the *inputs*

These are properties of the given line system and oracle.

* `IsCanonicalLineSystem L` — the paper's own "we fix some canonical parameterization of each
  line" (§4): every point of a line names the same line.
* `IsClosestPolynomialOracle L g f d` together with `∀ ℓ, (g ℓ).natDegree ≤ d` — the *definition*
  of `f_𝕃` (§4).  It is needed: GLRSW's inequality (13)
  (App. A.3) fails without it, and the counterexample is recorded at
  `IsClosestPolynomialOracle`.  `isClosestPolynomialOracle_of_isMaxAgreementOracle` above shows it
  is implied by the `IsMaxAgreementOracle` phrasing.
* `∀ w : Y, direction w ≠ 0` — a direction `0` collapses the line `ℓ_{x,w}` to the point `x`;
  BSVW's `S` is a set of *directions of lines*, so this is a nondegeneracy convention.

Item 3 is stated for the *same* oracle `g = f_𝕃`, exactly as the paper writes it. -/
theorem exists_oneRoundCorrection :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y] (m d : ℕ) (lambda δ γ δ' : ℝ)
        (direction : Y → (Fin m → F)) (L : LineSystem direction)
        (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (T : Finset Y),
        IsCanonicalLineSystem L →
        (∀ ℓ, (g ℓ).natDegree ≤ d) →
        IsClosestPolynomialOracle L g f d →
        (∀ w : Y, direction w ≠ 0) →
        5 * d ≤ Fintype.card F →
        0 ≤ lambda →
        PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda →
        (Fintype.card Y : ℝ) ≤ 2 * (T.card : ℝ) →
        0 < γ → γ ≤ 1 / 2 → 0 < δ' → γ * δ' = δ → δ' ≤ 1 / 2 ^ 20 →
        ldTestRejectionProbOn L T f g ≤ δ →
        ∃ (f' : (Fin m → F) → F) (T' : Finset Y),
          T' ⊆ T ∧
          (1 - γ) * (T.card : ℝ) ≤ (T'.card : ℝ) ∧
          tableDistance f' f ≤ 2 * δ / (1 - γ) ∧
          ldTestRejectionProbOn L T' f' g ≤ c * (lambda + 1 / (Fintype.card F : ℝ)) * δ' := by
  classical
  refine ⟨2 ^ 40, by norm_num, ?_⟩
  intro F _ _ _ Y _ _ m d lambda δ γ δ' direction L f g T hL hdeg hclosest hdir hd hlambda hbias
    hcardY hγ hγhalf hδ' hδγ hδ'le hrej
  -- The good directions.
  set T' : Finset Y := T.filter (fun y => directionRejectionRate L f g y ≤ δ') with hT'def
  have hsub : T' ⊆ T := Finset.filter_subset _ _
  have hTne : T.Nonempty := nonempty_of_card_le_two_mul hcardY
  -- Item 1.
  have hitem1 : (1 - γ) * (T.card : ℝ) ≤ (T'.card : ℝ) :=
    card_goodDirections_ge L f g hTne hδ' (by rw [hδγ]; exact hrej)
  -- Sizes.
  have hcardT' : (Fintype.card Y : ℝ) ≤ 4 * (T'.card : ℝ) :=
    card_le_four_mul_of_le_two_mul hγhalf (Nat.cast_nonneg _) hcardY hitem1
  have : Nonempty {y : Y // y ∈ T'} := by
    obtain ⟨y₀, hy₀⟩ := nonempty_of_card_le_four_mul hcardT'
    exact ⟨⟨y₀, hy₀⟩⟩
  refine ⟨correctedTable L g (Subtype.val : {y : Y // y ∈ T'} → Y), T', hsub, hitem1, ?_, ?_⟩
  · -- Item 2, with the E27 constant.
    exact tableDistance_correctedTable_le_of_subset L f g hsub (by linarith) hitem1 hrej
  · -- Item 3.
    refine ldTestRejectionProbOn_correctedTable_le L hL g f hdeg hd hclosest hbias hlambda T'
      (fun w _ => hdir w) hcardT' ?_ hδ' hδ'le
    intro y hy
    rw [hT'def, Finset.mem_filter] at hy
    exact hy.2

/-- **Lemma 4.4 with GLRSW's item 2** (App. A.3): under `γ ≤ 1/2` the
constant `2δ/(1-γ)` of `exists_oneRoundCorrection` is at most `4δ`. -/
theorem exists_oneRoundCorrection_four_mul :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y] (m d : ℕ) (lambda δ γ δ' : ℝ)
        (direction : Y → (Fin m → F)) (L : LineSystem direction)
        (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (T : Finset Y),
        IsCanonicalLineSystem L →
        (∀ ℓ, (g ℓ).natDegree ≤ d) →
        IsClosestPolynomialOracle L g f d →
        (∀ w : Y, direction w ≠ 0) →
        5 * d ≤ Fintype.card F →
        0 ≤ lambda →
        PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda →
        (Fintype.card Y : ℝ) ≤ 2 * (T.card : ℝ) →
        0 < γ → γ ≤ 1 / 2 → 0 < δ' → γ * δ' = δ → δ' ≤ 1 / 2 ^ 20 →
        ldTestRejectionProbOn L T f g ≤ δ →
        ∃ (f' : (Fin m → F) → F) (T' : Finset Y),
          T' ⊆ T ∧
          (1 - γ) * (T.card : ℝ) ≤ (T'.card : ℝ) ∧
          tableDistance f' f ≤ 4 * δ ∧
          ldTestRejectionProbOn L T' f' g ≤ c * (lambda + 1 / (Fintype.card F : ℝ)) * δ' := by
  obtain ⟨c, hc, hmain⟩ := exists_oneRoundCorrection
  refine ⟨c, hc, ?_⟩
  intro F _ _ _ Y _ _ m d lambda δ γ δ' direction L f g T hL hdeg hclosest hdir hd hlambda hbias
    hcardY hγ hγhalf hδ' hδγ hδ'le hrej
  obtain ⟨f', T', hsub, h1, h2, h3⟩ := hmain F Y m d lambda δ γ δ' direction L f g T hL hdeg
    hclosest hdir hd hlambda hbias hcardY hγ hγhalf hδ' hδγ hδ'le hrej
  refine ⟨f', T', hsub, h1, ?_, h3⟩
  refine h2.trans ?_
  have hδnn : 0 ≤ δ := by
    have := ldTestRejectionProbOn_nonneg L T f g
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - γ)]
  nlinarith

end

end
end PCP.BSVW03
