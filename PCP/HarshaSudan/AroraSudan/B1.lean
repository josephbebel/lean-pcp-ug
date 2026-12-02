import PCP.HarshaSudan.AroraSudan.B2

/-!
# Arora–Sudan §B.1: the reconstruction procedure, in the form §B.2 uses

Arora–Sudan (*Improved low degree testing and its applications*), §B.1, describes the
*reconstruction procedure* — the verifier that reads one value of `f`, one curve polynomial and
one line polynomial, and reconstructs the values of a heavy polynomial at `k` prescribed points —
and proves its correctness (Lemma 40). It is the inner verifier of Lemma 5 of Harsha–Sudan,
*Small PCPs with low query complexity* (ECCC TR00-061).

The module `PCP.HarshaSudan.AroraSudan.Lemma31` proves the four mathematical ingredients:

* `Certificate.planePointCertificate` / `exists_planePointCertificate` — the plane–point
  list-decoder certificate (Harsha–Sudan Theorem 11 and the Johnson bound);
* `avg_curve_le`, `avg_interpolatingCurve_le`, `aroraSudan_curveAverage_le` — `E_C[Y_C] ≤ 2δ + k/q`,
  the one probabilistic step of §B.1;
* `aroraSudan_case_sum` — the closing arithmetic of §B.2's soundness analysis;
* `exists_lemma31_schedule` — the `(m, d, F)` parameter schedule of Lemma 31.

This file states §B.1's conclusion in the form used by §B.2's soundness analysis
(module `PCP.HarshaSudan.AroraSudan.B2`).

## What §B.2 needs from §B.1

`composedAcceptanceProb_le` takes, among its hypotheses, three that §B.1 provides:

* `Lpt` with `hLpt : ∀ R, IsHeavyList (π.point R) d (rho/2) (Lpt R)` and
  `hldt : ∀ R, eventProb (outsideListAccepts (π.point R) (π.planes R) (Lpt R)) ≤ rho` — the
  heavy list of the point oracle `π_f(R, ·)` together with Theorem 17's off-list bound;
* `Lb` with `hLb : ∀ i q, IsHeavyList (π.block i q) d (rho²) (Lb i q)` — the heavy lists of the
  `p` block oracles `π'ᵢ(qᵢ, ·)`, from which §B.2's soundness analysis decodes the outer provers;
* the degree bound `hgdeg` on the curve answers.

`exists_aroraSudan_reconstruction` below provides the first two groups: the lists are the
canonical `heavyPolynomialFinset`s (`pointHeavyList`, `blockHeavyList`), the `IsHeavyList` specs
are `heavyPolynomialFinset_isHeavyList`, and `hldt` is Harsha–Sudan Theorem 11
(`PCP.HarshaSudan.exists_planePointLowDegreeTest`) applied at each outer random string.

## Two points where the hypotheses need care

**(1) The curve degree bound holds only on curves that occur.**  A degree hypothesis of the form

```
htdeg : ∀ (c : Fin m → MvPolynomial (Fin 1) F) (j : MvPolynomial (Fin m) F),
          j.totalDegree ≤ d → (MvPolynomial.bind₁ c j).totalDegree ≤ D
```

quantified over all coordinate families `c` is false for every `D` when `m ≥ 1`, `d ≥ 1`:
take `j = X 0` and `c 0 = X 0 ^ (D+1)`, so that `bind₁ c j = c 0` has total degree `D + 1`
(`not_forall_bind₁_totalDegree_le`).  The true statement is `bind₁_curveOf_totalDegree_le`: on the
curves that occur in the verifier — `curveOf forced t w`, the degree-`k` interpolating curve
through the `k = a₂ + p` forced points — a degree-`d` polynomial restricts to degree `d·k`, which
is the paper's `kd` (§B.1: "*the restriction of a degree `d` polynomial to this curve is a
univariate polynomial of degree `kd`*").  `case2_le` uses it directly, from
`hjdeg : j.totalDegree ≤ d`, with `D = d * (a₂ + p)`.  The remaining degree hypothesis `hgdeg` — a
constraint on the prover's answer format (`π_curves` "*responds with a degree `kd` univariate
polynomial*") — is imposed only at curves of this form, and `honestCurves_totalDegree_le` below
checks that the honest prover meets it.

**(2) Heavy lists can be empty.**  A block oracle need not have any degree-`d` polynomial of
agreement `ρ²`, and then its heavy list is empty, so a hypothesis `∀ i q, (Lb i q).Nonempty` would
be false in general.  The paper accounts for this ("*If `lᵢ > 0`, `πᵢ` picks a random `j`*"),
and the remedy is the paper's own: decode from a padded list, which falls back to `{0}` when the
heavy list is empty.  Case 5's inversion only applies at random strings where the heavy lists
are nonempty (its hypothesis is `∀ i, ρ.pullback i j ∈ Lb i (question R i)`), so the padding does
not affect it.  `composedAcceptanceProb_le` does that padding itself (`padList`, in module
`PCP.HarshaSudan.AroraSudan.B2`); `aroraSudan_reconstruction_composedAcceptanceProb_le` below
reaches the same conclusion through `composedAcceptanceProb_le_of_decoder` with
`paddedBlockHeavyList`.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

section Reconstruction

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {Q : Type*} {m d r p a₂ : ℕ}

/-! ## The two heavy lists of §B.2's soundness analysis

§B.2's soundness analysis fixes the outer random string `R` and introduces two families of heavy
lists: the polynomials of agreement `ρ/2` with the point oracle `f = π_f(R, ·)`, and, for each
prover `i` and question `qᵢ`, the polynomials of agreement `ρ²` with the block oracle
`fᵢ = π'ᵢ(qᵢ, ·)`.  Both are the canonical `heavyPolynomialFinset`, so their `IsHeavyList`
specifications are free. -/

/-- **The soundness analysis's `f^{(1)}, …, f^{(l)}`** — the degree-`d` polynomials of agreement
`ρ/2` with the point oracle `π_f(R, ·)`. -/
def pointHeavyList (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ) :
    RandTape r → Finset (MvPolynomial (Fin m) F) :=
  fun R => PCP.HarshaSudan.heavyPolynomialFinset (π.point R) d (rho / 2)

/-- **The soundness analysis's `fᵢ^{(1)}, …, fᵢ^{(lᵢ)}`** — the degree-`d` polynomials of agreement
`ρ²` with the block oracle `π'ᵢ(qᵢ, ·)`. -/
def blockHeavyList (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ) :
    Fin p → Q → Finset (MvPolynomial (Fin m) F) :=
  fun i q => PCP.HarshaSudan.heavyPolynomialFinset (π.block i q) d (rho ^ 2)

omit [DecidableEq F] in
theorem pointHeavyList_isHeavyList (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ)
    (R : RandTape r) :
    PCP.HarshaSudan.IsHeavyList (π.point R) d (rho / 2) (pointHeavyList π d rho R) :=
  PCP.HarshaSudan.heavyPolynomialFinset_isHeavyList _ _ _

omit [DecidableEq F] in
theorem blockHeavyList_isHeavyList (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ)
    (i : Fin p) (q : Q) :
    PCP.HarshaSudan.IsHeavyList (π.block i q) d (rho ^ 2) (blockHeavyList π d rho i q) :=
  PCP.HarshaSudan.heavyPolynomialFinset_isHeavyList _ _ _

omit [DecidableEq F] in
/-- **The "*If `lᵢ > 0`*" clause of the decoded provers.**  The decoded prover has to answer every
question, so where the heavy list `blockHeavyList π d rho i q` is empty this list is `{0}`; otherwise
it is the heavy list.  Case 5 of the soundness analysis only inverts at random strings where the
heavy lists are nonempty, so the padding does not affect the analysis — see
`aroraSudan_reconstruction_composedAcceptanceProb_le`. -/
def paddedBlockHeavyList (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ) :
    Fin p → Q → Finset (MvPolynomial (Fin m) F) :=
  fun i q =>
    if (blockHeavyList π d rho i q).Nonempty then blockHeavyList π d rho i q else {0}

omit [DecidableEq F] in
theorem paddedBlockHeavyList_nonempty (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ)
    (i : Fin p) (q : Q) : (paddedBlockHeavyList π d rho i q).Nonempty := by
  unfold paddedBlockHeavyList
  split
  · assumption
  · exact ⟨0, Finset.mem_singleton_self 0⟩

omit [DecidableEq F] in
theorem paddedBlockHeavyList_eq_of_nonempty (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ)
    (i : Fin p) (q : Q) (h : (blockHeavyList π d rho i q).Nonempty) :
    paddedBlockHeavyList π d rho i q = blockHeavyList π d rho i q := by
  unfold paddedBlockHeavyList
  simp [h]

omit [DecidableEq F] in
theorem mem_paddedBlockHeavyList (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ)
    {i : Fin p} {q : Q} {P : MvPolynomial (Fin m) F} (hP : P ∈ blockHeavyList π d rho i q) :
    P ∈ paddedBlockHeavyList π d rho i q := by
  rw [paddedBlockHeavyList_eq_of_nonempty π d rho i q ⟨P, hP⟩]
  exact hP

/-- The padded list still obeys Proposition 4's bound `l ≤ 2/ρ²`: on a nonempty heavy list it *is*
the heavy list, and the fallback is a singleton. -/
theorem paddedBlockHeavyList_card_le (π : ComposedProvers F Q m r a₂ p) (d : ℕ) (rho : ℝ)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hβb : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho ^ 2) ^ 2)
    (i : Fin p) (q : Q) :
    ((paddedBlockHeavyList π d rho i q).card : ℝ) ≤ 2 / rho ^ 2 := by
  unfold paddedBlockHeavyList
  split
  · exact PCP.HarshaSudan.heavyList_card_le (d := d) (π.block i q) (rho ^ 2) _
      (blockHeavyList_isHeavyList π d rho i q) (pow_pos hrho 2) hβb
  · have h1 : ((({0} : Finset (MvPolynomial (Fin m) F)).card : ℕ) : ℝ) = 1 := by simp
    rw [h1]
    rw [le_div_iff₀ (pow_pos hrho 2)]
    nlinarith [sq_nonneg rho, hrho.le]

/-! ## The low-degree test's off-list bound, per outer random string

The first case of §B.2's soundness analysis is Theorem 17 applied to the point oracle at the fixed
outer random string.  In the plane–point model used here that is Harsha–Sudan Theorem 11,
`exists_planePointLowDegreeTest`, whose hypotheses are the field-size conditions below. -/

/-- **Theorem 17's off-list bound (`hldt`) for the canonical point heavy list.**  At each outer
random string `R`, the event `outsideListAccepts` for `f = π_f(R, ·)`, the plane oracle
`π_planes(R, ·)` and the list `pointHeavyList π d rho R` has probability at most `rho`, provided
`0 < rho ≤ 1`, `0 < d`, the plane oracles answer with degree-`d` polynomials, and the three
field-size conditions hold.

`h11` is Theorem 11's statement, exactly as `Certificate.planePointCertificate` takes it and as
`Certificate.exists_planePointCertificate` supplies it. -/
theorem pointHeavyList_outsideListAccepts_le (c₀ c₁ : ℕ)
    (h11 : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 → 0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
        ((PCP.HarshaSudan.degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PCP.HarshaSudan.PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PCP.HarshaSudan.PlanesOracleDegreeLE fp d → PCP.HarshaSudan.IsHeavyList f d (δ / 2) L →
          Probability.eventProb (PCP.HarshaSudan.outsideListAccepts f fp L) ≤ δ)
    (π : ComposedProvers F Q m r a₂ p) (rho : ℝ)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hd : 0 < d)
    (hfield : (c₀ : ℝ) * d * ((m : ℝ) / rho) ^ c₁ ≤ (Fintype.card F : ℝ))
    (hmean : (4 : ℝ) * (d + 1) ≤ (rho / 2) * (Fintype.card F : ℝ))
    (hunion : ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-((rho / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log ((rho / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1)
    (hplanes : ∀ R : RandTape r, PCP.HarshaSudan.PlanesOracleDegreeLE (π.planes R) d)
    (R : RandTape r) :
    Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) (pointHeavyList π d rho R)) ≤ rho :=
  h11 F m d rho hrho hrho1 hd hfield hmean hunion (π.point R) (π.planes R)
    (pointHeavyList π d rho R) (hplanes R) (pointHeavyList_isHeavyList π d rho R)

end Reconstruction

/-! ## The reconstruction theorem

This is §B.1's conclusion in the shape §B.2 uses. -/

/-- **Lemma 40 (§B.1), in the form the composition uses.**

There are constants `c₀, c₁ > 0` such that, for every family of composed provers whose plane
oracle answers with degree-`d` polynomials (`0 < d`), and every `0 < ρ ≤ 1` for which the field
satisfies the three size conditions of Theorem 17 and `4d/|F| ≤ ρ⁴`, there are heavy lists

* `Lpt R` for the point oracle `π_f(R, ·)` at agreement `ρ/2`, off which the low-degree test
  accepts with probability at most `ρ` — the bound the first case of §B.2's soundness analysis
  needs;
* `Lb i q` for each block oracle `π'ᵢ(q, ·)` at agreement `ρ²`, from which the soundness analysis
  decodes the outer provers; together with the padded family `Lb'` of the "*if `lᵢ > 0`*" clause,
  which is nonempty everywhere, agrees with `Lb` wherever `Lb` is nonempty, and still obeys
  Proposition 4's `l ≤ 2/ρ²`.

`c₀, c₁` are Theorem 17's constants, here supplied by Harsha–Sudan Theorem 11 through
`Certificate.exists_planePointCertificate`.

The degree bound `hgdeg` of `composedAcceptanceProb_le` is not part of this statement: it is a
constraint on the prover's answer format (`π_curves` "*responds with a degree `kd` univariate
polynomial*"), not an output of §B.1. -/
theorem exists_aroraSudan_reconstruction.{u} :
    ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (Q : Type u) (m d r p a₂ : ℕ)
        (π : ComposedProvers F Q m r a₂ p) (rho : ℝ),
        0 < rho → rho ≤ 1 → 0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / rho) ^ c₁ ≤ (Fintype.card F : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (rho / 2) * (Fintype.card F : ℝ) →
        ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) *
            Real.exp (-((rho / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
              (Real.log ((rho / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1 →
        4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho ^ 2) ^ 2 →
        (∀ R : RandTape r, PCP.HarshaSudan.PlanesOracleDegreeLE (π.planes R) d) →
        ∃ (Lpt : RandTape r → Finset (MvPolynomial (Fin m) F))
          (Lb Lb' : Fin p → Q → Finset (MvPolynomial (Fin m) F)),
          (∀ R, PCP.HarshaSudan.IsHeavyList (π.point R) d (rho / 2) (Lpt R)) ∧
          (∀ R, Probability.eventProb
            (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) (Lpt R)) ≤ rho) ∧
          (∀ i q, PCP.HarshaSudan.IsHeavyList (π.block i q) d (rho ^ 2) (Lb i q)) ∧
          (∀ i q, (Lb' i q).Nonempty) ∧
          (∀ i q, (Lb i q).Nonempty → Lb' i q = Lb i q) ∧
          (∀ i q, ((Lb' i q).card : ℝ) ≤ 2 / rho ^ 2) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, h11⟩ := Certificate.exists_planePointCertificate
  refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
  intro F _ _ _ Q m d r p a₂ π rho hrho hrho1 hd hfield hmean hunion hβb hplanes
  exact ⟨pointHeavyList π d rho, blockHeavyList π d rho, paddedBlockHeavyList π d rho,
    pointHeavyList_isHeavyList π d rho,
    pointHeavyList_outsideListAccepts_le c₀ c₁ h11 π rho hrho hrho1 hd hfield hmean hunion
      hplanes,
    blockHeavyList_isHeavyList π d rho,
    paddedBlockHeavyList_nonempty π d rho,
    fun i q h => paddedBlockHeavyList_eq_of_nonempty π d rho i q h,
    paddedBlockHeavyList_card_le π d rho hrho hrho1 hβb⟩

/-! ## The curve degree bound `kd`

"*the restriction of a degree `d` polynomial to this curve is a univariate polynomial of degree
`kd`*" (§B.1).  See point (1) of the module docstring.  `curveOf_totalDegree_le`,
`bind₁_curveOf_totalDegree_le` and `not_forall_bind₁_totalDegree_le` are in module
`PCP.HarshaSudan.AroraSudan.CurveReparam`, beside `curveOf` itself, so that `case2_le` can
prove the degree bound rather than assume it. -/

/-! ## Non-vacuity: the degree hypothesis is satisfiable

The only degree hypothesis §B.2 takes is `hgdeg`, the prover's answer format.  It is
*satisfiable*, and the honest prover satisfies it: on the query `C` answer with `f` restricted to
`C`, i.e. `bind₁ C f`.  So `composedAcceptanceProb_le` is not vacuous for the reason
`not_forall_bind₁_totalDegree_le` records. -/

section NonVacuity

variable {F : Type} [Field F] {Q : Type*} {m d p a₂ r : ℕ}

/-- **The honest curve oracle.**  Answer the query `C` with the restriction of the fixed
degree-`d` polynomial `j₀` to `C`. -/
def honestCurves (j₀ : MvPolynomial (Fin m) F) :
    RandTape r → (Fin m → MvPolynomial (Fin 1) F) → MvPolynomial (Fin 1) F :=
  fun _ c => MvPolynomial.bind₁ c j₀

/-- **`hgdeg` holds for the honest prover.**  On a curve that occurs — degree `k` through the
`k = a₂ + p` forced points — the honest answer has degree at most `kd`, which is exactly the
bound `case2_le` uses.  Contrast `not_forall_bind₁_totalDegree_le`: over all coordinate
families no such bound exists. -/
theorem honestCurves_totalDegree_le (j₀ : MvPolynomial (Fin m) F) (hj₀ : j₀.totalDegree ≤ d)
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
    (t : NonForcedParam F (a₂ + p)) (w : Fin m → F) :
    (honestCurves (r := r) j₀ R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p) :=
  bind₁_curveOf_totalDegree_le forced t w hforced j₀ hj₀

/-- The same, exhibited on an actual `ComposedProvers`: whatever the other three oracles are,
there is a prover family meeting `composedAcceptanceProb_le`'s `hgdeg`. -/
theorem exists_composedProvers_hgdeg
    (block : Fin p → Q → (Fin m → F) → F) (point : RandTape r → (Fin m → F) → F)
    (planes : RandTape r → PCP.HarshaSudan.PlanesOracle F m)
    (j₀ : MvPolynomial (Fin m) F) (hj₀ : j₀.totalDegree ≤ d)
    (hforced : Function.Injective (forcedCoord F (a₂ + p))) :
    ∃ π : ComposedProvers F Q m r a₂ p,
      π.block = block ∧ π.point = point ∧ π.planes = planes ∧
      ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
        (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
        (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p) :=
  ⟨⟨block, point, planes, honestCurves j₀⟩, rfl, rfl, rfl,
    honestCurves_totalDegree_le j₀ hj₀ hforced⟩

end NonVacuity

/-! ## Plugging §B.1 into §B.2 -/

section PlugIn

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Nonempty F]
  {Stmt Q : Type*} {m d p a₂ r r₂ : ℕ}

/-- **§B.1 plugged into §B.2, with padded heavy lists.**

The bound `composedAcceptanceProb ≤ ρ + (4/ρ)·(kd/qk + ρ² + e₂ + e·(2/ρ²)^p)` of
`composedAcceptanceProb_le`, obtained from `composedAcceptanceProb_le_of_decoder` with the heavy
lists `pointHeavyList` and `blockHeavyList`.  The decoded prover of the soundness analysis draws
from `paddedBlockHeavyList`, so no nonemptiness assumption on the heavy lists is needed (point (2)
of the module docstring).  `composedAcceptanceProb_le` pads internally as well; this theorem
reaches the same bound through the decoder form.

The hypotheses are those of `composedAcceptanceProb_le` without `hLpt`, `hldt` and `hLb`
(supplied here), with `hldt` replaced by Harsha–Sudan Theorem 11 (`h11`) and the field-size
conditions Theorem 17 needs.  `hV₂`, `houter` and `harith` are the hypotheses on the inner
verifier `V₂`, the outer verifier `V₁` and `V₁`'s arithmetization, as in §B.2. -/
theorem aroraSudan_reconstruction_composedAcceptanceProb_le
    [Nonempty (NonForcedParam F (a₂ + p))] [Fintype Q] [DecidableEq Q] {A : Type*}
    (c₀ c₁ : ℕ)
    (h11 : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 → 0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
        ((PCP.HarshaSudan.degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PCP.HarshaSudan.PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PCP.HarshaSudan.PlanesOracleDegreeLE fp d → PCP.HarshaSudan.IsHeavyList f d (δ / 2) L →
          Probability.eventProb (PCP.HarshaSudan.outsideListAccepts f fp L) ≤ δ)
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂) (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ)
    (houter : ∀ σ : Fin p → Q → A,
      Probability.eventProb
        (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e)
    (π : ComposedProvers F Q m r a₂ p) (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hd : 0 < d)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (hfield : (c₀ : ℝ) * d * ((m : ℝ) / rho) ^ c₁ ≤ (Fintype.card F : ℝ))
    (hmean : (4 : ℝ) * (d + 1) ≤ (rho / 2) * (Fintype.card F : ℝ))
    (hunion : ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-((rho / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log ((rho / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1)
    (hplanes : ∀ R : RandTape r, PCP.HarshaSudan.PlanesOracleDegreeLE (π.planes R) d)
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho / 2) ^ 2)
    (hβb : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho ^ 2) ^ 2)
    (decode : Fin p → MvPolynomial (Fin m) F → A)
    (harith : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈ blockHeavyList π d rho i (question R i)) →
      V₂.Satisfies (circuit R) j →
      outerAccept R (fun i => decode i (ρ.pullback i j)) = true)
    (kd qk : ℝ)
    (hkd : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ kd / qk)
    (hkdnn : 0 ≤ kd / qk) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + e * (2 / rho ^ 2) ^ p) := by
  classical
  refine composedAcceptanceProb_le_of_decoder V₂ hV₂ he₂ ρ question circuit π rho hrho t₀
    hforced hgdeg (pointHeavyList π d rho) (pointHeavyList_isHeavyList π d rho) hβ
    (pointHeavyList_outsideListAccepts_le c₀ c₁ h11 π rho hrho hrho1 hd hfield hmean hunion
      hplanes)
    (blockHeavyList π d rho) (blockHeavyList_isHeavyList π d rho)
    (fun R => Probability.eventProb
      (fun c : (i : Fin p) → {x // x ∈ paddedBlockHeavyList π d rho i (question R i)} =>
        outerAccept R (fun i => decode i (c i)) = true))
    (fun _R => Probability.eventProb_nonneg _)
    (fun R j hheavy hsat => invert_of_heavy_and_sat
      (fun i => paddedBlockHeavyList π d rho i (question R i)) decode (outerAccept R) ρ j rho hrho
      (fun i => paddedBlockHeavyList_card_le π d rho hrho hrho1 hβb i (question R i))
      (fun i => mem_paddedBlockHeavyList π d rho (hheavy i)) (harith R j hheavy hsat))
    kd qk hkd hkdnn e ?_
  exact decodedProver_avg_le (paddedBlockHeavyList π d rho)
    (paddedBlockHeavyList_nonempty π d rho) decode question outerAccept e houter

end PlugIn

/-! ## `composedAcceptanceProb_le` with the heavy lists of this file -/

section PlugInTest

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Nonempty F]
  {Stmt Q : Type*} {m d p a₂ r r₂ : ℕ}

/-- `composedAcceptanceProb_le` applied with `pointHeavyList` and `blockHeavyList`: its arguments
`Lpt`, `hLpt`, `hldt`, `Lb` and `hLb` are supplied by the definitions and lemmas of this file, the
data `exists_aroraSudan_reconstruction` returns, with `hldt` obtained from Theorem 11
(`hschedule`) by `pointHeavyList_outsideListAccepts_le`.  The remaining hypotheses are §B.2's own —
`hV₂`, `houter`, `harith`, `hgdeg`, `hkd` — and `hgdeg` is satisfiable
(`honestCurves_totalDegree_le`). -/
theorem plugin_composedAcceptanceProb_le
    [Nonempty (NonForcedParam F (a₂ + p))] [Fintype Q] [DecidableEq Q] {A : Type*}
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂) (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ)
    (houter : ∀ σ : Fin p → Q → A,
      Probability.eventProb
        (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e)
    (π : ComposedProvers F Q m r a₂ p) (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hd : 0 < d)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    -- The answer format: on a curve that occurs, `π_curves` responds with a degree-`kd`
    -- univariate polynomial.  Satisfiable — see `exists_composedProvers_hgdeg` above.
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (hplanes : ∀ R : RandTape r, PCP.HarshaSudan.PlanesOracleDegreeLE (π.planes R) d)
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho / 2) ^ 2)
    (hβb : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho ^ 2) ^ 2)
    (decode : Fin p → MvPolynomial (Fin m) F → A)
    (kd qk : ℝ)
    (hkd : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ kd / qk)
    (hkdnn : 0 ≤ kd / qk)
    -- Theorem 11 with constants `c₀, c₁` (`hschedule`), then the three field-size conditions
    -- Theorem 17 needs, at `δ = rho`
    (c₀ c₁ : ℕ)
    (hschedule : ∀ (F' : Type) [Field F'] [Fintype F'] [DecidableEq F'] (m' d' : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 → 0 < d' →
      (c₀ : ℝ) * d' * ((m' : ℝ) / δ) ^ c₁ ≤ (Fintype.card F' : ℝ) →
      (4 : ℝ) * (d' + 1) ≤ (δ / 2) * (Fintype.card F' : ℝ) →
      ((PCP.HarshaSudan.degreeLEPolynomialFinset F' m' d').card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F' : ℝ) ^ m') *
            (Real.log ((δ / 2) * (Fintype.card F' : ℝ) / 2) - 1)) < 1 →
      ∀ (f : (Fin m' → F') → F') (fp : PCP.HarshaSudan.PlanesOracle F' m')
        (L : Finset (MvPolynomial (Fin m') F')),
        PCP.HarshaSudan.PlanesOracleDegreeLE fp d' → PCP.HarshaSudan.IsHeavyList f d' (δ / 2) L →
        Probability.eventProb (PCP.HarshaSudan.outsideListAccepts f fp L) ≤ δ)
    (hfield : (c₀ : ℝ) * d * ((m : ℝ) / rho) ^ c₁ ≤ (Fintype.card F : ℝ))
    (hmean : (4 : ℝ) * (d + 1) ≤ (rho / 2) * (Fintype.card F : ℝ))
    (hunion : ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-((rho / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log ((rho / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1)
    (harith : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈ blockHeavyList π d rho i (question R i)) →
      V₂.Satisfies (circuit R) j →
      outerAccept R (fun i => decode i (ρ.pullback i j)) = true) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + e * (2 / rho ^ 2) ^ p) :=
  composedAcceptanceProb_le (A := A) V₂ hV₂ he₂ ρ question circuit outerAccept e houter π rho hrho
    t₀ hforced hgdeg (pointHeavyList π d rho) (pointHeavyList_isHeavyList π d rho) hβ
    (pointHeavyList_outsideListAccepts_le c₀ c₁ hschedule π rho hrho hrho1 hd hfield hmean hunion
      hplanes)
    (blockHeavyList π d rho) (blockHeavyList_isHeavyList π d rho) hβb decode harith
    kd qk hkd hkdnn

end PlugInTest

end

end AroraSudan
end
end PCP.HarshaSudan
