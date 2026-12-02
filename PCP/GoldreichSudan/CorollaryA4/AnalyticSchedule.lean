import PCP.GoldreichSudan.CorollaryA4.Schedule
import PCP.HarshaSudan.AP.PrimeEvolution
import PCP.HarshaSudan.PlanePointTest

/-!
# The analytic quadratic schedule for Corollary A.4

This file supplies the parameter schedule of Goldreich--Sudan Corollary A.4, used by
`PCP.GoldreichSudan.corollary_A4` when it instantiates `lemma_A2` and `lemma_A3` (the
reduction of Lemma A.2 and the restricted-variety verifier of Lemma A.3).

The four analytic hypotheses of corrected `lemma_A3` are

```text
c0*d*(ambient/delta)^c1 <= q,
4*(d+1) <= (delta/2)*q,
|Poly(ambient,d)| * exp (-(delta/4)*q^ambient
  *(log ((delta/2)*q/2)-1)) < 1,
16*(d/q) <= delta^2,
```

together with `t <= q^(2*ambient)`, `r <= b`, and the exact selector condition
`t ∣ 2^clog₂(t*q)`.  The schedule establishes this list with
`N = max 2 n`, internal block count `mm = K*m`, `r = mm+9`, the concrete A.2 budget `b`,
`t = q^(mm+2)`, and the quadratic field `q = |H|^2` chosen by
`exists_corollaryA4QuadraticFieldSchedule`.

The proof proceeds in order: bound the A.2 maximum defining `b` by `A*|H|`; enlarge the
large-input floor so `|H|` dominates `A` times every fixed analytic coefficient; apply that
single domination separately to the field, mean, Johnson, and coefficient-carrier estimates;
then use the exact power-of-two cardinality to split the selector uniformly.  The polynomial
carrier remains intact until `PCP.HarshaSudan.polynomialCarrier_mul_qaryTail_lt_one` is applied.

The power-gap hypotheses of `PCP.HarshaSudan.routeMeanAndJohnson_of_powerGap`,
`routeTheorem11Field_of_powerGap`, and `routePolynomialCarrierConcentration_of_powerGap` are
tailored to the higher-degree outer field in Harsha--Sudan Lemma 4: they require
`L^(scale+9+c1) <= q`.  They are therefore stronger than, and do not fit, the present quadratic
extension `q=|H|^2` with the A.2 budget linear in `|H|`.  The proof below uses their common
final step `polynomialCarrier_mul_qaryTail_lt_one` and proves the sharper quadratic
domination directly.  It does not use `PCP.HarshaSudan.lemma4`.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

/-- The support-size headroom used by the AP′ constraint circuit when
`psiDeg ≤ cpsi`. -/
def corollaryA4SupportHeadroom (cpsi : ℕ) : ℕ :=
  (cpsi + 1) ^ 7 * (7 * (2 * cpsi + 2) + 4) + 1

/-- The maximum of the A.2 bundle-degree and AP′ circuit-support headrooms. -/
def corollaryA4Headroom (mm cpsi : ℕ) : ℕ :=
  max ((cpsi + 1) * (mm + 2)) (corollaryA4SupportHeadroom cpsi)

/-- The seven-variable AP′ constraint support fits the circuit arm of the Corollary A.4
headroom. -/
theorem apPrimeCircuitSupport_le_corollaryA4Headroom
    {H F : Type*} [Field H] [Fintype H] [Field F]
    {mm cpsi : ℕ} (ι : H →+* F) (I : PCP.HarshaSudan.APPrimeInstance H (mm + 1))
    (hpsi : I.psiDeg ≤ cpsi) :
    (PCP.HarshaSudan.apPrimePsiHat ι I).support.card *
          (7 * (2 * I.psiDeg + 2) + 4) + 1 ≤
        corollaryA4Headroom mm cpsi := by
  classical
  let psiHat := PCP.HarshaSudan.apPrimePsiHat ι I
  let emb : {d // d ∈ psiHat.support} ↪ (Fin 7 → Fin (I.psiDeg + 1)) :=
    ⟨fun d i => ⟨d.1 i, by
        have hdi : d.1 i ≤ psiHat.totalDegree :=
          (MvPolynomial.monomial_le_degreeOf i d.2).trans
            (MvPolynomial.degreeOf_le_totalDegree psiHat i)
        have hdeg : psiHat.totalDegree ≤ I.psiDeg := by
          exact PCP.HarshaSudan.totalDegree_apPrimePsiHat_le ι I
        omega⟩,
      by
        intro a b hab
        apply Subtype.ext
        ext i
        exact congrArg (fun z => (z i).val) hab⟩
  have hsupp : psiHat.support.card ≤ (I.psiDeg + 1) ^ 7 := by
    calc
      psiHat.support.card = Fintype.card {d // d ∈ psiHat.support} := by simp
      _ ≤ Fintype.card (Fin 7 → Fin (I.psiDeg + 1)) :=
        Fintype.card_le_of_injective emb emb.injective
      _ = (I.psiDeg + 1) ^ 7 := by simp
  have hsuppC : psiHat.support.card ≤ (cpsi + 1) ^ 7 :=
    hsupp.trans (Nat.pow_le_pow_left (by omega) 7)
  have hfactor :
      7 * (2 * I.psiDeg + 2) + 4 ≤ 7 * (2 * cpsi + 2) + 4 := by
    omega
  have hspsi : psiHat.support.card * (7 * (2 * I.psiDeg + 2) + 4) + 1 ≤
      corollaryA4SupportHeadroom cpsi := by
    dsimp [corollaryA4SupportHeadroom]
    exact Nat.add_le_add_right (Nat.mul_le_mul hsuppC hfactor) 1
  exact hspsi.trans (Nat.le_max_right _ _)

/-- A linear coefficient dominating all three terms in the exact A.2 maximum defining `b`.
The factor `30` simultaneously pays for the four field copies, ten exponent copies, and sixteen
constant gates in `gapPCSCircuitSizeBound`. -/
def corollaryA4BudgetCoefficient (mm headroom : ℕ) : ℕ :=
  (mm + 4) * (headroom + 30) + 5

/-- Every positive binary extension exponent is at most the cardinality `2^e` of its field. -/
theorem exponent_le_two_pow (e : ℕ) : e ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ]
      have hone : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      omega

/-- The concrete A.2 budget produced by the quadratic schedule is linear in the inner-field
cardinality.  This is the budget estimate used by every A.3 analytic premise below. -/
theorem quadraticScheduleBudget_le_mul
    (mm headroom e h b : ℕ)
    (hh : 1 ≤ h) (heh : e ≤ h)
    (hb : b = max (headroom * h + (mm + 3))
      (max (PCP.HarshaSudan.gapPCSQueryCount (mm + 2) h)
        ((mm + 4) * (headroom + 4 * h + 10 * e + 16) + 5))) :
    b ≤ corollaryA4BudgetCoefficient mm headroom * h := by
  rw [hb, max_le_iff, max_le_iff]
  have hhead : headroom ≤ headroom * h := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left headroom hh
  have hmm : mm + 3 ≤ (mm + 3) * h := by
    simpa using Nat.mul_le_mul_left (mm + 3) hh
  have hmm11 : mm + 11 ≤ (mm + 11) * h := by
    simpa using Nat.mul_le_mul_left (mm + 11) hh
  have h16 : 16 ≤ 16 * h := by omega
  have h5 : 5 ≤ 5 * h := by omega
  have hin :
      headroom + 4 * h + 10 * e + 16 ≤ (headroom + 30) * h := by
    rw [show (headroom + 30) * h =
      headroom * h + 4 * h + 10 * h + 16 * h by ring]
    omega
  constructor
  · calc
      headroom * h + (mm + 3) ≤ headroom * h + (mm + 3) * h :=
        Nat.add_le_add_left hmm _
      _ = (headroom + mm + 3) * h := by ring
      _ ≤ corollaryA4BudgetCoefficient mm headroom * h := by
        apply Nat.mul_le_mul_right
        dsimp [corollaryA4BudgetCoefficient]
        nlinarith
  constructor
  · simp only [PCP.HarshaSudan.gapPCSQueryCount]
    calc
      mm + 2 + 2 + 6 + (mm + 2) * h + 1 =
          (mm + 11) + (mm + 2) * h := by ring
      _ ≤ (mm + 11) * h + (mm + 2) * h :=
        Nat.add_le_add_right hmm11 _
      _ = (2 * mm + 13) * h := by ring
      _ ≤ corollaryA4BudgetCoefficient mm headroom * h := by
        apply Nat.mul_le_mul_right
        dsimp [corollaryA4BudgetCoefficient]
        nlinarith
  · calc
      (mm + 4) * (headroom + 4 * h + 10 * e + 16) + 5 ≤
          (mm + 4) * ((headroom + 30) * h) + 5 * h :=
        Nat.add_le_add (Nat.mul_le_mul_left (mm + 4) hin) h5
      _ = corollaryA4BudgetCoefficient mm headroom * h := by
        dsimp [corollaryA4BudgetCoefficient]
        ring

/-- The largest real coefficient that the inner-field cardinality must dominate. Its six
entries are, in order, the A.3 field hypothesis, mean/box estimate, Johnson estimate,
q-ary logarithmic scale, curve/variety term, and reciprocal `5 / μ` term. -/
def corollaryA4AnalyticCoefficient
    (A r ambient c₀ c₁ : ℕ) (δ μ : ℝ) : ℝ :=
  max ((c₀ : ℝ) * A * ((ambient : ℝ) / δ) ^ c₁)
    (max (8 * (A + 1) / δ)
      (max (16 * A / δ ^ 2)
        (max (16 * Real.exp 2 / δ ^ 2)
          (max (40 * r * A / (δ * μ)) (5 / μ)))))

/-- The additional inner-field coefficient required by A.2's direct polynomial-identity
threshold.  The two arms respectively dominate `psiDeg * D` and `D + |H|` after using
`psiDeg ≤ headroom` and `D ≤ A * |H|`. -/
def corollaryA4UniformCoefficient (headroom A : ℕ) (τ : ℝ) : ℝ :=
  ((max (headroom * A) (A + 1) : ℕ) : ℝ) / τ

/-- The natural large-input floor used to invoke the quadratic field schedule.  The first arm
supplies A.2 degree headroom; the strict successor in the second arm supplies strict carrier and
soundness inequalities after taking a positive `mm`-th root. -/
def corollaryA4AnalyticFloor
    (mm headroom A r ambient c₀ c₁ : ℕ) (δ τ μ : ℝ) : ℕ :=
  max (2 * headroom)
    (max (Nat.ceil (corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ) + 1)
      (Nat.ceil (corollaryA4UniformCoefficient headroom A τ) + 1))

/-- The fixed denominator scale `s = 2*(c₁+5)` in the capped dimension
`clog₂(C*N) / (s * clog₂ clog₂(C*N))` used by Corollary A.4. -/
def corollaryA4RouteScale (c₁ : ℕ) : ℕ :=
  2 * (c₁ + 5)

set_option maxHeartbeats 800000 in
/-- For fixed paper constants, the complete A.2/A.3 cardinality floor grows polynomially in
the internal block dimension `mm`.  This lets the capped dimension choice (as in Harsha--Sudan
Proposition 23) reserve enough inner-field cardinality for every analytic premise. -/
theorem exists_corollaryA4AnalyticFloor_polynomial_bound
    (cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) (hμ : 0 < μ) :
    ∃ B : ℕ, 0 < B ∧ ∀ mm : ℕ,
      corollaryA4AnalyticFloor mm (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ τ μ ≤
        B * (mm + 2) ^ (c₁ + 3) := by
  let g : ℕ := cpsi + 1 + corollaryA4SupportHeadroom cpsi
  let a : ℕ := 2 * (g + 15) + 5
  let R : ℝ :=
    (c₀ : ℝ) * a * (2 / δ) ^ c₁ +
      8 * (a + 1) / δ + 16 * a / δ ^ 2 +
      16 * Real.exp 2 / δ ^ 2 + 40 * (5 * a) / (δ * μ) + 5 / μ +
      ((g * a + (a + 1) : ℕ) : ℝ) / τ
  let B : ℕ := Nat.ceil R + 2 * g + 2
  refine ⟨B, by dsimp [B]; omega, ?_⟩
  intro mm
  let x : ℕ := mm + 2
  let D : ℕ := c₁ + 3
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hxpos : (0 : ℝ) < x := by positivity
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hheadroom : corollaryA4Headroom mm cpsi ≤ g * x := by
    rw [corollaryA4Headroom, max_le_iff]
    constructor
    · apply Nat.mul_le_mul_right
      dsimp [g]
      omega
    · calc
        corollaryA4SupportHeadroom cpsi ≤ corollaryA4SupportHeadroom cpsi * x := by
          simpa only [mul_one] using Nat.mul_le_mul_left
            (corollaryA4SupportHeadroom cpsi) (show 1 ≤ x by omega)
        _ ≤ g * x := by
          apply Nat.mul_le_mul_right
          dsimp [g]
          omega
  have hmm4 : mm + 4 ≤ 2 * x := by dsimp [x]; omega
  have hhead30 : corollaryA4Headroom mm cpsi + 30 ≤ (g + 15) * x := by
    have h30 : 30 ≤ 15 * x := by omega
    calc
      corollaryA4Headroom mm cpsi + 30 ≤ g * x + 15 * x :=
        Nat.add_le_add hheadroom h30
      _ = (g + 15) * x := by ring
  have hx2one : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x (by omega)
  have hA :
      corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) ≤ a * x ^ 2 := by
    dsimp [corollaryA4BudgetCoefficient, a]
    calc
      (mm + 4) * (corollaryA4Headroom mm cpsi + 30) + 5 ≤
          (2 * x) * ((g + 15) * x) + 5 * x ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul hmm4 hhead30)
          (by simpa using Nat.mul_le_mul_left 5 hx2one)
      _ = (2 * (g + 15) + 5) * x ^ 2 := by ring
  have hr : mm + 9 ≤ 5 * x := by dsimp [x]; omega
  have hambient : mm + 3 ≤ 2 * x := by dsimp [x]; omega
  have hpowTwo : (x : ℝ) ^ 2 ≤ (x : ℝ) ^ D := by
    apply pow_le_pow_right₀ hxone
    dsimp [D]
    omega
  have hpowThree : (x : ℝ) ^ 3 ≤ (x : ℝ) ^ D := by
    apply pow_le_pow_right₀ hxone
    dsimp [D]
    omega
  let u : ℕ := g * a + (a + 1)
  have hpowTwoNat : x ^ 2 ≤ x ^ D := by
    apply Nat.pow_le_pow_right (by omega)
    dsimp [D]
    omega
  have hpowThreeNat : x ^ 3 ≤ x ^ D := by
    apply Nat.pow_le_pow_right (by omega)
    dsimp [D]
    omega
  have hUniformNat :
      max (corollaryA4Headroom mm cpsi *
          corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
        (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) + 1) ≤
          u * x ^ D := by
    rw [max_le_iff]
    constructor
    · calc
        corollaryA4Headroom mm cpsi *
            corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) ≤
            (g * x) * (a * x ^ 2) := Nat.mul_le_mul hheadroom hA
        _ = (g * a) * x ^ 3 := by ring
        _ ≤ (g * a) * x ^ D := Nat.mul_le_mul_left _ hpowThreeNat
        _ ≤ u * x ^ D := by
          apply Nat.mul_le_mul_right
          dsimp [u]
          omega
    · calc
        corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) + 1 ≤
            a * x ^ 2 + x ^ 2 := Nat.add_le_add hA hx2one
        _ = (a + 1) * x ^ 2 := by ring
        _ ≤ (a + 1) * x ^ D := Nat.mul_le_mul_left _ hpowTwoNat
        _ ≤ u * x ^ D := by
          apply Nat.mul_le_mul_right
          dsimp [u]
          omega
  have hUniform :
      corollaryA4UniformCoefficient (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi)) τ ≤
        (u : ℝ) / τ * (x : ℝ) ^ D := by
    have hUniformCast :
        ((max (corollaryA4Headroom mm cpsi *
            corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) + 1) : ℕ) : ℝ) ≤
            ((u * x ^ D : ℕ) : ℝ) := by exact_mod_cast hUniformNat
    dsimp [corollaryA4UniformCoefficient]
    calc
      _ ≤ ((u * x ^ D : ℕ) : ℝ) / τ :=
        div_le_div_of_nonneg_right hUniformCast hτ.le
      _ = (u : ℝ) / τ * (x : ℝ) ^ D := by push_cast; ring
  have hambientDiv : ((mm + 3 : ℕ) : ℝ) / δ ≤ (2 / δ) * x := by
    calc
      ((mm + 3 : ℕ) : ℝ) / δ ≤ (2 * (x : ℝ)) / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le
        exact_mod_cast hambient
      _ = (2 / δ) * x := by ring
  have hambientPow : (((mm + 3 : ℕ) : ℝ) / δ) ^ c₁ ≤
      (2 / δ) ^ c₁ * (x : ℝ) ^ c₁ := by
    calc
      (((mm + 3 : ℕ) : ℝ) / δ) ^ c₁ ≤ ((2 / δ) * x) ^ c₁ := by
        gcongr
      _ = (2 / δ) ^ c₁ * (x : ℝ) ^ c₁ := by rw [mul_pow]
  have hpowJoin : (x : ℝ) ^ 2 * (x : ℝ) ^ c₁ ≤ (x : ℝ) ^ D := by
    rw [← pow_add]
    apply pow_le_pow_right₀ hxone
    dsimp [D]
    omega
  have hcoeff :
      corollaryA4AnalyticCoefficient
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ μ ≤ R * (x : ℝ) ^ D := by
    have hAR :
        (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) : ℝ) ≤
          (a : ℝ) * (x : ℝ) ^ 2 := by exact_mod_cast hA
    have hrR : ((mm + 9 : ℕ) : ℝ) ≤ 5 * (x : ℝ) := by exact_mod_cast hr
    have hDnonneg : 0 ≤ (x : ℝ) ^ D := by positivity
    have hterm1 :
        (c₀ : ℝ) *
            corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) *
              (((mm + 3 : ℕ) : ℝ) / δ) ^ c₁ ≤
          ((c₀ : ℝ) * a * (2 / δ) ^ c₁) * (x : ℝ) ^ D := by
      calc
        _ ≤ (c₀ : ℝ) * ((a : ℝ) * (x : ℝ) ^ 2) *
            ((2 / δ) ^ c₁ * (x : ℝ) ^ c₁) := by gcongr
        _ = ((c₀ : ℝ) * a * (2 / δ) ^ c₁) *
            ((x : ℝ) ^ 2 * (x : ℝ) ^ c₁) := by ring
        _ ≤ ((c₀ : ℝ) * a * (2 / δ) ^ c₁) * (x : ℝ) ^ D := by
          gcongr
    have hterm2 :
        8 * ((corollaryA4BudgetCoefficient mm
            (corollaryA4Headroom mm cpsi) : ℝ) + 1) / δ ≤
          (8 * (a + 1) / δ) * (x : ℝ) ^ D := by
      have hAone :
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) : ℝ) + 1 ≤
            ((a : ℝ) + 1) * (x : ℝ) ^ 2 := by nlinarith [hAR, hx2one]
      have hscaled :
          8 * ((corollaryA4BudgetCoefficient mm
              (corollaryA4Headroom mm cpsi) : ℝ) + 1) / δ ≤
            (8 * ((a : ℝ) + 1) * (x : ℝ) ^ 2) / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le
        nlinarith
      calc
        _ ≤ (8 * ((a : ℝ) + 1) * (x : ℝ) ^ 2) / δ := hscaled
        _ = (8 * ((a : ℝ) + 1) / δ) * (x : ℝ) ^ 2 := by ring
        _ ≤ (8 * ((a : ℝ) + 1) / δ) * (x : ℝ) ^ D := by gcongr
    have hterm3 :
        16 * (corollaryA4BudgetCoefficient mm
            (corollaryA4Headroom mm cpsi) : ℝ) / δ ^ 2 ≤
          (16 * a / δ ^ 2) * (x : ℝ) ^ D := by
      have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
      have hscaled :
          16 * (corollaryA4BudgetCoefficient mm
              (corollaryA4Headroom mm cpsi) : ℝ) / δ ^ 2 ≤
            (16 * ((a : ℝ) * (x : ℝ) ^ 2)) / δ ^ 2 := by
        apply div_le_div_of_nonneg_right _ hδsq
        nlinarith
      calc
        _ ≤ (16 * ((a : ℝ) * (x : ℝ) ^ 2)) / δ ^ 2 := hscaled
        _ = (16 * (a : ℝ) / δ ^ 2) * (x : ℝ) ^ 2 := by ring
        _ ≤ (16 * (a : ℝ) / δ ^ 2) * (x : ℝ) ^ D := by gcongr
    have hterm4 : 16 * Real.exp 2 / δ ^ 2 ≤
        (16 * Real.exp 2 / δ ^ 2) * (x : ℝ) ^ D := by
      have honePow : (1 : ℝ) ≤ (x : ℝ) ^ D := by
        calc
          (1 : ℝ) ≤ x := hxone
          _ = (x : ℝ) ^ 1 := by rw [pow_one]
          _ ≤ (x : ℝ) ^ D := pow_le_pow_right₀ hxone (by omega)
      have hfactor : 0 ≤ 16 * Real.exp 2 / δ ^ 2 := by positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left honePow hfactor
    have hterm5 :
        40 * ((mm + 9 : ℕ) : ℝ) *
            corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) / (δ * μ) ≤
          (40 * (5 * a) / (δ * μ)) * (x : ℝ) ^ D := by
      have hden : 0 ≤ δ * μ := mul_nonneg hδ.le hμ.le
      have hnum :
          40 * ((mm + 9 : ℕ) : ℝ) *
              corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) ≤
            40 * (5 * (x : ℝ)) * ((a : ℝ) * (x : ℝ) ^ 2) := by
        nlinarith [hAR, hrR]
      calc
        _ ≤ (40 * (5 * (x : ℝ)) * ((a : ℝ) * (x : ℝ) ^ 2)) / (δ * μ) :=
          div_le_div_of_nonneg_right hnum hden
        _ = (40 * (5 * (a : ℝ)) / (δ * μ)) * (x : ℝ) ^ 3 := by ring
        _ ≤ (40 * (5 * (a : ℝ)) / (δ * μ)) * (x : ℝ) ^ D := by gcongr
    have hterm6 : 5 / μ ≤ (5 / μ) * (x : ℝ) ^ D := by
      have honePow : (1 : ℝ) ≤ (x : ℝ) ^ D := by
        calc
          (1 : ℝ) ≤ x := hxone
          _ = (x : ℝ) ^ 1 := by rw [pow_one]
          _ ≤ (x : ℝ) ^ D := pow_le_pow_right₀ hxone (by omega)
      have hfactor : 0 ≤ 5 / μ := by positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left honePow hfactor
    dsimp [corollaryA4AnalyticCoefficient]
    have hc1 : 0 ≤ (c₀ : ℝ) * a * (2 / δ) ^ c₁ := by positivity
    have hc2 : 0 ≤ 8 * (a + 1) / δ := by positivity
    have hc3 : 0 ≤ 16 * a / δ ^ 2 := by positivity
    have hc4 : 0 ≤ 16 * Real.exp 2 / δ ^ 2 := by positivity
    have hc5 : 0 ≤ 40 * (5 * a) / (δ * μ) := by positivity
    have hc6 : 0 ≤ 5 / μ := by positivity
    have hc7 : 0 ≤ ((g * a + (a + 1) : ℕ) : ℝ) / τ := by positivity
    have hR1 : (c₀ : ℝ) * a * (2 / δ) ^ c₁ ≤ R := by
      dsimp [R]
      linarith
    have hR2 : 8 * (a + 1) / δ ≤ R := by dsimp [R]; linarith
    have hR3 : 16 * a / δ ^ 2 ≤ R := by dsimp [R]; linarith
    have hR4 : 16 * Real.exp 2 / δ ^ 2 ≤ R := by dsimp [R]; linarith
    have hR5 : 40 * (5 * a) / (δ * μ) ≤ R := by dsimp [R]; linarith
    have hR6 : 5 / μ ≤ R := by dsimp [R]; linarith
    exact max_le
      (hterm1.trans (mul_le_mul_of_nonneg_right hR1 hDnonneg))
      (max_le
        (hterm2.trans (mul_le_mul_of_nonneg_right hR2 hDnonneg))
        (max_le
          (hterm3.trans (mul_le_mul_of_nonneg_right hR3 hDnonneg))
          (max_le
            (hterm4.trans (mul_le_mul_of_nonneg_right hR4 hDnonneg))
            (max_le
              (hterm5.trans (mul_le_mul_of_nonneg_right hR5 hDnonneg))
              (hterm6.trans (mul_le_mul_of_nonneg_right hR6 hDnonneg))))))
  have hRceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
  have hRU : (u : ℝ) / τ ≤ R := by
    have h1 : 0 ≤ (c₀ : ℝ) * a * (2 / δ) ^ c₁ := by positivity
    have h2 : 0 ≤ 8 * (a + 1) / δ := by positivity
    have h3 : 0 ≤ 16 * a / δ ^ 2 := by positivity
    have h4 : 0 ≤ 16 * Real.exp 2 / δ ^ 2 := by positivity
    have h5 : 0 ≤ 40 * (5 * a) / (δ * μ) := by positivity
    have h6 : 0 ≤ 5 / μ := by positivity
    dsimp [R, u]
    linarith
  have hceil : Nat.ceil (corollaryA4AnalyticCoefficient
      (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
      (mm + 9) (mm + 3) c₀ c₁ δ μ) ≤ Nat.ceil R * x ^ D := by
    apply Nat.ceil_le.2
    calc
      corollaryA4AnalyticCoefficient
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ μ ≤ R * (x : ℝ) ^ D := hcoeff
      _ ≤ (Nat.ceil R : ℝ) * (x : ℝ) ^ D := by gcongr
      _ = ((Nat.ceil R * x ^ D : ℕ) : ℝ) := by push_cast; rfl
  have hUniformCeil : Nat.ceil (corollaryA4UniformCoefficient
      (corollaryA4Headroom mm cpsi)
      (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi)) τ) ≤
        Nat.ceil R * x ^ D := by
    apply Nat.ceil_le.2
    calc
      corollaryA4UniformCoefficient (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi)) τ ≤
          (u : ℝ) / τ * (x : ℝ) ^ D := hUniform
      _ ≤ R * (x : ℝ) ^ D := by gcongr
      _ ≤ (Nat.ceil R : ℝ) * (x : ℝ) ^ D := by gcongr
      _ = ((Nat.ceil R * x ^ D : ℕ) : ℝ) := by push_cast; rfl
  have hxDnat : 1 ≤ x ^ D := Nat.one_le_pow D x (by omega)
  have hxpow : x ≤ x ^ D := by
    calc
      x = x ^ 1 := by simp
      _ ≤ x ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
  rw [corollaryA4AnalyticFloor, max_le_iff, max_le_iff]
  constructor
  · calc
      2 * corollaryA4Headroom mm cpsi ≤ 2 * (g * x) :=
        Nat.mul_le_mul_left 2 hheadroom
      _ ≤ (2 * g) * x ^ D := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2 * g) hxpow
      _ ≤ B * x ^ D := by
        apply Nat.mul_le_mul_right
        dsimp [B]
        omega
  constructor
  · calc
      Nat.ceil (corollaryA4AnalyticCoefficient
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ μ) + 1 ≤
          Nat.ceil R * x ^ D + x ^ D := Nat.add_le_add hceil hxDnat
      _ = (Nat.ceil R + 1) * x ^ D := by ring
      _ ≤ B * x ^ D := by
        apply Nat.mul_le_mul_right
        dsimp [B]
        omega
  · calc
      Nat.ceil (corollaryA4UniformCoefficient (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi)) τ) + 1 ≤
          Nat.ceil R * x ^ D + x ^ D := Nat.add_le_add hUniformCeil hxDnat
      _ = (Nat.ceil R + 1) * x ^ D := by ring
      _ ≤ B * x ^ D := by
        apply Nat.mul_le_mul_right
        dsimp [B]
        omega

/-- For all large `n`, the fixed-scale capped dimension `mm` satisfies the logarithmic fitting
and analytic-floor hypotheses of `exists_corollaryA4AnalyticSchedule`. -/
theorem exists_eventual_corollaryA4AnalyticRoute
    (C cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (hC : 0 < C) (hδ : 0 < δ) (hτ : 0 < τ) (hμ : 0 < μ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ mm : ℕ, 0 < mm ∧
        mm = Nat.clog 2 (C * n) /
          (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * n))) ∧
        corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * n)) ≤ mm ∧
        16 ≤ Nat.clog 2 (C * n) ∧
        2 * (mm * Nat.clog 2 (Nat.clog 2 (C * n))) ≤ Nat.clog 2 (C * n) ∧
        (corollaryA4AnalyticFloor mm (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ τ μ) ^ mm ≤ C * n ∧
        ∀ k : ℕ, 0 < k → k ≤ mm →
          (corollaryA4AnalyticFloor k (corollaryA4Headroom k cpsi)
            (corollaryA4BudgetCoefficient k (corollaryA4Headroom k cpsi))
            (k + 9) (k + 3) c₀ c₁ δ τ μ) ^ k ≤ C * n := by
  obtain ⟨B, hB, hfloor⟩ :=
    exists_corollaryA4AnalyticFloor_polynomial_bound cpsi c₀ c₁ δ τ μ hδ hτ hμ
  let D := c₁ + 3
  let s := 2 * (D + 2)
  have hs : 2 ≤ s := by dsimp [s]; omega
  obtain ⟨Nroute, hroute⟩ := PCP.HarshaSudan.exists_eventual_routeBlockSchedule C s hC hs
  obtain ⟨NSquare, hSquare⟩ := PCP.HarshaSudan.exists_eventual_clogSquareBound s (by omega)
  let K := max 16 (max B (max (2 ^ D + 2) NSquare))
  let N := max Nroute (2 ^ K)
  refine ⟨N, ?_⟩
  intro n hn
  have hnRoute : Nroute ≤ n := (Nat.le_max_left _ _).trans hn
  obtain ⟨mm, e, hmmDef, hn2, hL16, hmm, he, hLroute, hcapacity,
      hroutePad, heScale, heUpper, hprimitive⟩ := hroute n hnRoute
  let L := Nat.clog 2 (C * n)
  let t := Nat.clog 2 L
  have hpowKN : 2 ^ K ≤ n := (Nat.le_max_right _ _).trans hn
  have hnCn : n ≤ C * n := by nlinarith
  have hpowK : 2 ^ K ≤ C * n := hpowKN.trans hnCn
  have hKL : K ≤ L := by
    calc
      K = Nat.clog 2 (2 ^ K) := (Nat.clog_pow 2 K (by norm_num)).symm
      _ ≤ Nat.clog 2 (C * n) := Nat.clog_mono_right 2 hpowK
      _ = L := rfl
  have hL16' : 16 ≤ L := by
    exact (Nat.le_max_left _ _).trans hKL
  have hLB : B ≤ L := by
    exact ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hKL
  have hLD : 2 ^ D + 2 ≤ L := by
    exact (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
      (Nat.le_max_right _ _)).trans hKL
  have hNSquare : NSquare ≤ L := by
    exact (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans
      (Nat.le_max_right _ _)).trans hKL
  have ht : 0 < t := Nat.clog_pos (by norm_num) (by omega)
  have hst : 0 < s * t := Nat.mul_pos (by omega) ht
  have hmmDef' : mm = L / (s * t) := by simpa [L, t] using hmmDef
  have hmmL : mm ≤ L := by
    rw [hmmDef']
    exact Nat.div_le_self _ _
  have hblock : mm * (s * t) ≤ L := by
    rw [hmmDef']
    exact Nat.div_mul_le_self L (s * t)
  have hfit : 2 * (mm * t) ≤ L := by
    have hs2 : 2 ≤ s := hs
    calc
      2 * (mm * t) ≤ s * (mm * t) := Nat.mul_le_mul_right (mm * t) hs2
      _ = mm * (s * t) := by ring
      _ ≤ L := hblock
  have hscaleDimension : s * t ≤ mm := by
    rw [hmmDef']
    apply (Nat.le_div_iff_mul_le hst).2
    simpa [pow_two] using hSquare L hNSquare
  have hmm2 : mm + 2 ≤ 2 * L := by omega
  have hfloorBase :
      corollaryA4AnalyticFloor mm (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ τ μ ≤ L ^ (D + 2) := by
    calc
      _ ≤ B * (mm + 2) ^ D := by simpa [D] using hfloor mm
      _ ≤ L * (2 * L) ^ D := Nat.mul_le_mul hLB (Nat.pow_le_pow_left hmm2 D)
      _ = 2 ^ D * L ^ (D + 1) := by rw [mul_pow, pow_succ']; ring
      _ ≤ L * L ^ (D + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (D + 2) := by rw [pow_succ']; ring
  have hLt : L ≤ 2 ^ t := Nat.le_pow_clog (by norm_num) L
  have hexponent : (D + 2) * mm * t ≤ L / 2 := by
    have hscaled : 2 * ((D + 2) * mm * t) ≤ L := by
      calc
        2 * ((D + 2) * mm * t) = mm * (s * t) := by dsimp [s]; ring
        _ ≤ L := hblock
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 (by
      simpa [Nat.mul_comm] using hscaled)
  have hhalf : L / 2 ≤ L - 1 := by omega
  have hpred : 2 ^ (L - 1) < C * n := by
    rw [show L = Nat.clog 2 (C * n) from rfl]
    exact Nat.pow_pred_clog_lt_self 2 (by nlinarith)
  refine ⟨mm, hmm, by simpa [corollaryA4RouteScale, D, s, L, t] using hmmDef',
    by simpa [corollaryA4RouteScale, D, s, L, t] using hscaleDimension,
    by simpa [L] using hL16', by simpa [L, t] using hfit, ?_, ?_⟩
  · calc
      (corollaryA4AnalyticFloor mm (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ τ μ) ^ mm ≤ (L ^ (D + 2)) ^ mm :=
        Nat.pow_le_pow_left hfloorBase mm
      _ = L ^ ((D + 2) * mm) := by rw [pow_mul]
      _ ≤ (2 ^ t) ^ ((D + 2) * mm) :=
        Nat.pow_le_pow_left hLt ((D + 2) * mm)
      _ = 2 ^ ((D + 2) * mm * t) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (L / 2) := Nat.pow_le_pow_right (by norm_num) hexponent
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hhalf
      _ ≤ C * n := Nat.le_of_lt hpred
  · intro k hk hkmm
    have hk2 : k + 2 ≤ 2 * L := by omega
    have hfloorBaseK :
        corollaryA4AnalyticFloor k (corollaryA4Headroom k cpsi)
            (corollaryA4BudgetCoefficient k (corollaryA4Headroom k cpsi))
            (k + 9) (k + 3) c₀ c₁ δ τ μ ≤ L ^ (D + 2) := by
      calc
        _ ≤ B * (k + 2) ^ D := by simpa [D] using hfloor k
        _ ≤ L * (2 * L) ^ D := Nat.mul_le_mul hLB (Nat.pow_le_pow_left hk2 D)
        _ = 2 ^ D * L ^ (D + 1) := by rw [mul_pow, pow_succ']; ring
        _ ≤ L * L ^ (D + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = L ^ (D + 2) := by rw [pow_succ']; ring
    calc
      (corollaryA4AnalyticFloor k (corollaryA4Headroom k cpsi)
          (corollaryA4BudgetCoefficient k (corollaryA4Headroom k cpsi))
          (k + 9) (k + 3) c₀ c₁ δ τ μ) ^ k ≤ (L ^ (D + 2)) ^ k :=
        Nat.pow_le_pow_left hfloorBaseK k
      _ = L ^ ((D + 2) * k) := by rw [pow_mul]
      _ ≤ L ^ ((D + 2) * mm) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (D + 2) hkmm)
      _ ≤ (2 ^ t) ^ ((D + 2) * mm) :=
        Nat.pow_le_pow_left hLt ((D + 2) * mm)
      _ = 2 ^ ((D + 2) * mm * t) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (L / 2) := Nat.pow_le_pow_right (by norm_num) hexponent
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hhalf
      _ ≤ C * n := Nat.le_of_lt hpred

/-- Rescaling the input by the eventual threshold makes the capped dimension choice of
`exists_eventual_corollaryA4AnalyticRoute` work for every positive input length.  The
multiplier `C` is fixed before the formula is inspected. -/
theorem exists_global_corollaryA4AnalyticRoute
    (cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hμ : 0 < μ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ mm : ℕ, 0 < mm ∧
        mm = Nat.clog 2 (C * n) /
          (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * n))) ∧
        corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * n)) ≤ mm ∧
        16 ≤ Nat.clog 2 (C * n) ∧
        2 * (mm * Nat.clog 2 (Nat.clog 2 (C * n))) ≤ Nat.clog 2 (C * n) ∧
        (corollaryA4AnalyticFloor mm (corollaryA4Headroom mm cpsi)
          (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
          (mm + 9) (mm + 3) c₀ c₁ δ τ μ) ^ mm ≤ C * n ∧
        ∀ k : ℕ, 0 < k → k ≤ mm →
          (corollaryA4AnalyticFloor k (corollaryA4Headroom k cpsi)
            (corollaryA4BudgetCoefficient k (corollaryA4Headroom k cpsi))
            (k + 9) (k + 3) c₀ c₁ δ τ μ) ^ k ≤ C * n := by
  obtain ⟨N, hN⟩ :=
    exists_eventual_corollaryA4AnalyticRoute 1 cpsi c₀ c₁ δ τ μ
      (by norm_num) hδ hτ hμ
  let C := max 1 N
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro n hn
  have hNC : N ≤ C := Nat.le_max_right _ _
  have hCn : C ≤ C * n := by
    simpa using Nat.mul_le_mul_left C hn
  have hthreshold : N ≤ C * n := hNC.trans hCn
  simpa only [one_mul] using hN (C * n) hthreshold

theorem two_mul_headroom_le_analyticFloor
    (mm headroom A r ambient c₀ c₁ : ℕ) (δ τ μ : ℝ) :
    2 * headroom ≤ corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ :=
  Nat.le_max_left _ _

theorem analyticCoefficient_lt_analyticFloor
    (mm headroom A r ambient c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (_hcoeff : 0 ≤ corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ) :
    corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ <
      corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ := by
  have hceil := Nat.le_ceil
    (corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ)
  have hright :
      Nat.ceil (corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ) + 1 ≤
        corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  exact lt_of_lt_of_le (by exact_mod_cast (show
    corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ <
      (Nat.ceil (corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ) + 1 : ℕ) by
        exact_mod_cast (lt_of_le_of_lt hceil (lt_add_one _)))) (by exact_mod_cast hright)

theorem uniformCoefficient_lt_analyticFloor
    (mm headroom A r ambient c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (_hcoeff : 0 ≤ corollaryA4UniformCoefficient headroom A τ) :
    corollaryA4UniformCoefficient headroom A τ <
      corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ := by
  have hceil := Nat.le_ceil (corollaryA4UniformCoefficient headroom A τ)
  have hright :
      Nat.ceil (corollaryA4UniformCoefficient headroom A τ) + 1 ≤
        corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ :=
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  exact lt_of_lt_of_le (by exact_mod_cast (show
    corollaryA4UniformCoefficient headroom A τ <
      (Nat.ceil (corollaryA4UniformCoefficient headroom A τ) + 1 : ℕ) by
        exact_mod_cast (lt_of_le_of_lt hceil (lt_add_one _)))) (by exact_mod_cast hright)

/-- The inverse-`tau` floor converts the exact A.2 uniform degree threshold into an error bound
over the quadratic outer field. -/
theorem uniformThreshold_div_quadratic_le
    (headroom A h psiDeg D : ℕ) (τ : ℝ)
    (hh : 0 < h) (hτ : 0 < τ)
    (hdom : corollaryA4UniformCoefficient headroom A τ < h)
    (hpsi : psiDeg ≤ headroom) (hD : D ≤ A * h) :
    ((max (psiDeg * D) (D + h) : ℕ) : ℝ) / (h ^ 2 : ℕ) ≤ τ := by
  let K : ℕ := max (headroom * A) (A + 1)
  have hthreshold : max (psiDeg * D) (D + h) ≤ K * h := by
    rw [max_le_iff]
    constructor
    · calc
        psiDeg * D ≤ headroom * (A * h) := Nat.mul_le_mul hpsi hD
        _ = (headroom * A) * h := by ring
        _ ≤ K * h := Nat.mul_le_mul_right h (Nat.le_max_left _ _)
    · calc
        D + h ≤ A * h + h := Nat.add_le_add_right hD h
        _ = (A + 1) * h := by ring
        _ ≤ K * h := Nat.mul_le_mul_right h (Nat.le_max_right _ _)
  have hK : (K : ℝ) < τ * h := by
    have hroute := (div_lt_iff₀ hτ).mp hdom
    simpa [corollaryA4UniformCoefficient, K, mul_comm] using hroute
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hthresholdR :
      ((max (psiDeg * D) (D + h) : ℕ) : ℝ) ≤ ((K * h : ℕ) : ℝ) := by
    exact_mod_cast hthreshold
  calc
    ((max (psiDeg * D) (D + h) : ℕ) : ℝ) / (h ^ 2 : ℕ) ≤
        ((K * h : ℕ) : ℝ) / (h ^ 2 : ℕ) := by
          apply div_le_div_of_nonneg_right hthresholdR
          positivity
    _ = (K : ℝ) / h := by push_cast; field_simp
    _ ≤ τ := le_of_lt ((div_lt_iff₀ hhR).2 (by simpa [mul_comm] using hK))

set_option maxHeartbeats 2000000 in
/-- The analytic premises of corrected Lemma A.3.  If the inner-field
cardinality strictly dominates `corollaryA4AnalyticCoefficient`, then a budget `d <= b <= A*h`
over the quadratic outer field `q=h^2` satisfies Theorem 11's field bound, the mean bound, the
complete polynomial-carrier union bound, and the Johnson bound.  The last conclusion also pays
the variety, exceptional-slice, and exact-selector terms in Claim 12. -/
theorem corollaryA4AnalyticPremises_of_quadraticBudget
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (A r ambient c₀ c₁ b h d : ℕ) (δ τ μ : ℝ)
    (hh : 2 ≤ h) (hcard : Fintype.card F = h ^ 2)
    (hbudget : b ≤ A * h) (hd : 0 < d) (hdb : d ≤ b)
    (hambient : 0 < ambient) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hτ : 0 ≤ τ) (hμ : 0 < μ) (hδμ : δ ≤ μ / 5)
    (hτμ : τ ≤ δ * μ / 20)
    (hdom : corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ < h) :
    (c₀ : ℝ) * d * ((ambient : ℝ) / δ) ^ c₁ ≤ Fintype.card F ∧
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * Fintype.card F ∧
      ((PCP.HarshaSudan.degreeLEPolynomialFinset F ambient d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ ambient) *
            (Real.log ((δ / 2) * Fintype.card F / 2) - 1)) < 1 ∧
      16 * ((d : ℝ) / Fintype.card F) ≤ δ ^ 2 ∧
      δ + 4 * τ / δ +
          4 * ((r * d : ℕ) : ℝ) /
            (δ * ((Fintype.card F : ℝ) - 1)) +
          1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) ≤ μ := by
  let fieldCoeff : ℝ := (c₀ : ℝ) * A * ((ambient : ℝ) / δ) ^ c₁
  let meanCoeff : ℝ := 8 * (A + 1) / δ
  let johnsonCoeff : ℝ := 16 * A / δ ^ 2
  let logCoeff : ℝ := 16 * Real.exp 2 / δ ^ 2
  let curveCoeff : ℝ := 40 * r * A / (δ * μ)
  let reciprocalCoeff : ℝ := 5 / μ
  have hdom' :
      max fieldCoeff (max meanCoeff (max johnsonCoeff
        (max logCoeff (max curveCoeff reciprocalCoeff)))) < h := by
    simpa [corollaryA4AnalyticCoefficient, fieldCoeff, meanCoeff, johnsonCoeff,
      logCoeff, curveCoeff, reciprocalCoeff] using hdom
  have hrest :
      max meanCoeff (max johnsonCoeff
        (max logCoeff (max curveCoeff reciprocalCoeff))) < h := by
    exact lt_of_le_of_lt (le_max_right fieldCoeff _) hdom'
  have hfieldCoeff : fieldCoeff < h :=
    lt_of_le_of_lt (le_max_left _ _) hdom'
  have hrest' :
      max johnsonCoeff (max logCoeff (max curveCoeff reciprocalCoeff)) < h :=
    lt_of_le_of_lt (le_max_right meanCoeff _) hrest
  have hmeanCoeff : meanCoeff < h :=
    lt_of_le_of_lt (le_max_left _ _) hrest
  have hrest'' : max logCoeff (max curveCoeff reciprocalCoeff) < h :=
    lt_of_le_of_lt (le_max_right johnsonCoeff _) hrest'
  have hjohnsonCoeff : johnsonCoeff < h :=
    lt_of_le_of_lt (le_max_left _ _) hrest'
  have hrest''' : max curveCoeff reciprocalCoeff < h :=
    lt_of_le_of_lt (le_max_right logCoeff _) hrest''
  have hlogCoeff : logCoeff < h :=
    lt_of_le_of_lt (le_max_left _ _) hrest''
  have hcurveCoeff : curveCoeff < h :=
    lt_of_le_of_lt (le_max_left _ _) hrest'''
  have hreciprocalCoeff : reciprocalCoeff < h :=
    lt_of_le_of_lt (le_max_right _ _) hrest'''
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hh)
  have hhone : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hqNat : Fintype.card F = h ^ 2 := hcard
  have hq : (Fintype.card F : ℝ) = (h : ℝ) ^ 2 := by
    exact_mod_cast hqNat
  have hqpos : (0 : ℝ) < Fintype.card F := by rw [hq]; positivity
  have hhtwo : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hqone : (1 : ℝ) < Fintype.card F := by
    rw [hq]
    nlinarith
  have hdAhNat : d ≤ A * h := hdb.trans hbudget
  have hdAh : (d : ℝ) ≤ A * h := by exact_mod_cast hdAhNat
  have hd1Nat : d + 1 ≤ (A + 1) * h := by
    calc
      d + 1 ≤ A * h + 1 := Nat.add_le_add_right hdAhNat 1
      _ ≤ A * h + h := Nat.add_le_add_left (by omega : 1 ≤ h) _
      _ = (A + 1) * h := by ring
  have hd1 : ((d + 1 : ℕ) : ℝ) ≤ (A + 1) * h := by exact_mod_cast hd1Nat
  have hfield :
      (c₀ : ℝ) * d * ((ambient : ℝ) / δ) ^ c₁ ≤ Fintype.card F := by
    rw [hq]
    calc
      (c₀ : ℝ) * d * ((ambient : ℝ) / δ) ^ c₁ ≤
          (c₀ : ℝ) * (A * h) * ((ambient : ℝ) / δ) ^ c₁ := by
        gcongr
      _ = fieldCoeff * h := by
        dsimp [fieldCoeff]
        ring
      _ ≤ h * h := mul_le_mul_of_nonneg_right hfieldCoeff.le hhpos.le
      _ = (h : ℝ) ^ 2 := by ring
  have hmeanScale : 8 * (A + 1) < δ * h := by
    have hscaled := (div_lt_iff₀ hδ).mp hmeanCoeff
    nlinarith
  have hmean :
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * Fintype.card F := by
    rw [hq]
    have hd1h := mul_le_mul_of_nonneg_right hd1 hhpos.le
    have hscaleh := mul_le_mul_of_nonneg_right hmeanScale.le hhpos.le
    push_cast at hd1h ⊢
    nlinarith
  have hjohnsonScale : 16 * A < δ ^ 2 * h := by
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hscaled := (div_lt_iff₀ hδsq).mp hjohnsonCoeff
    nlinarith
  have hjohnson : 16 * ((d : ℝ) / Fintype.card F) ≤ δ ^ 2 := by
    rw [show 16 * ((d : ℝ) / Fintype.card F) =
      (16 * d) / Fintype.card F by ring, div_le_iff₀ hqpos, hq]
    have hdScaled := mul_le_mul_of_nonneg_left hdAh (by norm_num : (0 : ℝ) ≤ 16)
    have hscaleh := mul_le_mul_of_nonneg_right hjohnsonScale.le hhpos.le
    nlinarith
  have hlogScale :
      4 * Real.exp 2 ≤ (δ / 2) ^ 2 * (Fintype.card F : ℝ) := by
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hlogMul : 16 * Real.exp 2 < δ ^ 2 * h := by
      have hscaled := (div_lt_iff₀ hδsq).mp hlogCoeff
      nlinarith
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_left hhone (mul_nonneg hδsq.le hhpos.le)]
  have hboxBase : ((d + 1 : ℕ) : ℝ) <
      (δ / 8) * (Fintype.card F : ℝ) := by
    rw [hq]
    have hd1h := mul_le_mul_of_nonneg_right hd1 hhpos.le
    have hscaleh := mul_lt_mul_of_pos_right hmeanScale hhpos
    push_cast at hd1h ⊢
    nlinarith
  have hδeight0 : 0 ≤ δ / 8 := by positivity
  have hδeight1 : δ / 8 ≤ 1 := by nlinarith
  have hboxPow :
      (((d + 1) ^ ambient : ℕ) : ℝ) <
        (δ / 2) * (Fintype.card F : ℝ) ^ ambient / 4 := by
    have hp := pow_lt_pow_left₀ hboxBase (by positivity) hambient.ne'
    have hcoeffPow : (δ / 8) ^ ambient ≤ δ / 8 :=
      by simpa only [pow_one] using
        (pow_le_pow_of_le_one hδeight0 hδeight1 hambient)
    calc
      (((d + 1) ^ ambient : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) ^ ambient := by
        norm_num
      _ < ((δ / 8) * (Fintype.card F : ℝ)) ^ ambient := hp
      _ = (δ / 8) ^ ambient * (Fintype.card F : ℝ) ^ ambient := by
        rw [mul_pow]
      _ ≤ (δ / 8) * (Fintype.card F : ℝ) ^ ambient :=
        mul_le_mul_of_nonneg_right hcoeffPow (by positivity)
      _ = (δ / 2) * (Fintype.card F : ℝ) ^ ambient / 4 := by ring
  have hcarrierNat :=
    PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F ambient d
  have hcarrier :
      ((PCP.HarshaSudan.degreeLEPolynomialFinset F ambient d).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ ((d + 1) ^ ambient) := by
    exact_mod_cast hcarrierNat
  have hunion :
      ((PCP.HarshaSudan.degreeLEPolynomialFinset F ambient d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ ambient) *
            (Real.log ((δ / 2) * Fintype.card F / 2) - 1)) < 1 := by
    exact PCP.HarshaSudan.polynomialCarrier_mul_qaryTail_lt_one
      (PCP.HarshaSudan.degreeLEPolynomialFinset F ambient d).card
      ((d + 1) ^ ambient) ambient (δ / 2) (Fintype.card F)
      (by positivity) hqone hcarrier hlogScale hboxPow
  have hcurveScale : 40 * r * A < δ * μ * h := by
    have hδμpos : 0 < δ * μ := mul_pos hδ hμ
    have hscaled := (div_lt_iff₀ hδμpos).mp hcurveCoeff
    nlinarith
  have hqgap : (Fintype.card F : ℝ) / 2 ≤ Fintype.card F - 1 := by
    rw [hq]
    nlinarith
  have hqgapPos : 0 < (Fintype.card F : ℝ) - 1 := by linarith
  have hcurve :
      4 * ((r * d : ℕ) : ℝ) /
          (δ * ((Fintype.card F : ℝ) - 1)) ≤ μ / 5 := by
    have hrdNat : r * d ≤ r * (A * h) := Nat.mul_le_mul_left r hdAhNat
    have hrd : ((r * d : ℕ) : ℝ) ≤ r * (A * h) := by exact_mod_cast hrdNat
    have hcurveH := mul_le_mul_of_nonneg_right hcurveScale.le hhpos.le
    have hdenpos : 0 < δ * ((Fintype.card F : ℝ) - 1) := mul_pos hδ hqgapPos
    apply (div_le_iff₀ hdenpos).2
    rw [show (μ / 5) * (δ * ((Fintype.card F : ℝ) - 1)) =
      δ * μ * ((Fintype.card F : ℝ) - 1) / 5 by ring]
    have hgapScaled := mul_le_mul_of_nonneg_left hqgap (mul_nonneg hδ.le hμ.le)
    push_cast at hrd ⊢
    nlinarith
  have hreciprocalScale : 5 < μ * h := by
    have hscaled := (div_lt_iff₀ hμ).mp hreciprocalCoeff
    simpa [mul_comm] using hscaled
  have hreciprocal : 1 / (Fintype.card F : ℝ) ≤ μ / 5 := by
    apply (div_le_iff₀ hqpos).2
    rw [hq]
    nlinarith
  have htau : 4 * τ / δ ≤ μ / 5 := by
    apply (div_le_iff₀ hδ).2
    nlinarith
  refine ⟨hfield, hmean, hunion, hjohnson, ?_⟩
  linarith

/-- The five analytic conditions used together when Corollary A.4 invokes Lemma A.3 and then
Claim 12.  Stating them as a structure avoids elaborating a deeply nested conjunction whose
polynomial-carrier field depends on the chosen finite-field instance. -/
structure CorollaryA4AnalyticPremises
    (F : Type*) [Field F] [Fintype F]
    (ambient c₀ c₁ r d : ℕ) (δ τ μ : ℝ) : Prop where
  fieldSize :
    (c₀ : ℝ) * d * ((ambient : ℝ) / δ) ^ c₁ ≤ Fintype.card F
  meanDistance :
    (4 : ℝ) * (d + 1) ≤ (δ / 2) * Fintype.card F
  polynomialCarrier :
    ((PCP.HarshaSudan.degreeLEPolynomialFinset F ambient d).card : ℝ) *
        Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ ambient) *
          (Real.log ((δ / 2) * Fintype.card F / 2) - 1)) < 1
  johnson :
    16 * ((d : ℝ) / Fintype.card F) ≤ δ ^ 2
  claim12 :
    δ + 4 * τ / δ +
        4 * (((r * d : ℕ) : ℝ)) / (δ * ((Fintype.card F : ℝ) - 1)) +
        1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) ≤ μ

/-- The arithmetic data used by the A.2/A.3 invocation in Corollary A.4: the fields, budget and
selector of one input length together with the inequalities they satisfy.  It is inhabited by
`exists_corollaryA4AnalyticSchedule`. -/
structure CorollaryA4AnalyticScheduleData
    (C N mm headroom A r ambient c₀ c₁ e : ℕ) (δ τ μ : ℝ)
    (p : Polynomial (ZMod 2))
    (H F : Type*) [Field H] [Fintype H] [CharP H 2]
    [Field F] [Fintype F] [Algebra H F] where
  iotaRoot : H →+* H
  iota : H →+* F
  tag : Fin 4 → H
  fs : Fin (mm + 4) → F
  b : ℕ
  t : ℕ
  selectorBits : ℕ
  positiveExponent : 0 < e
  monic : p.Monic
  degree : p.natDegree = e
  routedDegree : p.natDegree = (mm * e) / mm
  iotaRoot_eq : iotaRoot = RingHom.id H
  iota_eq : iota = algebraMap H F
  tag_injective : Function.Injective tag
  tag_zero_ne : tag 0 ≠ 0
  tag_one_ne : tag 1 ≠ 0
  fs_injective : Function.Injective fs
  card_inner : Nat.card H = 2 ^ e
  card_outer : Nat.card F = 2 ^ (e * 2)
  card_quadratic : Nat.card F = Nat.card H ^ 2
  card_gap : Nat.card H < Nat.card F
  headroom_le : 2 * headroom ≤ Nat.card H
  route_capacity : C * N ≤ Nat.card H ^ mm
  degree_dvd : mm ∣ mm * e
  root_order : 5 * (mm * e) < orderOf (AdjoinRoot.root p)
  route_padding : mm * e < Nat.clog 2 (C * N) + mm
  width : mm + 4 ≤ Nat.card F
  outer_nontrivial : 2 ≤ Nat.card F
  budget_eq :
    b = max (headroom * Nat.card H + (mm + 3))
      (max (PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (Nat.card H))
        ((mm + 4) * (headroom + 4 * Nat.card H + 10 * e + 16) + 5))
  degree_budget : ∀ psiDeg : ℕ,
    (psiDeg + 1) * (mm + 2) ≤ headroom →
      (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) ≤ b
  query_budget : PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (Nat.card H) ≤ b
  circuit_budget : ∀ spsi : ℕ, spsi ≤ headroom →
    PCP.HarshaSudan.gapPCSCircuitSizeBound (mm + 2) (Nat.card H) (Nat.card F) spsi ≤ b
  degree_headroom : ∀ psiDeg : ℕ,
    (psiDeg + 1) * (mm + 2) ≤ headroom →
      (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) < Nat.card F
  budget_linear : b ≤ A * Nat.card H
  uniform_threshold : ∀ psiDeg D : ℕ,
    psiDeg ≤ headroom → D ≤ b →
      ((max (psiDeg * D) (D + Nat.card H) : ℕ) : ℝ) /
          (Nat.card F : ℝ) ≤ τ
  repetitions_le_budget : r ≤ b
  query_count : t = Nat.card F ^ (mm + 2)
  query_count_pos : 0 < t
  query_count_le : t ≤ Nat.card F ^ (2 * ambient)
  selector_bits : selectorBits = Nat.clog 2 (t * Nat.card F)
  selector_tape : 2 ^ selectorBits = t * Nat.card F
  query_count_dvd_selector : t ∣ 2 ^ selectorBits
  selector_ratio :
    (t : ℝ) / (2 ^ selectorBits : ℕ) = 1 / (Nat.card F : ℝ)
  analytic : ∀ d : ℕ, 0 < d → d ≤ b →
    CorollaryA4AnalyticPremises F ambient c₀ c₁ r d δ τ μ
  outer_power :
    Nat.card F ^ mm ≤ 2 ^ (2 * (Nat.clog 2 (C * N) + mm))
  carrier_power :
    (Nat.card F ^ ambient) ^ mm ≤
      2 ^ (2 * (Nat.clog 2 (C * N) + mm) * ambient)

set_option maxHeartbeats 800000 in
/-- **Goldreich--Sudan Corollary A.4 analytic schedule.**  For `N=max 2 n` and the internally
rescaled block count `mm=K*m`, this theorem chooses the binary field exponent, primitive
modulus, inner and quadratic outer fields, A.2 routing data, `r=mm+9`, the exact A.2 budget `b`,
and the binary selector.  Every premise of corrected `lemma_A3` is discharged uniformly
for `0<d<=b`, and Claim 12's five terms sum to at most `mu`.

The final powered carrier estimate is the division-free form of
`|F|^(K*m+3) <= 2^(2*(clog₂(C*N)+K*m)*(1+3/(K*m)))`; hence its leading input exponent is `2`
and the remaining exponent is `O(1/m)` for fixed positive `K`. -/
theorem exists_corollaryA4AnalyticSchedule
    (C n K m cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (hC : 0 < C) (hK : 0 < K) (hm : 0 < m)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hτ : 0 < τ)
    (hμ : 0 < μ) (hδμ : δ ≤ μ / 5) (hτμ : τ ≤ δ * μ / 20)
    (hlog : 16 ≤ Nat.clog 2 (C * max 2 n))
    (hfit : 2 * ((K * m) * Nat.clog 2 (Nat.clog 2 (C * max 2 n))) ≤
      Nat.clog 2 (C * max 2 n))
    (hlarge :
      (corollaryA4AnalyticFloor (K * m)
        (corollaryA4Headroom (K * m) cpsi)
        (corollaryA4BudgetCoefficient (K * m)
          (corollaryA4Headroom (K * m) cpsi))
        (K * m + 9) (K * m + 3) c₀ c₁ δ τ μ) ^ (K * m) ≤
          C * max 2 n) :
    let N := max 2 n
    let mm := K * m
    let headroom := corollaryA4Headroom mm cpsi
    let A := corollaryA4BudgetCoefficient mm headroom
    let r := mm + 9
    let ambient := mm + 3
    let floor := corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ
    ∃ (e : ℕ) (p : Polynomial (ZMod 2)) (hpmonic : p.Monic)
        (hpirr : Irreducible p),
      letI : Fact (Irreducible p) := ⟨hpirr⟩
      let H := AdjoinRoot p
      letI : Fintype H :=
        Module.fintypeOfFintype (AdjoinRoot.powerBasis hpmonic.ne_zero).basis
      letI : CharP H 2 :=
        charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := p)) 2
      let F := FiniteField.Extension H 2 2
      letI : Fintype F := Fintype.ofFinite F
      letI : DecidableEq F := Classical.decEq F
      Nonempty (CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
        δ τ μ p H F) := by
  classical
  let N := max 2 n
  let mm := K * m
  let headroom := corollaryA4Headroom mm cpsi
  let A := corollaryA4BudgetCoefficient mm headroom
  let r := mm + 9
  let ambient := mm + 3
  let floor := corollaryA4AnalyticFloor mm headroom A r ambient c₀ c₁ δ τ μ
  have hN : 2 ≤ N := by simp [N]
  have hmm : 0 < mm := by
    dsimp [mm]
    exact Nat.mul_pos hK hm
  have hheadroom : (2 * headroom) ^ mm ≤ C * N := by
    apply (Nat.pow_le_pow_left
      (two_mul_headroom_le_analyticFloor mm headroom A r ambient c₀ c₁ δ τ μ) mm).trans
    simpa [N, mm, headroom, A, r, ambient, floor] using hlarge
  obtain ⟨e, p, hpmonic, hpirr, hschedule⟩ :=
    exists_corollaryA4QuadraticFieldSchedule C N mm headroom hC hN hmm
      (by simpa [N] using hlog) (by simpa [N, mm] using hfit) hheadroom
  refine ⟨e, p, hpmonic, hpirr, ?_⟩
  letI : Fact (Irreducible p) := ⟨hpirr⟩
  let H := AdjoinRoot p
  letI : Fintype H :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hpmonic.ne_zero).basis
  letI : CharP H 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := p)) 2
  let F := FiniteField.Extension H 2 2
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  rcases hschedule with
    ⟨iotaRoot, iota, tag, fs, b, he, hpmonic', hpdeg, hpdegDiv,
      hiotaRoot, hiota, htag, htag0, htag1, hfs, hcardH, hcardF,
      hcardSquare, hHltF, hheadInner, hcapacity, hdvd, hroot,
      hroutePadding, hwidth, hFtwo, hb, hdegreeBudget, hqueryBudget, hcircuitBudget,
      hdegreeHeadroom, hpower⟩
  have hHtwo : 2 ≤ Nat.card H := by
    rw [hcardH]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have heH : e ≤ Nat.card H := by
    rw [hcardH]
    exact exponent_le_two_pow e
  have hbLinear : b ≤ A * Nat.card H := by
    exact quadraticScheduleBudget_le_mul mm headroom e (Nat.card H) b
      (by omega) heH hb
  have hfloorPow : floor ^ mm ≤ Nat.card H ^ mm := by
    have hlarge' : floor ^ mm ≤ C * N := by
      simpa [N, mm, headroom, A, r, ambient, floor] using hlarge
    exact hlarge'.trans hcapacity
  have hfloor : floor ≤ Nat.card H :=
    (Nat.pow_le_pow_iff_left hmm.ne').mp hfloorPow
  have hcoeffNonneg :
      0 ≤ corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ := by
    dsimp [corollaryA4AnalyticCoefficient]
    positivity
  have hdom :
      corollaryA4AnalyticCoefficient A r ambient c₀ c₁ δ μ < Nat.card H := by
    exact (analyticCoefficient_lt_analyticFloor mm headroom A r ambient c₀ c₁ δ τ μ
      hcoeffNonneg).trans_le (by exact_mod_cast hfloor)
  have hUniformNonneg : 0 ≤ corollaryA4UniformCoefficient headroom A τ := by
    dsimp [corollaryA4UniformCoefficient]
    positivity
  have hdomUniform :
      corollaryA4UniformCoefficient headroom A τ < Nat.card H := by
    exact (uniformCoefficient_lt_analyticFloor mm headroom A r ambient c₀ c₁ δ τ μ
      hUniformNonneg).trans_le (by exact_mod_cast hfloor)
  have hUniformThreshold : ∀ psiDeg D : ℕ,
      psiDeg ≤ headroom → D ≤ b →
        ((max (psiDeg * D) (D + Nat.card H) : ℕ) : ℝ) /
            (Nat.card F : ℝ) ≤ τ := by
    intro psiDeg D hpsi hD
    rw [hcardSquare]
    exact uniformThreshold_div_quadratic_le headroom A (Nat.card H) psiDeg D τ
      (by omega) hτ hdomUniform hpsi (hD.trans hbLinear)
  have hheadroomThree : 3 ≤ headroom := by
    calc
      3 ≤ (cpsi + 1) * (mm + 2) := by nlinarith [hmm]
      _ ≤ headroom := by
        dsimp [headroom, corollaryA4Headroom]
        exact Nat.le_max_left _ _
  have hheadroomSix : 6 ≤ headroom * Nat.card H := by nlinarith
  have hrb : r ≤ b := by
    have hbFirst : headroom * Nat.card H + (mm + 3) ≤ b := by
      rw [hb]
      exact Nat.le_max_left _ _
    dsimp [r]
    omega
  let t := Nat.card F ^ (mm + 2)
  let selectorBits := Nat.clog 2 (t * Nat.card F)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have htSize : t ≤ Nat.card F ^ (2 * ambient) := by
    dsimp [t, ambient]
    have hFpos : 0 < Nat.card F := lt_of_lt_of_le (by norm_num) hFtwo
    apply Nat.pow_le_pow_right hFpos
    omega
  have hselectorTape : 2 ^ selectorBits = t * Nat.card F := by
    dsimp [selectorBits, t]
    rw [hcardF, ← pow_succ, ← pow_mul,
      Nat.clog_pow 2 ((e * 2) * (mm + 2 + 1)) (by norm_num)]
  have hselectorDvd : t ∣ 2 ^ selectorBits := by
    rw [hselectorTape]
    exact dvd_mul_right t (Nat.card F)
  have hselectorRatio :
      (t : ℝ) / (2 ^ selectorBits : ℕ) = 1 / (Nat.card F : ℝ) := by
    rw [hselectorTape]
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    have hFR : (0 : ℝ) < Nat.card F := by positivity
    push_cast
    field_simp
  have hcardFFintype : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  have hcardSquareFintype : Fintype.card F = Nat.card H ^ 2 := by
    rw [hcardFFintype, hcardSquare]
  have hanalytic : ∀ d : ℕ, 0 < d → d ≤ b →
      CorollaryA4AnalyticPremises F ambient c₀ c₁ r d δ τ μ := by
    intro d hdpos hdb
    rcases corollaryA4AnalyticPremises_of_quadraticBudget F A r ambient c₀ c₁ b
        (Nat.card H) d δ τ μ hHtwo hcardSquareFintype hbLinear hdpos hdb
        (by dsimp [ambient]; omega) hδ hδone hτ.le hμ hδμ hτμ hdom with
      ⟨hfield, hmean, hcarrier, hjohnson, hclaim12⟩
    exact ⟨hfield, hmean, hcarrier, hjohnson, hclaim12⟩
  have hcarrierPower :
      (Nat.card F ^ ambient) ^ mm ≤
        2 ^ (2 * (Nat.clog 2 (C * N) + mm) * ambient) := by
    calc
      (Nat.card F ^ ambient) ^ mm = (Nat.card F ^ mm) ^ ambient := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ ≤ (2 ^ (2 * (Nat.clog 2 (C * N) + mm))) ^ ambient :=
        Nat.pow_le_pow_left hpower ambient
      _ = 2 ^ ((2 * (Nat.clog 2 (C * N) + mm)) * ambient) := by
        exact (pow_mul 2 (2 * (Nat.clog 2 (C * N) + mm)) ambient).symm
      _ = 2 ^ (2 * (Nat.clog 2 (C * N) + mm) * ambient) := by rfl
  exact ⟨{
    iotaRoot := iotaRoot
    iota := iota
    tag := tag
    fs := fs
    b := b
    t := t
    selectorBits := selectorBits
    positiveExponent := he
    monic := hpmonic'
    degree := hpdeg
    routedDegree := hpdegDiv
    iotaRoot_eq := hiotaRoot
    iota_eq := hiota
    tag_injective := htag
    tag_zero_ne := htag0
    tag_one_ne := htag1
    fs_injective := hfs
    card_inner := hcardH
    card_outer := hcardF
    card_quadratic := hcardSquare
    card_gap := hHltF
    headroom_le := hheadInner
    route_capacity := hcapacity
    degree_dvd := hdvd
    root_order := hroot
    route_padding := hroutePadding
    width := hwidth
    outer_nontrivial := hFtwo
    budget_eq := hb
    degree_budget := hdegreeBudget
    query_budget := hqueryBudget
    circuit_budget := hcircuitBudget
    degree_headroom := hdegreeHeadroom
    budget_linear := hbLinear
    uniform_threshold := hUniformThreshold
    repetitions_le_budget := hrb
    query_count := rfl
    query_count_pos := ht
    query_count_le := htSize
    selector_bits := rfl
    selector_tape := hselectorTape
    query_count_dvd_selector := hselectorDvd
    selector_ratio := hselectorRatio
    analytic := hanalytic
    outer_power := hpower
    carrier_power := hcarrierPower }⟩

/-- The formula-independent finite-field schedule: at every input length, the capped dimension
of `exists_global_corollaryA4AnalyticRoute` is fed into `exists_corollaryA4AnalyticSchedule`. -/
theorem exists_global_corollaryA4AnalyticSchedule
    (cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hτ : 0 < τ)
    (hμ : 0 < μ) (hδμ : δ ≤ μ / 5) (hτμ : τ ≤ δ * μ / 20) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      ∃ mm : ℕ, 0 < mm ∧
        mm = Nat.clog 2 (C * max 2 n) /
          (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * max 2 n))) ∧
        corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * max 2 n)) ≤ mm ∧
        let N := max 2 n
        let headroom := corollaryA4Headroom mm cpsi
        let A := corollaryA4BudgetCoefficient mm headroom
        let r := mm + 9
        let ambient := mm + 3
        ∃ (e : ℕ) (p : Polynomial (ZMod 2)) (hpmonic : p.Monic)
            (hpirr : Irreducible p),
          letI : Fact (Irreducible p) := ⟨hpirr⟩
          let H := AdjoinRoot p
          letI : Fintype H :=
            Module.fintypeOfFintype (AdjoinRoot.powerBasis hpmonic.ne_zero).basis
          letI : CharP H 2 :=
            charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := p)) 2
          let F := FiniteField.Extension H 2 2
          letI : Fintype F := Fintype.ofFinite F
          letI : DecidableEq F := Classical.decEq F
          Nonempty (CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
            δ τ μ p H F) := by
  obtain ⟨C, hC, hroute⟩ :=
    exists_global_corollaryA4AnalyticRoute cpsi c₀ c₁ δ τ μ hδ hτ hμ
  refine ⟨C, hC, ?_⟩
  intro n
  let N := max 2 n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨mm, hmm, hmmDef, hscaleDimension, hlog, hfit, hlarge, _hdown⟩ :=
    hroute N hN
  refine ⟨mm, hmm, by simpa [N] using hmmDef,
    by simpa [N] using hscaleDimension, ?_⟩
  simpa only [Nat.mul_one, N] using
    exists_corollaryA4AnalyticSchedule C n mm 1 cpsi c₀ c₁ δ τ μ
      hC hmm (by norm_num) hδ hδone hτ hμ hδμ hτμ
      (by simpa [N] using hlog) (by simpa [N] using hfit)
      (by simpa [N] using hlarge)

/-- One input-length component of the Corollary A.4 schedule: a block dimension `mm` below the
cap, the primitive modulus `p` and its two finite fields, and the corresponding
`CorollaryA4AnalyticScheduleData`.  Bundling the dependent modulus lets the family theorem
choose it before seeing a formula. -/
structure CorollaryA4InputSchedule
    (C n cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ) where
  mm : ℕ
  mm_pos : 0 < mm
  cap : ℕ
  cap_pos : 0 < cap
  mm_le_cap : mm ≤ cap
  route_dimension :
    cap = Nat.clog 2 (C * max 2 n) /
      (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * max 2 n)))
  route_scale_le_dimension :
    corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * max 2 n)) ≤ cap
  e : ℕ
  p : Polynomial (ZMod 2)
  monic : p.Monic
  irreducible : Irreducible p
  data :
    let N := max 2 n
    let headroom := corollaryA4Headroom mm cpsi
    let A := corollaryA4BudgetCoefficient mm headroom
    let r := mm + 9
    let ambient := mm + 3
    letI : Fact (Irreducible p) := ⟨irreducible⟩
    let H := AdjoinRoot p
    letI : Fintype H :=
      Module.fintypeOfFintype (AdjoinRoot.powerBasis monic.ne_zero).basis
    letI : CharP H 2 :=
      charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := p)) 2
    let F := FiniteField.Extension H 2 2
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F

/-- The global analytic theorem as a directly selectable, formula-independent input family. -/
theorem exists_global_corollaryA4InputSchedule
    (cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hτ : 0 < τ)
    (hμ : 0 < μ) (hδμ : δ ≤ μ / 5) (hτμ : τ ≤ δ * μ / 20) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      Nonempty (CorollaryA4InputSchedule C n cpsi c₀ c₁ δ τ μ) := by
  obtain ⟨C, hC, hall⟩ :=
    exists_global_corollaryA4AnalyticSchedule cpsi c₀ c₁ δ τ μ
      hδ hδone hτ hμ hδμ hτμ
  refine ⟨C, hC, ?_⟩
  intro n
  obtain ⟨mm, hmm, hmmDef, hscaleDimension, e, p, hpmonic, hpirr, hdata⟩ := hall n
  exact ⟨{
    mm := mm
    mm_pos := hmm
    cap := mm
    cap_pos := hmm
    mm_le_cap := le_rfl
    route_dimension := hmmDef
    route_scale_le_dimension := hscaleDimension
    e := e
    p := p
    monic := hpmonic
    irreducible := hpirr
    data := Classical.choice hdata }⟩

/-- Every positive dimension `k` below the canonical cap admits the analytic schedule.  Corollary
A.4 uses this downward-closed form to select `min (K*u) cap` before seeing a formula. -/
theorem exists_global_corollaryA4InputScheduleBelowCap
    (cpsi c₀ c₁ : ℕ) (δ τ μ : ℝ)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hτ : 0 < τ)
    (hμ : 0 < μ) (hδμ : δ ≤ μ / 5) (hτμ : τ ≤ δ * μ / 20) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      ∃ cap : ℕ, 0 < cap ∧
        cap = Nat.clog 2 (C * max 2 n) /
          (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * max 2 n))) ∧
        corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (C * max 2 n)) ≤ cap ∧
        ∀ k : ℕ, 0 < k → k ≤ cap →
          ∃ schedule : CorollaryA4InputSchedule C n cpsi c₀ c₁ δ τ μ,
            schedule.mm = k := by
  obtain ⟨C, hC, hroute⟩ :=
    exists_global_corollaryA4AnalyticRoute cpsi c₀ c₁ δ τ μ hδ hτ hμ
  refine ⟨C, hC, ?_⟩
  intro n
  let N := max 2 n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨cap, hcap, hcapDef, hscale, hlog, hfit, _hlarge, hdown⟩ :=
    hroute N hN
  refine ⟨cap, hcap, by simpa [N] using hcapDef, by simpa [N] using hscale, ?_⟩
  intro k hk hkcap
  have hfitk :
      2 * (k * Nat.clog 2 (Nat.clog 2 (C * N))) ≤ Nat.clog 2 (C * N) := by
    calc
      2 * (k * Nat.clog 2 (Nat.clog 2 (C * N))) ≤
          2 * (cap * Nat.clog 2 (Nat.clog 2 (C * N))) := by
        gcongr
      _ ≤ Nat.clog 2 (C * N) := hfit
  have hlargek := hdown k hk hkcap
  obtain ⟨e, p, hpmonic, hpirr, hdata⟩ :=
    exists_corollaryA4AnalyticSchedule C n k 1 cpsi c₀ c₁ δ τ μ
      hC hk (by norm_num) hδ hδone hτ hμ hδμ hτμ
      (by simpa [N] using hlog) (by simpa [N] using hfitk)
      (by simpa [N] using hlargek)
  refine ⟨{
    mm := k
    mm_pos := hk
    cap := cap
    cap_pos := hcap
    mm_le_cap := hkcap
    route_dimension := by simpa [N] using hcapDef
    route_scale_le_dimension := by simpa [N] using hscale
    e := e
    p := p
    monic := hpmonic
    irreducible := hpirr
    data := Classical.choice (by simpa using hdata) }, rfl⟩

end

end
end PCP.GoldreichSudan
