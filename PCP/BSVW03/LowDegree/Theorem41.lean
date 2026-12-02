import PCP.BSVW03.LowDegree.Lemma44
import PCP.BSVW03.LowDegree.Characterization
import PCP.BSVW03.LowDegree.IterationArithmetic

/-!
# BSVW Theorem 4.1 — the iteration

This file proves **Theorem 4.1** of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03),

by iterating the one-round correction Lemma 4.4 (`PCP.BSVW03.exists_oneRoundCorrection_four_mul`,
in the module `PCP.BSVW03.LowDegree.Lemma44`).

**The iteration is not BSVW's.**  BSVW say only "We repeat this process several times"; no
parameter schedule is printed.  The schedule formalized here is the one written out by

> Guruswami, Lin, Ren, Sun, Wu, *Almost Optimal Time Lower Bound for Approximating Parameterized
> Clique, CSP, and More, under ETH*, ECCC TR24-075 rev. 1;

their **Theorem A.7** is BSVW Theorem 4.1 in the "parallel" (vector-valued `f : 𝔽^m → 𝔽^t`)
setting, and its proof is the missing iteration.

We formalize the **`t = 1` (scalar) specialization**: everywhere GLRSW write "parallel degree-`d`"
we read "degree-`d`".

## Structure

* `exists_param_affine_ne_zero`, `exists_param_affine_through` — the canonical line parameter of
  `x + t·y` is an *invertible* affine function of `t`.  This is the geometric fact both remaining
  steps need.
* `directionRejectionRate_eq_avg_lineDisagreement`,
  `ldTestRejectionProbOn_le_of_isClosestPolynomialOracle` — GLRSW's "we may assume `g = f_𝕃`".
  This is what makes re-choosing the oracle each round legal.
* `oneRoundCorrection_explicit` — **(a)**, Lemma 4.4 with the constant `2^40` exposed (the library
  form `exists_oneRoundCorrection_four_mul` hides it behind an `∃ c`, and the schedule needs the
  number).
* `exists_iterate_rounds` — **(b)**, the induction: `i` rounds of correction starting from a table
  whose rejection probability is `base`, ending at `(1/2)^i · base`.
* `forall_lineReadback_eq_of_rejection_lt`, `exists_totalDegree_of_forall_lineReadback_eq`,
  `exists_totalDegree_of_iterate` — **(c)**, the final step: granularity kills the rejection
  probability outright, and GLRSW's Theorem A.9 (`exists_totalDegree_le_of_lines_lowDegree`) turns
  "every line restriction is degree-`d`" into a total-degree-`m·d` polynomial.
* `exists_lowDegreeAnalysis'` — **(d)**, Theorem 4.1.  Both GLRSW cases are formalized: for
  `δ < 1/(2⁶⁰·m log|𝔽|)` the loop runs directly from `S₁ = S`, `f⁽¹⁾ = f`; otherwise a
  preprocessing round at `γ = 2⁻²⁰` comes first.

## How the statement below differs from BSVW's printed Theorem 4.1

* `5 * d ≤ |𝔽|` rather than `d ≤ |𝔽|/3`.  Our Lemma 4.4 runs at `5d ≤ |𝔽|`; see the module
  `PCP.BSVW03.LowDegree.Lemma44`.
* The parameter conditions take GLRSW's explicit shape `|𝔽| ≥ 2^100 · m log|𝔽|` and
  `λ ≤ 1/(2^100 · m log|𝔽|)` and `δ ≤ 2^{-30}` instead of BSVW's `α`-parameterized
  `m ≤ α|𝔽|/log|𝔽|`, `λ ≤ α/(m log|𝔽|)`, `δ ≤ α`.  Reason: the schedule needs *numbers*, and
  BSVW never says what `α` is.
* The conclusion is `Δ ≤ 2^30 · δ` rather than `4δ`, which is GLRSW's constant (their
  Theorem A.7).  BSVW's printed `4δ` is the cost of a *single* round; the iteration pays for every
  round.
* `(|Y| : ℝ) ≤ |𝔽|^m` is an extra hypothesis.  BSVW's and GLRSW's `S` is literally a subset of
  `𝔽^m`; here the direction sampler is an abstract index type `Y`, so the containment has to be
  said out loud.  It is used only in the granularity step, which compares the rejection
  probability against `1/(|𝔽^m| · |S_k|)`.
* `1 ≤ m` and the derived `1 ≤ m · log|𝔽|`, again implicit in the paper.
* `IsCanonicalLineSystem L`, `∀ w, direction w ≠ 0` and the degree bound on `g` are carried from
  Lemma 4.4; see the module `PCP.BSVW03.LowDegree.Lemma44` for why each is the paper's own
  convention.
-/

namespace PCP.BSVW03
section

open DHK
open scoped BigOperators
open Probability

noncomputable section

/-! ### The line parameter is an affine function of the line coordinate -/

section Affine

variable {F : Type*} [Field F] [Fintype F]
variable {m : ℕ} {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}

omit [Fintype F] [Fintype Y] in
/-- **The canonical parametrization of a line is an *invertible* affine reparametrization of any
affine coordinate on it.**

`PCP.BSVW03.exists_param_affine` gives the affine formula `param ℓ (w + t·v) = c₀ + t·c₁`.  Two
further facts are needed by the iteration, and both follow immediately: `c₁ ≠ 0` (so `t ↦ c₀ + t·c₁`
is a *bijection* of `𝔽`, which is what lets a uniform line parameter be traded for a uniform `t`),
and the converse identity `point ℓ (c₀ + t·c₁) = w + t·v`. -/
theorem exists_param_affine_ne_zero (L : LineSystem direction) (ℓ : L.Line) (w v : Fin m → F)
    (hv : v ≠ 0) (hmem : ∀ t : F, ∃ s : F, L.point ℓ s = w + t • v) :
    ∃ c₀ c₁ : F, c₁ ≠ 0 ∧
      ∀ t : F, L.param ℓ (w + t • v) = c₀ + t * c₁ ∧
        L.point ℓ (c₀ + t * c₁) = w + t • v := by
  classical
  obtain ⟨c₀, c₁, hc⟩ := exists_param_affine L ℓ w v hmem
  have hpt : ∀ t : F, L.point ℓ (c₀ + t * c₁) = w + t • v := by
    intro t
    obtain ⟨s, hs⟩ := hmem t
    have hps : L.param ℓ (w + t • v) = s := by rw [← hs, L.param_point]
    rw [← hc t, hps, hs]
  refine ⟨c₀, c₁, ?_, fun t => ⟨hc t, hpt t⟩⟩
  intro h0
  apply hv
  have e0 := hpt 0
  have e1 := hpt 1
  rw [h0] at e0 e1
  simp only [mul_zero, add_zero, zero_smul, add_zero, one_smul] at e0 e1
  have hww : w + v = w + 0 := by rw [add_zero, ← e1, e0]
  exact add_left_cancel hww

omit [Fintype F] [Fintype Y] in
/-- The specialization of `exists_param_affine_ne_zero` to the canonical line `ℓ_{x, direction y}`
and the paper's coordinate `t ↦ x + t·direction y`. -/
theorem exists_param_affine_through (L : LineSystem direction) (x : Fin m → F) (y : Y)
    (hy : direction y ≠ 0) :
    ∃ c₀ c₁ : F, c₁ ≠ 0 ∧
      ∀ t : F,
        L.param (L.through x y) (linePoint x (direction y) t) = c₀ + t * c₁ ∧
          L.point (L.through x y) (c₀ + t * c₁) = linePoint x (direction y) t :=
  exists_param_affine_ne_zero L (L.through x y) x (direction y) hy
    (fun t => L.point_through x y t)

end Affine

/-! ### "We may assume `g = f_𝕃`" (GLRSW, proof of Theorem A.7)

`IsClosestPolynomialOracle L g f d` is a property of the *pair* `(g, f)`, so it does not survive
the correction step `f ↝ f'`.  The iteration therefore re-chooses the oracle each round with
`exists_closestPolynomialOracle`; for that to be legal, re-choosing must not *raise* the rejection
probability.  That is what this section proves. -/

section Wlog

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    Probability.avg (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq F] [Fintype Y] in
/-- **Drawing a uniform point is the same as drawing a uniform line and a uniform point on it.**

For a fixed direction `v`, the map `(w, j) ↦ w + j·v` pushes the uniform distribution on
`𝔽^m × 𝔽` forward to the uniform distribution on `𝔽^m` — because for each fixed `j` the
translation `w ↦ w + j·v` is a bijection.  Averaging in the other order gives the statement. -/
theorem eventProb_eq_avg_linePoint (v : Fin m → F) (E : (Fin m → F) → Prop) :
    eventProb E =
      Probability.avg (fun w : Fin m → F => eventProb (fun j : F => E (linePoint w v j))) := by
  classical
  have h1 : eventProb (fun s : (Fin m → F) × F => E (linePoint s.1 v s.2)) =
      Probability.avg (fun w : Fin m → F => eventProb (fun j : F => E (linePoint w v j))) :=
    eventProb_prod_eq_avg_left (fun w (j : F) => E (linePoint w v j))
  have h2 : eventProb (fun s : (Fin m → F) × F => E (linePoint s.1 v s.2)) =
      Probability.avg (fun j : F => eventProb (fun w : Fin m → F => E (linePoint w v j))) :=
    eventProb_prod_eq_avg_right (fun w (j : F) => E (linePoint w v j))
  have h3 : ∀ j : F, eventProb (fun w : Fin m → F => E (linePoint w v j)) = eventProb E :=
    fun j => eventProb_equiv (Equiv.addRight (j • v)) _ _ (fun _ => Iff.rfl)
  rw [← h1, h2, Probability.avg_eq_of_const h3, avg_const]

omit [DecidableEq F] [Fintype Y] in
/-- **The per-direction rejection rate is the average, over lines in that direction, of the
line's disagreement density.**

This is the identity that makes "the closest-polynomial oracle minimizes the test's rejection
probability" a one-line consequence of the *per-line* minimality that
`IsClosestPolynomialOracle` asserts. -/
theorem directionRejectionRate_eq_avg_lineDisagreement
    (L : LineSystem direction) (hL : IsCanonicalLineSystem L)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (y : Y) (hy : direction y ≠ 0) :
    directionRejectionRate L f g y =
      Probability.avg (fun w : Fin m → F =>
        eventProb (fun t : F =>
          (g (L.through w y)).eval t ≠ f (L.point (L.through w y) t))) := by
  classical
  rw [directionRejectionRate,
    eventProb_eq_avg_linePoint (direction y)
      (fun x => lineReadback L g (L.through x y) x ≠ f x)]
  refine Probability.avg_eq_of_const fun w => ?_
  obtain ⟨c₀, c₁, hc₁, hc⟩ := exists_param_affine_through L w y hy
  have hstep : ∀ j : F,
      (lineReadback L g (L.through (linePoint w (direction y) j) y)
          (linePoint w (direction y) j) ≠ f (linePoint w (direction y) j)) ↔
        ((g (L.through w y)).eval (c₀ + j * c₁) ≠
          f (L.point (L.through w y) (c₀ + j * c₁))) := by
    intro j
    rw [hL w y j, lineReadback, (hc j).1, (hc j).2]
  refine (eventProb_equiv (Equiv.refl F) _
    (fun j : F => (g (L.through w y)).eval (c₀ + j * c₁) ≠
      f (L.point (L.through w y) (c₀ + j * c₁))) hstep).trans ?_
  exact eventProb_equiv ((Equiv.mulRight₀ c₁ hc₁).trans (Equiv.addLeft c₀)) _ _ fun _ => Iff.rfl

omit [DecidableEq F] [Fintype Y] in
/-- **GLRSW's "we may assume `g = f_𝕃`"** (proof of Theorem A.7): replacing the oracle by
one that is closest to `f` on every line can only lower the test's rejection probability. -/
theorem ldTestRejectionProbOn_le_of_isClosestPolynomialOracle
    (L : LineSystem direction) (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (f : (Fin m → F) → F) {d : ℕ} {g g' : L.Line → Polynomial F}
    (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d) (hclosest : IsClosestPolynomialOracle L g' f d)
    (T : Finset Y) [Nonempty {y : Y // y ∈ T}] :
    ldTestRejectionProbOn L T f g' ≤ ldTestRejectionProbOn L T f g := by
  rw [← subRejectionProb_subtype_val, ← subRejectionProb_subtype_val,
    subRejectionProb_eq_avg_directionRejectionRate,
    subRejectionProb_eq_avg_directionRejectionRate]
  refine Probability.avg_le_avg' fun z => ?_
  rw [directionRejectionRate_eq_avg_lineDisagreement L hL f g' z.1 (hdir z.1),
    directionRejectionRate_eq_avg_lineDisagreement L hL f g z.1 (hdir z.1)]
  exact Probability.avg_le_avg' fun w => hclosest (L.through w z.1) (g (L.through w z.1)) (hdeg _)

/-! ### The relative Hamming distance is a pseudometric -/

omit [Field F] [DecidableEq F] [Fintype Y] in
@[simp] theorem tableDistance_self (f : (Fin m → F) → F) : tableDistance f f = 0 := by
  have h : (fun x : Fin m → F => f x ≠ f x) = fun _ : Fin m → F => False := by
    funext x; simp
  rw [tableDistance, h, eventProb_false]

omit [Field F] [Fintype Y] in
theorem tableDistance_trans (f₁ f₂ f₃ : (Fin m → F) → F) :
    tableDistance f₁ f₃ ≤ tableDistance f₁ f₂ + tableDistance f₂ f₃ := by
  have h := eventProb_union3_le (Ω := Fin m → F)
    (Bad := fun x => f₁ x ≠ f₃ x) (A := fun x => f₁ x ≠ f₂ x) (B := fun x => f₂ x ≠ f₃ x)
    (C := fun _ => False) ?_
  · simpa [tableDistance] using h
  · intro x hx
    by_cases h12 : f₁ x = f₂ x
    · exact Or.inr (Or.inl (by rw [← h12]; exact hx))
    · exact Or.inl h12

end Wlog

/-! ### (a) Lemma 4.4 with the constant exposed

`exists_oneRoundCorrection_four_mul` hides its constant behind an `∃ c, 0 < c ∧ …`.  GLRSW's
parameter schedule needs the actual number `2^40`, so we re-assemble the same statement from the
same three components, keeping the constant explicit.  Nothing new is proved here; this is
`exists_oneRoundCorrection` with `c` written out. -/

section OneRound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] {direction : Y → (Fin m → F)}

/-- **Lemma 4.4, with the constant `2^40` explicit.**  See `exists_oneRoundCorrection` for
the statement's provenance and for every way it departs from BSVW's printed Lemma 4.4. -/
theorem oneRoundCorrection_explicit {d : ℕ} {lambda δ γ δ' : ℝ}
    (L : LineSystem direction) (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (T : Finset Y)
    (hL : IsCanonicalLineSystem L) (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hclosest : IsClosestPolynomialOracle L g f d) (hdir : ∀ w : Y, direction w ≠ 0)
    (hd : 5 * d ≤ Fintype.card F) (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hcardY : (Fintype.card Y : ℝ) ≤ 2 * (T.card : ℝ))
    (hγhalf : γ ≤ 1 / 2) (hδ' : 0 < δ') (hδγ : γ * δ' = δ)
    (hδ'le : δ' ≤ 1 / 2 ^ 20) (hrej : ldTestRejectionProbOn L T f g ≤ δ) :
    ∃ (f' : (Fin m → F) → F) (T' : Finset Y),
      T' ⊆ T ∧
      (1 - γ) * (T.card : ℝ) ≤ (T'.card : ℝ) ∧
      tableDistance f' f ≤ 4 * δ ∧
      ldTestRejectionProbOn L T' f' g ≤ 2 ^ 40 * (lambda + 1 / (Fintype.card F : ℝ)) * δ' := by
  classical
  set T' : Finset Y := T.filter (fun y => directionRejectionRate L f g y ≤ δ') with hT'def
  have hsub : T' ⊆ T := Finset.filter_subset _ _
  have hTne : T.Nonempty := nonempty_of_card_le_two_mul hcardY
  have hitem1 : (1 - γ) * (T.card : ℝ) ≤ (T'.card : ℝ) :=
    card_goodDirections_ge L f g hTne hδ' (by rw [hδγ]; exact hrej)
  have hcardT' : (Fintype.card Y : ℝ) ≤ 4 * (T'.card : ℝ) :=
    card_le_four_mul_of_le_two_mul hγhalf (Nat.cast_nonneg _) hcardY hitem1
  have : Nonempty {y : Y // y ∈ T'} := by
    obtain ⟨y₀, hy₀⟩ := nonempty_of_card_le_four_mul hcardT'
    exact ⟨⟨y₀, hy₀⟩⟩
  refine ⟨correctedTable L g (Subtype.val : {y : Y // y ∈ T'} → Y), T', hsub, hitem1, ?_, ?_⟩
  · have hδnn : 0 ≤ δ := le_trans (ldTestRejectionProbOn_nonneg L T f g) hrej
    refine (tableDistance_correctedTable_le_of_subset L f g hsub (by linarith) hitem1 hrej).trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - γ)]
    nlinarith
  · refine ldTestRejectionProbOn_correctedTable_le L hL g f hdeg hd hclosest hbias hlambda T'
      (fun w _ => hdir w) hcardT' ?_ hδ' hδ'le
    intro y hy
    rw [hT'def, Finset.mem_filter] at hy
    exact hy.2

end OneRound

/-! ### The round arithmetic

GLRSW's schedule, translated into the parametrization of Lemma 4.4 used here.  GLRSW's round
parameter `γᵢ` is our `δ'` and their `δᵢ/γᵢ` is our `γ`; concretely, at round `i` we run
Lemma 4.4 with

* `γ  = 1/(2¹⁰·N)`               (constant across rounds — this is what makes `|Sᵢ|` telescope),
* `δ' = (1/2)^i · base · 2¹⁰·N`  (so that `γ·δ' = (1/2)^i · base = δᵢ`).

The two lemmas below are the two numeric side-conditions this choice has to meet. -/

section RoundArithmetic

/-- Lemma 4.4's hypothesis `δ' ≤ 2^{-20}` holds throughout the schedule. -/
theorem round_delta'_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) {base : ℝ} (hbase0 : 0 < base)
    (hbase : base ≤ 1 / (2 ^ 30 * (N : ℝ))) (i : ℕ) :
    (1 / 2 : ℝ) ^ i * base * (2 ^ 10 * (N : ℝ)) ≤ 1 / 2 ^ 20 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpow : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfac : (0 : ℝ) < 2 ^ 10 * (N : ℝ) := by positivity
  calc (1 / 2 : ℝ) ^ i * base * (2 ^ 10 * (N : ℝ))
      = (1 / 2 : ℝ) ^ i * (base * (2 ^ 10 * (N : ℝ))) := by ring
    _ ≤ 1 * (base * (2 ^ 10 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = base * (2 ^ 10 * (N : ℝ)) := by ring
    _ ≤ (1 / (2 ^ 30 * (N : ℝ))) * (2 ^ 10 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hbase hfac.le
    _ = 1 / 2 ^ 20 := by field_simp

/-- Lemma 4.4's item 3 output at round `i` is at most the round-`i+1` budget. -/
theorem round_output_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) {e base : ℝ}
    (he : e ≤ 1 / (2 ^ 51 * (N : ℝ))) (hbase0 : 0 ≤ base) (i : ℕ) :
    2 ^ 40 * e * ((1 / 2 : ℝ) ^ i * base * (2 ^ 10 * (N : ℝ))) ≤ (1 / 2 : ℝ) ^ (i + 1) * base := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hB : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i * base := by positivity
  have h2 : 2 ^ 50 * (N : ℝ) * e ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 ^ 50 * (N : ℝ))
    have hval : (2 ^ 50 * (N : ℝ)) * (1 / (2 ^ 51 * (N : ℝ))) = 1 / 2 := by
      field_simp
    calc 2 ^ 50 * (N : ℝ) * e ≤ (2 ^ 50 * (N : ℝ)) * (1 / (2 ^ 51 * (N : ℝ))) := hmul
      _ = 1 / 2 := hval
  calc 2 ^ 40 * e * ((1 / 2 : ℝ) ^ i * base * (2 ^ 10 * (N : ℝ)))
      = (2 ^ 50 * (N : ℝ) * e) * ((1 / 2 : ℝ) ^ i * base) := by ring
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ i * base) := mul_le_mul_of_nonneg_right h2 hB
    _ = (1 / 2 : ℝ) ^ (i + 1) * base := by rw [pow_succ]; ring

end RoundArithmetic

/-! ### (b) The induction -/

section Iterate

/-- **The iteration in GLRSW's proof of Theorem A.7.**

Starting from a table `f₁`, a direction set `S₁` still holding at least a `1 - 2^{-10}` fraction of
`Y`, and an oracle witnessing rejection probability at most `base`, `i` rounds of Lemma 4.4 produce
a table whose rejection probability is at most `2^{-i} · base` — while the direction set shrinks
only by the fixed factor `1 - 1/(2¹⁰N)` per round and the accumulated distance telescopes.

The oracle is **re-chosen every round** (`exists_closestPolynomialOracle`), because
`IsClosestPolynomialOracle L g f d` is a property of the pair and does not survive `f ↝ f'`; the
re-choice is legal by `ldTestRejectionProbOn_le_of_isClosestPolynomialOracle`.  GLRSW suppress this
by writing `f_𝕃` for the oracle at every round. -/
theorem exists_iterate_rounds
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Y : Type*} [Fintype Y] [Nonempty Y] {m d : ℕ} {lambda : ℝ}
    {direction : Y → (Fin m → F)} (L : LineSystem direction)
    (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (hd : 5 * d ≤ Fintype.card F) (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    {N : ℕ} (hN : 1 ≤ N)
    (hsmall : lambda + 1 / (Fintype.card F : ℝ) ≤ 1 / (2 ^ 51 * (N : ℝ)))
    {base : ℝ} (hbase0 : 0 < base) (hbase : base ≤ 1 / (2 ^ 30 * (N : ℝ)))
    (f₁ : (Fin m → F) → F) (S₁ : Finset Y)
    (hS₁ : (1 - 1 / 2 ^ 10) * (Fintype.card Y : ℝ) ≤ (S₁.card : ℝ))
    (g₁ : L.Line → Polynomial F) (hg₁ : ∀ ℓ, (g₁ ℓ).natDegree ≤ d)
    (hrej₁ : ldTestRejectionProbOn L S₁ f₁ g₁ ≤ base) :
    ∀ i : ℕ, i ≤ 2 * N →
      ∃ (f' : (Fin m → F) → F) (S' : Finset Y) (g' : L.Line → Polynomial F),
        S' ⊆ S₁ ∧
        (1 - 1 / (2 ^ 10 * (N : ℝ))) ^ i * (1 - 1 / 2 ^ 10) * (Fintype.card Y : ℝ) ≤
          (S'.card : ℝ) ∧
        tableDistance f' f₁ ≤ ∑ j ∈ Finset.range i, 4 * ((1 / 2 : ℝ) ^ j * base) ∧
        (∀ ℓ, (g' ℓ).natDegree ≤ d) ∧
        ldTestRejectionProbOn L S' f' g' ≤ (1 / 2 : ℝ) ^ i * base := by
  classical
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hγpos : (0 : ℝ) < 1 / (2 ^ 10 * (N : ℝ)) := by positivity
  have hγhalf : 1 / (2 ^ 10 * (N : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcardY0 : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨f₁, S₁, g₁, subset_rfl, by simpa using hS₁, by simp, hg₁, by simpa using hrej₁⟩
  | succ i ih =>
    intro hi
    obtain ⟨f', S', g', hsub', hcard', hdist', hdeg', hrej'⟩ := ih (Nat.le_of_succ_le hi)
    -- The direction set is still at least `0.9|Y|`, hence Lemma 4.4's size condition holds.
    have hsched := schedule_card_lower_bound hN (Nat.le_of_succ_le hi)
    have hbig : (9 / 10 : ℝ) * (Fintype.card Y : ℝ) ≤ (S'.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsched hcardY0
      linarith
    have hcardY2 : (Fintype.card Y : ℝ) ≤ 2 * (S'.card : ℝ) := by linarith
    have hne : Nonempty {y : Y // y ∈ S'} := by
      obtain ⟨y₀, hy₀⟩ := nonempty_of_card_le_two_mul hcardY2
      exact ⟨⟨y₀, hy₀⟩⟩
    -- Re-choose the oracle so that it is closest to the *current* table.
    obtain ⟨g'', hg''deg, hg''closest⟩ := exists_closestPolynomialOracle L f' d
    have hrej'' : ldTestRejectionProbOn L S' f' g'' ≤ (1 / 2 : ℝ) ^ i * base :=
      le_trans (ldTestRejectionProbOn_le_of_isClosestPolynomialOracle L hL hdir f' hdeg'
        hg''closest S') hrej'
    -- One round of Lemma 4.4.
    obtain ⟨f'', S'', hsub'', hcard'', hdist'', hrejnew⟩ :=
      oneRoundCorrection_explicit (γ := 1 / (2 ^ 10 * (N : ℝ)))
        (δ' := (1 / 2 : ℝ) ^ i * base * (2 ^ 10 * (N : ℝ))) (δ := (1 / 2 : ℝ) ^ i * base)
        L f' g'' S' hL hg''deg hg''closest hdir hd hlambda hbias hcardY2 hγhalf
        (by positivity) (by field_simp) (round_delta'_le hNR hbase0 hbase i) hrej''
    refine ⟨f'', S'', g'', hsub''.trans hsub', ?_, ?_, hg''deg, ?_⟩
    · have hrw : (1 - 1 / (2 ^ 10 * (N : ℝ))) ^ (i + 1) * (1 - 1 / 2 ^ 10) *
          (Fintype.card Y : ℝ) =
          (1 - 1 / (2 ^ 10 * (N : ℝ))) *
            ((1 - 1 / (2 ^ 10 * (N : ℝ))) ^ i * (1 - 1 / 2 ^ 10) * (Fintype.card Y : ℝ)) := by
        rw [pow_succ]; ring
      rw [hrw]
      exact le_trans
        (mul_le_mul_of_nonneg_left hcard' (by linarith : (0 : ℝ) ≤ 1 - 1 / (2 ^ 10 * (N : ℝ))))
        hcard''
    · rw [Finset.sum_range_succ]
      exact le_trans (tableDistance_trans f'' f' f₁) (by linarith [hdist'', hdist'])
    · exact hrejnew.trans (round_output_le hNR hsmall hbase0.le i)

end Iterate

/-! ### (c) The final step: granularity, then the characterization

The test's rejection probability is an integer multiple of `1/(|𝔽^m|·|S_k|)`, so once it is
*below* that quantity it is zero — the test then never rejects, and every line restriction of the
corrected table is a degree-`d` polynomial.  GLRSW's Theorem A.9
(`exists_totalDegree_le_of_lines_lowDegree`) turns
that into a polynomial of total degree `m·d`. -/

section Endgame

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] {direction : Y → (Fin m → F)}

omit [Fintype Y] [Nonempty Y] in
/-- **Granularity** (GLRSW, proof of Theorem A.7).  A rejection probability strictly below
`1/(|𝔽^m|·|T|)` is zero, i.e. the test never rejects. -/
theorem forall_lineReadback_eq_of_rejection_lt (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) (T : Finset Y)
    (h : ldTestRejectionProbOn L T f g < 1 / ((Fintype.card F : ℝ) ^ m * (T.card : ℝ))) :
    ∀ x : Fin m → F, ∀ y ∈ T, lineReadback L g (L.through x y) x = f x := by
  classical
  have hcard : ((Fintype.card ((Fin m → F) × {y : Y // y ∈ T}) : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ m * (T.card : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_coe]
  have hzero := forall_not_of_eventProb_lt_one_div
    (fun s : (Fin m → F) × {y : Y // y ∈ T} =>
      lineReadback L g (L.through s.1 s.2.1) s.1 ≠ f s.1) (by rw [hcard]; exact h)
  intro x y hy
  simpa using hzero (x, ⟨y, hy⟩)

/-- **From "the test never rejects" to a polynomial of total degree `m·d`.**

Every restriction of `f` to a line `ℓ_{x,y}` with `y ∈ T` is the degree-`d` polynomial `g(ℓ)`
read through the affine reparametrization of `exists_param_affine_ne_zero`; GLRSW's Theorem A.9
then assembles those restrictions into a single `m·d`-total-degree polynomial. -/
theorem exists_totalDegree_of_forall_lineReadback_eq (L : LineSystem direction)
    (hL : IsCanonicalLineSystem L) {lambda : ℝ}
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    {T : Finset Y} (hT : (1 + lambda) / 2 * (Fintype.card Y : ℝ) < (T.card : ℝ))
    (f : (Fin m → F) → F) {d : ℕ} (g : L.Line → Polynomial F) (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (h : ∀ x : Fin m → F, ∀ y ∈ T, lineReadback L g (L.through x y) x = f x) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d ∧ ∀ x, f x = MvPolynomial.eval x P := by
  refine exists_totalDegree_le_of_lines_lowDegree hbias hT f d ?_
  intro x y hy
  obtain ⟨p, hp, hpe⟩ := exists_linePoly L g (L.through x y) (hdeg _) x (direction y)
    (fun t => L.point_through x y t)
  refine ⟨p, hp, fun t => ?_⟩
  have hx := h (linePoint x (direction y) t) y hy
  rw [hL x y t] at hx
  rw [hpe t]
  exact hx.symm

/-- The granularity comparison, as pure arithmetic: `2^{-2N}·base` is below `1/(P·S)` whenever
`S ≤ P ≤ 2^N` and `base < 1`. -/
theorem pow_half_mul_lt_one_div {N : ℕ} {P S base : ℝ}
    (hP : 0 < P) (hS : 0 < S) (hSP : S ≤ P) (hPN : P ≤ 2 ^ N) (hbase1 : base < 1) :
    (1 / 2 : ℝ) ^ (2 * N) * base < 1 / (P * S) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1 : (1 / 2 : ℝ) ^ (2 * N) = 1 / ((2 : ℝ) ^ N * (2 : ℝ) ^ N) := by
    rw [two_mul, pow_add, div_pow, one_pow]
    field_simp
  have h2 : P * S ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ N := by nlinarith
  have h3 : 1 / ((2 : ℝ) ^ N * (2 : ℝ) ^ N) ≤ 1 / (P * S) :=
    one_div_le_one_div_of_le (by positivity) h2
  have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * N) := by positivity
  nlinarith

/-- **(b) + (c) combined.**  `2⌈m log|𝔽|⌉` rounds of correction, followed by granularity and the
low-degree characterization: the final table *is* a polynomial of total degree `m·d`, and it sits
within `8·base` of the table the iteration started from. -/
theorem exists_totalDegree_of_iterate {d : ℕ} {lambda : ℝ} (L : LineSystem direction)
    (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (hd : 5 * d ≤ Fintype.card F) (hlambda : 0 ≤ lambda) (hlamhalf : lambda ≤ 1 / 2)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    {N : ℕ} (hN : 1 ≤ N)
    (hsmall : lambda + 1 / (Fintype.card F : ℝ) ≤ 1 / (2 ^ 51 * (N : ℝ)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ m)
    (hcardpow : (Fintype.card F : ℝ) ^ m ≤ 2 ^ N)
    {base : ℝ} (hbase0 : 0 < base) (hbase1 : base < 1)
    (hbase : base ≤ 1 / (2 ^ 30 * (N : ℝ)))
    (f₁ : (Fin m → F) → F) (S₁ : Finset Y)
    (hS₁ : (1 - 1 / 2 ^ 10) * (Fintype.card Y : ℝ) ≤ (S₁.card : ℝ))
    (g₁ : L.Line → Polynomial F) (hg₁ : ∀ ℓ, (g₁ ℓ).natDegree ≤ d)
    (hrej₁ : ldTestRejectionProbOn L S₁ f₁ g₁ ≤ base) :
    ∃ (f' : (Fin m → F) → F) (P : MvPolynomial (Fin m) F),
      P.totalDegree ≤ m * d ∧ (∀ x, f' x = MvPolynomial.eval x P) ∧
        tableDistance f' f₁ ≤ 8 * base := by
  obtain ⟨f', S', g', _, hcard, hdist, hdeg, hrej⟩ :=
    exists_iterate_rounds L hL hdir hd hlambda hbias hN hsmall hbase0 hbase f₁ S₁ hS₁ g₁ hg₁ hrej₁
      (2 * N) le_rfl
  have hcardY0 : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsched := schedule_card_lower_bound hN (le_refl (2 * N))
  have hbig : (9 / 10 : ℝ) * (Fintype.card Y : ℝ) ≤ (S'.card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsched hcardY0.le
    linarith
  have hS'pos : (0 : ℝ) < (S'.card : ℝ) := by linarith
  have hS'le : (S'.card : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by
    refine le_trans ?_ hcardY
    have hle : S'.card ≤ Fintype.card Y := Finset.card_le_univ S'
    exact_mod_cast hle
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hgran : ldTestRejectionProbOn L S' f' g' <
      1 / ((Fintype.card F : ℝ) ^ m * (S'.card : ℝ)) :=
    lt_of_le_of_lt hrej (pow_half_mul_lt_one_div (pow_pos hFpos m) hS'pos hS'le hcardpow hbase1)
  have hT : (1 + lambda) / 2 * (Fintype.card Y : ℝ) < (S'.card : ℝ) := by nlinarith
  obtain ⟨P, hPdeg, hPeq⟩ := exists_totalDegree_of_forall_lineReadback_eq L hL hbias hT f' g' hdeg
    (forall_lineReadback_eq_of_rejection_lt L f' g' S' hgran)
  exact ⟨f', P, hPdeg, hPeq, hdist.trans (sum_geometric_halving_le hbase0.le (2 * N))⟩

end Endgame

/-! ### (d) Theorem 4.1 -/

section Main

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] {direction : Y → (Fin m → F)}

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- `|𝔽|^m ≤ 2^N` whenever `m log₂|𝔽| ≤ N`.  This is the comparison behind GLRSW's
`2^{-k} < |𝔽|^{-2m}`. -/
theorem card_pow_le_two_pow {N : ℕ} (h : (m : ℝ) * fieldBitSize F ≤ (N : ℝ)) :
    (Fintype.card F : ℝ) ^ m ≤ 2 ^ N := by
  have hc : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card F : ℝ) = (2 : ℝ) ^ (fieldBitSize F) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hc).symm
  calc (Fintype.card F : ℝ) ^ m = ((2 : ℝ) ^ (fieldBitSize F)) ^ m := by rw [← h1]
    _ = (2 : ℝ) ^ ((m : ℝ) * fieldBitSize F) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (fieldBitSize F)) m, ← Real.rpow_mul (by norm_num),
          mul_comm]
    _ ≤ (2 : ℝ) ^ ((N : ℝ)) := (Real.rpow_le_rpow_left_iff (by norm_num)).mpr h
    _ = (2 : ℝ) ^ N := Real.rpow_natCast 2 N

omit [Nonempty Y] in
/-- The test run over all of `Y` *is* the test run over `Finset.univ`. -/
theorem ldTestRejectionProbOn_univ (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) :
    ldTestRejectionProbOn L Finset.univ f g = ldTestRejectionProb L f g :=
  eventProb_equiv
    ((Equiv.refl (Fin m → F)).prodCongr (Equiv.subtypeUnivEquiv Finset.mem_univ)) _ _
    fun _ => Iff.rfl

/-- The bound `λ + 1/|𝔽| ≤ 1/(2⁵¹N)` that the schedule needs, from GLRSW's two smallness
hypotheses `λ ≤ 1/(2¹⁰⁰·n)` and `|𝔽| ≥ 2¹⁰⁰·n` together with `N ≤ 2n`. -/
theorem lambda_add_inv_le {n lam c : ℝ} {N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ (N : ℝ))
    (hNn : (N : ℝ) ≤ 2 * n) (hlam : lam ≤ 1 / (2 ^ 100 * n)) (hc : 2 ^ 100 * n ≤ c) :
    lam + 1 / c ≤ 1 / (2 ^ 51 * (N : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : 1 / c ≤ 1 / (2 ^ 100 * n) := one_div_le_one_div_of_le (by positivity) hc
  have hsame : 1 / (2 ^ 100 * n) + 1 / (2 ^ 100 * n) = 2 / (2 ^ 100 * n) := by ring
  have h2 : 1 / (2 ^ 100 * n) + 1 / (2 ^ 100 * n) ≤ 1 / (2 ^ 51 * (N : ℝ)) := by
    rw [hsame, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

set_option maxRecDepth 4096 in
/-- The distance accounting of the `δ ≥ 1/(2⁶⁰n)` case of GLRSW's proof: the
preprocessing round costs `4δ` and the loop costs `8/(2⁷⁹n)`, which is below `δ`. -/
theorem caseB_distance_le {n δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ)
    (hcase : 1 / (2 ^ 60 * n) < δ) :
    8 * (1 / (2 ^ 79 * n)) + 4 * δ ≤ 2 ^ 30 * δ := by
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : 1 < δ * (2 ^ 60 * n) := by
    exact (div_lt_iff₀ (mul_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) 60) hnpos)).mp hcase
  have h2 : 8 * (1 / (2 ^ 79 * n)) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ (mul_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) 79) hnpos)]
    calc
      (8 : ℝ) = 8 * 1 := (mul_one _).symm
      _ ≤ 8 * (δ * (2 ^ 60 * n)) := mul_le_mul_of_nonneg_left h1.le (by norm_num)
      _ = δ * ((8 * 2 ^ 60) * n) := by ring
      _ ≤ δ * (2 ^ 79 * n) := by
        apply mul_le_mul_of_nonneg_left _ hδ0.le
        apply mul_le_mul_of_nonneg_right _ hnpos.le
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by decide)
  calc
    _ ≤ δ + 4 * δ := add_le_add_left h2 _
    _ = 5 * δ := by ring
    _ ≤ 2 ^ 30 * δ := by
      have hpow : (2 : ℝ) ^ 3 ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact mul_le_mul_of_nonneg_right ((show (5 : ℝ) ≤ 2 ^ 3 by norm_num).trans hpow) hδ0.le

set_option maxRecDepth 4096 in
/-- **Theorem 4.1 (Low Degree Analysis)** of BSVW, in the form GLRSW's Theorem A.7 proves it,
specialized to `t = 1`.

> Assume `5d ≤ |𝔽|`, `|𝔽| ≥ 2¹⁰⁰ · m log|𝔽|`, and `λ ≤ 1/(2¹⁰⁰ · m log|𝔽|)`.  Let the direction
> sampler be `λ`-biased.  If `Pr[LDTest^{f,g} accepts] ≥ 1 - δ` with `0 < δ ≤ 2^{-30}`, then `f` is
> `2³⁰δ`-close to a polynomial of total degree `m·d`.

Every departure from BSVW's printed statement is listed in the module docstring. -/
theorem exists_lowDegreeAnalysis' {d : ℕ} {lambda δ : ℝ} (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F)
    (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (hm : 1 ≤ m) (hd : 5 * d ≤ Fintype.card F) (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hFbig : 2 ^ 100 * ((m : ℝ) * fieldBitSize F) ≤ (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤ 1 / (2 ^ 100 * ((m : ℝ) * fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ m)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2 ^ 30)
    (hrej : ldTestRejectionProb L f g ≤ δ) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d ∧
      eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P) ≤ 2 ^ 30 * δ := by
  classical
  have hcardY0 : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
  have hFcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hFcard2R : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFcard2
  have hbits : (1 : ℝ) ≤ fieldBitSize F := by
    rw [fieldBitSize, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hFcard2R
  set n : ℝ := (m : ℝ) * fieldBitSize F with hndef
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hndef]
    exact one_le_mul_of_one_le_of_one_le hm1 hbits
  have hnpos : (0 : ℝ) < n := by linarith
  set N : ℕ := ⌈n⌉₊ with hNdef
  have hnN : n ≤ (N : ℝ) := Nat.le_ceil n
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr hnpos
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN2 : (N : ℝ) ≤ 2 * n := by
    have := Nat.ceil_lt_add_one (le_of_lt hnpos)
    rw [← hNdef] at this
    linarith
  have hsmall : lambda + 1 / (Fintype.card F : ℝ) ≤ 1 / (2 ^ 51 * (N : ℝ)) :=
    lambda_add_inv_le hn1 hN1R hN2 hlam hFbig
  have hcardpow : (Fintype.card F : ℝ) ^ m ≤ 2 ^ N := card_pow_le_two_pow (by linarith)
  have hlamhalf : lambda ≤ 1 / 2 := by
    have : 1 / (2 ^ 100 * n) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have hδ1 : δ < 1 := by norm_num at hδ ⊢; linarith
  -- The test over all of `Y` is the test over `Finset.univ`.
  have hrejU : ldTestRejectionProbOn L Finset.univ f g ≤ δ := by
    rw [ldTestRejectionProbOn_univ]; exact hrej
  have hunivcard : ((Finset.univ : Finset Y).card : ℝ) = (Fintype.card Y : ℝ) := by
    rw [Finset.card_univ]
  have hcardYuniv : (Fintype.card Y : ℝ) ≤ 2 * ((Finset.univ : Finset Y).card : ℝ) := by
    rw [hunivcard]; linarith
  have hSuniv : (1 - 1 / 2 ^ 10) * (Fintype.card Y : ℝ) ≤
      ((Finset.univ : Finset Y).card : ℝ) := by
    rw [hunivcard]; linarith
  by_cases hcase : δ ≤ 1 / (2 ^ 60 * n)
  · -- **The `δ < 1/(2⁶⁰n)` case**: no preprocessing.
    have hbase : δ ≤ 1 / (2 ^ 30 * (N : ℝ)) := by
      refine hcase.trans (one_div_le_one_div_of_le (by linarith) ?_)
      linarith
    obtain ⟨f', P, hPdeg, hPeq, hdist⟩ :=
      exists_totalDegree_of_iterate L hL hdir hd hlambda hlamhalf hbias hN1 hsmall hcardY hcardpow
        hδ0 hδ1 hbase f Finset.univ hSuniv g hdeg hrejU
    refine ⟨P, hPdeg, ?_⟩
    have hev : eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P) =
        tableDistance f' f := by
      refine eventProb_equiv (Equiv.refl _) _ (fun x : Fin m → F => f' x ≠ f x) fun x => ?_
      rw [← hPeq x]
      exact ne_comm
    rw [hev]
    linarith
  · -- **The `δ ≥ 1/(2⁶⁰n)` case**: one preprocessing round at
    -- `γ = 2^{-20}`, then the same loop from `base = 1/(2⁷⁹n)`.
    rw [not_le] at hcase
    have hne : Nonempty {y : Y // y ∈ (Finset.univ : Finset Y)} :=
      ⟨⟨Classical.arbitrary Y, Finset.mem_univ _⟩⟩
    obtain ⟨g₀, hg₀deg, hg₀closest⟩ := exists_closestPolynomialOracle L f d
    have hrej₀ : ldTestRejectionProbOn L Finset.univ f g₀ ≤ δ :=
      le_trans (ldTestRejectionProbOn_le_of_isClosestPolynomialOracle L hL hdir f hdeg hg₀closest
        Finset.univ) hrejU
    have hδ20 : 2 ^ 20 * δ ≤ 1 / 2 ^ 10 := by
      rw [show (1 : ℝ) / 2 ^ 10 = 2 ^ 20 * (1 / 2 ^ 30) by norm_num]
      linarith
    obtain ⟨f₁, S₁, _, hcard₁, hdist₁, hrej₁⟩ :=
      oneRoundCorrection_explicit (γ := 2 ^ 20 * δ) (δ' := 1 / 2 ^ 20) (δ := δ)
        L f g₀ Finset.univ hL hg₀deg hg₀closest hdir hd hlambda hbias hcardYuniv
        (by linarith) (by norm_num) (by ring) (le_refl _) hrej₀
    rw [hunivcard] at hcard₁
    have hS₁ : (1 - 1 / 2 ^ 10) * (Fintype.card Y : ℝ) ≤ (S₁.card : ℝ) := by
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hδ20 1) (Nat.cast_nonneg _)).trans hcard₁
    -- The preprocessing round lands the rejection probability below `1/(2⁷⁹n)`.
    have hbase0 : (0 : ℝ) < 1 / (2 ^ 79 * n) := by positivity
    have hbaserej : ldTestRejectionProbOn L S₁ f₁ g₀ ≤ 1 / (2 ^ 79 * n) := by
      refine hrej₁.trans ?_
      have hlin : 2 ^ 40 * (lambda + 1 / (Fintype.card F : ℝ)) * (1 / 2 ^ 20) =
          2 ^ 20 * (lambda + 1 / (Fintype.card F : ℝ)) := by ring
      rw [hlin]
      have hinv : 1 / (Fintype.card F : ℝ) ≤ 1 / (2 ^ 100 * n) :=
        one_div_le_one_div_of_le (by positivity) hFbig
      have hsum : lambda + 1 / (Fintype.card F : ℝ) ≤ 1 / (2 ^ 100 * n) + 1 / (2 ^ 100 * n) := by
        linarith
      have hval : 2 ^ 20 * (1 / (2 ^ 100 * n) + 1 / (2 ^ 100 * n)) = 1 / (2 ^ 79 * n) := by
        field_simp
        ring
      linarith
    have hbase1 : 1 / (2 ^ 79 * n) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hbase : 1 / (2 ^ 79 * n) ≤ 1 / (2 ^ 30 * (N : ℝ)) := by
      refine one_div_le_one_div_of_le (by linarith) ?_
      linarith
    obtain ⟨f', P, hPdeg, hPeq, hdist⟩ :=
      exists_totalDegree_of_iterate L hL hdir hd hlambda hlamhalf hbias hN1 hsmall hcardY hcardpow
        hbase0 hbase1 hbase f₁ S₁ hS₁ g₀ hg₀deg hbaserej
    refine ⟨P, hPdeg, ?_⟩
    have hev : eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P) =
        tableDistance f' f := by
      refine eventProb_equiv (Equiv.refl _) _ (fun x : Fin m → F => f' x ≠ f x) fun x => ?_
      rw [← hPeq x]
      exact ne_comm
    rw [hev]
    refine le_trans (tableDistance_trans f' f₁ f) ?_
    have := caseB_distance_le hn1 hδ0 hcase
    linarith

/-- **Theorem 4.1 (Low Degree Analysis)** of BSVW, in BSVW's own `∃ α`-parameterized
phrasing:

> There exists a universal constant `α > 0` such that the following holds.  Let `d ≤ |𝔽|/3`,
> `m ≤ α|𝔽|/log|𝔽|`, `S ⊆ 𝔽^m` be a `λ`-biased set for `λ ≤ α/(m log|𝔽|)`, and `δ ≤ α`.  If
> `Pr[LDTest_S^{f,g} accepts] ≥ 1 - δ`, then `f` has distance at most `4δ` from some polynomial of
> total degree `md`.

This recovers exactly the *parameter shape* of BSVW's statement — a single constant `α`
simultaneously controlling the degree/field-size ratio, the bias bound, and the rejection
threshold — witnessed here by `α = 2^{-100}`; it is proved by specializing
`exists_lowDegreeAnalysis'` above (`hFbig`, `hlam`, `hδ` there are exactly `α`'s three roles at
that value). What still differs from BSVW's printed statement (inherited unchanged from
`exists_lowDegreeAnalysis'`; the module docstring lists the same points):

* `5 * d ≤ |𝔽|` rather than `d ≤ |𝔽|/3` (Lemma 4.4's threshold, see the module
  `PCP.BSVW03.LowDegree.Lemma44`);
* the conclusion `2^30 · δ` rather than `4δ` — GLRSW's schedule is anchored at
  `1/(2^50 · m log|𝔽|)` rather than at `δ`, which is what costs the extra rounds. This is **not**
  a claim that BSVW's printed `4δ` is false; whether a better-tuned schedule attains `4δ` is not
  settled here;
* three extra input hypotheses, all inherited from Lemma 4.4 or from `Y` being an abstract index
  type rather than literally `𝔽^m`: `IsCanonicalLineSystem L`, `∀ w, direction w ≠ 0`, and
  `(Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ m`; also `1 ≤ m`. -/
theorem exists_lowDegreeAnalysis_alpha :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y] (m d : ℕ) (lambda δ : ℝ)
        (direction : Y → (Fin m → F)) (L : LineSystem direction)
        (f : (Fin m → F) → F) (g : L.Line → Polynomial F),
        IsCanonicalLineSystem L → (∀ w : Y, direction w ≠ 0) →
        1 ≤ m → 5 * d ≤ Fintype.card F → (∀ ℓ, (g ℓ).natDegree ≤ d) →
        ((m : ℝ) * fieldBitSize F) ≤ α * (Fintype.card F : ℝ) →
        0 ≤ lambda →
        PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / ((m : ℝ) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ m →
        0 < δ → δ ≤ α →
        ldTestRejectionProb L f g ≤ δ →
        ∃ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ m * d ∧
          eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P) ≤ 2 ^ 30 * δ := by
  refine ⟨1 / 2 ^ 100, by norm_num, ?_⟩
  intro F _ _ _ Y _ _ m d lambda δ direction L f g hL hdir hm hd hdeg hFbig hlambda hbias hlam
    hcardY hδ0 hδ hrej
  have hδ' : δ ≤ 1 / 2 ^ 30 := hδ.trans (by norm_num)
  have hFbig' : 2 ^ 100 * ((m : ℝ) * fieldBitSize F) ≤ (Fintype.card F : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul] at hFbig
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hFbig
  have hnpos : (0 : ℝ) < (m : ℝ) * fieldBitSize F := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hFcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hFcard2R : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFcard2
    have hbits : (1 : ℝ) ≤ fieldBitSize F := by
      rw [fieldBitSize, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      simpa using hFcard2R
    exact mul_pos (zero_lt_one.trans_le hm1) (zero_lt_one.trans_le hbits)
  have hlam' : lambda ≤ 1 / (2 ^ 100 * ((m : ℝ) * fieldBitSize F)) := by
    rw [div_div] at hlam
    exact hlam
  exact exists_lowDegreeAnalysis' L f g hL hdir hm hd hdeg hFbig' hlambda hbias hlam' hcardY hδ0
    hδ' hrej

end Main

end

end
end PCP.BSVW03
