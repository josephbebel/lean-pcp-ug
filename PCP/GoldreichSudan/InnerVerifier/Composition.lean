import PCP.GoldreichSudan.InnerVerifier.Linear

/-!
# Goldreich–Sudan Lemma 5.4 — composition of linear inner verifiers

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

Goldreich and Sudan (GS below) state Lemma 5.4 as follows: given a
`(F, (p,ℓ) → (p',ℓ'), δ₁, γ₁)`-linear inner verifier `V₁` and a
`(F, (p',ℓ') → (p'',ℓ''), δ₂, γ₂)`-linear inner verifier `V₂`, their composition
`V₁ ⊗ V₂` is a `(F, (p,ℓ) → (p'',ℓ''), δ₁δ₂, γ₁γ₂δ₂/6)`-linear inner verifier, of encoding length
`n₁ · n₂` and proof length `N₁ · n₂ + 2^{r₁} · N₂`.

This file proves the construction in the proof of Lemma 5.4, its parameters, completeness,
encoding distance, and the intermediate soundness steps. The augmented-soundness conclusion is
not proved: the corrected distance bounds keep two error terms, one from the query distribution
of `V₁` and one from a mismatch of decoded local views, which Definition 5.1 does not let one
bound for an arbitrary outer verifier `V₁`. No composed `LinearInnerVerifier` is constructed; see
"Soundness" below.

## Modeling choices

* **The composed oracle index stays `OracleIdx p (n₁·n₂) (N₁·n₂ + |Rand₁|·N₂)`**, as
  `LinearInnerVerifierData` demands, but every construction is phrased through two structured
  views: `IVComp.blockIdx` (position `w` of a `V₁`-oracle, refined to its `n₂` sub-positions) and
  `IVComp.ProofIdx` (the two halves `P⁽¹⁾`, `P⁽²⁾` of the composed proof). `IVComp.remap` — the
  analogue of `Prop53.remap` — expresses the paper's identification of `Verdict₂`'s oracles as a
  single index map, which is what makes `accepts_iff` a near-`rfl` statement.
* **`2^{r₁}` is `Fintype.card V₁.Rand`.** `LinearInnerVerifierData.Rand` is an abstract finite
  coin space (never bit strings), so "`2^{r₁}` blocks, one per `R₁`" is literally a
  `V₁.Rand`-indexed family, and "the resulting verifier uses `r₁ + r₂` coins" is
  `Rand = V₁.Rand × V₂.Rand`.
* **`L_{R₁}` is `V₁.cond L R₁`.** This is the reason `LinearConditions` and
  `LinearInnerVerifierData.cond` carry the matrix as data: the construction feeds `L_{R₁}` to
  `P₂`, so the condition checked by `Verdict₁` must be a first-class value.
* **GS's decoder `D₂` is `IVComp.decode`**, a `dif` on the (classically decidable)
  existence of a codeword within relative distance `< δ₂/2`, with `IVComp.decode_eq` as its
  specification. `LinearInnerVerifier.E_unique_decode` is what makes the specification hold.
* **`ε₂(R₁)` is a plain function of the real number `p₂(R₁)`**, `IVComp.eps₂`, so the
  two facts used about it — `eps₂_le` and `avg_eps₂_le` — are pure real analysis with no
  verifier context.

## Defects in the proof of Lemma 5.4

* **Equalities that must be inequalities.** "rejected … with probability `(γ₁γ₂δ₂/6)·ε`" and
  `E_{R₁}[p₂(R₁)] = (γ₁γ₂δ₂/6)ε` are both written with `=`; both must be `≤`. With `=` the lemma
  would only constrain oracle tuples whose rejection probability hits an exact value. The
  formalization uses `≤` throughout (and, in `exists_close`, the sharper reading `ε :=
  rejProb/γ`, for which `E_{R₁}[p₂(R₁)] = γ·ε` does hold with equality).
* **The distance display's denominator.** The first line of the display bounding
  `Δ(E(x_i), X_i)/(n₁n₂)` has denominator `n₁ℓ'` on the middle term; it must be `n₁`.
  `Δ₁(E₁(x_i), Y_i)` counts disagreements among the `n₁` symbols of `(F^{ℓ'})^{n₁}`, so the
  normalizer is `n₁`. Relatedly, `Δ₁` and `Δ₂` are used in that display but never defined; they
  are the Hamming distances at the two granularities (`(F^{ℓ'})^{n₁}` and `(F^{ℓ''})^{n₁n₂}`).
* **"the `p'` coordinates of `E₁(x₁), …, E_p(x_p)`"** — read `E₁(x₁), …, E₁(x_p)`.
  There is only one encoding function `E₁`; it is applied to each of the `p` inputs.
* **Statement vs proof**: the statement of the lemma describes a verifier by the tuple
  `(F, (p,ℓ) → (p',ℓ'), δ₁, γ₁)` while the proof writes `(F, (p,ℓ) → (p',ℓ'), r₁, δ₁, γ₁)`, with
  the randomness `r₁` inserted. The statement's "Furthermore" clause carries the `r_i` separately,
  so the proof's tuple is the informative one; `LinearInnerVerifierData` keeps `Rand` as a field
  rather than as a parameter, which reconciles the two readings.
* **The block-average step does not follow from what precedes it.** "Recall that the
  `Y_i`'s are at relative distance at most `E_{R₁}[ε₂(R₁)]` from the corresponding blocks of the
  `X_i`'s" compares two *different* averages: the left-hand side averages over the `n₁` block
  positions of `X_i` (uniformly), the right-hand side over `V₁`'s coins `R₁`. They agree only if
  `Verdict₁`'s `p'` queries hit each of the `p·n₁ + N₁` oracle positions with equal marginal
  probability — a *smoothness* property that Definition 5.1 nowhere requires. The uniform
  statement is false (see the counterexample before the numerical chain below);
  `queriedBlockDistance_le_eps₂` and `inputDistance_le_uniformCorrection_add_epsilon` state the two
  valid versions.
* **"The same holds with respect to the distance of `Π⁽¹⁾`"** silently changes the
  normalizer: `Π⁽¹⁾` has `N₁·n₂` coordinates but sits inside the length-`N₁·n₂ + 2^{r₁}·N₂`
  oracle `X_{p+1}`, so the two halves must be recombined as a *weighted* average, with weights
  `N₁n₂/N` and `2^{r₁}N₂/N`. GS never perform that recombination or charge the decoded-local-
  view mismatch. See `proofDist_bridge_corrected`.

## Verdict on the constant `γ₁γ₂δ₂/6`

The arithmetic closes with room to spare, but needs `δ₂ ≤ 1`, which GS do not state.
Writing `Ep₂ := E_{R₁}[p₂(R₁)] ≤ (γ₁γ₂δ₂/6)ε` and `p₁ ≤ γ₁ε/3` (`markov_bound`), the three
summands of the final line of the distance display are `p₁/γ₁ ≤ ε/3`, `Ep₂/γ₂ ≤ (γ₁δ₂/6)ε ≤ ε/6`
and `p₁ ≤ γ₁ε/3 ≤ ε/3`, for a total of `5ε/6 ≤ ε` — strict when `ε > 0`, an equality at `ε = 0`
(so the conclusion one may assert is `≤ ε`, not `< ε`; the `≤` form is also all that the
soundness argument needs). `γ₁ ≤ 1` and `γ₂ ≤ 1` are hypotheses of Lemma 5.4; `δ₂ ≤ 1` is not,
but holds for every inner verifier with `ℓ' > 0` because a relative Hamming distance cannot
exceed `1` (`IVComp.delta_le_one`). See `final_bound`. So the numerical chain needs no change
to the printed constant; the defect lies in the block-average step above, whose repair adds
error terms that this chain does not account for.

## Soundness

The file contains the construction, its parameters, perfect completeness (`accepts_canonical`),
the minimum distance `δ₁δ₂` of the composed encoding (`compEncode_dist`), and soundness steps 1–5
of the paper's analysis — `decode_eq` (step 1, `D₂`), `rejProb_eq_avg_p₂` (step 2),
`accepts₁_of_p₂_lt` and `rejProb₁_le_p₁` (step 3), `markov_bound` (step 4), `eps₂`/`avg_eps₂_le`
(step 5), and the numerical chain `final_bound` (step 6). The block-average and proof-oracle
accumulations of step 6 are stated in corrected form: the results retain the query-weighted block
distribution, the uniform error term on the blocks of `Π⁽¹⁾`, the exact weights of the two proof
halves, and the decoded-local-view mismatch. These terms are not bounded for an arbitrary outer
verifier, so the file does not construct a composed `LinearInnerVerifier`.

## Main definitions

* `IVComp.ProofIdx`, `IVComp.proofIdxEquiv` — the two halves `P⁽¹⁾`, `P⁽²⁾` of the composed proof.
* `IVComp.blockIdx`, `IVComp.remap` — the identification of `Verdict₂`'s oracles with
  blocks of the composed oracles.
* `IVComp.compEncode`, `IVComp.compProof`, `IVComp.subTuple` — the composed `E` and
  `P = (P⁽¹⁾, P⁽²⁾)`.
* `IVComp.data` — the composed verifier data, without the augmented-soundness field.
* `IVComp.decode` — GS's `D₂`.
* `IVComp.subOracle`, `IVComp.p₂`, `IVComp.p₁`, `IVComp.eps₂`, `IVComp.decoded` — the named
  quantities of the soundness analysis.

## Main results

* `IVComp.accepts_canonical` — perfect completeness of `V₁ ⊗ V₂`.
* `IVComp.compEncode_dist` — the composed code has minimum distance `δ₁δ₂ · n₁n₂`.
* `IVComp.decode_eq` — the specification of `D₂`.
* `IVComp.rejProb_eq_avg_p₂` — `p₂(R₁)` averages to the rejection probability.
* `IVComp.accepts₁_of_p₂_lt`, `IVComp.rejProb₁_le_p₁` — step 3 of the soundness analysis.
* `IVComp.markov_bound` — `p₁ ≤ γ₁ε/3`.
* `IVComp.delta_le_one` — every inner verifier over a nonempty message space has `δ ≤ 1`, the
  fact the numerical chain uses without stating.
* `IVComp.queriedBlockDistance_le_eps₂`, `IVComp.avg_queriedBlockDistance_le_avg_eps₂` — the
  strongest unconditional query-marginal form of the block-average step.
* `IVComp.inputDistance_le_uniformCorrection_add_epsilon` — the corrected triangle bound for a
  fixed input oracle, keeping the uniform block-decoding error term.
* `IVComp.firstProofPartDistance_le`, `IVComp.secondProofPartDistance_le`,
  `IVComp.proofDist_bridge_corrected` — the corrected weighted proof-half bounds, including the
  local-view mismatch the paper omits.
* `IVComp.avg_eps₂_le`, `IVComp.final_bound` — step 5 and the numerical chain.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

namespace IVComp

/-! ## Distance helpers

The block-distance display in the proof of Lemma 5.4 and its proof-oracle analogue both
re-normalize a Hamming distance along a product decomposition of the index set.
`PCP.RobustLTC.relativeDistance_prod_eq_avg_block` does that for a literal product `I × J`; the
composed encoding is indexed by `Fin (n₁ · n₂)`, so the statements below add the
re-indexing along `finProdFinEquiv`.

The corresponding statements for absolute Hamming distance (`hammingDistance_congr_equiv`,
`hammingDistance_prod_eq_sum`, `hammingDistance_sum_eq_add`) are in
`PCP.GoldreichSudan.InnerVerifier.Linear`, where Propositions 5.2 and 5.3 use them. -/

section Distance

variable {A : Type*} [DecidableEq A]

/-- Relative Hamming distance is invariant under re-indexing the positions. -/
theorem relativeDistance_congr_equiv {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] (e : I ≃ I') (x y : I' → A) :
    PCP.RobustLTC.relativeDistance (fun i => x (e i)) (fun i => y (e i))
      = PCP.RobustLTC.relativeDistance x y := by
  unfold PCP.RobustLTC.relativeDistance
  rw [hammingDistance_congr_equiv e, Fintype.card_congr e]

/-- Relative distance on a sum `A ⊕ B` of index types is the cardinality-weighted average of the
relative distances on the two parts. The formula also holds when one part is empty, so no
positivity assumption on either proof length is needed. -/
theorem relativeDistance_sum_eq_weighted
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq Alphabet]
    (w v : (A ⊕ B) → Alphabet) :
    PCP.RobustLTC.relativeDistance w v =
      (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
          PCP.RobustLTC.relativeDistance
            (fun a => w (Sum.inl a)) (fun a => v (Sum.inl a)) +
        (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
          PCP.RobustLTC.relativeDistance
            (fun b => w (Sum.inr b)) (fun b => v (Sum.inr b)) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card A) with hA | hA
  · rcases Nat.eq_zero_or_pos (Fintype.card B) with hB | hB
    · letI : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
      letI : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
      simp [PCP.RobustLTC.relativeDistance, hA, hB, Fintype.card_sum]
    · letI : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
      have hBR : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
      have hzeroA : PCP.RobustLTC.hammingDistance
          (fun a : A => w (Sum.inl a)) (fun a : A => v (Sum.inl a)) = 0 := by
        unfold PCP.RobustLTC.hammingDistance
        simp
      unfold PCP.RobustLTC.relativeDistance
      rw [hammingDistance_sum_eq_add w v]
      simp [hzeroA, Fintype.card_sum, hBR]
  · rcases Nat.eq_zero_or_pos (Fintype.card B) with hB | hB
    · letI : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
      have hAR : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
      have hzeroB : PCP.RobustLTC.hammingDistance
          (fun b : B => w (Sum.inr b)) (fun b : B => v (Sum.inr b)) = 0 := by
        unfold PCP.RobustLTC.hammingDistance
        simp
      unfold PCP.RobustLTC.relativeDistance
      rw [hammingDistance_sum_eq_add w v]
      simp [hzeroB, Fintype.card_sum, hAR]
    · have hAR : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
      have hBR : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
      letI : Nonempty A := Fintype.card_pos_iff.mp hA
      letI : Nonempty B := Fintype.card_pos_iff.mp hB
      have hSumR : (Fintype.card (A ⊕ B) : ℝ) ≠ 0 := by
        have hSumNat : Fintype.card (A ⊕ B) ≠ 0 := by
          rw [Fintype.card_sum]
          omega
        exact_mod_cast hSumNat
      unfold PCP.RobustLTC.relativeDistance
      rw [hammingDistance_sum_eq_add w v]
      field_simp [hAR, hBR, hSumR]
      rw [Nat.cast_add]

/-- A relative distance never exceeds `1`. -/
theorem relativeDistance_le_one {I : Type*} [Fintype I] [DecidableEq I] (x y : I → A) :
    PCP.RobustLTC.relativeDistance x y ≤ 1 := by
  classical
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hc | hc
  · simp [hc]
  · have hcR : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast hc
    rw [div_le_one hcR]
    have := Finset.card_filter_le (Finset.univ : Finset I) fun i => x i ≠ y i
    simpa [Finset.card_univ] using (by exact_mod_cast this : ((Finset.univ.filter
      fun i => x i ≠ y i).card : ℝ) ≤ (Finset.univ : Finset I).card)

/-- **The block accumulation of the distance display**, in the form used twice below: if each
block of `x` is within `f i` of the corresponding block of `y`, the relative distance of the whole
words is at most the average of `f`. -/
theorem relativeDistance_prod_le_avg {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (x y : I × J → A) (f : I → ℝ)
    (h : ∀ i, PCP.RobustLTC.relativeDistance (fun j => x (i, j)) (fun j => y (i, j)) ≤ f i) :
    PCP.RobustLTC.relativeDistance x y ≤ Probability.avg f := by
  rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
  exact Probability.avg_le_avg h

/-- The `Fin (m * n)`-indexed form of `PCP.RobustLTC.relativeDistance_prod_eq_avg_block`. -/
theorem relativeDistance_fin_mul_eq_avg {m n : ℕ} (x y : Fin (m * n) → A) :
    PCP.RobustLTC.relativeDistance x y
      = Probability.avg fun a : Fin m =>
          PCP.RobustLTC.relativeDistance (fun c : Fin n => x (finProdFinEquiv (a, c)))
            (fun c : Fin n => y (finProdFinEquiv (a, c))) := by
  rw [← relativeDistance_congr_equiv (finProdFinEquiv (m := m) (n := n)) x y,
    PCP.RobustLTC.relativeDistance_prod_eq_avg_block]

/-- The `Fin (m * n)`-indexed form of `relativeDistance_prod_le_avg`. -/
theorem relativeDistance_fin_mul_le_avg {m n : ℕ} (x y : Fin (m * n) → A) (f : Fin m → ℝ)
    (h : ∀ a : Fin m,
      PCP.RobustLTC.relativeDistance (fun c : Fin n => x (finProdFinEquiv (a, c)))
        (fun c : Fin n => y (finProdFinEquiv (a, c))) ≤ f a) :
    PCP.RobustLTC.relativeDistance x y ≤ Probability.avg f := by
  rw [relativeDistance_fin_mul_eq_avg]
  exact Probability.avg_le_avg h

end Distance

/-! ## Probability helpers -/

section Probability

/-- The average of a `propIndicator` is the event probability. -/
theorem avg_propIndicator {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    Probability.avg (fun ω => Probability.propIndicator (E ω)) = Probability.eventProb E := rfl

/-- **Markov's inequality** in the `eventProb`/`Probability.avg` form, used for the paper's
`p₁ ≤ γ₁ε/3`. -/
theorem eventProb_le_avg_div {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 < t) :
    Probability.eventProb (fun ω => t ≤ f ω) ≤ Probability.avg f / t := by
  classical
  rw [le_div_iff₀ ht]
  have hrw : Probability.eventProb (fun ω => t ≤ f ω) * t
      = Probability.avg fun ω => t * Probability.propIndicator (t ≤ f ω) := by
    rw [Probability.avg_mul_left, avg_propIndicator]; ring
  rw [hrw]
  refine Probability.avg_le_avg fun ω => ?_
  by_cases h : t ≤ f ω
  · simp [Probability.propIndicator, h]
  · have : (0 : ℝ) ≤ f ω := hf ω
    simp [Probability.propIndicator, h, this]

/-- An `eventProb` over a product coin space is the average over the first coordinate of the
`eventProb` over the second — the paper's "the probability is taken over `V₂`'s actions". -/
theorem eventProb_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (E : Ω₁ × Ω₂ → Prop) :
    Probability.eventProb E = Probability.avg fun a : Ω₁ => Probability.eventProb fun b : Ω₂ => E (a, b) := by
  classical
  have h := Probability.avg_product_right_eq_avg_sum_div
    (fun (a : Ω₁) (b : Ω₂) => Probability.propIndicator (E (a, b)))
  have hβ : (Fintype.card Ω₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω₂ ≠ 0)
  show Probability.avg (fun ab : Ω₁ × Ω₂ => Probability.propIndicator (E ab)) = _
  have hcast : (fun ab : Ω₁ × Ω₂ => Probability.propIndicator (E ab))
      = fun ab : Ω₁ × Ω₂ => Probability.propIndicator (E (ab.1, ab.2)) := rfl
  rw [hcast, h]
  show _ = Probability.avg fun a : Ω₁ => Probability.avg fun b : Ω₂ => Probability.propIndicator (E (a, b))
  unfold Probability.avg
  field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp

end Probability

/-! ## The threshold function `ε₂` -/

/-- **`ε₂(R₁)`**: `p₂(R₁)/γ₂` below the threshold `γ₂δ₂/2`, and `1` above it.
Isolated as a function of the real number `p₂(R₁)` alone, since nothing about the verifiers is
used in its two properties below. -/
def eps₂ (γ₂ δ₂ q : ℝ) : ℝ := if q < γ₂ * δ₂ / 2 then q / γ₂ else 1

/-- `ε₂` is bounded by `p₂/γ₂` plus the indicator of the bad event `p₂(R₁) ≥ γ₂δ₂/2`. -/
theorem eps₂_le {γ₂ δ₂ q : ℝ} (hγ₂ : 0 < γ₂) (hq : 0 ≤ q) :
    eps₂ γ₂ δ₂ q ≤ q / γ₂ + Probability.propIndicator (γ₂ * δ₂ / 2 ≤ q) := by
  unfold eps₂ Probability.propIndicator
  by_cases h : q < γ₂ * δ₂ / 2
  · have hnot : ¬ (γ₂ * δ₂ / 2 ≤ q) := not_le.mpr h
    have : (0 : ℝ) ≤ q / γ₂ := div_nonneg hq hγ₂.le
    simp [h, hnot]
  · have hle : γ₂ * δ₂ / 2 ≤ q := not_lt.mp h
    have : (0 : ℝ) ≤ q / γ₂ := div_nonneg hq hγ₂.le
    simp [h, hle]
    linarith

/-- **`E_{R₁}[ε₂(R₁)] ≤ E_{R₁}[p₂(R₁)]/γ₂ + p₁`**. -/
theorem avg_eps₂_le {Ω : Type*} [Fintype Ω] {γ₂ δ₂ : ℝ} (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (hγ₂ : 0 < γ₂) :
    Probability.avg (fun ω => eps₂ γ₂ δ₂ (q ω))
      ≤ Probability.avg q / γ₂ + Probability.eventProb fun ω => γ₂ * δ₂ / 2 ≤ q ω := by
  classical
  have hstep : Probability.avg (fun ω => eps₂ γ₂ δ₂ (q ω))
      ≤ Probability.avg fun ω => q ω / γ₂ + Probability.propIndicator (γ₂ * δ₂ / 2 ≤ q ω) :=
    Probability.avg_le_avg fun ω => eps₂_le hγ₂ (hq ω)
  refine hstep.trans (le_of_eq ?_)
  rw [Probability.avg_add, avg_propIndicator]
  congr 1
  have : (fun ω => q ω / γ₂) = fun ω => γ₂⁻¹ * q ω := by
    funext ω; rw [div_eq_inv_mul]
  rw [this, Probability.avg_mul_left, inv_mul_eq_div]

/-! ## The construction -/

section Construction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' p'' ℓ'' : ℕ}

/-- **The two halves of the composed proof**: `P⁽¹⁾` is the symbol-by-symbol
`E₂`-encoding of `P₁(L, x₁, …, x_p)`, indexed by `[N₁] × [n₂]`; `P⁽²⁾` carries one `V₂`-proof for
each of the `2^{r₁}` possible checks of `Verdict₁`, indexed by `Rand₁ × [N₂]`. -/
abbrev ProofIdx (N₁ n₂ : ℕ) (Rand₁ : Type) (N₂ : ℕ) := (Fin N₁ × Fin n₂) ⊕ (Rand₁ × Fin N₂)

/-- `ProofIdx` re-indexed as `Fin (N₁·n₂ + 2^{r₁}·N₂)` ("the proof length is
`N₁ · n₂ + 2^{r₁} · N₂`, where the first (resp., second) term corresponds to `P⁽¹⁾` (resp.,
`P⁽²⁾`)"). -/
def proofIdxEquiv (N₁ n₂ : ℕ) (Rand₁ : Type) [Fintype Rand₁] (N₂ : ℕ) :
    ProofIdx N₁ n₂ Rand₁ N₂ ≃ Fin (N₁ * n₂ + Fintype.card Rand₁ * N₂) :=
  (Equiv.sumCongr finProdFinEquiv
      (((Fintype.equivFin Rand₁).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv)).trans
    finSumFinEquiv

variable (V₁ : LinearInnerVerifierData F p ℓ p' ℓ') (V₂ : LinearInnerVerifierData F p' ℓ' p'' ℓ'')

/-- The composed proof length `N₁ · n₂ + 2^{r₁} · N₂`. -/
abbrev proofLen : ℕ := V₁.N * V₂.n + Fintype.card V₁.Rand * V₂.N

/-- **Block refinement**: sub-position `c ∈ [n₂]` of the composed oracle block that
holds the `E₂`-encoding of position `w` of a `V₁`-oracle. Positions of the `p` input oracles land
in the `E`-part, positions of `Π⁽¹⁾` in the first half of the composed proof. -/
def blockIdx (c : Fin V₂.n) :
    OracleIdx p V₁.n V₁.N → OracleIdx p (V₁.n * V₂.n) (proofLen V₁ V₂) :=
  Sum.elim (fun z : Fin p × Fin V₁.n => Sum.inl (z.1, finProdFinEquiv (z.2, c)))
    (fun b : Fin V₁.N => Sum.inr (proofIdxEquiv V₁.N V₂.n V₁.Rand V₂.N (Sum.inl (b, c))))

/-- **Oracle identification**: `Verdict₂`'s `j`-th input oracle is the `E₂`-block at
`Verdict₁`'s `j`-th query, and `Verdict₂`'s proof oracle is the `R₁`-block of `Π⁽²⁾`. -/
def remap (L : LinearConditions F (p * ℓ)) (R₁ : V₁.Rand) :
    OracleIdx p' V₂.n V₂.N → OracleIdx p (V₁.n * V₂.n) (proofLen V₁ V₂) :=
  Sum.elim (fun z : Fin p' × Fin V₂.n => blockIdx V₁ V₂ z.2 (V₁.query L R₁ z.1))
    (fun d : Fin V₂.N => Sum.inr (proofIdxEquiv V₁.N V₂.n V₁.Rand V₂.N (Sum.inr (R₁, d))))

/-- **The composed encoding `E`**: `E(x) = (E₂(y₁), …, E₂(y_{n₁}))` where
`(y₁, …, y_{n₁}) = E₁(x)`. Linearity is inherited from `E₁` and `E₂`. -/
def compEncode : (Fin ℓ → F) →ₗ[F] (Fin (V₁.n * V₂.n) → Sym F ℓ'') where
  toFun x := fun i => V₂.E (V₁.E x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  map_add' x y := by funext i; simp
  map_smul' a x := by funext i; simp

@[simp]
theorem compEncode_apply_equiv (x : Fin ℓ → F) (a : Fin V₁.n) (c : Fin V₂.n) :
    compEncode V₁ V₂ x (finProdFinEquiv (a, c)) = V₂.E (V₁.E x a) c := by
  show V₂.E (V₁.E x (finProdFinEquiv.symm (finProdFinEquiv (a, c))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (a, c))).2 = _
  rw [Equiv.symm_apply_apply]

/-- **`z₁, …, z_{p'}`**: the `p'` coordinates of `E₁(x₁), …, E₁(x_p)` and
`P₁(L, x₁, …, x_p)` inspected by `Verdict₁(L, R₁, …)`.

The paper writes these as the coordinates of "`E₁(x₁), …, E_p(x_p)`"; there is only one encoding
function, so read `E₁(x₁), …, E₁(x_p)`. -/
def subTuple (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ) (R₁ : V₁.Rand) :
    Fin p' → Sym F ℓ' :=
  fun j => V₁.canonical L x (V₁.query L R₁ j)

/-- **`P = (P⁽¹⁾, P⁽²⁾)`**, on the structured index. -/
def compProofPart (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ) :
    ProofIdx V₁.N V₂.n V₁.Rand V₂.N → Sym F ℓ'' :=
  Sum.elim (fun z : Fin V₁.N × Fin V₂.n => V₂.E (V₁.P L x z.1) z.2)
    (fun z : V₁.Rand × Fin V₂.N => V₂.P (V₁.cond L z.1) (subTuple V₁ L x z.1) z.2)

/-- **`P = (P⁽¹⁾, P⁽²⁾)`**, on the flat index `Fin (N₁n₂ + 2^{r₁}N₂)`. -/
def compProof (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ) :
    Fin (proofLen V₁ V₂) → Sym F ℓ'' :=
  fun i => compProofPart V₁ V₂ L x ((proofIdxEquiv V₁.N V₂.n V₁.Rand V₂.N).symm i)

@[simp]
theorem compProof_apply_equiv (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ)
    (z : ProofIdx V₁.N V₂.n V₁.Rand V₂.N) :
    compProof V₁ V₂ L x (proofIdxEquiv V₁.N V₂.n V₁.Rand V₂.N z) = compProofPart V₁ V₂ L x z := by
  simp [compProof]

/-- **`V₁ ⊗ V₂`, the data part**: encoding length `n₁ · n₂`, proof length
`N₁ · n₂ + 2^{r₁} · N₂`, coin space `Rand₁ × Rand₂` (i.e. `r₁ + r₂` coins), and `Verdict` running
`Verdict₂` on input `L_{R₁} = V₁.cond L R₁` through the identification `remap`. -/
def data : LinearInnerVerifierData F p ℓ p'' ℓ'' where
  n := V₁.n * V₂.n
  N := proofLen V₁ V₂
  Rand := V₁.Rand × V₂.Rand
  randFintype := inferInstance
  randNonempty := inferInstance
  E := compEncode V₁ V₂
  P := compProof V₁ V₂
  query := fun L R t => remap V₁ V₂ L R.1 (V₂.query (V₁.cond L R.1) R.2 t)
  cond := fun L R => V₂.cond (V₁.cond L R.1) R.2

/-- **Encoding length `n₁ · n₂`**. -/
@[simp] theorem data_n : (data V₁ V₂).n = V₁.n * V₂.n := rfl

/-- **Proof length `N₁ · n₂ + 2^{r₁} · N₂`**. -/
@[simp] theorem data_N : (data V₁ V₂).N = V₁.N * V₂.n + Fintype.card V₁.Rand * V₂.N := rfl

/-- **`r₁ + r₂` coins**, in the abstract-coin-space reading. -/
theorem data_card_rand :
    Fintype.card (data V₁ V₂).Rand = Fintype.card V₁.Rand * Fintype.card V₂.Rand :=
  Fintype.card_prod _ _

/-- **`Verdict₂`'s oracle tuple on coins `R₁`** ("the `p'` input oracles and
the proof oracle (i.e., part of `Π⁽²⁾`) determined by `R₁`"). -/
def subOracle (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p (V₁.n * V₂.n) (proofLen V₁ V₂) → Sym F ℓ'') (R₁ : V₁.Rand) :
    OracleIdx p' V₂.n V₂.N → Sym F ℓ'' :=
  fun w => X (remap V₁ V₂ L R₁ w)

/-- The composed verdict *is* `Verdict₂` on the identified sub-oracles. -/
theorem accepts_iff (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p (V₁.n * V₂.n) (proofLen V₁ V₂) → Sym F ℓ'') (R : V₁.Rand × V₂.Rand) :
    (data V₁ V₂).accepts L R X ↔
      V₂.accepts (V₁.cond L R.1) R.2 (subOracle V₁ V₂ L X R.1) := Iff.rfl

/-- `flatten` of the `p'` inspected coordinates is exactly `Verdict₁`'s view. -/
theorem flatten_subTuple (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ) (R₁ : V₁.Rand) :
    flatten (subTuple V₁ L x R₁) = V₁.view L (V₁.canonical L x) R₁ := rfl

/-- **The composed honest oracles restrict to `V₂`'s honest oracles**:
this single identity is what makes both completeness and the soundness analysis go through. -/
theorem canonical_remap (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ) (R₁ : V₁.Rand)
    (w : OracleIdx p' V₂.n V₂.N) :
    (data V₁ V₂).canonical L x (remap V₁ V₂ L R₁ w)
      = V₂.canonical (V₁.cond L R₁) (subTuple V₁ L x R₁) w := by
  cases w with
  | inl z =>
      obtain ⟨j, c⟩ := z
      show (data V₁ V₂).canonical L x (blockIdx V₁ V₂ c (V₁.query L R₁ j)) = _
      cases hq : V₁.query L R₁ j with
      | inl y =>
          simp only [blockIdx, LinearInnerVerifierData.canonical, data, subTuple, hq,
            Sum.elim_inl]
          exact compEncode_apply_equiv V₁ V₂ (x y.1) y.2 c
      | inr b =>
          simp [blockIdx, LinearInnerVerifierData.canonical, data, compProofPart, subTuple, hq]
  | inr d =>
      simp [remap, LinearInnerVerifierData.canonical, data, compProofPart, subTuple]

/-- `subOracle` applied to the composed honest oracles. -/
theorem subOracle_canonical (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ)
    (R₁ : V₁.Rand) :
    subOracle V₁ V₂ L ((data V₁ V₂).canonical L x) R₁
      = V₂.canonical (V₁.cond L R₁) (subTuple V₁ L x R₁) := by
  funext w; exact canonical_remap V₁ V₂ L x R₁ w

end Construction

/-! ## `V₁ ⊗ V₂` is a linear inner verifier: parameters, completeness, distance -/

section Verifier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' p'' ℓ'' : ℕ}
  {δ₁ γ₁ δ₂ γ₂ : ℝ}

/-- A Hamming distance never exceeds the word length. -/
theorem hammingDistance_le_card {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (x y : I → A) : PCP.RobustLTC.hammingDistance x y ≤ Fintype.card I := by
  classical
  simpa [PCP.RobustLTC.hammingDistance, Finset.card_univ] using
    Finset.card_filter_le (Finset.univ : Finset I) fun i => x i ≠ y i

/-- **Every inner verifier over a nonempty message space has `δ ≤ 1`.**

Lemma 5.4 assumes `γ₁, γ₂ ≤ 1` but says nothing about `δ₂`, yet the numerical chain of its
proof needs `δ₂ ≤ 1` (see `final_bound`). It is not a missing hypothesis: `δ` is a *relative*
minimum distance, and a relative Hamming distance cannot exceed `1`. -/
theorem delta_le_one (W : LinearInnerVerifier F p ℓ p' ℓ' δ₁ γ₁) (hℓ : 0 < ℓ) : δ₁ ≤ 1 := by
  classical
  have hne : (0 : Fin ℓ → F) ≠ (fun _ => (1 : F)) := by
    intro h
    have := congrFun h ⟨0, hℓ⟩
    exact one_ne_zero (α := F) this.symm
  have hd := W.E_dist 0 (fun _ => (1 : F)) hne
  have hle : (PCP.RobustLTC.hammingDistance (W.E 0) (W.E fun _ => (1 : F)) : ℝ) ≤ (W.n : ℝ) := by
    have := hammingDistance_le_card (W.E 0) (W.E fun _ => (1 : F))
    simpa using (by exact_mod_cast this :
      (PCP.RobustLTC.hammingDistance (W.E 0) (W.E fun _ => (1 : F)) : ℝ)
        ≤ (Fintype.card (Fin W.n) : ℝ))
  have hn : (0 : ℝ) < (W.n : ℝ) := by exact_mod_cast W.n_pos
  nlinarith

variable (W₁ : LinearInnerVerifier F p ℓ p' ℓ' δ₁ γ₁)
  (W₂ : LinearInnerVerifier F p' ℓ' p'' ℓ'' δ₂ γ₂)

/-- **`V₁ ⊗ V₂`'s underlying data**. -/
abbrev vdata : LinearInnerVerifierData F p ℓ p'' ℓ'' :=
  data W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData

/-- **Perfect completeness of `V₁ ⊗ V₂`**: if `(x₁,…,x_p) ∈ L` then
`Verdict` accepts the canonical oracles on every coin sequence `(R₁, R₂)`. -/
theorem accepts_canonical (L : LinearConditions F (p * ℓ)) (x : Fin p → Sym F ℓ)
    (hx : L.Sat (flatten x)) (R : W₁.Rand × W₂.Rand) :
    (vdata W₁ W₂).accepts L R ((vdata W₁ W₂).canonical L x) := by
  have hsat : (W₁.cond L R.1).Sat
      (flatten (subTuple W₁.toLinearInnerVerifierData L x R.1)) := by
    rw [flatten_subTuple]
    exact W₁.completeness L x hx R.1
  have hsub := subOracle_canonical W₁.toLinearInnerVerifierData
    W₂.toLinearInnerVerifierData L x R.1
  show W₂.accepts (W₁.cond L R.1) R.2
    (subOracle W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData L
      ((vdata W₁ W₂).canonical L x) R.1)
  rw [hsub]
  exact W₂.completeness (W₁.cond L R.1) (subTuple W₁.toLinearInnerVerifierData L x R.1) hsat R.2

/-- **The composed encoding has minimum distance `δ₁δ₂ · n₁n₂`** (Lemma 5.4).

Two distinct messages have `E₁`-encodings differing in at least `δ₁ n₁` of the `n₁` symbols
(`W₁.E_dist`), and each differing symbol contributes an `E₂`-block differing in at least
`δ₂ n₂` positions (`W₂.E_dist`). -/
theorem compEncode_dist (x y : Fin ℓ → F) (hxy : x ≠ y) :
    δ₁ * δ₂ * ((W₁.n * W₂.n : ℕ) : ℝ)
      ≤ (PCP.RobustLTC.hammingDistance
          (compEncode W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData x)
          (compEncode W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData y) : ℝ) := by
  classical
  set Ex : Fin (W₁.n * W₂.n) → Sym F ℓ'' :=
    compEncode W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData x with hEx
  set Ey : Fin (W₁.n * W₂.n) → Sym F ℓ'' :=
    compEncode W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData y with hEy
  set hd : Fin W₁.n → ℕ := fun a =>
    PCP.RobustLTC.hammingDistance (W₂.E (W₁.E x a)) (W₂.E (W₁.E y a)) with hdDef
  have keyx : ∀ a : Fin W₁.n,
      (fun c : Fin W₂.n => Ex (finProdFinEquiv (a, c))) = W₂.E (W₁.E x a) := by
    intro a; funext c
    exact compEncode_apply_equiv W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData x a c
  have keyy : ∀ a : Fin W₁.n,
      (fun c : Fin W₂.n => Ey (finProdFinEquiv (a, c))) = W₂.E (W₁.E y a) := by
    intro a; funext c
    exact compEncode_apply_equiv W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData y a c
  have hblock : PCP.RobustLTC.hammingDistance Ex Ey = ∑ a : Fin W₁.n, hd a := by
    rw [← hammingDistance_congr_equiv (finProdFinEquiv (m := W₁.n) (n := W₂.n)) Ex Ey,
      hammingDistance_prod_eq_sum]
    simp only [keyx, keyy, hdDef]
  have hcast : ((PCP.RobustLTC.hammingDistance Ex Ey : ℕ) : ℝ)
      = ∑ a : Fin W₁.n, ((hd a : ℕ) : ℝ) := by
    rw [hblock, Nat.cast_sum]
  set S : Finset (Fin W₁.n) := Finset.univ.filter fun a => W₁.E x a ≠ W₁.E y a with hSdef
  have hS : δ₁ * (W₁.n : ℝ) ≤ (S.card : ℝ) := by
    have := W₁.E_dist x y hxy
    simpa [hSdef, PCP.RobustLTC.hammingDistance] using this
  have hterm : ∀ a ∈ S, δ₂ * (W₂.n : ℝ) ≤ ((hd a : ℕ) : ℝ) := by
    intro a ha
    have hne : W₁.E x a ≠ W₁.E y a := by
      simpa [hSdef] using ha
    exact W₂.E_dist _ _ hne
  have hsum_ge : (δ₂ * (W₂.n : ℝ)) * (S.card : ℝ) ≤ ∑ a : Fin W₁.n, ((hd a : ℕ) : ℝ) := by
    calc (δ₂ * (W₂.n : ℝ)) * (S.card : ℝ) = ∑ _a ∈ S, δ₂ * (W₂.n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ S, ((hd a : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ a : Fin W₁.n, ((hd a : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ => by positivity)
  have hδ₂ : (0 : ℝ) ≤ δ₂ * (W₂.n : ℝ) := by
    have := W₂.δ_pos; positivity
  have hfin : δ₁ * δ₂ * ((W₁.n * W₂.n : ℕ) : ℝ) ≤ (δ₂ * (W₂.n : ℝ)) * (S.card : ℝ) := by
    have hn : ((W₁.n * W₂.n : ℕ) : ℝ) = (W₁.n : ℝ) * (W₂.n : ℝ) := by push_cast; ring
    rw [hn]
    nlinarith [hS, hδ₂]
  rw [hcast]
  linarith [hsum_ge, hfin]

/-! ## Soundness, steps 1–5 -/

/-- The composed oracle index type: `p` input oracles of length `n₁n₂` and one proof oracle of
length `N₁n₂ + 2^{r₁}N₂`. -/
abbrev compIdx : Type :=
  OracleIdx p (W₁.n * W₂.n)
    (proofLen W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData)

/-- **GS's unique decoding function `D₂`**: `D₂(X) = x` if
`Δ(E₂(x), X) ≤ (δ₂/2)·n₂`, arbitrary otherwise.

Two departures from the printed definition, both forced. First the inequality must be **strict**
(`Δ(E₂(x), X) < (δ₂/2)·n₂`), otherwise the "unique" in "unique decoding function" is false: a word
exactly halfway between two codewords at distance exactly `δ₂` has two decodings. Second the
"arbitrary otherwise" is pinned to `0`, so that `decode` is a genuine function. -/
def decode (B : Fin W₂.n → Sym F ℓ'') : Fin ℓ' → F := by
  classical
  exact if h : ∃ z : Fin ℓ' → F, PCP.RobustLTC.relativeDistance (W₂.E z) B < δ₂ / 2
    then h.choose else 0

/-- The specification of `D₂`, resting on
`LinearInnerVerifier.E_unique_decode`. -/
theorem decode_eq {B : Fin W₂.n → Sym F ℓ''} {z : Fin ℓ' → F}
    (hz : PCP.RobustLTC.relativeDistance (W₂.E z) B < δ₂ / 2) : decode W₂ B = z := by
  classical
  have hex : ∃ z' : Fin ℓ' → F, PCP.RobustLTC.relativeDistance (W₂.E z') B < δ₂ / 2 := ⟨z, hz⟩
  unfold decode
  split
  · next h => exact W₂.E_unique_decode h.choose_spec hz
  · next h => exact absurd hex h

/-- **`Y₁, …, Y_p, Y_{p+1}`**: the result of applying `D₂` to each of the
`n₁` blocks of `X_i` and to each of the `N₁` blocks of `Π⁽¹⁾`, packaged as a single oracle tuple
for `V₁`. -/
def decoded (X : compIdx W₁ W₂ → Sym F ℓ'') :
    OracleIdx p W₁.n W₁.N → Sym F ℓ' :=
  fun w => decode W₂ fun c =>
    X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c w)

/-- **`p₂(R₁)`**: the probability, over `V₂`'s coins, that `V₁ ⊗ V₂` rejects
on coins `(R₁, ·)`. -/
def p₂ (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'') (R₁ : W₁.Rand) : ℝ :=
  W₂.rejProb (W₁.cond L R₁)
    (subOracle W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData L X R₁)

theorem p₂_nonneg (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (R₁ : W₁.Rand) : 0 ≤ p₂ W₁ W₂ L X R₁ :=
  Probability.eventProb_nonneg _

/-- **Step 2**: the composed rejection probability is the average of
`p₂(R₁)` over `V₁`'s coins. -/
theorem rejProb_eq_avg_p₂ (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'') :
    (vdata W₁ W₂).rejProb L X = Probability.avg fun R₁ : W₁.Rand => p₂ W₁ W₂ L X R₁ := by
  show Probability.eventProb (fun R : W₁.Rand × W₂.Rand => ¬ (vdata W₁ W₂).accepts L R X) = _
  rw [eventProb_prod]
  rfl

/-- **`p₁ = Pr_{R₁}[p₂(R₁) ≥ γ₂δ₂/2]`**. -/
def p₁ (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'') : ℝ :=
  Probability.eventProb fun R₁ : W₁.Rand => γ₂ * δ₂ / 2 ≤ p₂ W₁ W₂ L X R₁

/-- **Step 4, Markov**: from `E_{R₁}[p₂(R₁)] ≤ (γ₁γ₂δ₂/6)ε` it follows that
`p₁ ≤ γ₁ε/3`. The paper writes the hypothesis with `=`; the argument uses only `≤`. -/
theorem markov_bound (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'') {ε : ℝ}
    (hE : Probability.avg (fun R₁ : W₁.Rand => p₂ W₁ W₂ L X R₁) ≤ γ₁ * γ₂ * δ₂ / 6 * ε) :
    p₁ W₁ W₂ L X ≤ γ₁ * ε / 3 := by
  have ht : 0 < γ₂ * δ₂ / 2 := by
    have := W₂.γ_pos; have := W₂.δ_pos; positivity
  have hm := eventProb_le_avg_div (fun R₁ : W₁.Rand => p₂ W₁ W₂ L X R₁)
    (fun R₁ => p₂_nonneg W₁ W₂ L X R₁) ht
  refine hm.trans ?_
  rw [div_le_iff₀ ht]
  have heq : γ₁ * ε / 3 * (γ₂ * δ₂ / 2) = γ₁ * γ₂ * δ₂ / 6 * ε := by ring
  rw [heq]
  exact hE

/-- **Step 3**: on coins `R₁` with `p₂(R₁) < γ₂δ₂/2`, `V₂`'s basic
soundness produces a satisfying tuple that is within the unique-decoding radius of each of the
`p'` inspected blocks — so that tuple *is* the corresponding entry of `Y`, and `Verdict₁` accepts
`Y` on coins `R₁`. -/
theorem accepts₁_of_p₂_lt (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (R₁ : W₁.Rand) (h : p₂ W₁ W₂ L X R₁ < γ₂ * δ₂ / 2) :
    W₁.accepts L R₁ (decoded W₁ W₂ X) := by
  have hγ₂ := W₂.γ_pos
  set L' := W₁.cond L R₁ with hL'
  set Y := subOracle W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData L X R₁ with hY
  have h' : W₂.rejProb L' Y < γ₂ * (δ₂ / 2) := by
    have hrw : γ₂ * (δ₂ / 2) = γ₂ * δ₂ / 2 := by ring
    rw [hrw]; exact h
  obtain ⟨z, hz, hzle⟩ := LinearInnerVerifierData.exists_close_of_rejProb_lt W₂ L' Y h'
  have hlt : W₂.rejProb L' Y / γ₂ < δ₂ / 2 := by
    rw [div_lt_iff₀ hγ₂]
    calc W₂.rejProb L' Y < γ₂ * (δ₂ / 2) := h'
      _ = δ₂ / 2 * γ₂ := by ring
  have hblk : ∀ j : Fin p', decoded W₁ W₂ X (W₁.query L R₁ j) = z j := by
    intro j
    have hd1 : W₂.relDistAt L' Y z j.castSucc ≤ W₂.epsilon L' Y z :=
      LinearInnerVerifierData.relDistAt_le_epsilon L' Y z _
    simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc] at hd1
    have hd2 : PCP.RobustLTC.relativeDistance (fun c => Y (Sum.inl (j, c))) (W₂.E (z j))
        < δ₂ / 2 :=
      lt_of_le_of_lt (hd1.trans (hzle.trans (le_of_eq rfl))) hlt
    refine decode_eq W₂ ?_
    rw [PCP.RobustLTC.relativeDistance_comm]
    exact hd2
  show L'.Sat (W₁.view L (decoded W₁ W₂ X) R₁)
  have hview : W₁.view L (decoded W₁ W₂ X) R₁ = flatten z := by
    funext i
    exact congrFun (hblk (finProdFinEquiv.symm i).1) _
  rw [hview]
  exact hz

/-- **Step 3, in probability form**: `Verdict₁` rejects the decoded oracles
only on the `p₁`-fraction of coins where `V₂` already rejects heavily. -/
theorem rejProb₁_le_p₁ (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'') :
    W₁.rejProb L (decoded W₁ W₂ X) ≤ p₁ W₁ W₂ L X := by
  refine Probability.eventProb_mono ?_
  intro R₁ hR
  by_contra hb
  exact hR (accepts₁_of_p₂_lt W₁ W₂ L X R₁ (not_le.mp hb))

/-! ## Soundness, step 6: the two distance accumulations -/

/-- The word `(E₂(u₁), …, E₂(u_{n₁}))`, i.e. the symbol-by-symbol `E₂`-encoding of a
`V₁`-level word. The paper's distance display interposes `E₂(Y_i)` between `X_i` and `E(x_i)`. -/
def liftEnc (u : Fin W₁.n → Sym F ℓ') : Fin (W₁.n * W₂.n) → Sym F ℓ'' :=
  fun idx => W₂.E (u (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2

@[simp]
theorem liftEnc_apply (u : Fin W₁.n → Sym F ℓ') (a : Fin W₁.n) (c : Fin W₂.n) :
    liftEnc W₁ W₂ u (finProdFinEquiv (a, c)) = W₂.E (u a) c := by
  show W₂.E (u (finProdFinEquiv.symm (finProdFinEquiv (a, c))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (a, c))).2 = _
  rw [Equiv.symm_apply_apply]

/-- The composed encoding *is* the `E₂`-lift of the `E₁`-encoding. -/
theorem compEncode_eq_liftEnc (z : Fin ℓ → F) :
    (vdata W₁ W₂).E z = liftEnc W₁ W₂ (W₁.E z) := rfl

/-- The average of the `{0,1}`-disagreement indicator is the relative distance. -/
theorem avg_ite_eq_relativeDistance {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (u v : I → A) :
    Probability.avg (fun a => if u a = v a then (0 : ℝ) else 1)
      = PCP.RobustLTC.relativeDistance u v := by
  classical
  have h1 : (PCP.RobustLTC.hammingDistance u v : ℝ)
      = ∑ a : I, (if u a = v a then (0 : ℝ) else 1) := by
    unfold PCP.RobustLTC.hammingDistance
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : u a = v a <;> simp [h]
  unfold Probability.avg PCP.RobustLTC.relativeDistance
  rw [h1]

/-- **`Δ₂(E₂(u), E₂(v)) / (n₁n₂) ≤ Δ₁(u, v) / n₁`** (second summand of the first line of the
distance display, with the paper's erroneous denominator `n₁ℓ'` corrected to `n₁`): encoding
symbol-by-symbol can only shrink the relative distance. -/
theorem relativeDistance_liftEnc_le (u v : Fin W₁.n → Sym F ℓ') :
    PCP.RobustLTC.relativeDistance (liftEnc W₁ W₂ u) (liftEnc W₁ W₂ v)
      ≤ PCP.RobustLTC.relativeDistance u v := by
  classical
  rw [← avg_ite_eq_relativeDistance u v]
  refine relativeDistance_fin_mul_le_avg _ _ _ fun a => ?_
  have hu : (fun c : Fin W₂.n => liftEnc W₁ W₂ u (finProdFinEquiv (a, c))) = W₂.E (u a) := by
    funext c; exact liftEnc_apply W₁ W₂ u a c
  have hv : (fun c : Fin W₂.n => liftEnc W₁ W₂ v (finProdFinEquiv (a, c))) = W₂.E (v a) := by
    funext c; exact liftEnc_apply W₁ W₂ v a c
  rw [hu, hv]
  by_cases h : u a = v a
  · simp [h, PCP.RobustLTC.relativeDistance]
  · simpa [h] using relativeDistance_le_one (W₂.E (u a)) (W₂.E (v a))

/-- For fixed coins `R₁` and a query slot `j`, the composed block at `V₁`'s `j`-th query is within
`eps₂(p₂(R₁))` of the `E₂`-encoding of its decoded symbol. This holds for every `R₁`, before any
passage from the query distribution to uniformly chosen block positions. -/
theorem queriedBlockDistance_le_eps₂
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (R₁ : W₁.Rand) (j : Fin p') :
    PCP.RobustLTC.relativeDistance
        (fun c : Fin W₂.n =>
          X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c
            (W₁.query L R₁ j)))
        (W₂.E (decoded W₁ W₂ X (W₁.query L R₁ j)))
      ≤ eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁) := by
  by_cases hlow : p₂ W₁ W₂ L X R₁ < γ₂ * δ₂ / 2
  · have hγ₂ := W₂.γ_pos
    set L' := W₁.cond L R₁ with hL'
    set Y := subOracle W₁.toLinearInnerVerifierData
      W₂.toLinearInnerVerifierData L X R₁ with hY
    have h' : W₂.rejProb L' Y < γ₂ * (δ₂ / 2) := by
      have hrw : γ₂ * (δ₂ / 2) = γ₂ * δ₂ / 2 := by ring
      rw [hrw]
      exact hlow
    obtain ⟨z, hz, hzle⟩ :=
      LinearInnerVerifierData.exists_close_of_rejProb_lt W₂ L' Y h'
    have hlt : W₂.rejProb L' Y / γ₂ < δ₂ / 2 := by
      rw [div_lt_iff₀ hγ₂]
      calc
        W₂.rejProb L' Y < γ₂ * (δ₂ / 2) := h'
        _ = δ₂ / 2 * γ₂ := by ring
    have hd1 : W₂.relDistAt L' Y z j.castSucc ≤ W₂.epsilon L' Y z :=
      LinearInnerVerifierData.relDistAt_le_epsilon L' Y z _
    simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc] at hd1
    have hd2 :
        PCP.RobustLTC.relativeDistance
            (fun c : Fin W₂.n =>
              X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c
                (W₁.query L R₁ j)))
            (W₂.E (z j))
          ≤ p₂ W₁ W₂ L X R₁ / γ₂ := by
      have hdist := hd1.trans hzle
      simpa [L', Y, p₂, subOracle, remap] using hdist
    have hdecode : decoded W₁ W₂ X (W₁.query L R₁ j) = z j := by
      apply decode_eq W₂
      rw [PCP.RobustLTC.relativeDistance_comm]
      exact lt_of_le_of_lt hd2 hlt
    rw [hdecode]
    simpa [eps₂, hlow] using hd2
  · simpa [eps₂, hlow] using relativeDistance_le_one
      (fun c : Fin W₂.n =>
        X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c
          (W₁.query L R₁ j)))
      (W₂.E (decoded W₁ W₂ X (W₁.query L R₁ j)))

/-- Averaging the preceding estimate over the query slots `j` and the coins `R₁` gives a bound by
the `R₁`-average of `eps₂` (assuming `0 < p'`). This is the strongest form of the paper's
block-average step that holds for every outer verifier: its left side averages over the blocks
weighted by `V₁`'s query distribution, not uniformly over the blocks of a fixed oracle. -/
theorem avg_queriedBlockDistance_le_avg_eps₂ (hp' : 0 < p')
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'') :
    Probability.avg (fun R₁ : W₁.Rand => Probability.avg fun j : Fin p' =>
        PCP.RobustLTC.relativeDistance
          (fun c : Fin W₂.n =>
            X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c
              (W₁.query L R₁ j)))
          (W₂.E (decoded W₁ W₂ X (W₁.query L R₁ j))))
      ≤ Probability.avg fun R₁ : W₁.Rand => eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁) := by
  letI : Nonempty (Fin p') := ⟨⟨0, hp'⟩⟩
  calc
    Probability.avg (fun R₁ : W₁.Rand => Probability.avg fun j : Fin p' =>
        PCP.RobustLTC.relativeDistance
          (fun c : Fin W₂.n =>
            X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c
              (W₁.query L R₁ j)))
          (W₂.E (decoded W₁ W₂ X (W₁.query L R₁ j))))
        ≤ Probability.avg (fun R₁ : W₁.Rand => Probability.avg fun _j : Fin p' =>
            eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁)) := by
          apply Probability.avg_le_avg
          intro R₁
          apply Probability.avg_le_avg
          intro j
          exact queriedBlockDistance_le_eps₂ W₁ W₂ L X R₁ j
    _ = Probability.avg (fun R₁ : W₁.Rand => eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁)) := by
      congr 1
      funext R₁
      exact Probability.avg_const _

/-- For fixed outer coins `R₁`, the `R₁`-block of `Π⁽²⁾` is within `eps₂(p₂(R₁))` of the `V₂`
proof for the decoded local `V₁` view. The decoded local view need not agree with the tuple
induced by a global message; `secondProofPartDistance_le` accounts for that mismatch. -/
theorem queriedProofDistance_le_eps₂
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (R₁ : W₁.Rand) :
    PCP.RobustLTC.relativeDistance
        (fun d : Fin W₂.N =>
          X (Sum.inr (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inr (R₁, d)))))
        (W₂.P (W₁.cond L R₁) (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)))
      ≤ eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁) := by
  by_cases hlow : p₂ W₁ W₂ L X R₁ < γ₂ * δ₂ / 2
  · have hγ₂ := W₂.γ_pos
    set L' := W₁.cond L R₁ with hL'
    set Y := subOracle W₁.toLinearInnerVerifierData
      W₂.toLinearInnerVerifierData L X R₁ with hY
    have h' : W₂.rejProb L' Y < γ₂ * (δ₂ / 2) := by
      have hrw : γ₂ * (δ₂ / 2) = γ₂ * δ₂ / 2 := by ring
      rw [hrw]
      exact hlow
    obtain ⟨z, hz, hzle⟩ :=
      LinearInnerVerifierData.exists_close_of_rejProb_lt W₂ L' Y h'
    have hlt : W₂.rejProb L' Y / γ₂ < δ₂ / 2 := by
      rw [div_lt_iff₀ hγ₂]
      calc
        W₂.rejProb L' Y < γ₂ * (δ₂ / 2) := h'
        _ = δ₂ / 2 * γ₂ := by ring
    have hdecoded : (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)) = z := by
      funext j
      apply decode_eq W₂
      rw [PCP.RobustLTC.relativeDistance_comm]
      have hd1 : W₂.relDistAt L' Y z j.castSucc ≤ W₂.epsilon L' Y z :=
        LinearInnerVerifierData.relDistAt_le_epsilon L' Y z _
      simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc] at hd1
      have hd2 := hd1.trans hzle
      have hd3 :
          PCP.RobustLTC.relativeDistance
              (fun c : Fin W₂.n =>
                X (blockIdx W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData c
                  (W₁.query L R₁ j)))
              (W₂.E (z j))
            ≤ W₂.rejProb L' Y / γ₂ := by
        simpa [L', Y, subOracle, remap] using hd2
      exact lt_of_le_of_lt hd3 hlt
    have hd1 : W₂.relDistAt L' Y z (Fin.last p') ≤ W₂.epsilon L' Y z :=
      LinearInnerVerifierData.relDistAt_le_epsilon L' Y z _
    simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_last] at hd1
    have hd2 := hd1.trans hzle
    rw [hdecoded]
    have hd3 :
        PCP.RobustLTC.relativeDistance
            (fun d : Fin W₂.N =>
              X (Sum.inr
                (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inr (R₁, d)))))
            (W₂.P (W₁.cond L R₁) z)
          ≤ p₂ W₁ W₂ L X R₁ / γ₂ := by
      simpa [L', Y, p₂, subOracle, remap] using hd2
    simpa [eps₂, hlow] using hd3
  · simpa [eps₂, hlow] using relativeDistance_le_one
      (fun d : Fin W₂.N =>
        X (Sum.inr (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inr (R₁, d)))))
      (W₂.P (W₁.cond L R₁) (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)))

/-- The distance of the `Π⁽²⁾` half from `P⁽²⁾(L, x)` is at most the average of `eps₂` plus the
probability of the event on which the decoded local `V₁` view differs from the local tuple induced
by the global message `x`. The paper omits the latter term for the proof oracle. -/
theorem secondProofPartDistance_le
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (x : Fin p → Sym F ℓ) :
    PCP.RobustLTC.relativeDistance
        (fun z : W₁.Rand × Fin W₂.N =>
          X (Sum.inr (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inr z))))
        (fun z : W₁.Rand × Fin W₂.N =>
          W₂.P (W₁.cond L z.1) (subTuple W₁.toLinearInnerVerifierData L x z.1) z.2)
      ≤ Probability.avg (fun R₁ : W₁.Rand => eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁))
        + Probability.eventProb (fun R₁ : W₁.Rand =>
            (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)) ≠
              subTuple W₁.toLinearInnerVerifierData L x R₁) := by
  classical
  refine (relativeDistance_prod_le_avg _ _
    (fun R₁ : W₁.Rand =>
      eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁) +
        Probability.propIndicator
          ((fun j => decoded W₁ W₂ X (W₁.query L R₁ j)) ≠
            subTuple W₁.toLinearInnerVerifierData L x R₁)) ?_).trans ?_
  · intro R₁
    have htri := PCP.RobustLTC.relativeDistance_triangle
      (fun d : Fin W₂.N =>
        X (Sum.inr
          (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inr (R₁, d)))))
      (W₂.P (W₁.cond L R₁) (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)))
      (W₂.P (W₁.cond L R₁) (subTuple W₁.toLinearInnerVerifierData L x R₁))
    have hfirst := queriedProofDistance_le_eps₂ W₁ W₂ L X R₁
    have hsecond :
        PCP.RobustLTC.relativeDistance
            (W₂.P (W₁.cond L R₁) (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)))
            (W₂.P (W₁.cond L R₁) (subTuple W₁.toLinearInnerVerifierData L x R₁))
          ≤ Probability.propIndicator
              ((fun j => decoded W₁ W₂ X (W₁.query L R₁ j)) ≠
                subTuple W₁.toLinearInnerVerifierData L x R₁) := by
      by_cases hview : (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)) =
          subTuple W₁.toLinearInnerVerifierData L x R₁
      · simp [hview, Probability.propIndicator, PCP.RobustLTC.relativeDistance]
      · simpa [hview, Probability.propIndicator] using relativeDistance_le_one
          (W₂.P (W₁.cond L R₁) (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)))
          (W₂.P (W₁.cond L R₁) (subTuple W₁.toLinearInnerVerifierData L x R₁))
    linarith
  · rw [Probability.avg_add, avg_propIndicator]

/-- The distance of the `Π⁽¹⁾` half from `P⁽¹⁾(L, x)` is at most the uniform average, over the
`N₁` proof blocks, of the distance of each block from the `E₂`-encoding of its decoded symbol, plus
`W₁.epsilon` at the decoded oracles. The first term is not bounded by the
query-weighted averages unless the queries of `V₁` cover the proof blocks suitably. -/
theorem firstProofPartDistance_le
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (x : Fin p → Sym F ℓ) :
    PCP.RobustLTC.relativeDistance
        (fun z : Fin W₁.N × Fin W₂.n =>
          X (Sum.inr (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inl z))))
        (fun z : Fin W₁.N × Fin W₂.n => W₂.E (W₁.P L x z.1) z.2)
      ≤ Probability.avg (fun b : Fin W₁.N =>
          PCP.RobustLTC.relativeDistance
            (fun c : Fin W₂.n =>
              X (Sum.inr
                (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inl (b, c)))))
            (W₂.E (decoded W₁ W₂ X (Sum.inr b))))
        + W₁.epsilon L (decoded W₁ W₂ X) x := by
  classical
  let raw : Fin W₁.N × Fin W₂.n → Sym F ℓ'' := fun z =>
    X (Sum.inr (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inl z)))
  let middle : Fin W₁.N × Fin W₂.n → Sym F ℓ'' := fun z =>
    W₂.E (decoded W₁ W₂ X (Sum.inr z.1)) z.2
  let target : Fin W₁.N × Fin W₂.n → Sym F ℓ'' := fun z => W₂.E (W₁.P L x z.1) z.2
  have htri := PCP.RobustLTC.relativeDistance_triangle raw middle target
  have hfirst := PCP.RobustLTC.relativeDistance_prod_eq_avg_block raw middle
  have hsecond : PCP.RobustLTC.relativeDistance middle target ≤
      W₁.epsilon L (decoded W₁ W₂ X) x := by
    have hencoded : PCP.RobustLTC.relativeDistance middle target ≤
        Probability.avg (fun b : Fin W₁.N =>
          if decoded W₁ W₂ X (Sum.inr b) = W₁.P L x b then (0 : ℝ) else 1) := by
      apply relativeDistance_prod_le_avg
      intro b
      by_cases hb : decoded W₁ W₂ X (Sum.inr b) = W₁.P L x b
      · simp [middle, target, hb, PCP.RobustLTC.relativeDistance]
      · simpa [middle, target, hb] using relativeDistance_le_one
          (W₂.E (decoded W₁ W₂ X (Sum.inr b))) (W₂.E (W₁.P L x b))
    calc
      PCP.RobustLTC.relativeDistance middle target ≤
          Probability.avg (fun b : Fin W₁.N =>
            if decoded W₁ W₂ X (Sum.inr b) = W₁.P L x b then (0 : ℝ) else 1) := hencoded
      _ = PCP.RobustLTC.relativeDistance
          (fun b : Fin W₁.N => decoded W₁ W₂ X (Sum.inr b)) (W₁.P L x) :=
        avg_ite_eq_relativeDistance _ _
      _ ≤ W₁.epsilon L (decoded W₁ W₂ X) x := by
        have hproof := LinearInnerVerifierData.relDistAt_le_epsilon
          L (decoded W₁ W₂ X) x (Fin.last p)
        simpa [LinearInnerVerifierData.relDistAt] using hproof
  dsimp [raw, middle, target] at htri hfirst ⊢
  rw [hfirst] at htri
  linarith

/-- Corrected proof-oracle accumulation: the composed proof distance is the cardinality-weighted
combination of the bounds for the two proof halves, from `firstProofPartDistance_le` (with its
uniform block-decoding term) and `secondProofPartDistance_le` (with the decoded-local-view mismatch
event). -/
theorem proofDist_bridge_corrected
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (x : Fin p → Sym F ℓ) :
    PCP.RobustLTC.relativeDistance
        (fun z : ProofIdx W₁.N W₂.n W₁.Rand W₂.N =>
          X (Sum.inr (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N z)))
        (compProofPart W₁.toLinearInnerVerifierData W₂.toLinearInnerVerifierData L x)
      ≤ (Fintype.card (Fin W₁.N × Fin W₂.n) : ℝ) /
            (Fintype.card (ProofIdx W₁.N W₂.n W₁.Rand W₂.N) : ℝ) *
          (Probability.avg (fun b : Fin W₁.N =>
              PCP.RobustLTC.relativeDistance
                (fun c : Fin W₂.n =>
                  X (Sum.inr
                    (proofIdxEquiv W₁.N W₂.n W₁.Rand W₂.N (Sum.inl (b, c)))))
                (W₂.E (decoded W₁ W₂ X (Sum.inr b))))
            + W₁.epsilon L (decoded W₁ W₂ X) x) +
        (Fintype.card (W₁.Rand × Fin W₂.N) : ℝ) /
            (Fintype.card (ProofIdx W₁.N W₂.n W₁.Rand W₂.N) : ℝ) *
          (Probability.avg (fun R₁ : W₁.Rand => eps₂ γ₂ δ₂ (p₂ W₁ W₂ L X R₁)) +
            Probability.eventProb (fun R₁ : W₁.Rand =>
              (fun j => decoded W₁ W₂ X (W₁.query L R₁ j)) ≠
                subTuple W₁.toLinearInnerVerifierData L x R₁)) := by
  classical
  rw [relativeDistance_sum_eq_weighted]
  have hfirst := firstProofPartDistance_le W₁ W₂ L X x
  have hsecond := secondProofPartDistance_le W₁ W₂ L X x
  have hweightFirst : 0 ≤
      (Fintype.card (Fin W₁.N × Fin W₂.n) : ℝ) /
        (Fintype.card (ProofIdx W₁.N W₂.n W₁.Rand W₂.N) : ℝ) := by positivity
  have hweightSecond : 0 ≤
      (Fintype.card (W₁.Rand × Fin W₂.N) : ℝ) /
        (Fintype.card (ProofIdx W₁.N W₂.n W₁.Rand W₂.N) : ℝ) := by positivity
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by simpa [compProofPart] using hfirst) hweightFirst)
    (mul_le_mul_of_nonneg_left (by simpa [compProofPart] using hsecond) hweightSecond)

/-- Corrected accumulation for one input oracle `X_i`, the first line of the distance display: the
distance from `E(x_i)` is at most the uniform distance of `X_i` from the `E₂`-lift of its decoded
blocks plus `W₁.epsilon` at the decoded oracles. Only the second term is controlled by `V₁`'s
augmented soundness. -/
theorem inputDistance_le_uniformCorrection_add_epsilon
    (L : LinearConditions F (p * ℓ)) (X : compIdx W₁ W₂ → Sym F ℓ'')
    (x : Fin p → Sym F ℓ) (i : Fin p) :
    PCP.RobustLTC.relativeDistance
        (fun j : Fin (W₁.n * W₂.n) => X (Sum.inl (i, j)))
        ((vdata W₁ W₂).E (x i))
      ≤ PCP.RobustLTC.relativeDistance
          (fun j : Fin (W₁.n * W₂.n) => X (Sum.inl (i, j)))
          (liftEnc W₁ W₂ fun a => decoded W₁ W₂ X (Sum.inl (i, a)))
        + W₁.epsilon L (decoded W₁ W₂ X) x := by
  have htri := PCP.RobustLTC.relativeDistance_triangle
    (fun j : Fin (W₁.n * W₂.n) => X (Sum.inl (i, j)))
    (liftEnc W₁ W₂ fun a => decoded W₁ W₂ X (Sum.inl (i, a)))
    ((vdata W₁ W₂).E (x i))
  have hdecoded : PCP.RobustLTC.relativeDistance
      (liftEnc W₁ W₂ fun a => decoded W₁ W₂ X (Sum.inl (i, a)))
      ((vdata W₁ W₂).E (x i)) ≤ W₁.epsilon L (decoded W₁ W₂ X) x := by
    rw [compEncode_eq_liftEnc]
    refine (relativeDistance_liftEnc_le W₁ W₂ _ _).trans ?_
    have hinput := LinearInnerVerifierData.relDistAt_le_epsilon
      L (decoded W₁ W₂ X) x i.castSucc
    simpa [LinearInnerVerifierData.relDistAt] using hinput
  linarith

/- **The block-average step of the proof of Lemma 5.4** — the one place where GS's argument does
not follow from what precedes it.

The paper says: "recall that the `Y_i`'s are at relative distance at most `E_{R₁}[ε₂(R₁)]` from
the corresponding blocks of the `X_i`'s". The left-hand side of that comparison is an average over
the `n₁` block positions of `X_i` (each weighted `1/n₁`); the right-hand side is an average over
`V₁`'s coins `R₁`. The bound `ε₂(R₁)` is available only at the `p'` positions
`Verdict₁` *queries* on coins `R₁`, so the two averages coincide only when the marginal
distribution of `Verdict₁`'s queries is uniform over the `p·n₁ + N₁` oracle positions — a
*smoothness* condition that Definition 5.1 never imposes.

This is a defect of the statement, not merely a missing weighted-average lemma. Augmented
soundness does not force an input position to be queried: a verifier can leave an input oracle
unqueried while its canonical tuples still explain every possible value of that input oracle, and
use a queried proof oracle to account for the only nonzero distance.

Counterexample (over `F₂`). Let `V₁` have one input symbol and one proof symbol, with `E₁` the
identity, `P₁ = 0`, and its sole query directed to the proof symbol; let its condition require
that proof symbol to be zero. Its augmented soundness holds: for any input/proof pair, choose the
message equal to the input, so `minEpsilon₁` is zero when the proof is zero and one otherwise,
exactly the case detected by the query. Let `V₂` have one input oracle, no proof oracle, and
`E₂(z) = (z,z)` with its query checking the equality of the two coordinates. Give the composed
input block `(1,0)` and the queried `V₁` proof block `E₂(0) = (0,0)`. Then `p₂(R₁) = 0`, hence the
right side of the paper's comparison is zero; but the inner decoder returns its fallback value on
`(1,0)`, and the left-hand block distance to `E₂(0)` is `1/2`.

What the `V₂` soundness argument does give:

* **Left side.** For fixed `i`, the paper's left side is
  `avg_{a : Fin n₁} Δ(X_i[a], E₂(D₂(X_i[a])))`: the `c : Fin n₂` coordinate has already been
  averaged inside `relativeDistance`, and `a` remains uniformly averaged over *all* blocks of
  input oracle `i`.
* **Right side.** The right side is `avg_{R₁} ε₂(p₂(R₁))`. There is no query-slot average and no
  conditioning on which `V₁` oracle `W₁.query L R₁ j` addresses.
* **Steps justified by `V₂` soundness.** Fix `R₁`; split at
  `p₂(R₁) < γ₂δ₂/2`; in the case `p₂(R₁) < γ₂δ₂/2` correct the entire `V₂` tuple and identify
  each queried input block's correction with `decoded` using uniqueness; otherwise use
  `relativeDistance ≤ 1`; average over `j : Fin p'`; then average over `R₁`. This proves only the
  query-weighted aggregate

  ```text
  avg R₁, avg j,
    Δ(X[blockIdx · · (W₁.query L R₁ j)],
      E₂(decoded X (W₁.query L R₁ j)))
    ≤ avg R₁, ε₂(p₂(R₁)).
  ```

  Both `R₁` and `j` must remain averaged until this endpoint. Replacing their induced query
  distribution by the uniform `a : Fin n₁` distribution for a fixed input `i` is an additional
  change-of-measure step, not a reindexing supplied by the present definitions. Perturbing a
  single block does not supply it either: an unqueried input value can be absorbed by choosing the
  decoded message, exactly as in the counterexample above.

The displayed query-weighted inequality is therefore the strongest form of the paper's step
available unconditionally, but `LinearInnerVerifierData.epsilon` is the maximum of *uniform
full-oracle* relative distances, so it does not yield augmented soundness of the composition.
That requires either a smoothness/coverage property of the particular outer verifier, or an
additional independent block-sampling test with corresponding resource changes. Neither follows
from `LinearInnerVerifier`.

The uniform statement is accordingly replaced by two valid ones:
`queriedBlockDistance_le_eps₂`, for the blocks `V₁` queries, and
`inputDistance_le_uniformCorrection_add_epsilon`, which keeps the uniform block-decoding error
term. -/

/- **The proof-oracle accumulation of the proof of Lemma 5.4**, "The same holds with respect to
the distance of `Π⁽¹⁾` from `P⁽¹⁾(L, x₁, …, x_p)` … it follows that the relative distance between
`Π⁽²⁾` and `P⁽²⁾(L, x₁, …, x_p)` is at most `p₁ + E_{R₁}[ε₂(R₁)]`".

The printed argument has two independent defects. First it inherits the block-average defect
above (for the `N₁` blocks of `Π⁽¹⁾`). Second, even after adding a coverage hypothesis, the
claimed unweighted right side is not forced by augmented soundness: the `N₁` proof blocks may
have highly nonuniform query marginals. A block queried with probability `q` can contribute a
distance of order `1/N₁` while contributing only `q` to the `R₁` average; the augmented-soundness
constant of `V₁` may shrink with `q`, but it does not occur in the paper's right side.

Counterexample: take `V₁` with no input oracles, `N₁ = K` proof symbols, a uniform finite coin
space whose query distribution gives one proof position probability `q < 1/(2K)`, and a condition
checking the queried symbol is zero. Set `P₁ = 0` and choose the positive augmented constant small
enough to account for the least query marginal; this is a valid Definition-5.1 verifier. Take
`V₂` with `E₂(z) = (z,z)` and its equality tester. Put an inner word at the rare proof position
that is at distance `1/2` from every decoded `E₂` word, and put zero blocks elsewhere. The decoded
`V₁` proof is still zero, so `W₁.epsilon = 0`; the composed proof distance is `1/(2K)`, while
`avg eps₂ = q < 1/(2K)`.

The missing weighted recombination of the two proof halves (with weights `N₁n₂/N` and
`2^{r₁}N₂/N`) does not repair this earlier failure; a corrected theorem needs query-weighted block
terms. `proofDist_bridge_corrected` is the exact weighted statement and keeps both the uniform
error term on the blocks of `Π⁽¹⁾` and the decoded-local-view mismatch event. -/

/-! ## Soundness, step 6: the numerical chain -/

/-- `r ≤ γ₁ε/3` and `ε ≤ δ₁δ₂ ≤ δ₁` put `r` strictly below `V₁`'s soundness threshold
`γ₁ · δ₁/2`. -/
theorem rejProb₁_lt_aux {a b c e r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc' : c ≤ 1) (_he : 0 ≤ e)
    (hec : e ≤ b * c) (hr : r ≤ a * e / 3) : r < a * (b / 2) := by
  have h1 : b * c ≤ b := by nlinarith
  have h2 : e ≤ b := le_trans hec h1
  have h3 : a * e ≤ a * b := by nlinarith
  linarith [mul_pos ha hb]

/-- `r ≤ γ₁ε/3` gives `r/γ₁ ≤ ε/3`, the first summand of the numerical chain. -/
theorem div_le_third {a e r : ℝ} (ha : 0 < a) (hr : r ≤ a * e / 3) : r / a ≤ e / 3 := by
  rw [div_le_iff₀ ha, show e / 3 * a = a * e / 3 from by ring]
  exact hr

/-- **The numerical chain `ε/3 + (E_{R₁}[p₂(R₁)]/γ₂ + p₁) ≤ ε`** of the proof of Lemma 5.4, the
arithmetic verdict on the constant `γ₁γ₂δ₂/6`.

The three summands are bounded by `ε/3`, `ε/6` and `ε/3`, totalling `5ε/6`. `γ₁ ≤ 1` is a
hypothesis of Lemma 5.4; `δ₂ ≤ 1` is not stated there but always holds (`delta_le_one`).
Note that `γ₂ ≤ 1` — the other hypothesis of Lemma 5.4 — is *not* needed. -/
theorem final_bound {γ₁ γ₂ δ₂ ε P₁ Ep₂ : ℝ} (hγ₁' : γ₁ ≤ 1) (hγ₂ : 0 < γ₂) (hδ₂ : 0 < δ₂)
    (hδ₂' : δ₂ ≤ 1) (_hγ₁ : 0 < γ₁) (hε : 0 ≤ ε) (hP₁ : P₁ ≤ γ₁ * ε / 3)
    (hEp : Ep₂ ≤ γ₁ * γ₂ * δ₂ / 6 * ε) :
    ε / 3 + (Ep₂ / γ₂ + P₁) ≤ ε := by
  have hg : γ₁ * δ₂ ≤ 1 := by nlinarith
  have h1 : Ep₂ / γ₂ ≤ ε / 6 := by
    rw [div_le_iff₀ hγ₂]
    nlinarith [mul_nonneg (mul_nonneg hγ₂.le hε) (sub_nonneg.mpr hg)]
  have h2 : P₁ ≤ ε / 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ₁') hε]
  linarith

/-! ## What is missing for Lemma 5.4

The construction `data`, perfect completeness, encoding distance, Markov step, and numerical bound
are proved above. The paper's final accumulation rests on the two uniform distance statements
shown false above. Obtaining a `LinearInnerVerifier` for the composition requires a theorem, for
the particular outer verifier, that bounds the error terms kept by
`inputDistance_le_uniformCorrection_add_epsilon` and `proofDist_bridge_corrected`. -/

end Verifier

end IVComp

end
end
end PCP.GoldreichSudan
