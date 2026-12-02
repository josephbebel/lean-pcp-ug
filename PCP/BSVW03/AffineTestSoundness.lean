import PCP.BSVW03.AffineTestFourier
import PCP.BSVW03.EpsilonOrthogonal

/-!
# BSVW §3.3 — Theorem 3.5, the Derandomized Linearity Analysis

This file proves **Theorem 3.5** of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03).

Verbatim (§3.2):

> **Theorem 3.5 (Derandomized Linearity Analysis).** Let `S ⊂ Z_p^m` be an `ε`-biased set for
> `ε ≥ 0`, and `f : Z_p^m → μ_p` be an arbitrary function that preserves scalar multiplication.
> Assume AffTest`_S^f` accepts with probability `1/p + (1 − 1/p)·δ`. Then
> 1. There exists `α ∈ Z_p^m` such that `|f̂_α| ≥ √(δ² − ε)`. Hence `f` has agreement
>    `≥ (1/p)(1 + √(δ² − ε))` with some affine function.
> 2. If `δ = 1 − γ` then there exists `α ∈ Z_p^m` such that `|f̂_α| ≥ √(1 − √(2γ) − ε)`. Hence
>    `f` has agreement `≥ (1/p)(1 + √(1 − √(2δ)))` with some affine function.

## Reading notes and departures from the paper

* **Typo in the statement of part 2.** The closing sentence of part 2 writes the agreement as
  `(1/p)(1 + √(1 − √(2δ)))`, with `δ`; the displayed Fourier bound immediately before it and the
  whole of the §3.3 proof use `γ`. The `δ` is a typo: the proof only ever
  produces `1 − √(2γ) − ε`. We formalize the `γ` version.

* **Part 2 is a formal weakening of part 1.** With `δ = 1 − γ ≥ 0` one always has
  `1 − √(2γ) ≤ (1 − γ)² = δ²` (`one_sub_sqrt_two_mul_le_sq`), so the bound of part 2 follows from
  that of part 1 with no extra work. Consequently `zpDerandAffAcceptance_part2` below is deduced
  from part 1. The paper's argument through the Unique Decoding half of Lemma 2.3 is
  formalized separately as `zpDerandAffAcceptance_part2_unique`; it proves a different bound,
  for a *specific* `α` (the one supplied by the averaging step).

* **The paper's part-2 arithmetic is slightly off.** §3.3 concludes
  `1 − γ ≤ (1 − γ)·f̂_α² + ε + √(2γ)` and then reads off `f̂_α² ≥ 1 − √(2γ) − ε`, which does not
  follow (dividing by `1 − γ` leaves `f̂_α² ≥ 1 − (ε + √(2γ))/(1 − γ)`). What the argument does
  give — and what `zpDerandAffAcceptance_part2_unique` proves — is
  `f̂_α² ≥ 1 − γ − √(2γ) − ε` for the `α` supplied by the averaging step.

* **Acceptance probability.** `zpDerandAffAcceptance f S` is complex-valued in this
  development, so "accepts with probability `1/p + (1 − 1/p)·δ`" is stated as the equation
  `zpDerandAffAcceptance f S = ((1/p + (1 − 1/p) * δ : ℝ) : ℂ)`, with `δ : ℝ`. Under
  `RespectsExp` the acceptance probability really is real (cf.
  `zpBLRAcceptance_real_of_respectsExp` for the full cube), so this loses nothing.

* **Radicands may be negative.** `Real.sqrt` of a negative number is `0`, so the conclusions
  stay true (but vacuous) when `δ² < ε`. The hypotheses `0 ≤ ε` and `0 ≤ δ` are the ones the
  paper intends and are used.

## Main definitions

* `restrictedFPow S f a` — the paper's `u`, the restriction of `f^a` to the sample set `S`.
* `restrictedCharCode S a` — the paper's code `C_S = {v_α}`, `v_α = χ_α^a↾S = χ_{a·α}↾S`.

## Main results

* `epsOrthogonal_restrictedCharCode` — the ε-orthogonality step of §3.3: for `a ≠ 0` and `S` `ε`-biased,
  `C_S` is an `ε`-orthogonal code.
* `exists_nonzero_norm_derandTerm_ge` — the triangle-inequality step of §3.3.
* `zpDerandAffAcceptance_part1` — Theorem 3.5, part 1.
* `zpDerandAffAcceptance_part1_agreement` — its agreement corollary, §3.2, resting on
  `zpAgreementRateShift_of_respectsExp` (the §3.1 formula `(1/p)(1 − f̂_α)` for the
  agreement of `f` with a *nontrivial* affine shift `ζ · χ_α`, which is the case needed when
  `f̂_α < 0`) and `exists_affine_agreement_ge`.
* `zpDerandAffAcceptance_part2` — Theorem 3.5, part 2 (with the `γ` reading).
* `zpDerandAffAcceptance_part2_unique` — the paper's unique-decoding argument for part 2.
* `zpBLRAcceptance_part1` — Theorem 3.4 (§3.1) as the `ε = 0`, `S = id` special case
  of part 1, as claimed in §3.2, together with `zpBLRAcceptance_thm34_of_le`, the
  independent derivation of the same statement from `zpBLRAcceptance_le`.
-/

namespace PCP.BSVW03
section

open PCP.HastadWigderson.ZpGraphTest
open PCP (complexAvg)
open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-! ## The restricted code `C_S` and the restricted word `u` -/

section Code

variable {m : ℕ} {Y : Type*} [Fintype Y]

/-- The paper's `u`: the restriction of `f^a` to the sample set `S` (§3.3). -/
def restrictedFPow (S : Y → ZpCube p m) (f : ZpCube p m → ZMod p) (a : ZMod p) : Y → ℂ :=
  fun s => zpFPow f a (S s)

/-- The paper's code `C_S = {v_α : α ∈ Z_p^m}` (§3.3), as an indexed family:
`v_α` is the restriction to `S` of `χ_α^a = χ_{a·α}`.

Note the `a`-twist: the code that the analysis of Theorem 3.5 uses depends on the character
index `a ≠ 0` selected by the triangle-inequality step, and `α ↦ a · α` is a bijection of
frequency space, so this really is the same code `{χ_β↾S : β}` for every `a ≠ 0`. -/
def restrictedCharCode (S : Y → ZpCube p m) (a : ZMod p) :
    (Fin m → ZMod p) → (Y → ℂ) :=
  fun α s => linChi (fun i => a * α i) (S s)

/-- Every character has unit modulus, pointwise. -/
theorem norm_linChi (α : Fin m → ZMod p) (x : ZpCube p m) : ‖linChi α x‖ = 1 :=
  AddChar.norm_apply (psi p) _

/-- Every restricted codeword is a `‖·‖_S`-unit vector (§2.2). -/
theorem normS_restrictedCharCode [Nonempty Y] (S : Y → ZpCube p m) (a : ZMod p)
    (α : Fin m → ZMod p) : normS (restrictedCharCode S a α) = 1 :=
  normS_eq_one_of_norm_eq_one fun _ => norm_linChi _ _

/-- The restricted word `u = f^a↾S` is a `‖·‖_S`-unit vector; in particular `‖u‖_S ≤ 1`, the
hypothesis of Lemma 2.3. -/
theorem normS_restrictedFPow [Nonempty Y] (S : Y → ZpCube p m) (f : ZpCube p m → ZMod p)
    (a : ZMod p) : normS (restrictedFPow S f a) = 1 :=
  normS_eq_one_of_norm_eq_one fun _ => AddChar.norm_apply (psi p) _

/-- Linear forms are additive in the frequency: `(α − β)(x) = α(x) − β(x)`. -/
theorem linearOf_sub (α β : Fin m → ZMod p) (x : ZpCube p m) :
    linearOf (fun i => α i - β i) x = linearOf α x - linearOf β x := by
  show (∑ i : Fin m, (α i - β i) * x i) = (∑ i : Fin m, α i * x i) - ∑ i : Fin m, β i * x i
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The inner product of two restricted codewords is the `S`-average of a single character:
`⟨v_α, v_β⟩_S = 𝔼_{y ∈ S} χ_{a·(α−β)}(y)`. -/
theorem innerS_restrictedCharCode (S : Y → ZpCube p m) (a : ZMod p) (α β : Fin m → ZMod p) :
    innerS (restrictedCharCode S a α) (restrictedCharCode S a β) =
      complexAvg (fun s : Y => linChi (fun i => a * (α i - β i)) (S s)) := by
  unfold innerS restrictedCharCode
  refine congrArg complexAvg (funext fun s => ?_)
  simp only [linChi]
  rw [← psi_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  rw [linearOf_smul_left, linearOf_smul_left, linearOf_smul_left, linearOf_sub]
  ring

/-- The twisted difference frequency `a·(α − β)` is nonzero when `a ≠ 0` and `α ≠ β`; this is
exactly where `ε`-bias applies. -/
theorem twisted_sub_ne_zero {a : ZMod p} (ha : a ≠ 0) {α β : Fin m → ZMod p} (hαβ : α ≠ β) :
    (fun i => a * (α i - β i)) ≠ (0 : Fin m → ZMod p) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hαβ
  intro hzero
  exact mul_ne_zero ha (sub_ne_zero.mpr hi) (congrFun hzero i)

/-- **The ε-orthogonality step** (§3.3): for `S` an `ε`-biased set and any `a ≠ 0`, the
restricted characters `v_α = χ_α^a↾S` form an `ε`-orthogonal code.

*Proof.* Unit norm is `normS_eq_one_of_norm_eq_one`, since characters have unit modulus. For
`α ≠ β`, `⟨v_α, v_β⟩_S` is the `S`-average of the single character `χ_{a·(α−β)}`
(`innerS_restrictedCharCode`), whose frequency is nonzero because `a ≠ 0` and `α ≠ β`
(`twisted_sub_ne_zero`); `ε`-bias bounds that average by `ε`. -/
theorem epsOrthogonal_restrictedCharCode [Nonempty Y] {S : Y → ZpCube p m} {ε : ℝ}
    (hS : zpSmallBias S ε) {a : ZMod p} (ha : a ≠ 0) :
    EpsOrthogonal (restrictedCharCode S a) ε := by
  refine ⟨fun α => normS_restrictedCharCode S a α, fun α β hαβ => ?_⟩
  rw [innerS_restrictedCharCode]
  exact hS _ (twisted_sub_ne_zero ha hαβ)

end Code

/-! ## Parseval as a distribution on frequencies -/

section Parseval

variable {m : ℕ}

/-- Parseval (`sum_normSq_linFhat_eq_one`) as a *real* identity: `∑_α f̂_α² = 1`.  Together with
`sq_nonneg` this is the statement that `{f̂_α²}` is a probability distribution on frequencies,
as the paper's proof of Theorem 3.5 requires (§3.3). -/
theorem sum_normSq_linFhat_eq_one_real (f : ZpCube p m → ZMod p) :
    (∑ α : Fin m → ZMod p, ‖linFhat f α‖ ^ 2) = 1 := by
  exact_mod_cast sum_normSq_linFhat_eq_one_complex f

end Parseval

/-! ## The triangle-inequality step (§3.3) -/

section TriangleStep

variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]

/-- `Fintype.card (ZMod p) = p`, as a complex number. -/
theorem card_zmod_complex : (Fintype.card (ZMod p) : ℂ) = (p : ℂ) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  rw [ZMod.card]

/-- The sum of the nonzero derandomized character terms is `(p − 1)·δ` when the test accepts with
probability `1/p + (1 − 1/p)·δ`. -/
theorem sum_derandBLRTerm_erase_zero {f : ZpCube p m → ZMod p} {S : Y → ZpCube p m} {δ : ℝ}
    (hacc : zpDerandAffAcceptance f S = ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ)) :
    (∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, zpDerandBLRTerm f a S) =
      ((((p : ℝ) - 1) * δ : ℝ) : ℂ) := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := by
    have : (0 : ℕ) < p := Nat.Prime.pos Fact.out
    exact_mod_cast this.ne'
  have hsplit : (∑ a : ZMod p, zpDerandBLRTerm f a S) =
      zpDerandBLRTerm f 0 S +
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, zpDerandBLRTerm f a S :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  rw [zpDerandAffAcceptance_eq_sum, hsplit, zpDerandBLRTerm_zero f S,
    card_zmod_complex] at hacc
  have hpush : (((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ)) : ℂ) =
      1 / (p : ℂ) + (1 - 1 / (p : ℂ)) * (δ : ℂ) := by push_cast; ring
  rw [hpush] at hacc
  have hgoal : ((((p : ℝ) - 1) * δ : ℝ) : ℂ) = ((p : ℂ) - 1) * (δ : ℂ) := by push_cast; ring
  rw [hgoal]
  field_simp at hacc ⊢
  linear_combination hacc

/-- **The triangle-inequality step** (§3.3): if the test accepts with probability
`1/p + (1 − 1/p)·δ` then some `a ≠ 0` has `δ ≤ |T_a^S(f)|`. -/
theorem exists_nonzero_norm_derandBLRTerm_ge {f : ZpCube p m → ZMod p} {S : Y → ZpCube p m}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hacc : zpDerandAffAcceptance f S = ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ)) :
    ∃ a : ZMod p, a ≠ 0 ∧ δ ≤ ‖zpDerandBLRTerm f a S‖ := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hcard : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hne : ((Finset.univ : Finset (ZMod p)).erase 0).Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.one_le_of_lt hp2
  -- The sum of the nonzero terms has norm exactly `(p − 1)·δ`.
  have hnorm : ((p : ℝ) - 1) * δ =
      ‖∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, zpDerandBLRTerm f a S‖ := by
    rw [sum_derandBLRTerm_erase_zero hacc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ ((p : ℝ) - 1) * δ)]
  -- Triangle inequality, then averaging over the `p − 1` nonzero characters.
  have hle : ∑ _a ∈ (Finset.univ : Finset (ZMod p)).erase 0, δ ≤
      ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖zpDerandBLRTerm f a S‖ := by
    refine le_trans (le_of_eq ?_) (hnorm ▸ norm_sum_le _ _)
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast; ring
  obtain ⟨a, ha, hab⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨a, (Finset.mem_erase.mp ha).1, hab⟩

end TriangleStep

/-! ## Part 1: the List Decoding half of Lemma 2.3 -/

section Part1

variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
/-- Lemma 3.6 with the restricted word and code named as in §3.3:
`T_a^S(f) = ∑_α f̂_α² · ⟨u, v_α⟩_S`. -/
theorem zpDerandBLRTerm_eq_sum_code {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {a : ZMod p} (ha : a ≠ 0) (S : Y → ZpCube p m) :
    zpDerandBLRTerm f a S =
      ∑ α : Fin m → ZMod p, ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ) *
        innerS (restrictedFPow S f a) (restrictedCharCode S a α) :=
  zpDerandBLRTerm_eq_sum_linFhat hf ha S

omit [Nonempty Y] in
/-- The two orders of the arguments of `⟨·,·⟩_S` give conjugate sums, hence the same norm; this
is what lets Lemma 2.3 (stated with `⟨v_i, u⟩_S`) be applied to Lemma 3.6 (stated with
`⟨u, v_i⟩_S`). -/
theorem norm_sum_innerS_comm {ι : Type*} [Fintype ι] (D : ι → ℝ) (u : Y → ℂ) (v : ι → Y → ℂ) :
    ‖∑ i, (D i : ℂ) * innerS u (v i)‖ = ‖∑ i, (D i : ℂ) * innerS (v i) u‖ := by
  have hconj : (∑ i, (D i : ℂ) * innerS (v i) u) =
      (starRingEnd ℂ) (∑ i, (D i : ℂ) * innerS u (v i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, Complex.conj_ofReal, innerS_conj_symm]
  rw [hconj, RCLike.norm_conj]

/-- **The List Decoding bound on a single character term** (§3.3): if every
`f̂_α² ≤ M`, then `|T_a^S(f)| ≤ √(M + ε)` for every `a ≠ 0`. -/
theorem norm_zpDerandBLRTerm_le {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {S : Y → ZpCube p m} {ε : ℝ} (hε : 0 ≤ ε) (hS : zpSmallBias S ε)
    {a : ZMod p} (ha : a ≠ 0) {M : ℝ} (hM : ∀ α : Fin m → ZMod p, ‖linFhat f α‖ ^ 2 ≤ M) :
    ‖zpDerandBLRTerm f a S‖ ≤ Real.sqrt (M + ε) := by
  rw [zpDerandBLRTerm_eq_sum_code hf ha S,
    norm_sum_innerS_comm (fun α : Fin m → ZMod p => ‖linFhat f α‖ ^ 2)]
  exact epsOrthogonal_listDecoding_sup (epsOrthogonal_restrictedCharCode hS ha) hε
    (le_of_eq (normS_restrictedFPow S f a)) _ (fun α => sq_nonneg _)
    (sum_normSq_linFhat_eq_one_real f) hM

/-- Some frequency maximizes `f̂_α²`. -/
theorem exists_max_normSq_linFhat (f : ZpCube p m → ZMod p) :
    ∃ α₀ : Fin m → ZMod p, ∀ α : Fin m → ZMod p, ‖linFhat f α‖ ^ 2 ≤ ‖linFhat f α₀‖ ^ 2 := by
  classical
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → ZMod p))
    (fun α => ‖linFhat f α‖ ^ 2) ⟨0, Finset.mem_univ _⟩
  exact ⟨α₀, fun α => hα₀ α (Finset.mem_univ _)⟩

/-- **Theorem 3.5, part 1, Fourier form** (§3.2): if the `ε`-biased derandomized
affineness test accepts with probability `1/p + (1 − 1/p)·δ`, then some Fourier coefficient
satisfies `|f̂_α| ≥ √(δ² − ε)`.

*Proof.* The triangle-inequality step (`exists_nonzero_norm_derandBLRTerm_ge`) produces `a ≠ 0`
with `δ ≤ |T_a^S(f)|`; Lemma 3.6 rewrites `T_a^S(f)` as `∑_α f̂_α² ⟨u, v_α⟩_S`; the restricted
characters form an `ε`-orthogonal code (`epsOrthogonal_restrictedCharCode`) and `{f̂_α²}` is a
distribution on it (`sum_normSq_linFhat_eq_one_real`), so the List Decoding half of Lemma 2.3
gives `δ ≤ √(max_α f̂_α² + ε)`. -/
theorem zpDerandAffAcceptance_part1 {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {S : Y → ZpCube p m} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hS : zpSmallBias S ε)
    (hacc : zpDerandAffAcceptance f S = ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ)) :
    ∃ α : Fin m → ZMod p, Real.sqrt (δ ^ 2 - ε) ≤ ‖linFhat f α‖ := by
  obtain ⟨a, ha, hTa⟩ := exists_nonzero_norm_derandBLRTerm_ge hδ hacc
  obtain ⟨α₀, hα₀⟩ := exists_max_normSq_linFhat f
  refine ⟨α₀, ?_⟩
  have hsqrt : δ ≤ Real.sqrt (‖linFhat f α₀‖ ^ 2 + ε) :=
    hTa.trans (norm_zpDerandBLRTerm_le hf hε hS ha hα₀)
  have hsq : δ ^ 2 ≤ ‖linFhat f α₀‖ ^ 2 + ε :=
    (Real.le_sqrt hδ (by positivity)).mp hsqrt
  calc Real.sqrt (δ ^ 2 - ε) ≤ Real.sqrt (‖linFhat f α₀‖ ^ 2) := by
        exact Real.sqrt_le_sqrt (by linarith)
  _ = ‖linFhat f α₀‖ := Real.sqrt_sq (norm_nonneg _)

end Part1

/-! ## Generic averaging lemmas for a distribution against a bounded score -/

section Averaging

variable {ι : Type*} [Fintype ι] {D c : ι → ℝ}

/-- If a `D`-average of scores is at least `b`, then the maximizing score is at least `b`. -/
theorem exists_max_of_weighted_sum_le [Nonempty ι] (hD : ∀ i, 0 ≤ D i) (hDsum : ∑ i, D i = 1)
    {b : ℝ} (hb : b ≤ ∑ i, D i * c i) :
    ∃ i₀ : ι, b ≤ c i₀ ∧ ∀ i, c i ≤ c i₀ := by
  classical
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) c ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  have hle : ∑ i, D i * c i ≤ ∑ _i : ι, D _i * c i₀ :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ _)) (hD i)
  rw [← Finset.sum_mul, hDsum, one_mul] at hle
  exact ⟨i₀, le_trans hb hle, fun i => hi₀ i (Finset.mem_univ _)⟩

/-- Splitting a `D`-average off the distinguished index `i₀`: if every other score is at most `K`
and every score is at most `1`, the average is at most `D i₀ + K`. -/
theorem weighted_sum_split_le (hD : ∀ i, 0 ≤ D i) (hDsum : ∑ i, D i = 1) (i₀ : ι) {K : ℝ}
    (hK : 0 ≤ K) (hc1 : ∀ i, c i ≤ 1) (hrest : ∀ i, i ≠ i₀ → c i ≤ K) :
    ∑ i, D i * c i ≤ D i₀ + K := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h1 : D i₀ * c i₀ ≤ D i₀ := by nlinarith [hD i₀, hc1 i₀]
  have h2 : ∑ i ∈ (Finset.univ : Finset ι).erase i₀, D i * c i ≤
      ∑ i ∈ (Finset.univ : Finset ι).erase i₀, D i * K :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hrest i (Finset.mem_erase.mp hi).1) (hD i)
  have h4 : ∑ i ∈ (Finset.univ : Finset ι).erase i₀, D i ≤ 1 := by
    rw [← hDsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hD i
  have h3 : ∑ i ∈ (Finset.univ : Finset ι).erase i₀, D i * K ≤ K := by
    rw [← Finset.sum_mul]
    nlinarith
  linarith

end Averaging

/-! ## Part 2: the Unique Decoding half of Lemma 2.3 -/

section Part2

variable {m : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
/-- Every restricted inner product is bounded by `1` (Cauchy–Schwarz, both sides being unit
vectors). -/
theorem norm_innerS_restricted_le_one (S : Y → ZpCube p m) (f : ZpCube p m → ZMod p)
    (a : ZMod p) (α : Fin m → ZMod p) :
    ‖innerS (restrictedFPow S f a) (restrictedCharCode S a α)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [innerS_def, Fintype.card_eq_zero]
  · have h := norm_innerS_le (restrictedFPow S f a) (restrictedCharCode S a α)
    rwa [normS_restrictedFPow, normS_restrictedCharCode, mul_one] at h

omit [Nonempty Y] in
/-- Triangle inequality on the Lemma 3.6 expansion of a character term. -/
theorem norm_zpDerandBLRTerm_le_sum {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {a : ZMod p} (ha : a ≠ 0) (S : Y → ZpCube p m) :
    ‖zpDerandBLRTerm f a S‖ ≤
      ∑ α : Fin m → ZMod p, ‖linFhat f α‖ ^ 2 *
        ‖innerS (restrictedFPow S f a) (restrictedCharCode S a α)‖ := by
  rw [zpDerandBLRTerm_eq_sum_code hf ha S]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- **Theorem 3.5, part 2, by the paper's argument** (§3.3).

With `δ = 1 − γ`, averaging produces a frequency `α` whose restricted codeword already has
`⟨u, v_α⟩_S ≥ 1 − γ`; the Unique Decoding half of Lemma 2.3 then bounds every *other* `⟨u, v_β⟩_S`
by `ε + √(2γ)`, and Parseval turns that into a lower bound on `f̂_α²` for that same `α`.

*Discrepancy with the paper.* §3.3 asserts the resulting inequality is
`1 − γ ≤ (1 − γ)·f̂_α² + ε + √(2γ)` and reads off `f̂_α² ≥ 1 − √(2γ) − ε`.  The step that
produces the factor `(1 − γ)` on the right is not justified — the split of the Parseval sum
bounds the `α`-term by `f̂_α² · ⟨u, v_α⟩_S ≤ f̂_α²`, with no `(1 − γ)` — and even granting the
paper's inequality, dividing by `1 − γ` gives `f̂_α² ≥ 1 − (ε + √(2γ))/(1 − γ)`, not
`1 − √(2γ) − ε`.  What the argument does establish is the bound below, which is weaker by `γ`.
The paper's *stated* bound is nevertheless true: it is a consequence of part 1, see
`zpDerandAffAcceptance_part2`. -/
theorem zpDerandAffAcceptance_part2_unique {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {S : Y → ZpCube p m} {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hS : zpSmallBias S ε)
    (hacc : zpDerandAffAcceptance f S =
      ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * (1 - γ) : ℝ) : ℂ)) :
    ∃ (a : ZMod p) (α : Fin m → ZMod p), a ≠ 0 ∧
      1 - γ ≤ ‖innerS (restrictedFPow S f a) (restrictedCharCode S a α)‖ ∧
      1 - γ - Real.sqrt (2 * γ) - ε ≤ ‖linFhat f α‖ ^ 2 := by
  classical
  obtain ⟨a, ha, hTa⟩ := exists_nonzero_norm_derandBLRTerm_ge (by linarith) hacc
  set c : (Fin m → ZMod p) → ℝ :=
    fun α => ‖innerS (restrictedFPow S f a) (restrictedCharCode S a α)‖ with hc_def
  have hsum : 1 - γ ≤ ∑ α : Fin m → ZMod p, ‖linFhat f α‖ ^ 2 * c α :=
    hTa.trans (norm_zpDerandBLRTerm_le_sum hf ha S)
  -- Averaging: some `α₀` maximizes the agreement `c`, and already has `c α₀ ≥ 1 − γ`.
  obtain ⟨α₀, hα₀, -⟩ := exists_max_of_weighted_sum_le (D := fun α => ‖linFhat f α‖ ^ 2)
    (fun α => sq_nonneg _) (sum_normSq_linFhat_eq_one_real f) hsum
  refine ⟨a, α₀, ha, hα₀, ?_⟩
  -- Unique Decoding: every other codeword is `(ε + √(2γ))`-far from `u`.
  have hrest : ∀ β : Fin m → ZMod p, β ≠ α₀ → c β ≤ ε + Real.sqrt (2 * γ) := fun β hβ =>
    epsOrthogonal_uniqueDecoding (epsOrthogonal_restrictedCharCode hS ha)
      (le_of_eq (normS_restrictedFPow S f a)) hγ hα₀ hβ
  have hK : (0 : ℝ) ≤ ε + Real.sqrt (2 * γ) := by linarith [Real.sqrt_nonneg (2 * γ)]
  have hsplit := weighted_sum_split_le (D := fun α : Fin m → ZMod p => ‖linFhat f α‖ ^ 2) (c := c)
    (fun α => sq_nonneg _) (sum_normSq_linFhat_eq_one_real f) α₀ hK
    (fun α => norm_innerS_restricted_le_one S f a α) hrest
  linarith

/-- Arithmetic core of part 2: `1 − √(2γ) ≤ (1 − γ)²` for every `γ ≥ 0`.  Substituting
`t = √(2γ)` (so `γ = t²/2`) this is `t⁴/4 − t² + t ≥ 0` for `t ≥ 0`. -/
theorem one_sub_sqrt_two_mul_le_sq {γ : ℝ} (hγ : 0 ≤ γ) :
    1 - Real.sqrt (2 * γ) ≤ (1 - γ) ^ 2 := by
  have ht0 : 0 ≤ Real.sqrt (2 * γ) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (2 * γ) ^ 2 = 2 * γ := Real.sq_sqrt (by linarith)
  nlinarith [sq_nonneg (Real.sqrt (2 * γ) - 1), sq_nonneg (Real.sqrt (2 * γ) + 2),
    mul_nonneg ht0 (sq_nonneg (Real.sqrt (2 * γ) - 1))]

/-- **Theorem 3.5, part 2, Fourier form** (§3.2): if `δ = 1 − γ`, some Fourier
coefficient satisfies `|f̂_α| ≥ √(1 − √(2γ) − ε)`.

As explained in the module docstring, this displayed bound is a formal consequence of part 1:
`1 − √(2γ) ≤ (1 − γ)² = δ²` whenever `γ ≥ 0` (`one_sub_sqrt_two_mul_le_sq`).  The paper's own
unique-decoding argument is `zpDerandAffAcceptance_part2_unique`. -/
theorem zpDerandAffAcceptance_part2 {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {S : Y → ZpCube p m} {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hS : zpSmallBias S ε)
    (hacc : zpDerandAffAcceptance f S =
      ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * (1 - γ) : ℝ) : ℂ)) :
    ∃ α : Fin m → ZMod p, Real.sqrt (1 - Real.sqrt (2 * γ) - ε) ≤ ‖linFhat f α‖ := by
  obtain ⟨α, hα⟩ := zpDerandAffAcceptance_part1 hf hε (by linarith) hS hacc
  refine ⟨α, le_trans (Real.sqrt_le_sqrt ?_) hα⟩
  have := one_sub_sqrt_two_mul_le_sq (γ := γ) hγ
  linarith

end Part2

/-! ## Theorem 3.4 as the `ε = 0`, `S = Z_p^m` special case (§3.2) -/

section FullCube

variable {m : ℕ}

/-- Character orthogonality, in the form "a nontrivial character sums to zero over the cube".
This is `sum_psi_orth` with the roles of frequency and point exchanged (`linearOf` is
symmetric). -/
theorem sum_linChi_eq_zero {α : Fin m → ZMod p} (hα : α ≠ 0) :
    (∑ x : ZpCube p m, linChi α x) = 0 := by
  have h := sum_psi_orth (p := p) (n := m) α
  rw [ite_eq_right hα] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  show psi p (linearOf α x) = psi p (linearOf x α)
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The whole cube is `0`-biased** (§3.2), which is what makes Theorem 3.4 a
special case of Theorem 3.5. -/
theorem zpSmallBias_id : zpSmallBias (id : ZpCube p m → ZpCube p m) 0 := by
  intro α hα
  rw [show (fun y : ZpCube p m => linChi α (id y)) = fun y : ZpCube p m => linChi α y from rfl]
  unfold complexAvg
  rw [sum_linChi_eq_zero hα]
  simp

/-- **Theorem 3.4** (§3.1), obtained exactly as §3.2 claims: as part 1 of
Theorem 3.5 for the `0`-biased set `S = Z_p^m`.

> For `f : Z_p^m → μ_p`, if AffTest`^f` accepts with probability `1/p + (1 − 1/p)·δ`, then
> `|f̂_α| ≥ δ` for some `α ∈ Z_p^m`. -/
theorem zpBLRAcceptance_part1 {f : ZpCube p m → ZMod p} (hf : RespectsExp f) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hacc : zpBLRAcceptance f = ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ)) :
    ∃ α : Fin m → ZMod p, δ ≤ ‖linFhat f α‖ := by
  have hacc' : zpDerandAffAcceptance f (id : ZpCube p m → ZpCube p m) =
      ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ) := by
    rw [zpDerandAffAcceptance_eq_zpBLRAcceptance]; exact hacc
  obtain ⟨α, hα⟩ := zpDerandAffAcceptance_part1 hf le_rfl hδ zpSmallBias_id hacc'
  exact ⟨α, by rwa [sub_zero, Real.sqrt_sq hδ] at hα⟩

/-- **Theorem 3.4 derived from `zpBLRAcceptance_le`** (in `PCP.HastadWigderson.ZpGraphTest`).

`zpBLRAcceptance_le` states `‖acc‖ ≤ (1/p)(1 + (p − 1)·max_α |f̂_α|)`.  Feeding it the acceptance
probability `1/p + (1 − 1/p)·δ` and cancelling `1/p` gives `δ ≤ max_α |f̂_α|`, i.e. *exactly* the
conclusion of `zpBLRAcceptance_part1`.  The two derivations agree: the `ε = 0` instance of the
`ε`-orthogonality analysis reproduces the Parseval-plus-triangle-inequality bound of
`zpBLRAcceptance_le`, with no discrepancy in the constants. -/
theorem zpBLRAcceptance_thm34_of_le {f : ZpCube p m → ZMod p} (hf : RespectsExp f) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hacc : zpBLRAcceptance f = ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ)) :
    ∃ α : Fin m → ZMod p, δ ≤ ‖linFhat f α‖ := by
  classical
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → ZMod p))
    (fun α => ‖linFhat f α‖) ⟨0, Finset.mem_univ _⟩
  refine ⟨α₀, ?_⟩
  have hb := zpBLRAcceptance_le hf (fun α => hα₀ α (Finset.mem_univ _))
  rw [hacc, Complex.norm_real, Real.norm_eq_abs] at hb
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.Prime.two_le (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hp2
  have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ := by nlinarith [one_div_pos.mpr hpos]
  rw [abs_of_nonneg hnn] at hb
  have hcancel : (1 - 1 / (p : ℝ)) * δ ≤ (1 - 1 / (p : ℝ)) * ‖linFhat f α₀‖ := by
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpos
    have hrw : 1 / (p : ℝ) * (1 + ((p : ℝ) - 1) * ‖linFhat f α₀‖) =
        1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * ‖linFhat f α₀‖ := by field_simp
    rw [hrw] at hb
    linarith
  have hfac : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
  exact le_of_mul_le_mul_left (by linarith [hcancel]) hfac

end FullCube

/-! ## The agreement conclusions (§3.1, §3.2) -/

section AffineAgreement

variable {m : ℕ}

/-- The `a = 0` twisted Fourier coefficient is `1`. -/
theorem linFhatTwisted_zero (f : ZpCube p m → ZMod p) (α : Fin m → ZMod p) :
    linFhatTwisted 0 f α = 1 := by
  have hcube_ne : (Fintype.card (ZpCube p m) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p m) := Fintype.card_pos
    exact_mod_cast h.ne'
  unfold linFhatTwisted
  simp only [zero_mul, AddChar.map_zero_eq_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- For `c ≠ 0`, the nonzero characters at `c` sum to `−1`. -/
theorem sum_psi_neg_mul_erase_zero {c : ZMod p} (hc : c ≠ 0) :
    (∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi p (-(a * c))) = -1 := by
  classical
  have hzero : (∑ a : ZMod p, psi p (-(a * c))) = 0 := by
    rw [show (fun a : ZMod p => psi p (-(a * c))) = fun a : ZMod p => psi p (a * (-c)) from
      funext fun a => by congr 1; ring]
    exact zmod_geom_sum_eq_zero_of_ne_zero (p := p) (neg_ne_zero.mpr hc)
  have hsplit : (∑ a : ZMod p, psi p (-(a * c))) =
      psi p (-((0 : ZMod p) * c)) +
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi p (-(a * c)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  rw [hsplit] at hzero
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one] at hzero
  linear_combination hzero

/-- **The agreement of `f` with a nontrivial affine shift of a character** (§3.1):

> for any `ζ ∈ μ_p`, `ζ ≠ 1`, the agreement of `f` with the affine function `ζ · χ_α` is
> `(1/p)(1 − f̂_α)`.

Written additively, `ζ · χ_α` is `x ↦ α(x) + c` for `c ≠ 0`.  The case `c = 0` is
`zpAgreementRate_of_respectsExp`. -/
theorem zpAgreementRateShift_of_respectsExp {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    (α : Fin m → ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    ((Finset.univ.filter (fun x : ZpCube p m => f x = linearOf α x + c)).card : ℂ) /
        (Fintype.card (ZpCube p m) : ℂ) =
      (1 / (Fintype.card (ZMod p) : ℂ)) * (1 - linFhat f α) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp_ne : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZMod p) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hcube_ne : (Fintype.card (ZpCube p m) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p m) := Fintype.card_pos
    exact_mod_cast h.ne'
  have h_ind : ∀ x : ZpCube p m,
      (if f x = linearOf α x + c then (1 : ℂ) else 0) =
        (1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p, psi p (a * (f x - (linearOf α x + c))) := by
    intro x
    by_cases hx : f x = linearOf α x + c
    · have hz : f x - (linearOf α x + c) = 0 := sub_eq_zero.mpr hx
      rw [ite_eq_left hx, hz]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp
    · have hz : f x - (linearOf α x + c) ≠ 0 := sub_ne_zero.mpr hx
      rw [ite_eq_right hx, zmod_geom_sum_eq_zero_of_ne_zero (p := p) hz]
      simp
  rw [show ((Finset.univ.filter (fun x : ZpCube p m => f x = linearOf α x + c)).card : ℂ) =
        ∑ x : ZpCube p m, (if f x = linearOf α x + c then (1 : ℂ) else 0) from by
    rw [← Finset.sum_boole]]
  rw [Finset.sum_congr rfl (fun x _ => h_ind x), ← Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [Finset.sum_comm]
  -- Pull the shift `c` out of each inner sum, recognizing the twisted coefficients.
  have hkey : (∑ a : ZMod p, ∑ x : ZpCube p m, psi p (a * (f x - (linearOf α x + c)))) /
        (Fintype.card (ZpCube p m) : ℂ) =
      ∑ a : ZMod p, psi p (-(a * c)) * linFhatTwisted a f α := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (∑ x : ZpCube p m, psi p (a * (f x - (linearOf α x + c)))) =
          psi p (-(a * c)) * ∑ x : ZpCube p m, psi p (a * (f x - linearOf α x)) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring]
    unfold linFhatTwisted
    field_simp
  rw [hkey, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), linFhatTwisted_zero]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
  rw [show (∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        psi p (-(a * c)) * linFhatTwisted a f α) =
      (∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi p (-(a * c))) * linFhat f α from by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by
      rw [linFhatTwisted_eq_linFhat_of_respectsExp hf (Finset.mem_erase.mp ha).1]]
  rw [sum_psi_neg_mul_erase_zero hc]
  ring

/-- The `c = 0` instance of the agreement formula, in the `x ↦ α(x) + c` shape used below. -/
theorem zpAgreementRate_shift_zero {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    (α : Fin m → ZMod p) :
    ((Finset.univ.filter (fun x : ZpCube p m => f x = linearOf α x + 0)).card : ℂ) /
        (Fintype.card (ZpCube p m) : ℂ) =
      1 / (Fintype.card (ZMod p) : ℂ) +
        (1 - 1 / (Fintype.card (ZMod p) : ℂ)) * linFhat f α := by
  simpa using zpAgreementRate_of_respectsExp hf α

/-- Under `RespectsExp`, `f̂_α` is the real number `(f̂_α).re` (`linFhat_real_of_respectsExp`). -/
theorem linFhat_eq_ofReal_re {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    (α : Fin m → ZMod p) : linFhat f α = (((linFhat f α).re : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [linFhat_real_of_respectsExp hf α])

/-- **The agreement conclusion, real form.**  For `f` preserving scalar multiplication, `f` has
agreement at least `(1/p)(1 + |f̂_α|)` with one of the `p` affine functions `x ↦ α(x) + c`
(§3.1, §3.2): with `χ_α` itself when `f̂_α ≥ 0`, and with any nontrivial
shift of it when `f̂_α < 0`. -/
theorem exists_affine_agreement_ge {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    (α : Fin m → ZMod p) :
    ∃ c : ZMod p,
      (1 / (p : ℝ)) * (1 + ‖linFhat f α‖) ≤
        (((Finset.univ.filter (fun x : ZpCube p m => f x = linearOf α x + c)).card : ℝ) /
          (Fintype.card (ZpCube p m) : ℝ)) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.Prime.two_le (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < (p : ℝ) := by linarith
  set t : ℝ := (linFhat f α).re with ht_def
  have hreal : linFhat f α = ((t : ℝ) : ℂ) := linFhat_eq_ofReal_re hf α
  have hnorm : ‖linFhat f α‖ = |t| := by rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  rcases le_total 0 t with hts | hts
  · -- `f̂_α ≥ 0`: take the character `χ_α` itself.
    refine ⟨0, ?_⟩
    have hC := zpAgreementRate_shift_zero hf α
    rw [hreal, card_zmod_complex] at hC
    have hR : (((Finset.univ.filter
          (fun x : ZpCube p m => f x = linearOf α x + 0)).card : ℝ) /
            (Fintype.card (ZpCube p m) : ℝ)) = 1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * t := by
      refine Complex.ofReal_inj.mp ?_
      push_cast
      linear_combination hC
    rw [hR, hnorm, abs_of_nonneg hts]
    nlinarith
  · -- `f̂_α < 0`: take a nontrivial affine shift.
    refine ⟨1, ?_⟩
    have hone : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hC := zpAgreementRateShift_of_respectsExp hf α hone
    rw [hreal, card_zmod_complex] at hC
    have hR : (((Finset.univ.filter
          (fun x : ZpCube p m => f x = linearOf α x + 1)).card : ℝ) /
            (Fintype.card (ZpCube p m) : ℝ)) = 1 / (p : ℝ) * (1 - t) := by
      refine Complex.ofReal_inj.mp ?_
      push_cast
      linear_combination hC
    rw [hR, hnorm, abs_of_nonpos hts]
    ring_nf
    rfl

/-- **Theorem 3.5, part 1, agreement form** (§3.2): under the hypotheses of part 1,
`f` has agreement at least `(1/p)(1 + √(δ² − ε))` with some affine function `x ↦ α(x) + c`. -/
theorem zpDerandAffAcceptance_part1_agreement {Y : Type*} [Fintype Y] [Nonempty Y]
    {f : ZpCube p m → ZMod p} (hf : RespectsExp f) {S : Y → ZpCube p m} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hS : zpSmallBias S ε)
    (hacc : zpDerandAffAcceptance f S = ((1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * δ : ℝ) : ℂ)) :
    ∃ (α : Fin m → ZMod p) (c : ZMod p),
      (1 / (p : ℝ)) * (1 + Real.sqrt (δ ^ 2 - ε)) ≤
        (((Finset.univ.filter (fun x : ZpCube p m => f x = linearOf α x + c)).card : ℝ) /
          (Fintype.card (ZpCube p m) : ℝ)) := by
  obtain ⟨α, hα⟩ := zpDerandAffAcceptance_part1 hf hε hδ hS hacc
  obtain ⟨c, hc⟩ := exists_affine_agreement_ge hf α
  refine ⟨α, c, le_trans ?_ hc⟩
  have hpos : (0 : ℝ) < (p : ℝ) := by
    have : (0 : ℕ) < p := Nat.Prime.pos Fact.out
    exact_mod_cast this
  have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h1

end AffineAgreement

end

end
end PCP.BSVW03
