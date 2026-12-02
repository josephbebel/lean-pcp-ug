import PCP.BGHSV05.Hadamard.AlgebraicSoundness

/-!
# The input-consistency block of the Hadamard PCP of proximity

The algebraic block (`PCP.BGHSV05.Hadamard.AlgebraicSoundness`) decodes the proof table `π` into
an assignment `a` satisfying the circuit, and shows that `π` is within `ε` of the Hadamard
encoding of `a` and its tensor square. The input-consistency block compares the *implicit input*
`y` against `a`'s input coordinates, with `O(⌈1/δ⌉)` queries and only
`O(⌈1/δ⌉ · (K+gates))` random bits.

## Why the offsets are split

Drawing, for each of the `⌈1/δ⌉` samples, a coordinate `i` and a *fresh* self-correcting offset
`r` uniform in the table's domain `GF(2)^{M+M²}` would cost `Θ(M²)` bits per sample and
`Θ(M²/δ)` bits in total: cubic in `M` after the truncation `⌈1/δ⌉ ≤ K`, which exceeds the
`2^{cP(M+1)²}` bound on the number of random strings allowed for the terminal base test.

The construction here draws **one** offset `ρ` uniform in `GF(2)^{M+M²}` (a single sample, of the
same `Θ(M²)` size as the algebraic block's randomness) and then, per block, only a `GF(2)^M`
*linear* shift `s` and a coordinate `i`, checking

  `y i = π (ρ + linearQuery s + e_i) + π (ρ + linearQuery s)`,   `e_i = linearQuery (basisVector i)`.

That is `M + log K ≤ 2M` bits per block, which is what
`PCP.BGHSV05.randCard_le_pow_of_hadamardLayout` allows.

The analysis is conditional. Conditioned on `ρ`, the blocks are **independent** (their shifts
`s` are), and each block's self-correction error is governed by

  `η ρ = Pr_s[π (ρ + linearQuery s) ≠ hadamard w (ρ + linearQuery s)]`,

the table's error rate on the coset `ρ + linearQuery (GF(2)^M)`, not on the whole domain. Both
reads of a block lie in that coset, because `e_i` does. Averaged over `ρ` the coset error rate is
the global one, so `avg η ≤ ε` (`avg_cosetErrorRate_le`) and Markov bounds the fraction of bad
cosets by `4ε` (`eventProb_cosetErrorRate_gt_le`). On a good coset each block accepts with
probability at most `1 - δ/2`, and `B` independent blocks with probability at most `(1-δ/2)^B`.

`PCP.BGHSV05.eventProb_consistencyBlocks_le` is the resulting bound and
`PCP.BGHSV05.eventProb_consistencyBlocks_le_quarter` its instantiation at `B = 4⌈1/δ⌉`, where
`(1-δ/2)^{4⌈1/δ⌉} ≤ e^{-2} ≤ 1/4` and the total is `1/4 + 4ε`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## Independent repetitions of an event -/

/-- The indicator of "all `t` samples satisfy `A`" is the product of the samples' indicators. -/
theorem indicator_forall_eq_prod {Ω : Type*} (A : Ω → Prop) [DecidablePred A] {t : ℕ}
    (v : Fin t → Ω) :
    (if (∀ j, A (v j)) then (1 : ℝ) else 0)
      = ∏ j : Fin t, (if A (v j) then (1 : ℝ) else 0) := by
  classical
  by_cases h : ∀ j, A (v j)
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun j _ => ite_eq_left (h j)).symm
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- **`t` independent samples all satisfy `A` with probability exactly `Pr[A]^t`.**

Used both for independent copies of the algebraic block and for the conditional analysis of the
input-consistency blocks. -/
theorem eventProb_forall_eq_pow {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) (t : ℕ) :
    Probability.eventProb (fun v : Fin t → Ω => ∀ j, A (v j)) = Probability.eventProb A ^ t := by
  classical
  have havg : Probability.eventProb (fun v : Fin t → Ω => ∀ j, A (v j))
      = Probability.avg (fun v : Fin t → Ω => ∏ j : Fin t, (if A (v j) then (1 : ℝ) else 0)) := by
    unfold Probability.eventProb
    congr 1
    funext v
    rw [← indicator_forall_eq_prod A v]
    by_cases h : ∀ j, A (v j) <;> simp [h]
  have hfac : (∑ v : Fin t → Ω, ∏ j : Fin t, (if A (v j) then (1 : ℝ) else 0))
      = (∑ a : Ω, (if A a then (1 : ℝ) else 0)) ^ t := by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
  have hbase : Probability.eventProb A = (∑ a : Ω, (if A a then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
    unfold Probability.eventProb Probability.avg
    congr 1
  have hcard : (Fintype.card (Fin t → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ t := by simp
  rw [havg]
  unfold Probability.avg
  rw [hfac, hcard, hbase, div_pow]

/-! ## Markov's inequality for the uniform average -/

/-- **Markov's inequality.** A nonnegative function exceeds `c > 0` on at most a `avg f / c`
fraction of the space. -/
theorem eventProb_gt_mul_le_avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {c : ℝ} :
    Probability.eventProb (fun ω => c < f ω) * c ≤ Probability.avg f := by
  classical
  have hpt : ∀ ω, c * (if c < f ω then (1 : ℝ) else 0) ≤ f ω := by
    intro ω
    by_cases h : c < f ω
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_right h]; simpa using hf ω
  have hle := Probability.avg_le_avg (f := fun ω => c * (if c < f ω then (1 : ℝ) else 0)) (g := f) hpt
  rw [Probability.avg_mul_left] at hle
  rw [← PCP.BGHSV04.eventProb_eq_avg_indicator (fun ω => c < f ω)] at hle
  linarith

/-! ## Two elementary real bounds -/

/-- `(1-x)^n ≤ e^{-xn}` for `x ≤ 1`. -/
theorem pow_one_sub_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(x * n)) := by
  have hbase : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hnn : (0 : ℝ) ≤ 1 - x := by linarith
  calc (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ hnn hbase _
    _ = Real.exp (-(x * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- `e^{-2} ≤ 1/4`, from `e ≥ 2`. -/
theorem exp_neg_two_le_quarter : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 : (4 : ℝ) ≤ Real.exp 2 := by rw [h2]; nlinarith
  have h4 : Real.exp (-2 : ℝ) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
  rw [h4]
  exact one_div_le_one_div_of_le (by norm_num) h3

/-! ## The linear block of the quadratic-Hadamard query space -/

/-- Hadamard evaluation is additive in the query. -/
theorem hadamard_add_right {ι : Type*} [Fintype ι] (w α β : ι → ZMod 2) :
    Codes.Hadamard.hadamard w (α + β)
      = Codes.Hadamard.hadamard w α + Codes.Hadamard.hadamard w β := by
  unfold Codes.Hadamard.hadamard
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show (α i + β i) * w i = α i * w i + β i * w i
  ring

/-- The embedding of the linear block into the quadratic-Hadamard query space is additive. -/
theorem linearQuery_add {ι : Type*} (β γ : ι → ZMod 2) :
    Codes.Hadamard.linearQuery (β + γ)
      = Codes.Hadamard.linearQuery (K := ZMod 2) β + Codes.Hadamard.linearQuery γ := by
  funext z
  cases z with
  | inl i => rfl
  | inr ij => show (0 : ZMod 2) = 0 + 0; ring

/-- Reading the `i`-th coordinate of the word through the linear block. -/
theorem hadamard_linearQuery_basisVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) (i : ι) :
    Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector i))
      = w (Sum.inl i) := by
  rw [Codes.Hadamard.hadamard_linearQuery]
  exact sum_basisVector_mul i (fun j => w (Sum.inl j))

/-! ## The coset error rate -/

/-- The table's error rate on the coset `ρ + linearQuery (GF(2)^ι)`.

Both reads of an input-consistency block lie in this coset, because the block's query point
`e_i = linearQuery (basisVector i)` does; so this — and not the table's *global* error rate — is
what governs a block's self-correction failure once `ρ` is fixed. -/
def cosetErrorRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2)
    (ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2) : ℝ :=
  Probability.eventProb (fun s : ι → ZMod 2 =>
    π (ρ + Codes.Hadamard.linearQuery s) ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery s))

theorem cosetErrorRate_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2)
    (ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2) :
    0 ≤ cosetErrorRate π w ρ := by
  unfold cosetErrorRate
  exact Probability.eventProb_nonneg _

/-- **The coset error rates average to the global error rate.**

Translating a uniform `ρ` by `linearQuery s` is a bijection, so each fixed shift sees the whole
domain; averaging over `ρ` therefore recovers the table's global distance to `hadamard w`. -/
theorem avg_cosetErrorRate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) {ε : ℝ}
    (hε : Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
      π x ≠ Codes.Hadamard.hadamard w x) ≤ ε) :
    Probability.avg (cosetErrorRate π w) ≤ ε := by
  classical
  have hneG : Nonempty (Codes.Hadamard.QuadraticIndex ι → ZMod 2) := ⟨fun _ => 0⟩
  have hneL : Nonempty (ι → ZMod 2) := ⟨fun _ => 0⟩
  have hjoint : Probability.avg (cosetErrorRate π w)
      = Probability.eventProb (fun p : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) × (ι → ZMod 2) =>
          π (p.1 + Codes.Hadamard.linearQuery p.2)
            ≠ Codes.Hadamard.hadamard w (p.1 + Codes.Hadamard.linearQuery p.2)) :=
    (Probability.eventProb_prod_eq_avg_right
      (E := fun p : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) × (ι → ZMod 2) =>
        π (p.1 + Codes.Hadamard.linearQuery p.2)
          ≠ Codes.Hadamard.hadamard w (p.1 + Codes.Hadamard.linearQuery p.2))).symm
  have hslice : Probability.eventProb (fun p : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) × (ι → ZMod 2) =>
        π (p.1 + Codes.Hadamard.linearQuery p.2)
          ≠ Codes.Hadamard.hadamard w (p.1 + Codes.Hadamard.linearQuery p.2))
      = Probability.avg (fun s : ι → ZMod 2 =>
        Probability.eventProb (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
          π (ρ + Codes.Hadamard.linearQuery s)
            ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery s))) :=
    Probability.eventProb_prod_eq_avg_left _
  have hconst : ∀ s : ι → ZMod 2,
      Probability.eventProb (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
          π (ρ + Codes.Hadamard.linearQuery s)
            ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery s))
        = Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
          π x ≠ Codes.Hadamard.hadamard w x) := by
    intro s
    exact Probability.eventProb_equiv (Equiv.addRight (Codes.Hadamard.linearQuery s)) _ _ (fun _ => Iff.rfl)
  rw [hjoint, hslice]
  have hrw : (fun s : ι → ZMod 2 =>
      Probability.eventProb (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
        π (ρ + Codes.Hadamard.linearQuery s)
          ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery s)))
      = (fun _ : ι → ZMod 2 => Probability.eventProb
          (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
            π x ≠ Codes.Hadamard.hadamard w x)) := funext hconst
  rw [hrw, Probability.avg_const]
  exact hε

/-- **Markov for the coset error rates:** at most a `4ε` fraction of cosets has error rate above
`1/4`. -/
theorem eventProb_cosetErrorRate_gt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) {ε : ℝ}
    (hε : Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
      π x ≠ Codes.Hadamard.hadamard w x) ≤ ε) :
    Probability.eventProb (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
      1 / 4 < cosetErrorRate π w ρ) ≤ 4 * ε := by
  have hm := eventProb_gt_mul_le_avg (cosetErrorRate π w) (cosetErrorRate_nonneg π w)
    (c := 1 / 4)
  have havg := avg_cosetErrorRate_le π w hε
  linarith

/-! ## A single input-consistency block -/

/-- **One input-consistency block.**

The block draws a coordinate `i` of the implicit input and a linear shift `s`, and checks the
implicit input's `i`-th symbol against the self-corrected read of the table at
`e_i = linearQuery (basisVector (coord i))`, using the offset `ρ + linearQuery s`. -/
def consistencyAccept {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2) (y : Fin K → ZMod 2)
    (coord : Fin K → ι) (ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2)
    (p : Fin K × (ι → ZMod 2)) : Prop :=
  y p.1 = scRead π (ρ + Codes.Hadamard.linearQuery p.2)
    (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coord p.1)))

/-- **The self-corrected read stays inside the coset.**

Both reads of a block, at `ρ + linearQuery s` and at `ρ + linearQuery (s + u)`, lie in
`ρ + linearQuery (GF(2)^ι)`, so for fixed `ρ` the block's self-correction fails with probability
(over the shift `s`) at most twice the *coset* error rate, whatever the table does elsewhere. This
is why a block needs only the `GF(2)^ι` shift as its own randomness. -/
theorem eventProb_scRead_coset_ne_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2)
    (ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2) (u : ι → ZMod 2) :
    Probability.eventProb (fun s : ι → ZMod 2 =>
        scRead π (ρ + Codes.Hadamard.linearQuery s) (Codes.Hadamard.linearQuery u)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery u))
      ≤ 2 * cosetErrorRate π w ρ := by
  classical
  have hne : Nonempty (ι → ZMod 2) := ⟨fun _ => 0⟩
  set Bad1 : (ι → ZMod 2) → Prop := fun s =>
    π (ρ + Codes.Hadamard.linearQuery s + Codes.Hadamard.linearQuery u)
      ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery s + Codes.Hadamard.linearQuery u)
    with hBad1
  set Bad2 : (ι → ZMod 2) → Prop := fun s =>
    π (ρ + Codes.Hadamard.linearQuery s)
      ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery s) with hBad2
  have hsub : ∀ s : ι → ZMod 2,
      scRead π (ρ + Codes.Hadamard.linearQuery s) (Codes.Hadamard.linearQuery u)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery u) → Bad1 s ∨ Bad2 s := by
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [hBad1] at h1
    rw [hBad2] at h2
    apply hs
    show π (ρ + Codes.Hadamard.linearQuery s + Codes.Hadamard.linearQuery u)
        + π (ρ + Codes.Hadamard.linearQuery s) = _
    rw [not_not] at h1 h2
    rw [h1, h2, hadamard_add_right]
    have hself : ∀ x z : ZMod 2, x + z + x = z := by decide
    exact hself _ _
  have h1le : Probability.eventProb Bad1 ≤ cosetErrorRate π w ρ := by
    have hshift : Probability.eventProb Bad1 = cosetErrorRate π w ρ := by
      unfold cosetErrorRate
      refine Probability.eventProb_equiv (Equiv.addRight u) _ _ ?_
      intro s
      have hadd : Codes.Hadamard.linearQuery (s + u)
          = Codes.Hadamard.linearQuery (K := ZMod 2) s + Codes.Hadamard.linearQuery u :=
        linearQuery_add s u
      show Bad1 s ↔ _
      rw [hBad1]
      show _ ↔ (π (ρ + Codes.Hadamard.linearQuery (s + u))
        ≠ Codes.Hadamard.hadamard w (ρ + Codes.Hadamard.linearQuery (s + u)))
      rw [hadd, ← add_assoc]
    exact le_of_eq hshift
  have h2le : Probability.eventProb Bad2 ≤ cosetErrorRate π w ρ := le_of_eq rfl
  calc Probability.eventProb (fun s : ι → ZMod 2 =>
        scRead π (ρ + Codes.Hadamard.linearQuery s) (Codes.Hadamard.linearQuery u)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery u))
      ≤ Probability.eventProb (fun s => Bad1 s ∨ Bad2 s) := Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Bad1 + Probability.eventProb Bad2 := Probability.eventProb_or_le _ _
    _ ≤ 2 * cosetErrorRate π w ρ := by linarith

/-- The average of the indicator of a finset, as a density. -/
theorem avg_ite_mem_finset {K : ℕ} (hK : 0 < K) (S : Finset (Fin K)) (b : ℝ) :
    Probability.avg (fun i : Fin K => if i ∈ S then b else (1 : ℝ))
      = 1 - (S.card : ℝ) * (1 - b) / (K : ℝ) := by
  classical
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum : (∑ i : Fin K, (if i ∈ S then b else (1 : ℝ)))
      = (K : ℝ) - (S.card : ℝ) * (1 - b) := by
    have hrw : ∀ i : Fin K, (if i ∈ S then b else (1 : ℝ))
        = 1 - (if i ∈ S then (1 - b) else 0) := by
      intro i
      by_cases h : i ∈ S <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hrw i), Finset.sum_sub_distrib]
    have h1 : (∑ _i : Fin K, (1 : ℝ)) = (K : ℝ) := by simp
    have h2 : (∑ i : Fin K, (if i ∈ S then (1 - b) else (0 : ℝ)))
        = (S.card : ℝ) * (1 - b) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
  unfold Probability.avg
  rw [hsum, Fintype.card_fin]
  field_simp

/-- **A block on a good coset rejects with probability at least `δ/2`.**

If the implicit input disagrees with the decoded assignment on a `δ`-fraction `S` of coordinates,
and the table's error rate on the coset `ρ + linearQuery (GF(2)^ι)` is at most `1/4`, then a
single block accepts with probability at most `1 - δ/2`: it must either miss `S` (probability
`1 - |S|/K ≤ 1 - δ`) or hit `S` and have its self-correction fail (probability at most `1/2` given
the coset). -/
theorem eventProb_consistencyAccept_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 0 < K) (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) (y : Fin K → ZMod 2) (coord : Fin K → ι)
    (S : Finset (Fin K))
    (hS : ∀ i ∈ S, y i ≠ Codes.Hadamard.hadamard w
      (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coord i))))
    {δ : ℝ} (hδS : δ * (K : ℝ) ≤ (S.card : ℝ))
    (ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2) (hρ : cosetErrorRate π w ρ ≤ 1 / 4) :
    Probability.eventProb (consistencyAccept π y coord ρ) ≤ 1 - δ / 2 := by
  classical
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hneK : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hneL : Nonempty (ι → ZMod 2) := ⟨fun _ => 0⟩
  have hslice : Probability.eventProb (consistencyAccept π y coord ρ)
      = Probability.avg (fun i : Fin K =>
        Probability.eventProb (fun s : ι → ZMod 2 => consistencyAccept π y coord ρ (i, s))) :=
    Probability.eventProb_prod_eq_avg_right _
  have hpt : ∀ i : Fin K,
      Probability.eventProb (fun s : ι → ZMod 2 => consistencyAccept π y coord ρ (i, s))
        ≤ (if i ∈ S then (1 / 2 : ℝ) else 1) := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have hmono : ∀ s : ι → ZMod 2, consistencyAccept π y coord ρ (i, s) →
          scRead π (ρ + Codes.Hadamard.linearQuery s)
              (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coord i)))
            ≠ Codes.Hadamard.hadamard w
              (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coord i))) := by
        intro s hs hcon
        exact hS i hi (by rw [show y i = _ from hs, hcon])
      have hle := Probability.eventProb_mono hmono
      have hb := eventProb_scRead_coset_ne_le π w ρ (Codes.Hadamard.basisVector (coord i))
      linarith
    · rw [ite_eq_right hi]
      exact Probability.eventProb_le_one _
  have havg := Probability.avg_le_avg hpt
  rw [avg_ite_mem_finset hK S (1 / 2 : ℝ)] at havg
  have hdens : δ / 2 ≤ (S.card : ℝ) * (1 - 1 / 2) / (K : ℝ) := by
    rw [le_div_iff₀ hKR]
    nlinarith
  rw [hslice]
  linarith

/-! ## The whole input-consistency block -/

/-- **The `B` input-consistency blocks accept with probability at most `(1-δ/2)^B + 4ε`.**

Here `S` is a set of coordinates on which the implicit input `y` disagrees with the word `w`
(`hS`), of density at least `δ` (`hδS`), and `π` is within `ε` of `hadamard w` (`hε`).
Conditioned on the shared offset `ρ` the `B` blocks are independent, so their joint acceptance is
the `B`-th power of a single block's; on cosets with error rate at most `1/4` that single-block
probability is at most `1 - δ/2` (`eventProb_consistencyAccept_le`), and the remaining cosets have
total probability at most `4ε` by Markov (`eventProb_cosetErrorRate_gt_le`). -/
theorem eventProb_consistencyBlocks_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 0 < K) (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) (y : Fin K → ZMod 2) (coord : Fin K → ι)
    (S : Finset (Fin K))
    (hS : ∀ i ∈ S, y i ≠ Codes.Hadamard.hadamard w
      (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coord i))))
    {δ ε : ℝ} (hδ1 : δ ≤ 1) (hδS : δ * (K : ℝ) ≤ (S.card : ℝ))
    (hε : Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
      π x ≠ Codes.Hadamard.hadamard w x) ≤ ε) (B : ℕ) :
    Probability.eventProb (fun p : (Codes.Hadamard.QuadraticIndex ι → ZMod 2)
          × (Fin B → (Fin K × (ι → ZMod 2))) =>
        ∀ j, consistencyAccept π y coord p.1 (p.2 j))
      ≤ (1 - δ / 2) ^ B + 4 * ε := by
  classical
  have hneK : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hneG : Nonempty (Codes.Hadamard.QuadraticIndex ι → ZMod 2) := ⟨fun _ => 0⟩
  have hneB : Nonempty (Fin K × (ι → ZMod 2)) := ⟨⟨⟨0, hK⟩, fun _ => 0⟩⟩
  have hslice : Probability.eventProb (fun p : (Codes.Hadamard.QuadraticIndex ι → ZMod 2)
          × (Fin B → (Fin K × (ι → ZMod 2))) =>
        ∀ j, consistencyAccept π y coord p.1 (p.2 j))
      = Probability.avg (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
        Probability.eventProb (fun v : Fin B → (Fin K × (ι → ZMod 2)) =>
          ∀ j, consistencyAccept π y coord ρ (v j))) :=
    Probability.eventProb_prod_eq_avg_right _
  have hpow : ∀ ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2,
      Probability.eventProb (fun v : Fin B → (Fin K × (ι → ZMod 2)) =>
          ∀ j, consistencyAccept π y coord ρ (v j))
        = Probability.eventProb (consistencyAccept π y coord ρ) ^ B :=
    fun ρ => eventProb_forall_eq_pow _ B
  have hbnd : ∀ ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2,
      Probability.eventProb (fun v : Fin B → (Fin K × (ι → ZMod 2)) =>
          ∀ j, consistencyAccept π y coord ρ (v j))
        ≤ (1 - δ / 2) ^ B + (if 1 / 4 < cosetErrorRate π w ρ then (1 : ℝ) else 0) := by
    intro ρ
    rw [hpow ρ]
    have hp0 : 0 ≤ Probability.eventProb (consistencyAccept π y coord ρ) := Probability.eventProb_nonneg _
    have hp1 : Probability.eventProb (consistencyAccept π y coord ρ) ≤ 1 := Probability.eventProb_le_one _
    have hhalf : (0 : ℝ) ≤ 1 - δ / 2 := by linarith
    by_cases hρ : 1 / 4 < cosetErrorRate π w ρ
    · rw [ite_eq_left hρ]
      have : Probability.eventProb (consistencyAccept π y coord ρ) ^ B ≤ 1 := by
        simpa using pow_le_pow_left₀ hp0 hp1 B
      have hpow0 : (0 : ℝ) ≤ (1 - δ / 2) ^ B := pow_nonneg hhalf B
      linarith
    · rw [ite_eq_right hρ]
      push Not at hρ
      have hsingle := eventProb_consistencyAccept_le hK π w y coord S hS hδS ρ hρ
      have := pow_le_pow_left₀ hp0 hsingle B
      linarith
  have hle : Probability.avg (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
        Probability.eventProb (fun v : Fin B → (Fin K × (ι → ZMod 2)) =>
          ∀ j, consistencyAccept π y coord ρ (v j)))
      ≤ Probability.avg (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
        (1 - δ / 2) ^ B + (if 1 / 4 < cosetErrorRate π w ρ then (1 : ℝ) else 0)) :=
    Probability.avg_le_avg hbnd
  have hcalc : Probability.avg (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
        (1 - δ / 2) ^ B + (if 1 / 4 < cosetErrorRate π w ρ then (1 : ℝ) else 0))
      = (1 - δ / 2) ^ B
        + Probability.eventProb (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
            1 / 4 < cosetErrorRate π w ρ) := by
    rw [Probability.avg_const_add,
      ← PCP.BGHSV04.eventProb_eq_avg_indicator
        (fun ρ : Codes.Hadamard.QuadraticIndex ι → ZMod 2 => 1 / 4 < cosetErrorRate π w ρ)]
  have hmarkov := eventProb_cosetErrorRate_gt_le π w hε
  rw [hslice]
  rw [hcalc] at hle
  linarith

/-- **At `B = 4⌈1/δ⌉` the input-consistency block accepts with probability at most `1/4 + 4ε`**,
for `0 < δ ≤ 1` and under the hypotheses of `eventProb_consistencyBlocks_le`.

`(1-δ/2)^{4⌈1/δ⌉} ≤ e^{-2δ⌈1/δ⌉} ≤ e^{-2} ≤ 1/4`. The factor `4` in the number of blocks lets the
exponential be bounded using only `e ≥ 2`; the query count is `Θ(⌈1/δ⌉)` either way. -/
theorem eventProb_consistencyBlocks_le_quarter {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 0 < K) (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) (y : Fin K → ZMod 2) (coord : Fin K → ι)
    (S : Finset (Fin K))
    (hS : ∀ i ∈ S, y i ≠ Codes.Hadamard.hadamard w
      (Codes.Hadamard.linearQuery (Codes.Hadamard.basisVector (coord i))))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδS : δ * (K : ℝ) ≤ (S.card : ℝ))
    (hε : Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
      π x ≠ Codes.Hadamard.hadamard w x) ≤ ε) :
    Probability.eventProb (fun p : (Codes.Hadamard.QuadraticIndex ι → ZMod 2)
          × (Fin (4 * ⌈(1 : ℝ) / δ⌉₊) → (Fin K × (ι → ZMod 2))) =>
        ∀ j, consistencyAccept π y coord p.1 (p.2 j))
      ≤ 1 / 4 + 4 * ε := by
  have hmain := eventProb_consistencyBlocks_le hK π w y coord S hS hδ1 hδS hε
    (4 * ⌈(1 : ℝ) / δ⌉₊)
  have hceil : (1 : ℝ) / δ ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hprod : (1 : ℝ) ≤ δ * (⌈(1 : ℝ) / δ⌉₊ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hceil hδ0.le
    rw [mul_one_div, div_self (ne_of_gt hδ0)] at h
    linarith
  have hexp : (1 - δ / 2) ^ (4 * ⌈(1 : ℝ) / δ⌉₊)
      ≤ Real.exp (-(δ / 2 * ((4 * ⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ))) :=
    pow_one_sub_le_exp_neg_mul (by linarith) _
  have hcast : ((4 * ⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) = 4 * (⌈(1 : ℝ) / δ⌉₊ : ℝ) := by push_cast; ring
  have hmono : Real.exp (-(δ / 2 * ((4 * ⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ))) ≤ Real.exp (-2) := by
    refine Real.exp_le_exp.2 ?_
    rw [hcast]
    nlinarith
  have hq := exp_neg_two_le_quarter
  linarith

end

end
end PCP.BGHSV05
