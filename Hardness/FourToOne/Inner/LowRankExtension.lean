import Hardness.FourToOne.Inner.SaturatedCodes
import Hardness.FourToOne.Prelim.FlagAgreement
import Grassmann.Counting.GrCard

/-!
# Propositions 6.23, 6.24 and Lemma 6.25 of TR26-179 (§§6.2.3-6.2.5)

This file proves three statements of §6.2 of TR26-179 (Fei, Minzer and Wang, *On the Hardness of
4-to-1 Games with Perfect Completeness*) about the low-rank (mixed-type) Grassmann graph
`MGr_J(ℰ', ℓ, s)`. They are derived from the fixed-mass code theory of
`Hardness.FourToOne.Inner.SaturatedCodes`: its Corollary 3.2
(`condProb_satAdvice_prefixSpan_eq`), its Theorem 4.1 (`prob_code_le_bounds`) and the
saturation-failure union bound (`prob_not_satAdvice_le`). "Corollary 3.2", "Theorem 4.1" and
"Lemma 3.1" refer to that module's own numbering, not to TR26-179.

## Main results

* `tv_condProb_sigmaAdv_le`: Proposition 6.23.
* `condProb_mgr_le_bounds`: Proposition 6.24.
* `exists_extension_of_agreement`: Lemma 6.25, from the joint flag law
  (`condProb_satAdvice_flag_eq`), the transfer from the advice sampler to the flag law
  (`condProb_and_of_finsetProb`) and the flag count (`exists_extension_of_flagAgreement`).

## The dictionary

`SaturatedCodes` fixes a *total mass* `R` and works with the level-`d` multiplicity
`s_d = satMult R d = R / 2^d`. Section 6.2 instead fixes the level-`ℓ` multiplicity `s`. The two
are matched by `R = 2^ℓ · s`, under which

* `satMult R ℓ = s` (`satMult_of_eq`),
* `satMult R q₀ = 2^{ℓ-q₀} · s` (`satMult_of_le`), which is exactly Definition 6.16's
  sub-advice multiplicity,
* `CodeAt J Es R d = MGr J Es d (satMult R d)` *by definition*, so `codeExt J Es R ℓ Q` is
  literally `{L ∈ MGr_J(ℰ',ℓ,s) | Q ⊆ L}`,
* the conditioning event `σ(𝒜_{[q₀]}) = Q` is the prefix span `Mspan_J(𝒜, 𝔽₂^{q₀}) = Q`
  (`Mspan_lowSpace`).

## Implementation notes

Every proof below starts by choosing such an `R` and substituting `s := satMult R ℓ`, so that the
dependent advice-length index `advLength ℓ s` matches the index `advLength d (satMult R d)` used
in `SaturatedCodes`.

Lemma 6.25 is stated over the **saturated** collection `𝒜*_c` and not the raw `𝒜_c`, because the
joint flag law is about the saturated one and the raw-versus-saturated comparison error cannot be
made to vanish (see the docstring of `exists_extension_of_agreement`). The paper's chain of
inequalities in the proof of Lemma 6.25 yields `η ≥ δ/4` only under `2/H ≤ δ` (`ERRATA.md` E120);
averaging over the extending functionals removes that condition
(`flagAgreement_numerator_le_three_add`), and no `2/H ≤ δ` hypothesis is assumed.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle
open Grassmann

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Arithmetic of the error terms -/

/-- `2n ≤ 2^n`. -/
theorem two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have h2 : 2 ≤ 2 ^ k := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega

/-- The per-block form of Proposition 6.23's error term: `2·2^m/2^n ≤ 2^{-n/2}` as soon as
`n ≥ 2m + 2`. -/
theorem two_mul_pow_div_le_rpow {m n : ℕ} (h : 2 * m + 2 ≤ n) :
    2 * ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
  have e2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
  have key : 2 * ((2 : ℝ) ^ (m : ℝ) / (2 : ℝ) ^ (n : ℝ))
      = (2 : ℝ) ^ (1 + (m : ℝ) - (n : ℝ)) := by
    rw [Real.rpow_sub h2, Real.rpow_add h2, Real.rpow_one]
    ring
  rw [e1, e2, key]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hc : (2 * (m : ℝ) + 2) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- `deltaSat` is dominated by Proposition 6.23's error term `∑_{c ∈ J} 2^{-|E'_c|/2}`. -/
theorem deltaSat_le_sum_rpow {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) {m : ℕ}
    (hm : ∀ c ∈ J, 2 * m + 2 ≤ (Es c).card) :
    deltaSat J Es m ≤ ∑ c ∈ J, (2 : ℝ) ^ (-((Es c).card : ℝ) / 2) :=
  Finset.sum_le_sum fun c hc => two_mul_pow_div_le_rpow (hm c hc)

/-- `exp(1/2) ≤ 27/16`.  (Squaring: `exp 1 < 2.7183 < (27/16)^2 = 2.847…`.) -/
theorem exp_half_le : Real.exp (1 / 2) ≤ 27 / 16 := by
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  nlinarith [hsq, hpos, h1]

/-- The first half of `ε_{q₀,ℓ,w}`: `(1 + 2^{w-s})^{ℓ-q₀} - 1 ≤ 11/16` when `s ≥ ℓ + w`. -/
theorem one_add_pow_sub_one_le {ℓ q₀ w s : ℕ} (hs : ℓ + w ≤ s) :
    (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ s) ^ (ℓ - q₀) - 1 ≤ 11 / 16 := by
  set e : ℝ := (2 : ℝ) ^ w / (2 : ℝ) ^ s with hedef
  set a : ℕ := ℓ - q₀ with hadef
  have he0 : 0 ≤ e := by rw [hedef]; positivity
  -- `e ≤ 2^{-ℓ}`
  have hple : (2 : ℝ) ^ (ℓ + w) ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have he : e * (2 : ℝ) ^ ℓ ≤ 1 := by
    rw [hedef, div_mul_eq_mul_div, div_le_one (by positivity)]
    calc (2 : ℝ) ^ w * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ + w) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ s := hple
  -- `a·e ≤ ℓ·2^{-ℓ} ≤ 1/2`
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hℓpow : 2 * (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have := two_mul_le_two_pow ℓ
    exact_mod_cast this
  have haℓ : (a : ℝ) ≤ (ℓ : ℝ) := by
    have : a ≤ ℓ := by rw [hadef]; omega
    exact_mod_cast this
  have hae : (a : ℝ) * e ≤ 1 / 2 := by
    have h1 : (a : ℝ) * e ≤ (ℓ : ℝ) * e := mul_le_mul_of_nonneg_right haℓ he0
    have h2 : (ℓ : ℝ) * e * 2 ≤ 1 := by nlinarith [he, hℓpow, he0, hpowpos]
    linarith
  -- `(1+e)^a ≤ exp(a e) ≤ exp(1/2) ≤ 27/16`
  have hexp : (1 + e) ^ a ≤ Real.exp ((a : ℝ) * e) := by
    calc (1 + e) ^ a ≤ (Real.exp e) ^ a :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp e]) a
      _ = Real.exp ((a : ℝ) * e) := by rw [← Real.exp_nat_mul]
  have hmono : Real.exp ((a : ℝ) * e) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hae
  linarith [exp_half_le, hexp, hmono]

omit [Fintype ι] [DecidableEq ι] in
/-- The second half of `ε_{q₀,ℓ,w}` at Proposition 6.24's parameters: the saturation error is at
most `1/16`.  This is where `|J| ≤ 2`, `s ≥ ℓ + w` and `|E'_c| ≥ 2^{ℓ+2}s` are used. -/
theorem pow_mul_deltaSat_le {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {ℓ q₀ w s : ℕ} (hq₀ : q₀ < ℓ) (hJcard : J.card ≤ 2) (hs : ℓ + w ≤ s)
    (hn : ∀ c ∈ J, 2 ^ (ℓ + 2) * s ≤ (Es c).card) :
    ((2 : ℝ) ^ w) ^ (ℓ - q₀) * deltaSat J Es ((2 ^ ℓ - 1) * s) ≤ 1 / 16 := by
  classical
  set N : ℕ := 2 ^ (ℓ + 2) * s with hNdef
  set m : ℕ := (2 ^ ℓ - 1) * s with hmdef
  set a : ℕ := ℓ - q₀ with hadef
  -- the nat inequality `w·a + 2 + m + 4 ≤ N`
  have hkey : w * a + 2 + m + 4 ≤ N := by
    obtain ⟨p, hp⟩ : ∃ p, (2 : ℕ) ^ ℓ = p + 1 :=
      ⟨2 ^ ℓ - 1, by have := Nat.one_le_two_pow (n := ℓ); omega⟩
    have hℓp : ℓ ≤ p := by
      have := Nat.lt_two_pow_self (n := ℓ)
      omega
    have hp1 : 1 ≤ p := by omega
    have hs1 : 1 ≤ s := by omega
    have haℓ : a ≤ ℓ := by rw [hadef]; omega
    have hwa : w * a ≤ w * p := Nat.mul_le_mul_left _ (le_trans haℓ hℓp)
    have hN : N = 4 * (p + 1) * s := by
      rw [hNdef, pow_add, hp]; ring
    have hm : m = p * s := by rw [hmdef, hp]; simp
    rw [hN, hm]
    nlinarith [hwa, hp1, hs1]
  -- `deltaSat ≤ 4 · 2^m / 2^N`
  have hdelta : deltaSat J Es m ≤ 4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N) := by
    have hterm : ∀ c ∈ J, 2 * ((2 : ℝ) ^ m / (2 : ℝ) ^ ((Es c).card))
        ≤ 2 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N) := by
      intro c hc
      have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ ((Es c).card) :=
        pow_le_pow_right₀ (by norm_num) (hn c hc)
      have := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ (2:ℝ) ^ m)
        (by positivity : (0:ℝ) < (2:ℝ) ^ N) h2
      linarith
    calc deltaSat J Es m ≤ ∑ _c ∈ J, 2 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N) :=
          Finset.sum_le_sum hterm
      _ = (J.card : ℝ) * (2 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N) := by
          have hcard : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJcard
          nlinarith [div_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)
            (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N)]
  have hpowa : ((2 : ℝ) ^ w) ^ a = (2 : ℝ) ^ (w * a) := by rw [← pow_mul]
  have hprod : (2 : ℝ) ^ (w * a) * (4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N))
      = (2 : ℝ) ^ (w * a + 2 + m) / (2 : ℝ) ^ N := by
    rw [pow_add, pow_add]
    norm_num
    ring
  have hfinal : (2 : ℝ) ^ (w * a + 2 + m) / (2 : ℝ) ^ N ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ^ (w * a + 2 + m + 4) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hkey
    have h2 : (2 : ℝ) ^ (w * a + 2 + m + 4) = (2 : ℝ) ^ (w * a + 2 + m) * 16 := by
      rw [pow_add]; norm_num
    linarith
  calc ((2 : ℝ) ^ w) ^ a * deltaSat J Es m
      ≤ (2 : ℝ) ^ (w * a) * (4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ N)) := by
        rw [hpowa]
        exact mul_le_mul_of_nonneg_left hdelta (by positivity)
    _ = (2 : ℝ) ^ (w * a + 2 + m) / (2 : ℝ) ^ N := hprod
    _ ≤ 1 / 16 := hfinal

omit [Fintype ι] [DecidableEq ι] in
/-- The error `ε_{q₀,ℓ,w}` of Theorem 4.1 is at most `3/4` at Proposition 6.24's parameters. -/
theorem epsExt_le_three_quarters {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {R ℓ q₀ w : ℕ} (hq₀ : q₀ < ℓ) (hJcard : J.card ≤ 2) (hs : ℓ + w ≤ satMult R ℓ)
    (hn : ∀ c ∈ J, 2 ^ (ℓ + 2) * satMult R ℓ ≤ (Es c).card) :
    epsExt J Es R q₀ ℓ w ≤ 3 / 4 := by
  have h1 := one_add_pow_sub_one_le (ℓ := ℓ) (q₀ := q₀) (w := w) (s := satMult R ℓ) hs
  have h2 := pow_mul_deltaSat_le (J := J) (Es := Es) (ℓ := ℓ) (q₀ := q₀) (w := w)
    (s := satMult R ℓ) hq₀ hJcard hs hn
  have hmass : satMass R ℓ = (2 ^ ℓ - 1) * satMult R ℓ := rfl
  rw [epsExt, hmass]
  linarith

/-! ## Proposition 6.23 -/

/-- **Proposition 6.23 of TR26-179**: conditioned on `σ(𝒜_{[q₀]}) = σ(𝒜')`, the law of `σ(𝒜)` is
within total variation `∑_{c ∈ J} 2^{-|E'_c|/2}` of the uniform law on
`{L ∈ MGr_J(ℰ',ℓ,s) | σ(𝒜') ⊆ L}`. (Total variation is stated event-by-event.)

The proof is Corollary 3.2 of `Hardness.FourToOne.Inner.SaturatedCodes`
(`condProb_satAdvice_prefixSpan_eq`, the uniformity claim the paper states as "it is not
hard to see") together with the saturation-failure union bound `prob_not_satAdvice_le`, which is
*exactly* the error term: Corollary 3.2 samples from `satAdviceFinset` and Proposition 6.23 from
`adviceFinset`, and `abs_finsetProb_sub_filter_le` converts the difference into
`P[¬ saturated | prefix span]`. -/
theorem tv_condProb_sigmaAdv_le {t ℓ s q₀ : ℕ} (hs : 0 < s) (hq₀ : q₀ < ℓ)
    (J : Finset (Fin t)) (hJne : J.Nonempty) (hJ : J ≠ Finset.univ) (Es : Fin t → Finset ι)
    (hEs : ∀ j, (Es j).Nonempty) (hsize : ∀ c ∈ J, 2 ^ (ℓ + 2) * s ≤ (Es c).card)
    (A' : MixedAdvice ι t q₀ (advLength q₀ (2 ^ (ℓ - q₀) * s)))
    (hA' : IsSatAdvice q₀ (2 ^ (ℓ - q₀) * s) J Es A')
    (S : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    |condProb (adviceFinset (q := advLength ℓ s) J Es)
        (fun A => sigmaAdv J (2 ^ (ℓ - q₀) * s)
            (subAdvice hq₀.le (advLength_sub_le hq₀.le) A)
          = sigmaAdv J (2 ^ (ℓ - q₀) * s) A')
        (fun A => S (sigmaAdv J s A))
      - finsetProb ((mgrFinset J Es ℓ s).filter
          fun L => sigmaAdv J (2 ^ (ℓ - q₀) * s) A' ≤ L) S|
      ≤ ∑ c ∈ J, (2 : ℝ) ^ (-((Es c).card : ℝ) / 2) := by
  classical
  obtain ⟨R, hR, hsd⟩ : ∃ R : ℕ, 2 ^ ℓ ∣ R ∧ satMult R ℓ = s :=
    ⟨2 ^ ℓ * s, ⟨s, rfl⟩, satMult_of_eq rfl⟩
  subst hsd
  -- `Q = σ(𝒜')` is a level-`q₀` code, because `satMult R q₀ = 2^{ℓ-q₀}·satMult R ℓ`
  have hP : CodeAt J Es R q₀ (sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ) A') := by
    show MGr J Es q₀ (satMult R q₀) _
    rw [satMult_of_le hq₀.le hR]
    exact ⟨A', hA', rfl⟩
  have hn : ∀ c ∈ J, satMass R ℓ ≤ (Es c).card := by
    intro c hc
    refine le_trans ?_ (hsize c hc)
    have h2 : (2 : ℕ) ^ ℓ - 1 ≤ 2 ^ (ℓ + 2) :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.mul_le_mul h2 (le_refl _)
  -- the conditioning event is Proposition 6.17's prefix span
  have hevent : (fun A : MixedAdvice ι t ℓ (advLength ℓ (satMult R ℓ)) =>
        sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ)
            (subAdvice hq₀.le (advLength_sub_le hq₀.le) A)
          = sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ) A')
      = fun A => Mspan J (satMult R ℓ) A (lowSpace hq₀.le)
          = sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ) A' := by
    funext A
    rw [Mspan_lowSpace J (satMult R ℓ) hq₀.le (advLength_sub_le hq₀.le) le_rfl A]
  rw [hevent]
  -- Corollary 3.2: over *saturated* advice the conditional law is exactly uniform on `codeExt`
  have hcor := condProb_satAdvice_prefixSpan_eq hJne hq₀.le (by omega) hs hR hn hP S
  have hext : codeExt J Es R ℓ (sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ) A')
      = (mgrFinset J Es ℓ (satMult R ℓ)).filter
          fun L => sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ) A' ≤ L := by
    ext L
    simp only [mem_codeExt, Finset.mem_filter, mem_mgrFinset]
    exact Iff.rfl
  rw [hext] at hcor
  rw [← hcor]
  -- the saturated and the raw sample spaces differ by the saturation-failure event
  have hdefect := abs_condProb_advice_sub_satAdvice_le (ℓ := ℓ)
    (q := advLength ℓ (satMult R ℓ)) (s := satMult R ℓ) J Es
    (fun A => Mspan J (satMult R ℓ) A (lowSpace hq₀.le)
      = sigmaAdv J (2 ^ (ℓ - q₀) * satMult R ℓ) A')
    (fun A => S (sigmaAdv J (satMult R ℓ) A))
  -- the saturation-failure event has probability at most `δ_sat`
  have hsatfail := condProb_prefixSpan_of_raw hq₀ hR hP
    (fun A => ¬ IsSatAdvice ℓ (satMult R ℓ) J Es A)
    (lo := 0) (hi := deltaSat J Es (satMass R ℓ))
    (fun A₀ hA₀sat _ => ⟨condProb_nonneg _ _ _, prob_not_satAdvice_le hq₀ hR hn A₀ hA₀sat⟩)
  -- and `δ_sat` is below the stated error term
  have hbound : deltaSat J Es (satMass R ℓ) ≤ ∑ c ∈ J, (2 : ℝ) ^ (-((Es c).card : ℝ) / 2) := by
    refine deltaSat_le_sum_rpow J Es fun c hc => ?_
    refine le_trans ?_ (hsize c hc)
    have hp : 1 ≤ (2 : ℕ) ^ ℓ := Nat.one_le_two_pow
    have hsub : ((2 : ℕ) ^ ℓ - 1) * satMult R ℓ ≤ 2 ^ ℓ * satMult R ℓ :=
      Nat.mul_le_mul (Nat.sub_le _ _) (le_refl _)
    have hpow : (2 : ℕ) ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; ring
    have hmass : satMass R ℓ = (2 ^ ℓ - 1) * satMult R ℓ := rfl
    rw [hmass, hpow]
    nlinarith [hsub, hp, hs]
  linarith [hdefect, hsatfail.2, hbound]

/-! ## Proposition 6.24 -/

/-- **Proposition 6.24 of TR26-179**: the zoom-out probability inside the low-rank Grassmann
graph itself. For `Q ∈ MGr_J(ℰ', q₀, 2^{ℓ-q₀}s)` and `W ⊆ 𝒱(ℰ')` of codimension `w` with
`Q ⊆ W`,
`2^{-w(ℓ-q₀)-2} ≤ P_{L ∈ MGr_J(ℰ',ℓ,s)}[L ⊆ W | Q ⊆ L] ≤ 2^{-w(ℓ-q₀)+2}`.

This is Theorem 4.1 of `Hardness.FourToOne.Inner.SaturatedCodes` (`prob_code_le_bounds`) at
`R = 2^ℓ s`, with `epsExt_le_three_quarters` turning its relative error `ε` into the factor
`4^{±1}`. -/
theorem condProb_mgr_le_bounds {t ℓ s w q₀ : ℕ} (hs : ℓ + w ≤ s) (hq₀ : q₀ < ℓ)
    (J : Finset (Fin t)) (hJne : J.Nonempty) (hJcard : J.card ≤ 2) (hJ : J ≠ Finset.univ)
    (Es : Fin t → Finset ι) (hEs : ∀ j, (Es j).Nonempty)
    (hsize : ∀ c ∈ J, 2 ^ (ℓ + 2) * s ≤ (Es c).card)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hQ : MGr J Es q₀ (2 ^ (ℓ - q₀) * s) Q) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (hQW : Q ≤ W) :
    (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) / 4
        ≤ condProb (mgrFinset J Es ℓ s) (fun L => Q ≤ L) (fun L => L ≤ W) ∧
      condProb (mgrFinset J Es ℓ s) (fun L => Q ≤ L) (fun L => L ≤ W)
        ≤ 4 * (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) := by
  classical
  obtain ⟨R, hR, hsd⟩ : ∃ R : ℕ, 2 ^ ℓ ∣ R ∧ satMult R ℓ = s :=
    ⟨2 ^ ℓ * s, ⟨s, rfl⟩, satMult_of_eq rfl⟩
  subst hsd
  have hspos : 0 < satMult R ℓ := by omega
  have hsw : w ≤ satMult R ℓ := by omega
  have hP : CodeAt J Es R q₀ Q := by
    show MGr J Es q₀ (satMult R q₀) Q
    rw [satMult_of_le hq₀.le hR]
    exact hQ
  have hn : ∀ c ∈ J, satMass R ℓ ≤ (Es c).card := by
    intro c hc
    refine le_trans ?_ (hsize c hc)
    have h2 : (2 : ℕ) ^ ℓ - 1 ≤ 2 ^ (ℓ + 2) :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.mul_le_mul h2 (le_refl _)
  have heps : epsExt J Es R q₀ ℓ w ≤ 3 / 4 :=
    epsExt_le_three_quarters hq₀ hJcard hs hsize
  have hmain := prob_code_le_bounds hJne hJ hEs hq₀ hR hspos hsw hn (by linarith) hP hW hQW hcodim
  have hpw : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) := by positivity
  refine ⟨le_trans ?_ hmain.1, le_trans hmain.2 ?_⟩
  · nlinarith [heps, hpw]
  · nlinarith [heps, hpw]

/-! ## §6.2.5, step 1: the joint law of the flag `(σ(𝒜_{[e]}), σ(𝒜))`

Corollary 3.2 (`condProb_satAdvice_prefixSpan_eq`) fixes the level-`p` prefix span and shows that
the *marginal* law of `σ(𝒜)` is uniform on `{K ∈ C_J(d) : P ⊆ K}`.  Lemma 6.25 needs the **joint**
law of the pair `(σ(𝒜_{[e]}), σ(𝒜))`, because the flag lemma
`Hardness.FourToOne.flagAgreement_le_two_fullAgreement_add` samples the hyperplane `L` uniformly
among the hyperplanes of `L'` containing `Q`. Corollary 3.2 does not give this: its event factors
through `σ(𝒜)` alone.

The same orbit argument *does* give it, once the orbit input is taken through a **common prefix
basis**: a basis of `P` extends through the flag `P ≤ L ≤ K` to an ordered basis of `K`, and
Lemma 3.1 (`exists_preservesCodes_basis`) then carries one flag to another while fixing `P`
pointwise.  So all fibers of `𝒜 ↦ (Mspan_e(𝒜), σ(𝒜))` over the flag set have the same size, and
the conditional joint law is *uniform on flags*. -/

omit [DecidableEq ι] in
/-- A linearly independent family of `finrank W` vectors of `W` spans `W`. -/
theorem span_eq_of_linearIndependent_card {t n : ℕ}
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (v : Fin n → F2Vec (Fin t × ι × ι)) (hv : LinearIndependent (ZMod 2) v)
    (hvW : ∀ i, v i ∈ W) (hn : Module.finrank (ZMod 2) W = n) :
    Submodule.span (ZMod 2) (Set.range v) = W := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro z ⟨i, rfl⟩
    exact hvW i
  · rw [finrank_span_eq_card hv, Fintype.card_fin, hn]

/-- The parameter subspaces `𝔽₂^p ⊆ 𝔽₂^e ⊆ 𝔽₂^d` are nested. (`lowSpace_mono` in
`Hardness.FourToOne.Inner.Game3` is the same fact in a different parameterization.) -/
theorem lowSpace_mono_of_le {p e d : ℕ} (hpd : p ≤ d) (hed : e ≤ d) (hpe : p ≤ e) :
    lowSpace hpd ≤ lowSpace hed := by
  intro u hu
  rw [mem_lowSpace] at hu ⊢
  exact fun b hb => hu b (le_trans hpe hb)

omit [DecidableEq ι] in
/-- **The flag basis.**  A given ordered basis `v` of `P` extends through a flag `P ≤ L ≤ K` to an
ordered basis of `K` whose first `p` vectors are `v`, whose first `e` vectors span `L`, and which
spans `K`.  This is what lets Lemma 3.1 be applied to two *flags* through one and the same prefix
basis. -/
theorem exists_flag_basis {t p e d : ℕ} (hpe : p ≤ e) (hed : e ≤ d)
    {P L K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hPL : P ≤ L) (hLK : L ≤ K)
    (hLr : Module.finrank (ZMod 2) L = e) (hKr : Module.finrank (ZMod 2) K = d)
    (v : Fin p → F2Vec (Fin t × ι × ι)) (hvind : LinearIndependent (ZMod 2) v)
    (hvspan : Submodule.span (ZMod 2) (Set.range v) = P) :
    ∃ w : Fin d → F2Vec (Fin t × ι × ι), LinearIndependent (ZMod 2) w ∧ (∀ i, w i ∈ K) ∧
      (∀ i : Fin p, w (Fin.castLE (hpe.trans hed) i) = v i) ∧
      Submodule.span (ZMod 2) (Set.range fun i : Fin e => w (Fin.castLE hed i)) = L ∧
      Submodule.span (ZMod 2) (Set.range w) = K := by
  classical
  have hvL : ∀ i, v i ∈ L := fun i =>
    hPL (by rw [← hvspan]; exact Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨u, huind, huL, huv⟩ := exists_fin_extend hpe (le_of_eq hLr.symm) v hvind hvL
  obtain ⟨w, hwind, hwK, hwu⟩ :=
    exists_fin_extend hed (le_of_eq hKr.symm) u huind fun i => hLK (huL i)
  refine ⟨w, hwind, hwK, ?_, ?_, ?_⟩
  · intro i
    rw [show (Fin.castLE (hpe.trans hed) i : Fin d) = Fin.castLE hed (Fin.castLE hpe i) from
      Fin.ext rfl, hwu, huv]
  · rw [show (fun i : Fin e => w (Fin.castLE hed i)) = u from funext hwu]
    exact span_eq_of_linearIndependent_card u huind huL hLr
  · exact span_eq_of_linearIndependent_card w hwind hwK hKr

/-- The fiber of the uniform saturated level-`d` advice over a **flag** `(L, K)`, conditioned on
the level-`p` prefix span being `P`. -/
def satFlagFiber {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R p e d : ℕ)
    (hpd : p ≤ d) (hed : e ≤ d)
    (P L K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (MixedAdvice ι t d (advLength d (satMult R d))) := by
  classical
  exact (satAdviceFinset d (satMult R d) J Es).filter
    fun A => Mspan J (satMult R d) A (lowSpace hpd) = P ∧
      Mspan J (satMult R d) A (lowSpace hed) = L ∧ sigmaAdv J (satMult R d) A = K

theorem mem_satFlagFiber {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R p e d : ℕ}
    {hpd : p ≤ d} {hed : e ≤ d} {P L K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {A : MixedAdvice ι t d (advLength d (satMult R d))} :
    A ∈ satFlagFiber J Es R p e d hpd hed P L K ↔
      IsSatAdvice d (satMult R d) J Es A ∧
        Mspan J (satMult R d) A (lowSpace hpd) = P ∧
          Mspan J (satMult R d) A (lowSpace hed) = L ∧ sigmaAdv J (satMult R d) A = K := by
  classical
  simp only [satFlagFiber, Finset.mem_filter, mem_satAdviceFinset]

omit [Fintype ι] [DecidableEq ι] in
/-- `Mspan_J(𝒜, ·)` is monotone in the parameter subspace. -/
theorem Mspan_mono {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    {U V : Submodule (ZMod 2) (F2Vec (Fin ℓ))} (h : U ≤ V) :
    Mspan J s A U ≤ Mspan J s A V :=
  Submodule.map_mono h

/-- **Every flag of codes is realized**, with a prescribed ordered basis of `P` as the parameter
prefix.  (The prescription is what makes two such advice sequences comparable by Lemma 3.1.) -/
theorem exists_satAdvice_flag {t p e d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpe : p ≤ e) (hed : e ≤ d) (hd : 0 < d) (hs : 0 < satMult R d)
    {P L K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : CodeAt J Es R d K) (hPL : P ≤ L) (hLK : L ≤ K)
    (hLr : Module.finrank (ZMod 2) L = e)
    (v : Fin p → F2Vec (Fin t × ι × ι)) (hvind : LinearIndependent (ZMod 2) v)
    (hvspan : Submodule.span (ZMod 2) (Set.range v) = P) :
    ∃ A : MixedAdvice ι t d (advLength d (satMult R d)),
      IsSatAdvice d (satMult R d) J Es A ∧
        Mspan J (satMult R d) A (lowSpace (hpe.trans hed)) = P ∧
          Mspan J (satMult R d) A (lowSpace hed) = L ∧
            sigmaAdv J (satMult R d) A = K ∧
              ∀ i : Fin p, rhoAdv J (satMult R d) A (Fin.castLE (hpe.trans hed) i) = v i := by
  classical
  have hKr : Module.finrank (ZMod 2) K = d := CodeAt.finrank_eq hJ hs hd hK
  obtain ⟨w, hwind, hwK, hwv, hwL, hwspan⟩ :=
    exists_flag_basis hpe hed hPL hLK hLr hKr v hvind hvspan
  obtain ⟨A, hA, hrho⟩ := exists_satAdvice_rhoAdv_eq hJ hs hd hK w hwK hwind
  refine ⟨A, hA, ?_, ?_, ?_, fun i => by rw [hrho]; exact hwv i⟩
  · rw [Mspan_lowSpace_eq_span_rho, hrho,
      show (fun i : Fin p => w (Fin.castLE (hpe.trans hed) i)) = v from funext hwv, hvspan]
  · rw [Mspan_lowSpace_eq_span_rho, hrho, hwL]
  · rw [sigmaAdv_eq_span_rho, hrho, hwspan]

/-- **The joint analogue of Corollary 3.2's measure transport.**  All fibers of the flag map
`𝒜 ↦ (Mspan_e(𝒜), σ(𝒜))` over flags `P ≤ L ≤ K` with `dim L = e` and `K ∈ C_J(d)` have the same
size.  In particular the fiber size does not depend on `L`, which is exactly the conditional
uniformity of the hyperplane that `flagAgreement_le_two_fullAgreement_add` assumes. -/
theorem satFlagFiber_card_eq {t p e d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpe : p ≤ e) (hed : e ≤ d) (hd : 0 < d) (hs : 0 < satMult R d)
    (hdvd : 2 ^ d ∣ R)
    {P L₁ L₂ K₁ K₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hP : CodeAt J Es R p P) (hK₁ : CodeAt J Es R d K₁) (hK₂ : CodeAt J Es R d K₂)
    (hPL₁ : P ≤ L₁) (hL₁K : L₁ ≤ K₁) (hL₁r : Module.finrank (ZMod 2) L₁ = e)
    (hPL₂ : P ≤ L₂) (hL₂K : L₂ ≤ K₂) (hL₂r : Module.finrank (ZMod 2) L₂ = e) :
    (satFlagFiber J Es R p e d (hpe.trans hed) hed P L₁ K₁).card
      = (satFlagFiber J Es R p e d (hpe.trans hed) hed P L₂ K₂).card := by
  classical
  have hsp : 0 < satMult R p := by
    rw [satMult_of_le (hpe.trans hed) hdvd]
    positivity
  have hPrank : Module.finrank (ZMod 2) P = p := CodeAt.finrank_eq' hJ hsp hP
  set bP := Module.finBasisOfFinrankEq (ZMod 2) P hPrank with hbP
  set v : Fin p → F2Vec (Fin t × ι × ι) := fun i => ((bP i : P) : F2Vec (Fin t × ι × ι)) with hvdef
  have hvind : LinearIndependent (ZMod 2) v :=
    bP.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have hvspan : Submodule.span (ZMod 2) (Set.range v) = P := by
    have hh1 : Submodule.span (ZMod 2) (Set.range bP) = ⊤ := bP.span_eq
    have hh2 := congrArg (Submodule.map P.subtype) hh1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hh2
    exact hh2
  obtain ⟨A₁, hA₁, hP₁, hL₁', hK₁', hρ₁⟩ :=
    exists_satAdvice_flag hJ hpe hed hd hs hK₁ hPL₁ hL₁K hL₁r v hvind hvspan
  obtain ⟨A₂, hA₂, hP₂, hL₂', hK₂', hρ₂⟩ :=
    exists_satAdvice_flag hJ hpe hed hd hs hK₂ hPL₂ hL₂K hL₂r v hvind hvspan
  have hpre : ∀ b : Fin d, (b : ℕ) < p →
      rhoAdv J (satMult R d) A₁ b = rhoAdv J (satMult R d) A₂ b := by
    intro b hb
    have e1 := hρ₁ ⟨(b : ℕ), hb⟩
    have e2 := hρ₂ ⟨(b : ℕ), hb⟩
    rw [show (Fin.castLE (hpe.trans hed) ⟨(b : ℕ), hb⟩ : Fin d) = b from Fin.ext rfl] at e1 e2
    rw [e1, e2]
  obtain ⟨g, -, hfix, hgρ, Φ, hΦsat, hΦ⟩ :=
    exists_preservesCodes_basis hJ (hpe.trans hed) hd hs hdvd hP hA₁ hA₂ hpre hP₁
  have hginj : Function.Injective
      (⇑(g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))) := g.injective
  have hPmap : P.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) = P := by
    refine le_antisymm ?_ fun z hz => ⟨z, hz, hfix z hz⟩
    rintro _ ⟨z, hz, rfl⟩
    have hgz : (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) z = z := hfix z hz
    rw [hgz]
    exact hz
  have hLmap : L₁.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) = L₂ := by
    rw [← hL₁', ← hL₂', Mspan_lowSpace_eq_span_rho, Mspan_lowSpace_eq_span_rho,
      Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext fun i => hgρ (Fin.castLE hed i))
  have hKmap : K₁.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) = K₂ := by
    rw [← hK₁', ← hK₂', sigmaAdv_eq_span_rho, sigmaAdv_eq_span_rho, Submodule.map_span,
      ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext hgρ)
  refine Finset.card_bij (fun A _ => Φ A) ?_ ?_ ?_
  · intro A hA
    rw [mem_satFlagFiber] at hA ⊢
    refine ⟨(hΦsat A).1 hA.1, ?_, ?_, ?_⟩
    · rw [Mspan_of_Mvec_eq (hΦ A), hA.2.1, hPmap]
    · rw [Mspan_of_Mvec_eq (hΦ A), hA.2.2.1, hLmap]
    · rw [sigmaAdv_of_Mvec_eq (hΦ A), hA.2.2.2, hKmap]
  · intro A _ A' _ h
    exact Φ.injective h
  · intro B hB
    rw [mem_satFlagFiber] at hB
    refine ⟨Φ.symm B, mem_satFlagFiber.2 ⟨?_, ?_, ?_, ?_⟩, Φ.apply_symm_apply B⟩
    · exact (hΦsat (Φ.symm B)).2 (by rw [Φ.apply_symm_apply]; exact hB.1)
    · refine Submodule.map_injective_of_injective hginj ?_
      rw [← Mspan_of_Mvec_eq (hΦ (Φ.symm B)), Φ.apply_symm_apply, hB.2.1, hPmap]
    · refine Submodule.map_injective_of_injective hginj ?_
      rw [← Mspan_of_Mvec_eq (hΦ (Φ.symm B)), Φ.apply_symm_apply, hB.2.2.1, hLmap]
    · refine Submodule.map_injective_of_injective hginj ?_
      rw [← sigmaAdv_of_Mvec_eq (hΦ (Φ.symm B)), Φ.apply_symm_apply, hB.2.2.2, hKmap]

/-- The flag set `{(L,K) : P ⊆ L ⊆ K, L ∈ C_J(e), K ∈ C_J(d)}`: Equation (3.1) at two levels at
once. -/
def codeFlagExt {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R e d : ℕ)
    (P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact ((codeExt J Es R e P) ×ˢ (codeExt J Es R d P)).filter fun pr => pr.1 ≤ pr.2

theorem mem_codeFlagExt {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R e d : ℕ}
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {pr : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    pr ∈ codeFlagExt J Es R e d P ↔
      (CodeAt J Es R e pr.1 ∧ P ≤ pr.1) ∧ (CodeAt J Es R d pr.2 ∧ P ≤ pr.2) ∧ pr.1 ≤ pr.2 := by
  classical
  simp only [codeFlagExt, Finset.mem_filter, Finset.mem_product, mem_codeExt, and_assoc]

/-- **The joint analogue of Corollary 3.2** (uniformity of the *flag* after fixing the prefix
span).  Uniform saturated level-`d` advice, conditioned on the span of its level-`p` prefix being
`P ∈ C_J(p)`, induces the uniform measure on the flag set
`{(L, K) : P ⊆ L ⊆ K, L ∈ C_J(e), K ∈ C_J(d)}`.

Corollary 3.2 (`condProb_satAdvice_prefixSpan_eq`) is the marginal statement, and it is *not*
enough for Lemma 6.25: the flag count of `Hardness.FourToOne.flagAgreement_le_two_fullAgreement_add`
samples the hyperplane `L` uniformly among the `H` hyperplanes of `K` containing `P`, which is a
statement about the joint law.  Uniformity on flags gives exactly that, since the number of such
`L` is the same for every `K`.

The proof is `satFlagFiber_card_eq`: all fibers of `𝒜 ↦ (Mspan_e(𝒜), σ(𝒜))` have the same size,
so the pushforward of the uniform measure is uniform. -/
theorem condProb_satAdvice_flag_eq {t p e d R : ℕ} {J : Finset (Fin t)}
    {Es : Fin t → Finset ι} (hJ : J.Nonempty) (hpe : p ≤ e) (hed : e ≤ d) (hd : 0 < d)
    (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hne : ∃ A₀ : MixedAdvice ι t d (advLength d (satMult R d)),
      IsSatAdvice d (satMult R d) J Es A₀ ∧
        Mspan J (satMult R d) A₀ (lowSpace (hpe.trans hed)) = P)
    (S : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) →
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (satAdviceFinset (q := advLength d (satMult R d)) d (satMult R d) J Es)
        (fun A => Mspan J (satMult R d) A (lowSpace (hpe.trans hed)) = P)
        (fun A => S (Mspan J (satMult R d) A (lowSpace hed)) (sigmaAdv J (satMult R d) A))
      = finsetProb (codeFlagExt J Es R e d P) fun pr => S pr.1 pr.2 := by
  classical
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, finsetProb_eq_card_div]
  set T := (satAdviceFinset (q := advLength d (satMult R d)) d (satMult R d) J Es).filter
    (fun A => Mspan J (satMult R d) A (lowSpace (hpe.trans hed)) = P) with hT
  set Ext := codeFlagExt J Es R e d P with hExt
  have hse : 0 < satMult R e := by
    rw [satMult_of_le hed hdvd]
    positivity
  have hmemT : ∀ A, A ∈ T ↔ (IsSatAdvice d (satMult R d) J Es A ∧
      Mspan J (satMult R d) A (lowSpace (hpe.trans hed)) = P) := by
    intro A
    rw [hT, Finset.mem_filter, mem_satAdviceFinset]
  -- the flag map lands in the flag set
  have hmap : ∀ A ∈ T,
      (Mspan J (satMult R d) A (lowSpace hed), sigmaAdv J (satMult R d) A) ∈ Ext := by
    intro A hA
    rw [hmemT] at hA
    have hPle : P ≤ Mspan J (satMult R d) A (lowSpace hed) := by
      rw [← hA.2]
      exact Mspan_mono J (satMult R d) A (lowSpace_mono_of_le _ _ hpe)
    exact mem_codeFlagExt.2 ⟨⟨code_prefix hed hdvd hA.1, hPle⟩,
      ⟨⟨A, hA.1, rfl⟩, le_trans hPle (Mspan_lowSpace_le J (satMult R d) hed A)⟩,
      Mspan_lowSpace_le J (satMult R d) hed A⟩
  -- the fibers are the `satFlagFiber`s
  have hfiber : ∀ pr : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)),
      T.filter (fun A => (Mspan J (satMult R d) A (lowSpace hed),
          sigmaAdv J (satMult R d) A) = pr)
        = satFlagFiber J Es R p e d (hpe.trans hed) hed P pr.1 pr.2 := by
    intro pr
    ext A
    simp only [Finset.mem_filter, hmemT, mem_satFlagFiber, Prod.ext_iff]
    tauto
  -- every flag has the same fiber size
  have hdim : ∀ pr ∈ Ext, Module.finrank (ZMod 2) pr.1 = e := by
    intro pr hpr
    exact CodeAt.finrank_eq' hJ hse (mem_codeFlagExt.1 hpr).1.1
  obtain ⟨A₀, hA₀, hspan₀⟩ := hne
  have hP : CodeAt J Es R p P := by
    rw [← hspan₀]; exact code_prefix (hpe.trans hed) hdvd hA₀
  have hA₀T : A₀ ∈ T := (hmemT A₀).2 ⟨hA₀, hspan₀⟩
  set pr₀ := (Mspan J (satMult R d) A₀ (lowSpace hed), sigmaAdv J (satMult R d) A₀) with hpr₀
  have hpr₀Ext : pr₀ ∈ Ext := hmap A₀ hA₀T
  set c := (satFlagFiber J Es R p e d (hpe.trans hed) hed P pr₀.1 pr₀.2).card with hc
  have hconst : ∀ pr ∈ Ext,
      (satFlagFiber J Es R p e d (hpe.trans hed) hed P pr.1 pr.2).card = c := by
    intro pr hpr
    obtain ⟨⟨h1, h2⟩, ⟨h3, -⟩, h5⟩ := mem_codeFlagExt.1 hpr
    obtain ⟨⟨-, k2⟩, ⟨k3, -⟩, k5⟩ := mem_codeFlagExt.1 hpr₀Ext
    exact satFlagFiber_card_eq hJ hpe hed hd hs hdvd hP h3 k3 h2 h5 (hdim pr hpr)
      k2 k5 (hdim pr₀ hpr₀Ext)
  have hcpos : 0 < c := by
    have hmem : A₀ ∈ satFlagFiber J Es R p e d (hpe.trans hed) hed P pr₀.1 pr₀.2 :=
      mem_satFlagFiber.2 ⟨hA₀, hspan₀, rfl, rfl⟩
    exact Finset.card_pos.2 ⟨A₀, hmem⟩
  -- the two counting identities
  have hcount : ∀ (S' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) →
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop),
      (T.filter fun A => S' (Mspan J (satMult R d) A (lowSpace hed))
          (sigmaAdv J (satMult R d) A)).card
        = (Ext.filter fun pr => S' pr.1 pr.2).card * c := by
    intro S'
    have hfib : (T.filter fun A => S' (Mspan J (satMult R d) A (lowSpace hed))
          (sigmaAdv J (satMult R d) A)).card
        = ∑ pr ∈ Ext.filter fun pr => S' pr.1 pr.2,
            ((T.filter fun A => S' (Mspan J (satMult R d) A (lowSpace hed))
              (sigmaAdv J (satMult R d) A)).filter
              fun A => (Mspan J (satMult R d) A (lowSpace hed),
                sigmaAdv J (satMult R d) A) = pr).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hmap A hA.1, hA.2⟩
    rw [hfib]
    have hterm : ∀ pr ∈ Ext.filter fun pr => S' pr.1 pr.2,
        ((T.filter fun A => S' (Mspan J (satMult R d) A (lowSpace hed))
          (sigmaAdv J (satMult R d) A)).filter
          fun A => (Mspan J (satMult R d) A (lowSpace hed),
            sigmaAdv J (satMult R d) A) = pr).card = c := by
      intro pr hpr
      rw [Finset.mem_filter] at hpr
      have heq : ((T.filter fun A => S' (Mspan J (satMult R d) A (lowSpace hed))
            (sigmaAdv J (satMult R d) A)).filter
            fun A => (Mspan J (satMult R d) A (lowSpace hed),
              sigmaAdv J (satMult R d) A) = pr)
          = T.filter fun A => (Mspan J (satMult R d) A (lowSpace hed),
              sigmaAdv J (satMult R d) A) = pr := by
        ext A
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hA, -⟩, hAK⟩
          exact ⟨hA, hAK⟩
        · rintro ⟨hA, hAK⟩
          refine ⟨⟨hA, ?_⟩, hAK⟩
          subst hAK
          exact hpr.2
      rw [heq, hfiber pr, hconst pr hpr.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hTcard : T.card = Ext.card * c := by
    have := hcount fun _ _ => True
    simpa using this
  rw [hTcard, hcount S, Nat.cast_mul, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos Ext.card with hE | hE
  · rw [hE]
    simp
  · have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    have hER : (0 : ℝ) < (Ext.card : ℝ) := by exact_mod_cast hE
    field_simp

/-! ## §6.2.5: extension of agreement -/

/-! ### The two Grassmann counts

The flag lemma needs two cardinalities, both of the shape `2^m - 1` over `𝔽₂`.
`Grassmann.card_zoom_eq_grCard` turns a window `{L : P ⊆ L ⊆ K, dim L = e}` into
`grCard (dim K - dim P) (e - dim P)`, and `Grassmann.grCard_pred` / `Grassmann.grCard_one`
evaluate the two instances that occur. -/

open Grassmann in
/-- **The flag count `H`.**  For a flag `P ⊆ K` of codes with `dim P = p` and `dim K = e + 1`,
the level-`e` codes `L` with `P ⊆ L ⊆ K` number `2^{e+1-p} - 1`.  (Every such `L` *is* a code, by
`code_restrict`, so the count is the plain Grassmann one.)  This is the `H` of
`Hardness.FourToOne.flagAgreement_le_two_fullAgreement_add`, and `codeFlagExt` therefore has exactly
`|C_J(e+1) ∩ {K ⊇ P}| · H` elements. -/
theorem card_codeFlags {t p e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpe : p ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {P K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hP : CodeAt J Es R p P) (hK : CodeAt J Es R (e + 1) K) (hPK : P ≤ K) :
    ((codeExt J Es R e P).filter fun L => L ≤ K).card = 2 ^ (e + 1 - p) - 1 := by
  classical
  have hsp : 0 < satMult R p := by
    rw [satMult_of_le (by omega : p ≤ e + 1) hdvd]
    positivity
  have hse : 0 < satMult R e := by
    rw [satMult_of_le (by omega : e ≤ e + 1) hdvd]
    positivity
  have hPr : Module.finrank (ZMod 2) P = p := CodeAt.finrank_eq' hJ hsp hP
  have hKr : Module.finrank (ZMod 2) K = e + 1 := CodeAt.finrank_eq hJ hs (by omega) hK
  -- `Boolean.F2` is a *reducible* abbreviation of `ZMod 2`, so the two spellings of
  -- `finrank` are defeq but not syntactically equal, and `rw`/`omega` see two atoms.
  have hPF : Module.finrank Boolean.F2 P = p := hPr
  have hKF : Module.finrank Boolean.F2 K = e + 1 := hKr
  have hbij : (zoom e P K).card = ((codeExt J Es R e P).filter fun L => L ≤ K).card := by
    refine Finset.card_bij (fun L _ => (L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))) ?_ ?_ ?_
    · intro L hL
      rw [mem_zoom] at hL
      exact Finset.mem_filter.2 ⟨mem_codeExt.2
        ⟨code_restrict (by omega : e ≤ e + 1) hdvd hJ (by omega) hs hK hL.2 L.2, hL.1⟩, hL.2⟩
    · intro L _ L' _ h
      exact Subtype.ext h
    · intro L hL
      rw [Finset.mem_filter, mem_codeExt] at hL
      exact ⟨⟨L, CodeAt.finrank_eq' hJ hse hL.1.1⟩, mem_zoom.2 ⟨hL.1.2, hL.2⟩, rfl⟩
  rw [← hbij, card_zoom_eq_grCard hPK hPF hpe, hKF]
  have h1 : e + 1 - p - 1 = e - p := by omega
  have h2 := grCard_pred (e + 1 - p) (by omega)
  rw [h1] at h2
  exact h2

omit [DecidableEq ι] in
open Grassmann in
/-- **The count of one-dimensional extensions**, `|Y| = 2^w - 1`: the subspaces `Y` with
`W ⊆ Y ⊆ 𝒱(ℰ')` and `dim Y = dim W + 1` are the lines of the `w`-dimensional quotient, and over
`𝔽₂` a line is its unique nonzero vector.  This is the `Fintype.card Y` of
`Hardness.FourToOne.flagAgreement_le_two_fullAgreement_add`'s hypothesis `hcard`. -/
theorem card_oneDimExtensions {t q n w : ℕ}
    {W X : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hWX : W ≤ X)
    (hq : Module.finrank (ZMod 2) W = q) (hn : Module.finrank (ZMod 2) X = n)
    (hw : q + w = n) :
    (zoom (q + 1) W X).card = 2 ^ w - 1 := by
  have hqF : Module.finrank Boolean.F2 W = q := hq
  have hnF : Module.finrank Boolean.F2 X = n := hn
  rw [card_zoom_eq_grCard hWX hqF (Nat.le_succ q), hnF]
  have h1 : q + 1 - q = 1 := by omega
  have h2 : n - q = w := by omega
  rw [h1, h2, grCard_one]

/-! ### Removing the condition `2/H ≤ δ` by averaging over `g`

`Hardness.FourToOne.flagAgreement_numerator_le` bounds the numerator by `(2η + H⁻¹)` times the
denominator, and the additive `H⁻¹` (which is correct, and which the paper's proof drops,
`ERRATA.md` E120) is what forces the hypothesis `2/H ≤ δ` in
`Hardness.FourToOne.flagAgreement_quarter_le`. Lemma 6.25's conclusion `δ/4 ≤ η` has no such
hypothesis.

The hypothesis can be removed because `η` is a **maximum over `g`**, a fact the two defining
inequalities `hEta0`/`hEtaY` do not exhaust. Average the full-agreement probability over the
`2^{dim W - q₀}` functionals `g = f + h` with `h|_Q = 0`: every `L'` inside `W` whose table entry
agrees with `f` on `Q` (that is, *every* `L'` counted by `a₀ + a₁`) is caught by exactly
`2^{dim W - q₀ - (ℓ+1-q₀)}` of them, because restriction `(W/Q)^* → (L'/Q)^*` is onto. Hence

  `(a₀ + a₁) / (H + 1) ≤ η p₀`,   `H + 1 = 2^{ℓ+1-q₀}`,

which is the hypothesis `havg` below. With it the numerator is at most `(3 + H⁻¹)η` times the
denominator, with **no** hypothesis on `δ`: the `a₁/H` term, which is exactly the term the
paper's proof absorbs incorrectly, is absorbed instead into `η p₀ (1 + H⁻¹)`.

The constant is `3 + H⁻¹`, not `4`, so the bound `δ/4` of Lemma 6.25 has a factor `4/(3 + H⁻¹)`
of slack. -/

/-- **The arithmetic core of Lemma 6.25, without a lower bound on `δ`.** Same data as
`Hardness.FourToOne.flagAgreement_numerator_le`, plus the averaging bound `havg` on `η` (which holds
because `η` is a maximum over the extending functionals `g`, not merely over the two extensions
used by `hEtaY`). The conclusion is `N ≤ (3 + H⁻¹) η D`, with no additive `H⁻¹` term. -/
theorem flagAgreement_numerator_le_three_add {Y : Type*} [Fintype Y]
    (H p₀ a₀ a₁ η : ℝ) (p a : Y → ℝ)
    (hH : 1 ≤ H) (hcard : 2 * (Fintype.card Y : ℝ) ≤ H)
    (hη : 0 ≤ η) (hp₀ : 0 ≤ p₀) (ha₀ : 0 ≤ a₀) (hp : ∀ y, 0 ≤ p y)
    (ha₀η : a₀ ≤ η * p₀)
    (haη : ∀ y, a₀ + a y / 2 ≤ η * (p₀ + p y))
    (havg : a₀ + a₁ ≤ η * ((H + 1) * p₀)) :
    a₀ + (a₁ + ∑ y, a y) / H ≤ (3 + H⁻¹) * η * (p₀ + (∑ y, p y) / H) := by
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH
  have hHinv : (0 : ℝ) < H⁻¹ := inv_pos.2 hH0
  have hcancel : H * H⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hH0)
  have hHinv1 : H⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr hH
  set m : ℝ := (Fintype.card Y : ℝ) with hm_def
  have hm0 : (0 : ℝ) ≤ m := by rw [hm_def]; positivity
  have hSp0 : (0 : ℝ) ≤ ∑ y, p y := Finset.sum_nonneg fun y _ => hp y
  have hηp₀ : (0 : ℝ) ≤ η * p₀ := mul_nonneg hη hp₀
  -- the union bound over the one-dimensional extensions (as in `flagAgreement_numerator_le`)
  have hsum : (∑ y, a y) ≤ 2 * η * (m * p₀ + ∑ y, p y) - 2 * m * a₀ := by
    have hrw : ∀ y : Y, 2 * η * (p₀ + p y) - 2 * a₀
        = (2 * η * p₀ - 2 * a₀) + 2 * η * p y := fun y => by ring
    calc (∑ y, a y) ≤ ∑ y, (2 * η * (p₀ + p y) - 2 * a₀) :=
          Finset.sum_le_sum fun y _ => by linarith [haη y]
      _ = ∑ y, ((2 * η * p₀ - 2 * a₀) + 2 * η * p y) :=
          Finset.sum_congr rfl fun y _ => hrw y
      _ = m * (2 * η * p₀ - 2 * a₀) + 2 * η * ∑ y, p y := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, hm_def]
      _ = 2 * η * (m * p₀ + ∑ y, p y) - 2 * m * a₀ := by ring
  have h2r : 2 * m * H⁻¹ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hcard hHinv.le
    rw [mul_inv_cancel₀ (ne_of_gt hH0)] at h
    linarith
  -- the `a₁` term: this is where `havg` replaces the manuscript's absorption
  have hA : a₁ * H⁻¹ ≤ η * p₀ + η * p₀ * H⁻¹ := by
    have h1 : a₁ ≤ η * ((H + 1) * p₀) := by linarith
    have h2 : a₁ * H⁻¹ ≤ (η * ((H + 1) * p₀)) * H⁻¹ :=
      mul_le_mul_of_nonneg_right h1 hHinv.le
    have h3 : (η * ((H + 1) * p₀)) * H⁻¹ = η * p₀ * (H * H⁻¹) + η * p₀ * H⁻¹ := by ring
    rw [hcancel] at h3
    linarith
  -- the `Σ a_y` term
  have hB : (∑ y, a y) * H⁻¹ ≤ η * p₀ + 2 * (η * ((∑ y, p y) * H⁻¹)) := by
    have h1 : (∑ y, a y) * H⁻¹
        ≤ (2 * η * (m * p₀ + ∑ y, p y) - 2 * m * a₀) * H⁻¹ :=
      mul_le_mul_of_nonneg_right hsum hHinv.le
    have hma : (0 : ℝ) ≤ 2 * m * a₀ * H⁻¹ := by positivity
    have hstep : 2 * η * (m * p₀) * H⁻¹ ≤ η * p₀ := by nlinarith [hηp₀, h2r]
    nlinarith [h1, hma, hstep]
  have hC : (0 : ℝ) ≤ η * ((∑ y, p y) * H⁻¹) := by positivity
  have hC' : (0 : ℝ) ≤ η * ((∑ y, p y) * H⁻¹) * H⁻¹ := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv, add_mul]
  linarith [ha₀η, hA, hB, hC, hC']

/-- The constant `4` of Lemma 6.25, from the sharper `3 + H⁻¹`: `N ≤ 4 η D`. -/
theorem flagAgreement_numerator_le_four {Y : Type*} [Fintype Y]
    (H p₀ a₀ a₁ η : ℝ) (p a : Y → ℝ)
    (hH : 1 ≤ H) (hcard : 2 * (Fintype.card Y : ℝ) ≤ H)
    (hη : 0 ≤ η) (hp₀ : 0 ≤ p₀) (ha₀ : 0 ≤ a₀) (hp : ∀ y, 0 ≤ p y)
    (ha₀η : a₀ ≤ η * p₀)
    (haη : ∀ y, a₀ + a y / 2 ≤ η * (p₀ + p y))
    (havg : a₀ + a₁ ≤ η * ((H + 1) * p₀)) :
    a₀ + (a₁ + ∑ y, a y) / H ≤ 4 * η * (p₀ + (∑ y, p y) / H) := by
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH
  have hHinv1 : H⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr hH
  have hD0 : (0 : ℝ) ≤ p₀ + (∑ y, p y) / H := by
    have : (0 : ℝ) ≤ ∑ y, p y := Finset.sum_nonneg fun y _ => hp y
    positivity
  refine le_trans (flagAgreement_numerator_le_three_add H p₀ a₀ a₁ η p a hH hcard hη hp₀ ha₀ hp
    ha₀η haη havg) ?_
  have hmul : (3 + H⁻¹) * η ≤ 4 * η := by nlinarith
  exact mul_le_mul_of_nonneg_right hmul hD0

/-- `N ≤ 4 η D` and `0 < D` give Lemma 6.25's `δ/4 ≤ η`, with **no** lower bound on `δ`. -/
theorem quarter_le_of_numerator_le_four {N D η : ℝ} (hD : 0 < D) (h : N ≤ 4 * η * D) :
    N / D / 4 ≤ η := by
  rw [div_div, div_le_iff₀ (by linarith)]
  linarith

/-- Lemma 6.25's flag hypothesis `H ≥ 2(2^w − 1)`, which is what
`Hardness.FourToOne.flagAgreement_le_two_fullAgreement_add` requires of
`H = 2^{ℓ+1-q₀} - 1`, follows from `ℓ > 2q₀ + 2w`.  (Indeed `ℓ + 1 - q₀ ≥ w + 2`, so
`H ≥ 4·2^w - 1 ≥ 2(2^w - 1)`.) -/
theorem two_mul_pow_sub_one_le_flagCount {ℓ q₀ w : ℕ} (hℓ : 2 * q₀ + 2 * w < ℓ) :
    2 * (2 ^ w - 1) ≤ 2 ^ (ℓ + 1 - q₀) - 1 := by
  have hexp : w + 2 ≤ ℓ + 1 - q₀ := by omega
  have hpow : (2 : ℕ) ^ (w + 2) ≤ 2 ^ (ℓ + 1 - q₀) := Nat.pow_le_pow_right (by norm_num) hexp
  have hw : (2 : ℕ) ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add]; ring
  have hw1 : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_two_pow
  omega

/-- **The flag count with constant `4η`**, the form used in Lemma 6.25.

This is `Hardness.FourToOne.flagAgreement_le_two_fullAgreement_add` with one extra hypothesis,
`havg`, and the conclusion `δ ≤ 4η` in place of `δ ≤ 2η + H⁻¹`. The bounds on the numerator and
denominator are proved as in that lemma; only the arithmetic step changes, from
`flagAgreement_numerator_le` to `flagAgreement_numerator_le_four`. `havg` is supplied by
`flagEta_havg` below, and is what removes the hypothesis `2/H ≤ δ`; see the section
docstring above. -/
theorem flagAgreement_le_four_of_avg
    {S : Type*} [Fintype S] {T : Type*} [DecidableEq T] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s)
    (flags : S → Finset T) (H : ℕ) (hHpos : 0 < H) (hflag_card : ∀ s, (flags s).card = H)
    (subW : T → Prop) [DecidablePred subW]
    (inW : S → Prop) [DecidablePred inW]
    (ext : S → Option Y)
    (Ev : S → T → Prop) [∀ s, DecidablePred (Ev s)]
    (full agQ : S → Prop) [DecidablePred full] [DecidablePred agQ]
    (agY : Y → S → Prop) [∀ y, DecidablePred (agY y)]
    -- the flag counts
    (hinW_sub : ∀ s, inW s → ∀ L ∈ flags s, subW L)
    (hinW_ext : ∀ s, inW s → ext s = none)
    (hext_one : ∀ s y, ext s = some y → 1 ≤ ((flags s).filter subW).card)
    (hN_inW_notfull : ∀ s, inW s → ¬ full s →
      ((flags s).filter fun L => subW L ∧ Ev s L).card ≤ if agQ s then 1 else 0)
    (hN_ext : ∀ s y, ext s = some y →
      ((flags s).filter fun L => subW L ∧ Ev s L).card ≤ if agY y s then 1 else 0)
    (hN_none : ∀ s, ¬ inW s → ext s = none →
      ((flags s).filter fun L => subW L ∧ Ev s L).card = 0)
    -- the named masses
    (p₀ a₀ a₁ η : ℝ) (p a : Y → ℝ)
    (hp₀ : p₀ = ∑ s, if inW s then ρ s else 0)
    (ha₀ : a₀ = ∑ s, if inW s ∧ full s then ρ s else 0)
    (ha₁ : a₁ = ∑ s, if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0)
    (hpY : ∀ y, p y = ∑ s, if ext s = some y then ρ s else 0)
    (haY : ∀ y, a y = ∑ s, if ext s = some y ∧ agY y s then ρ s else 0)
    -- `η` is the best full-agreement probability, and `havg` is the averaging bound
    (hη : 0 ≤ η) (hEta0 : a₀ ≤ η * p₀) (hEtaY : ∀ y, a₀ + a y / 2 ≤ η * (p₀ + p y))
    (havg : a₀ + a₁ ≤ η * (((H : ℝ) + 1) * p₀))
    -- `H ≥ 2(2^w − 1)`
    (hcard : 2 * (Fintype.card Y : ℝ) ≤ (H : ℝ))
    -- the conditioning has positive mass
    (hDpos : 0 < ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ)) :
    (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
        / (∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ))
      ≤ 4 * η := by
  classical
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  -- for every `s`, the `y`-sum picks out the single extension named by `ext s`
  have hextsum : ∀ s : S, (∑ y, if ext s = some y then ρ s else 0)
      = if ext s = none then 0 else ρ s := by
    intro s
    cases hs : ext s with
    | none => simp [hs]
    | some y =>
        simp only [hs, Option.some.injEq]
        rw [Finset.sum_ite_eq Finset.univ y fun _ => ρ s]
        simp
  -- the denominator: `D = p₀ + H⁻¹ Σ_Y p Y`
  have hD : p₀ + (∑ y, p y) / (H : ℝ)
      ≤ ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) := by
    have hpt : ∀ s : S,
        (if inW s then ρ s else 0) + (∑ y, if ext s = some y then ρ s else 0) / (H : ℝ)
          ≤ ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) := by
      intro s
      by_cases hs : inW s
      · rw [if_pos hs, hextsum s, if_pos (hinW_ext s hs), zero_div, add_zero]
        have hfil : (flags s).filter subW = flags s :=
          Finset.filter_true_of_mem fun L hL => hinW_sub s hs L hL
        rw [hfil, hflag_card s]
        rw [mul_div_assoc, div_self (ne_of_gt hHR), mul_one]
      · rw [if_neg hs, zero_add, hextsum s]
        cases hs' : ext s with
        | none =>
            rw [if_pos rfl, zero_div]
            exact div_nonneg (mul_nonneg (hρ s) (by positivity)) hHR.le
        | some y =>
            rw [if_neg (by simp [hs'])]
            have h1 : (1 : ℝ) ≤ (((flags s).filter subW).card : ℝ) := by
              exact_mod_cast hext_one s y hs'
            rw [div_le_div_iff_of_pos_right hHR]
            nlinarith [hρ s]
    calc p₀ + (∑ y, p y) / (H : ℝ)
        = ∑ s, ((if inW s then ρ s else 0)
            + (∑ y, if ext s = some y then ρ s else 0) / (H : ℝ)) := by
          rw [Finset.sum_add_distrib, ← hp₀, ← Finset.sum_div]
          congr 2
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => hpY y
      _ ≤ ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) :=
          Finset.sum_le_sum fun s _ => hpt s
  -- the numerator: `N ≤ a₀ + H⁻¹ (a₁ + Σ_Y a Y)`
  have hN : (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
      ≤ a₀ + (a₁ + ∑ y, a y) / (H : ℝ) := by
    have hextsum' : ∀ s : S, (∑ y, if ext s = some y ∧ agY y s then ρ s else 0)
        = ∑ y, (if ext s = some y then (if agY y s then ρ s else 0) else 0) := by
      intro s
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : ext s = some y <;> by_cases h2 : agY y s <;> simp [h1, h2]
    have hpt : ∀ s : S,
        ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ)
          ≤ (if inW s ∧ full s then ρ s else 0)
            + ((if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0)
              + ∑ y, if ext s = some y ∧ agY y s then ρ s else 0) / (H : ℝ) := by
      intro s
      rw [hextsum' s]
      set c : ℕ := ((flags s).filter fun L => subW L ∧ Ev s L).card with hc
      have hmono : ∀ B : ℝ, (c : ℝ) ≤ B → ρ s * (c : ℝ) / (H : ℝ) ≤ ρ s * B / (H : ℝ) := by
        intro B hB
        gcongr
        exact hρ s
      have hzero : c = 0 → ρ s * (c : ℝ) / (H : ℝ) = 0 := by
        intro hc0
        rw [hc0]
        simp
      by_cases hs : inW s
      · have hnone : ext s = none := hinW_ext s hs
        have hYsum : (∑ y, if ext s = some y then (if agY y s then ρ s else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hnone]
        rw [hYsum, add_zero]
        by_cases hf : full s
        · have e1 : (if inW s ∧ full s then ρ s else 0) = ρ s := if_pos ⟨hs, hf⟩
          have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = 0 := if_neg (by tauto)
          rw [e1, e2, zero_div, add_zero]
          have hcH : (c : ℝ) ≤ (H : ℝ) := by
            have hle := Finset.card_filter_le (flags s) fun L => subW L ∧ Ev s L
            rw [hflag_card s, ← hc] at hle
            exact_mod_cast hle
          refine le_trans (hmono (H : ℝ) hcH) ?_
          rw [mul_div_assoc, div_self (ne_of_gt hHR), mul_one]
        · have e1 : (if inW s ∧ full s then ρ s else 0) = 0 := if_neg (by tauto)
          rw [e1, zero_add]
          have hb := hN_inW_notfull s hs hf
          rw [← hc] at hb
          by_cases hq : agQ s
          · have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = ρ s := if_pos ⟨hs, hf, hq⟩
            rw [e2, if_pos hq] at *
            have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hb
            refine le_trans (hmono 1 hc1) ?_
            rw [mul_one]
          · have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = 0 := if_neg (by tauto)
            rw [e2, zero_div, hzero (Nat.le_zero.1 (by rwa [if_neg hq] at hb))]
      · have e1 : (if inW s ∧ full s then ρ s else 0) = 0 := if_neg (by tauto)
        have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = 0 := if_neg (by tauto)
        rw [e1, e2, zero_add, zero_add]
        by_cases hn : ext s = none
        · have hYsum : (∑ y, if ext s = some y then (if agY y s then ρ s else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hn]
          rw [hYsum, zero_div, hzero (by rw [hc]; exact hN_none s hs hn)]
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hn
          have hpick : (∑ y', if ext s = some y' then (if agY y' s then ρ s else 0) else 0)
              = if agY y s then ρ s else 0 := by
            rw [hy]
            simp only [Option.some.injEq]
            rw [Finset.sum_ite_eq Finset.univ y fun y' => if agY y' s then ρ s else 0]
            simp
          rw [hpick]
          have hb := hN_ext s y hy
          rw [← hc] at hb
          by_cases hyy : agY y s
          · rw [if_pos hyy] at *
            have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hb
            refine le_trans (hmono 1 hc1) ?_
            rw [mul_one]
          · rw [if_neg hyy, zero_div, hzero (Nat.le_zero.1 (by rwa [if_neg hyy] at hb))]
    calc (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
        ≤ ∑ s, ((if inW s ∧ full s then ρ s else 0)
            + ((if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0)
              + ∑ y, if ext s = some y ∧ agY y s then ρ s else 0) / (H : ℝ)) :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = a₀ + (a₁ + ∑ y, a y) / (H : ℝ) := by
          rw [Finset.sum_add_distrib, ← ha₀, ← Finset.sum_div, Finset.sum_add_distrib, ← ha₁]
          congr 3
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (haY y).symm
  -- combine with the arithmetic core
  have hp₀0 : 0 ≤ p₀ := by
    rw [hp₀]
    exact Finset.sum_nonneg fun s _ => by by_cases h : inW s <;> simp [h, hρ s]
  have ha₀0 : 0 ≤ a₀ := by
    rw [ha₀]
    exact Finset.sum_nonneg fun s _ => by by_cases h : inW s ∧ full s <;> simp [h, hρ s]
  have hpY0 : ∀ y, 0 ≤ p y := by
    intro y
    rw [hpY y]
    exact Finset.sum_nonneg fun s _ => by by_cases h : ext s = some y <;> simp [h, hρ s]
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHpos
  have hcore := flagAgreement_numerator_le_four (H : ℝ) p₀ a₀ a₁ η p a hH1 hcard hη hp₀0 ha₀0
    hpY0 hEta0 hEtaY havg
  have hcoef : (0 : ℝ) ≤ 4 * η := by positivity
  rw [div_le_iff₀ hDpos]
  calc (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
      ≤ a₀ + (a₁ + ∑ y, a y) / (H : ℝ) := hN
    _ ≤ 4 * η * (p₀ + (∑ y, p y) / (H : ℝ)) := hcore
    _ ≤ 4 * η * ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) :=
        mul_le_mul_of_nonneg_left hD hcoef

/-! ### §6.2.5, step 3: the flag set, counted over the upper space

`flagAgreement_le_four_of_avg` sums over the *upper* space `L'` and, for each, counts the
hyperplanes `L` of `L'` above `Q`.  `codeFlagExt` is the set of pairs, so the two presentations
are related by a fiberwise count over the second coordinate. -/

/-- Two `Finset.filter` cards agree when the predicates are pointwise equivalent, whatever
`Decidable` instances they carry.  This avoids the instance mismatch that `open scoped Classical`
produces: `rw` cannot cross a `Classical.propDecidable` /
`instDecidableAnd` mismatch, but `Finset.mem_filter` can. -/
theorem card_filter_congr {α : Type*} (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q a) :
    (S.filter p).card = (S.filter q).card := by
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => h a

/-- `codeFlagExt`, filtered and counted fiberwise over its upper coordinate. -/
theorem card_codeFlagExt_filter {t e d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (φ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) [DecidablePred φ] :
    ((codeFlagExt J Es R e d P).filter φ).card
      = ∑ K ∈ codeExt J Es R d P,
          ((codeExt J Es R e P).filter fun L => L ≤ K ∧ φ (L, K)).card := by
  classical
  have h1 : (codeFlagExt J Es R e d P).filter φ
      = ((codeExt J Es R e P) ×ˢ (codeExt J Es R d P)).filter fun pr => pr.1 ≤ pr.2 ∧ φ pr := by
    unfold codeFlagExt
    ext pr
    simp only [Finset.mem_filter]
    tauto
  rw [h1, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.card_filter]

/-- `(A/H)/(B/H) = A/B`, the cancellation that lets the flag count be read as a conditional
probability on `codeFlagExt`. -/
theorem flagRatio_div_cancel {H : ℝ} (hH : H ≠ 0) (A B : ℝ) : (A / H) / (B / H) = A / B := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · field_simp

/-- The conditional probability on the flag set, written in the form
`flagAgreement_le_four_of_avg` uses: a ratio of `H`-scaled fiber counts over the upper
space. -/
theorem condProb_codeFlagExt_eq {t e d R H : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hH : 0 < H)
    (C Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (codeFlagExt J Es R e d P) C Ev
      = (∑ K ∈ codeExt J Es R d P,
            (((codeExt J Es R e P).filter fun L => L ≤ K ∧ (C (L, K) ∧ Ev (L, K))).card : ℝ)
              / (H : ℝ))
        / (∑ K ∈ codeExt J Es R d P,
            (((codeExt J Es R e P).filter fun L => L ≤ K ∧ C (L, K)).card : ℝ) / (H : ℝ)) := by
  classical
  have hHR : (H : ℝ) ≠ 0 := by positivity
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, ← Finset.sum_div, ← Finset.sum_div,
    flagRatio_div_cancel hHR, ← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  · have hfil : ((codeFlagExt J Es R e d P).filter C).filter Ev
        = (codeFlagExt J Es R e d P).filter fun pr => C pr ∧ Ev pr := by
      ext pr
      simp only [Finset.mem_filter]
      tauto
    rw [hfil, card_codeFlagExt_filter (φ := fun pr => C pr ∧ Ev pr)]
  · rw [card_codeFlagExt_filter (φ := C)]


/-! ### §6.2.5, step 4: conditioning on a compound event through a statistic

Lemma 6.25 conditions on `σ(𝒜_{[q₀]}) = Q` **and** `σ(𝒜_{[ℓ]}) ⊆ W`, while the flag law
`condProb_satAdvice_flag_eq` fixes only the first.  The passage from one to the other is the
elementary identity `P[E | M ∧ C] = P[C ∧ E | M] / P[C | M]`, which needs no property of the
statistic beyond the flag law itself. -/

/-- `P[E | C] · P[C] = P[C ∧ E]`, with Lean's `x/0 = 0` convention throughout. -/
theorem condProb_mul_finsetProb {α : Type*} (S : Finset α) (C E : α → Prop) :
    condProb S C E * finsetProb S C = finsetProb S fun a => C a ∧ E a := by
  classical
  have hfil : (S.filter C).filter E = S.filter fun a => C a ∧ E a := by
    ext a
    simp only [Finset.mem_filter]
    tauto
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, finsetProb_eq_card_div,
    finsetProb_eq_card_div, hfil]
  rcases Nat.eq_zero_or_pos (S.filter C).card with hz | hp
  · have hsub : (S.filter fun a => C a ∧ E a) ⊆ S.filter C := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    have hz' : (S.filter fun a => C a ∧ E a).card = 0 :=
      Nat.le_zero.1 (hz ▸ Finset.card_le_card hsub)
    rw [hz, hz']
    simp
  · have hpR : ((S.filter C).card : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The conditioning transfer.**  If, conditioned on `M`, the statistic `k` is distributed as
the uniform law on `Ext`, then conditioning additionally on `C ∘ k` transfers verbatim:
`P[Ev ∘ k | M ∧ C ∘ k] = P_Ext[Ev | C]`.  The hypothesis `hC` rules out the null conditioning
that Lean's `x/0 = 0` convention would otherwise collapse. -/
theorem condProb_and_of_finsetProb {α β : Type*} (S : Finset α) (M : α → Prop) (k : α → β)
    (Ext : Finset β) (C Ev : β → Prop)
    (h : ∀ S' : β → Prop, condProb S M (fun a => S' (k a)) = finsetProb Ext S')
    (hC : finsetProb Ext C ≠ 0) :
    condProb S (fun a => M a ∧ C (k a)) (fun a => Ev (k a)) = condProb Ext C Ev := by
  classical
  have hsets : (S.filter fun a => M a ∧ C (k a)) = (S.filter M).filter fun a => C (k a) := by
    ext a
    simp only [Finset.mem_filter]
    tauto
  have hEq : condProb S (fun a => M a ∧ C (k a)) (fun a => Ev (k a))
      = condProb (S.filter M) (fun a => C (k a)) (fun a => Ev (k a)) := by
    rw [condProb_eq_finsetProb, condProb_eq_finsetProb, hsets]
  have hpC : finsetProb (S.filter M) (fun a => C (k a)) = finsetProb Ext C := by
    rw [← condProb_eq_finsetProb]
    exact h C
  have hpCE : finsetProb (S.filter M) (fun a => C (k a) ∧ Ev (k a))
      = finsetProb Ext fun b => C b ∧ Ev b := by
    rw [← condProb_eq_finsetProb]
    exact h fun b => C b ∧ Ev b
  have h1 := condProb_mul_finsetProb (S.filter M) (fun a => C (k a)) (fun a => Ev (k a))
  have h2 := condProb_mul_finsetProb Ext C Ev
  rw [hpC, hpCE] at h1
  rw [hEq]
  exact mul_right_cancel₀ hC (h1.trans h2.symm)


/-- A single witness makes a conditional probability positive. -/
theorem condProb_pos {α : Type*} (S : Finset α) (C E : α → Prop) {a : α} (ha : a ∈ S)
    (hC : C a) (hE : E a) : 0 < condProb S C E := by
  classical
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div]
  have h1 : a ∈ S.filter C := Finset.mem_filter.2 ⟨ha, hC⟩
  have h2 : a ∈ (S.filter C).filter E := Finset.mem_filter.2 ⟨h1, hE⟩
  have hd : (0 : ℝ) < ((S.filter C).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨a, h1⟩
  have hn : (0 : ℝ) < (((S.filter C).filter E).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨a, h2⟩
  positivity

/-- A positive conditional probability has a non-null conditioning event. -/
theorem filter_nonempty_of_condProb_pos {α : Type*} {S : Finset α} {C E : α → Prop}
    (h : 0 < condProb S C E) : (S.filter C).Nonempty := by
  classical
  rcases Finset.eq_empty_or_nonempty (S.filter C) with he | hne
  · rw [condProb_eq_finsetProb, he] at h
    simp [finsetProb] at h
  · exact hne

/-- A positive conditional probability exhibits a witness of both events. -/
theorem exists_mem_of_condProb_pos {α : Type*} {S : Finset α} {C E : α → Prop}
    (h : 0 < condProb S C E) : ∃ a, a ∈ S ∧ C a ∧ E a := by
  classical
  rcases Finset.eq_empty_or_nonempty ((S.filter C).filter E) with he | ⟨a, ha⟩
  · rw [condProb_eq_finsetProb, finsetProb_eq_card_div, he] at h
    simp at h
  · have h1 := Finset.mem_filter.1 ha
    have h2 := Finset.mem_filter.1 h1.1
    exact ⟨a, h2.1, h2.2, h1.2⟩

/-- A non-null conditioning event makes `finsetProb` nonzero. -/
theorem finsetProb_ne_zero {α : Type*} {S : Finset α} {C : α → Prop}
    (h : (S.filter C).Nonempty) : finsetProb S C ≠ 0 := by
  classical
  rw [finsetProb_eq_card_div]
  have h1 : (0 : ℝ) < ((S.filter C).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 h
  have h2 : (0 : ℝ) < (S.card : ℝ) := by
    have : (S.filter C).card ≤ S.card := Finset.card_filter_le _ _
    have : 0 < S.card := lt_of_lt_of_le (Finset.card_pos.2 h) this
    exact_mod_cast this
  positivity


/-- Rewriting the conditioning event or the event of a `condProb`.  `condProb`'s `Finset.filter`
instances live inside its definition, so this is a plain `rw` and never meets the
`Classical.propDecidable` mismatch that a card-level restatement would. -/
theorem condProb_congr_fun {α : Type*} (S : Finset α) {C C' E E' : α → Prop} (hC : C = C')
    (hE : E = E') : condProb S C E = condProb S C' E' := by rw [hC, hE]

/-! ### §6.2.5, step 5: the two agreement events as predicates on a flag -/

/-- **Restricted agreement** (Definition 6.49's predicate, on a flag `(L, L')`): the table entry
at the upper space restricts on `L` to `f|_L`.  This is the event of Lemma 6.25's hypothesis. -/
def flagAgree {t : ℕ} (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2)
    (pr : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  ∃ h₁ : pr.1 ≤ pr.2, ∃ h₂ : pr.1 ≤ W,
    (F pr.2).map (restrictFunctional h₁) = some (restrictFunctional h₂ f)

/-- **Full agreement on a single space** (Definition 6.52's predicate): the table entry at `K`
is `g|_K`.  This is the `full` of the flag lemma, and the event of Lemma 6.25's conclusion. -/
def spaceAgree {t : ℕ} (W' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (F : PacketTable t ι) (g : W' →ₗ[ZMod 2] ZMod 2)
    (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  ∃ h : K ≤ W', F K = some (restrictFunctional h g)

/-- `spaceAgree` at the upper coordinate of a flag. -/
def upperAgree {t : ℕ} (W' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (F : PacketTable t ι) (g : W' →ₗ[ZMod 2] ZMod 2)
    (pr : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  spaceAgree W' F g pr.2

/-! ### §6.2.5, step 6: the counts required by `flagAgreement_le_four_of_avg` -/

/-- **`hflag_card` at Lemma 6.25's data.**  Every upper space `K ∈ C_J(e+1)` above `Q` carries
exactly `H = 2^{e+1-q₀} - 1` level-`e` codes `L` with `Q ≤ L ≤ K`, so the `flags` of
`flagAgreement_le_four_of_avg` have constant cardinality. -/
theorem card_flags_of_mem_codeExt {t e q₀ R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hq₀ : q₀ ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQ : CodeAt J Es R q₀ Q)
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hK : K ∈ codeExt J Es R (e + 1) Q) :
    ((codeExt J Es R e Q).filter fun L => L ≤ K).card = 2 ^ (e + 1 - q₀) - 1 :=
  card_codeFlags hJ hq₀ hs hdvd hQ (mem_codeExt.1 hK).1 (mem_codeExt.1 hK).2

open Grassmann Grassmann in
/-- The index type `Y` of `flagAgreement_le_four_of_avg` at Lemma 6.25's data: the
one-dimensional extensions of `W` inside `𝒱(ℰ')`. -/
abbrev oneDimExtIndex {t : ℕ} (Es : Fin t → Finset ι)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Type _ :=
  {Y : GrVertex (Module.finrank (ZMod 2) W + 1) (F2Vec (Fin t × ι × ι)) //
    Y ∈ zoom (Module.finrank (ZMod 2) W + 1) W (packetSpace Es)}

open UniqueGames.DKKMS in
/-- **`hcard`'s left-hand side at Lemma 6.25's data**: there are `2^w - 1` one-dimensional
extensions of a codimension-`w` subspace `W` of `𝒱(ℰ')`. -/
theorem card_oneDimExtIndex {t w : ℕ} {Es : Fin t → Finset ι}
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es)) :
    Fintype.card (oneDimExtIndex Es W) = 2 ^ w - 1 := by
  rw [Fintype.card_coe]
  exact card_oneDimExtensions hW rfl rfl hcodim

open UniqueGames.DKKMS in
/-- **`hcard` at Lemma 6.25's data**: `2·|Y| ≤ H`, from `ℓ > 2q₀ + 2w`.  This is the only place
the hypothesis `hℓ` of Lemma 6.25 is used. -/
theorem two_mul_card_oneDimExtIndex_le {t e q₀ w : ℕ} {Es : Fin t → Finset ι}
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (hℓ : 2 * q₀ + 2 * w < e) :
    2 * (Fintype.card (oneDimExtIndex Es W) : ℝ) ≤ ((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ) := by
  have hnat : 2 * Fintype.card (oneDimExtIndex Es W) ≤ 2 ^ (e + 1 - q₀) - 1 := by
    rw [card_oneDimExtIndex hW hcodim]
    exact two_mul_pow_sub_one_le_flagCount hℓ
  exact_mod_cast hnat



/-! ### §6.2.5, step 7: when does `L'` leave `W` by exactly one dimension?

`flagAgreement_le_four_of_avg`'s `ext` must name the one-dimensional extension `W + L'` **only
when `W + L'` really is one-dimensional over `W`** — `L' ⊄ W` is not enough, since `dim L' = e+1`
allows `dim(W + L') - dim W` to be as large as `e+1`.  The two dimension counts below are what
decide the case split: `hN_none` is the `L' ⊄ W` case in which no hyperplane of `L'` lies in `W`
at all, and `hext_one`'s witness is `L' ⊓ W`. -/

omit [DecidableEq ι] in
/-- If some `e`-dimensional `L ≤ W` sits inside the `(e+1)`-dimensional `K`, then `K` leaves `W`
by at most one dimension.  Contrapositively: when `W + K` is more than one-dimensional over `W`,
**no** hyperplane of `K` lies in `W`, which is `hN_none`. -/
theorem finrank_sup_le_of_flag_le {t e : ℕ}
    {L W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hLW : L ≤ W) (hLK : L ≤ K)
    (hL : Module.finrank (ZMod 2) L = e) (hK : Module.finrank (ZMod 2) K = e + 1) :
    Module.finrank (ZMod 2) ↥(W ⊔ K) ≤ Module.finrank (ZMod 2) W + 1 := by
  have hsum : Module.finrank (ZMod 2) ↥(W ⊔ K) + Module.finrank (ZMod 2) ↥(W ⊓ K)
      = Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) K :=
    Submodule.finrank_sup_add_finrank_inf_eq W K
  have hle : Module.finrank (ZMod 2) L ≤ Module.finrank (ZMod 2) ↥(W ⊓ K) :=
    Submodule.finrank_mono (le_inf hLW hLK)
  omega

omit [DecidableEq ι] in
/-- When `W + K` **is** one-dimensional over `W`, the hyperplane `K ⊓ W` of `K` lies in `W`:
this is the witness of `hext_one`. -/
theorem finrank_inf_of_finrank_sup {t e : ℕ}
    {W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : Module.finrank (ZMod 2) K = e + 1)
    (hsup : Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1) :
    Module.finrank (ZMod 2) ↥(K ⊓ W) = e := by
  have hsum : Module.finrank (ZMod 2) ↥(W ⊔ K) + Module.finrank (ZMod 2) ↥(W ⊓ K)
      = Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) K :=
    Submodule.finrank_sup_add_finrank_inf_eq W K
  have hcomm : (K ⊓ W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = W ⊓ K := inf_comm K W
  rw [hcomm]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- `K ≤ W` is exactly the degenerate case of the previous count: `W + K = W`, so the sup has
dimension `dim W`, not `dim W + 1`. It is the step behind `hinW_ext` below. -/
theorem finrank_sup_ne_of_le {t : ℕ}
    {W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (h : K ≤ W) :
    Module.finrank (ZMod 2) ↥(W ⊔ K) ≠ Module.finrank (ZMod 2) W + 1 := by
  rw [sup_eq_left.2 h]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- Conversely, `W + K` of dimension `dim W + 1` forces `K ⊄ W`, which is what
`Hardness.FourToOne.flag_eq_inf_of_not_le` needs in `hN_ext`. -/
theorem not_le_of_finrank_sup {t : ℕ}
    {W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hsup : Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1) : ¬ K ≤ W :=
  fun h => finrank_sup_ne_of_le h hsup


open UniqueGames.DKKMS in
/-- **The `ext` of the flag lemma at Lemma 6.25's data**: the one-dimensional extension
`W + K` of `W`, when `W + K` really *is* one dimension above `W`, and `none` otherwise.

The dimension test is essential and is not `K ⊄ W`: with `dim K = e+1`, `W + K` can be up to
`e+1` dimensions above `W`, and `card_flags_le_W_eq_zero` is exactly the case this leaves
out. -/
noncomputable def extOf {t : ℕ} (Es : Fin t → Finset ι)
    (W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Option (oneDimExtIndex Es W) :=
  if h : W ≤ packetSpace Es ∧ K ≤ packetSpace Es ∧
      Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1 then
    some ⟨⟨W ⊔ K, h.2.2⟩, mem_zoom.2 ⟨le_sup_left, sup_le h.1 h.2.1⟩⟩
  else none

/-- **`hinW_ext`**: an upper space inside `W` names no one-dimensional extension. -/
theorem extOf_eq_none_of_le {t : ℕ} {Es : Fin t → Finset ι}
    {W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hKW : K ≤ W) :
    extOf Es W K = none :=
  dif_neg fun h => finrank_sup_ne_of_le hKW h.2.2

/-- Reading the dimension test back off `ext K = some y`. -/
theorem finrank_sup_of_extOf {t : ℕ} {Es : Fin t → Finset ι}
    {W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {y : oneDimExtIndex Es W}
    (h : extOf Es W K = some y) :
    Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1 := by
  by_cases hc : W ≤ packetSpace Es ∧ K ≤ packetSpace Es ∧
      Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1
  · exact hc.2.2
  · rw [extOf, dif_neg hc] at h
    exact absurd h (by simp)

/-- Reading the dimension test back off `ext K = none`, given that both spaces are inside
`𝒱(ℰ')`. -/
theorem finrank_sup_ne_of_extOf_eq_none {t : ℕ} {Es : Fin t → Finset ι}
    {W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hK : K ≤ packetSpace Es) (h : extOf Es W K = none) :
    Module.finrank (ZMod 2) ↥(W ⊔ K) ≠ Module.finrank (ZMod 2) W + 1 := by
  intro hrank
  rw [extOf, dif_pos ⟨hW, hK, hrank⟩] at h
  exact absurd h (by simp)

/-- Nested `Finset.filter` cards, as a single filter.  (`Finset.filter_filter` hands back
`instDecidableAnd` and breaks the next `rw`; going through `Finset.mem_filter` does not.) -/
theorem card_filter_filter_eq {α : Type*} (S : Finset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred fun a => p a ∧ q a] :
    ((S.filter p).filter q).card = (S.filter fun a => p a ∧ q a).card := by
  congr 1
  ext a
  simp only [Finset.mem_filter]
  tauto

/-! ### §6.2.5, step 8: the six counting hypotheses of the flag lemma

Each is stated for a fixed upper space `K ∈ C_J(e+1)` above `Q`, with `flags K` the level-`e`
codes between `Q` and `K`; the instantiation of `flagAgreement_le_four_of_avg` applies them at
`K = s.1`. -/

/-- Agreement of the table entry at `K` with `f` on the prefix `Q`: the `agQ` of the flag
lemma. -/
def prefixAgree {t : ℕ} {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W)
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2)
    (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  ∃ h : Q ≤ K, ∃ φ : K →ₗ[ZMod 2] ZMod 2, F K = some φ ∧
    restrictFunctional h φ = restrictFunctional hQW f

/-- **`hinW_sub`**: when `K ⊆ W`, every flag below `K` lies in `W`. -/
theorem flags_le_of_le {t e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {Q W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hKW : K ≤ W)
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hL : L ∈ (codeExt J Es R e Q).filter fun L => L ≤ K) : L ≤ W :=
  le_trans (Finset.mem_filter.1 hL).2 hKW

/-- **`hext_one`**: when `W + K` is one-dimensional over `W`, the hyperplane `K ⊓ W` of `K` is a
level-`e` code above `Q` inside `W`, so at least one flag below `K` lies in `W`. -/
theorem one_le_card_flags_le_W {t e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W)
    (hK : K ∈ codeExt J Es R (e + 1) Q)
    (hsup : Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1) :
    1 ≤ (((codeExt J Es R e Q).filter fun L => L ≤ K).filter fun L => L ≤ W).card := by
  classical
  have hKcode := (mem_codeExt.1 hK).1
  have hQK := (mem_codeExt.1 hK).2
  have hKrank : Module.finrank (ZMod 2) K = e + 1 :=
    CodeAt.finrank_eq hJ hs (Nat.succ_pos e) hKcode
  have hinf : Module.finrank (ZMod 2) ↥(K ⊓ W) = e := finrank_inf_of_finrank_sup hKrank hsup
  have hcode : CodeAt J Es R e (K ⊓ W) :=
    code_restrict (Nat.le_succ e) hdvd hJ (Nat.succ_pos e) hs hKcode inf_le_left hinf
  have hmem : (K ⊓ W) ∈ ((codeExt J Es R e Q).filter fun L => L ≤ K).filter fun L => L ≤ W := by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_codeExt.2 ⟨hcode, le_inf hQK hQW⟩,
      inf_le_left⟩, inf_le_right⟩
  exact Finset.card_pos.2 ⟨_, hmem⟩

/-- **`hN_none`**: if `W + K` is more than one dimension above `W`, then *no* flag below `K` lies
in `W` — this is the case `ext K = none` with `K ⊄ W`.  (Note `q₀` enters only through the level
of `Q`.) -/
theorem card_flags_le_W_eq_zero {t e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hKW : ¬ K ≤ W)
    (hsup : Module.finrank (ZMod 2) ↥(W ⊔ K) ≠ Module.finrank (ZMod 2) W + 1)
    (hK : K ∈ codeExt J Es R (e + 1) Q) :
    (((codeExt J Es R e Q).filter fun L => L ≤ K).filter fun L => L ≤ W).card = 0 := by
  classical
  have hse : 0 < satMult R e := by
    rw [satMult_of_le (Nat.le_succ e) hdvd]
    positivity
  have hKrank : Module.finrank (ZMod 2) K = e + 1 :=
    CodeAt.finrank_eq hJ hs (Nat.succ_pos e) (mem_codeExt.1 hK).1
  -- `¬ K ≤ W` makes `W` a *proper* subspace of `W + K`
  have hlt : W < W ⊔ K := lt_of_le_of_ne le_sup_left fun hEq => hKW (hEq ▸ le_sup_right)
  have hgt : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) ↥(W ⊔ K) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro L hL
  rw [Finset.mem_filter, Finset.mem_filter] at hL
  have hLrank : Module.finrank (ZMod 2) L = e :=
    CodeAt.finrank_eq' hJ hse (mem_codeExt.1 hL.1.1).1
  exact hsup (le_antisymm (finrank_sup_le_of_flag_le hL.2 hL.1.2 hLrank hKrank) hgt)


/-- **`hN_ext`**: when `W + K` is one dimension above `W`, the only flag below `K` that lies in
`W` is `K ⊓ W` (`Hardness.FourToOne.flag_eq_inf_of_not_le`), so the agreement count is at most `1`,
and is `0` unless `F[K]` already agrees with `f` on `K ⊓ W`. -/
theorem card_flags_agree_ext_le {t e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2)
    (hK : K ∈ codeExt J Es R (e + 1) Q)
    (hsup : Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1) :
    (((codeExt J Es R e Q).filter fun L => L ≤ K).filter
        fun L => L ≤ W ∧ flagAgree W F f (L, K)).card
      ≤ if flagAgree W F f (K ⊓ W, K) then 1 else 0 := by
  classical
  have hse : 0 < satMult R e := by
    rw [satMult_of_le (Nat.le_succ e) hdvd]
    positivity
  have hKrank : Module.finrank (ZMod 2) K = e + 1 :=
    CodeAt.finrank_eq hJ hs (Nat.succ_pos e) (mem_codeExt.1 hK).1
  have hnotle : ¬ K ≤ W := not_le_of_finrank_sup hsup
  have hforall : ∀ L ∈ ((codeExt J Es R e Q).filter fun L => L ≤ K).filter
      (fun L => L ≤ W ∧ flagAgree W F f (L, K)), L = K ⊓ W := by
    intro L hL
    have hL' := Finset.mem_filter.1 hL
    have hL'' := Finset.mem_filter.1 hL'.1
    have hLrank : Module.finrank (ZMod 2) L = e :=
      CodeAt.finrank_eq' hJ hse (mem_codeExt.1 hL''.1).1
    have hLF : Module.finrank Boolean.F2 L = e := hLrank
    have hKF : Module.finrank Boolean.F2 K = e + 1 := hKrank
    exact FourToOne.flag_eq_inf_of_not_le hL''.2 hL'.2.1 hnotle (by rw [hLF, hKF])
  by_cases hag : flagAgree W F f (K ⊓ W, K)
  · rw [if_pos hag]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [hforall a ha, hforall b hb]
  · rw [if_neg hag, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro L hL
    exact hag (hforall L hL ▸ (Finset.mem_filter.1 hL).2.2)


/-- **`hN_inW_notfull`**: for an upper space `K ⊆ W` whose table entry is *not* `f|_K`, the flags
below `K` on which `F[K]` does agree with `f` number at most one, and none at all unless `F[K]`
agrees with `f` on `Q`.

The functional `ψ = F[K] − f|_K` is nonzero on `K`, a flag `L` in the count is contained in
`ker ψ`, and `Hardness.FourToOne.flag_eq_inf_ker` then pins `L = K ⊓ ker ψ̃` for an ambient
extension `ψ̃` of `ψ` (`LinearMap.exists_extend`). `Q ≤ L ≤ ker ψ̃` is what forces `prefixAgree`. -/
theorem card_flags_agree_inW_le {t e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q W K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W)
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2)
    (hK : K ∈ codeExt J Es R (e + 1) Q) (hKW : K ≤ W)
    (hnotfull : ¬ spaceAgree W F f K) :
    (((codeExt J Es R e Q).filter fun L => L ≤ K).filter
        fun L => L ≤ W ∧ flagAgree W F f (L, K)).card
      ≤ if prefixAgree hQW F f K then 1 else 0 := by
  classical
  set Fil := ((codeExt J Es R e Q).filter fun L => L ≤ K).filter
    (fun L => L ≤ W ∧ flagAgree W F f (L, K)) with hFil
  have hse : 0 < satMult R e := by
    rw [satMult_of_le (Nat.le_succ e) hdvd]
    positivity
  have hQK : Q ≤ K := (mem_codeExt.1 hK).2
  have hKrank : Module.finrank (ZMod 2) K = e + 1 :=
    CodeAt.finrank_eq hJ hs (Nat.succ_pos e) (mem_codeExt.1 hK).1
  rcases Finset.eq_empty_or_nonempty Fil with hemp | ⟨L₀, hL₀⟩
  · rw [hemp]
    simp
  -- the table entry at `K` is not `nil`
  obtain ⟨h₁₀, h₂₀, hag₀⟩ := (Finset.mem_filter.1 hL₀).2.2
  obtain ⟨φ, hφ⟩ : ∃ φ : K →ₗ[ZMod 2] ZMod 2, F K = some φ := by
    cases hFK : F K with
    | none => rw [hFK] at hag₀; simp at hag₀
    | some φ => exact ⟨φ, rfl⟩
  have hφne : φ ≠ restrictFunctional hKW f := fun hEq =>
    hnotfull ⟨hKW, by rw [hφ, hEq]⟩
  have hψne : φ - restrictFunctional hKW f ≠ 0 := sub_ne_zero.2 hφne
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (φ - restrictFunctional hKW f)
  have hgval : ∀ y : K, g (y : F2Vec (Fin t × ι × ι))
      = (φ - restrictFunctional hKW f) y := fun y => by
    rw [← hg]; rfl
  have hnotker : ¬ K ≤ LinearMap.ker g := by
    intro hle
    refine hψne (LinearMap.ext fun y => ?_)
    have hz : g (y : F2Vec (Fin t × ι × ι)) = 0 := hle y.2
    rw [hgval y] at hz
    simpa using hz
  -- every flag in the count lies in the kernel
  have hLker : ∀ L ∈ Fil, L ≤ LinearMap.ker g := by
    intro L hL y hy
    obtain ⟨h₁, h₂, hag⟩ := (Finset.mem_filter.1 hL).2.2
    rw [hφ, Option.map_some] at hag
    have hag' : restrictFunctional h₁ φ = restrictFunctional h₂ f := Option.some_injective _ hag
    have hval := LinearMap.congr_fun hag' (⟨y, hy⟩ : L)
    have hyK : y ∈ K := h₁ hy
    rw [LinearMap.mem_ker, hgval ⟨y, hyK⟩]
    have hφy : φ ⟨y, hyK⟩ = f ⟨y, hKW hyK⟩ := hval
    simp only [LinearMap.sub_apply, restrictFunctional, LinearMap.comp_apply]
    rw [hφy]
    exact sub_eq_zero.2 (congrArg f (Subtype.ext rfl))
  -- so they are all `K ⊓ ker g`
  have hsub : ∀ L ∈ Fil, L = K ⊓ LinearMap.ker g := by
    intro L hL
    have hL1 := Finset.mem_filter.1 (Finset.mem_filter.1 hL).1
    have hLrank : Module.finrank (ZMod 2) L = e :=
      CodeAt.finrank_eq' hJ hse (mem_codeExt.1 hL1.1).1
    have hLF : Module.finrank Boolean.F2 L = e := hLrank
    have hKF : Module.finrank Boolean.F2 K = e + 1 := hKrank
    exact FourToOne.flag_eq_inf_ker g hL1.2 (hLker L hL) hnotker (by rw [hLF, hKF])
  by_cases hag : prefixAgree hQW F f K
  · rw [if_pos hag]
    exact Finset.card_le_one.2 fun a ha b hb => by rw [hsub a ha, hsub b hb]
  · refine absurd ?_ hag
    refine ⟨hQK, φ, hφ, LinearMap.ext fun z => ?_⟩
    have hQL₀ : Q ≤ L₀ := (mem_codeExt.1 (Finset.mem_filter.1
      (Finset.mem_filter.1 hL₀).1).1).2
    have hzker : (z : F2Vec (Fin t × ι × ι)) ∈ LinearMap.ker g := hLker L₀ hL₀ (hQL₀ z.2)
    have hz0 : (φ - restrictFunctional hKW f) ⟨(z : F2Vec (Fin t × ι × ι)), hQK z.2⟩ = 0 := by
      rw [← hgval ⟨(z : F2Vec (Fin t × ι × ι)), hQK z.2⟩]
      exact hzker
    simp only [LinearMap.sub_apply, restrictFunctional, LinearMap.comp_apply, sub_eq_zero] at hz0
    exact hz0


/-! ### §6.2.5, step 9: the masses of the flag count

`flagAgreement_le_four_of_avg` sums a weight `ρ` over the upper spaces; at Lemma 6.25's data the
upper spaces are `codeExt J Es R (e+1) Q` and `ρ ≡ 1`, so each mass is a plain count. -/

/-- `p₀`: the number of upper spaces inside `W`. -/
def flagP0 {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R e : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : ℝ :=
  ∑ s : {K // K ∈ codeExt J Es R (e + 1) Q}, if s.1 ≤ W then (1 : ℝ) else 0

/-- `a₀`: the number of upper spaces inside `W` at which `F` agrees fully with `f`. -/
def flagA0 {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R e : ℕ)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) : ℝ :=
  ∑ s : {K // K ∈ codeExt J Es R (e + 1) Q},
    if s.1 ≤ W ∧ spaceAgree W F f s.1 then (1 : ℝ) else 0

/-- `a₁`: the upper spaces inside `W` at which `F` agrees with `f` on `Q` but not fully. This is
the term the paper's proof absorbs into `2a₀` (`ERRATA.md` E120); `havg` is what absorbs it
correctly. -/
def flagA1 {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R e : ℕ)
    {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) : ℝ :=
  ∑ s : {K // K ∈ codeExt J Es R (e + 1) Q},
    if s.1 ≤ W ∧ ¬ spaceAgree W F f s.1 ∧ prefixAgree hQW F f s.1 then (1 : ℝ) else 0

/-- `p Y`: the upper spaces that leave `W` into the one-dimensional extension `Y`. -/
def flagPY {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R e : ℕ)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (y : oneDimExtIndex Es W) : ℝ :=
  ∑ s : {K // K ∈ codeExt J Es R (e + 1) Q}, if extOf Es W s.1 = some y then (1 : ℝ) else 0

/-- `a Y`: those of them at which `F` agrees with `f` on the hyperplane `K ⊓ W`. -/
def flagAY {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R e : ℕ)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) (y : oneDimExtIndex Es W) : ℝ :=
  ∑ s : {K // K ∈ codeExt J Es R (e + 1) Q},
    if extOf Es W s.1 = some y ∧ flagAgree W F f (s.1 ⊓ W, s.1) then (1 : ℝ) else 0

/-- **The flag count over a condition on the upper space.**  Every upper space carries the same
number `H = 2^{e+1-q₀} - 1` of flags, so a flag count whose predicate factors through the upper
coordinate is `H` times the corresponding count of upper spaces.

The predicate is taken twice — once on pairs (`χ'`, with its own `Decidable` instance, so that
`rw` can unify at a call site) and once on spaces (`χ`) — because a lemma stated with
`fun pr => χ pr.2` exposes the instance `fun pr => inst pr.2`, which is not a Miller pattern and
never unifies. -/
theorem card_codeFlagExt_snd {t e q₀ R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hq₀ : q₀ ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQ : CodeAt J Es R q₀ Q)
    (χ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) [DecidablePred χ]
    (χ' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) [DecidablePred χ']
    (hχ : ∀ pr, χ' pr ↔ χ pr.2) :
    ((codeFlagExt J Es R e (e + 1) Q).filter χ').card
      = (2 ^ (e + 1 - q₀) - 1) * ((codeExt J Es R (e + 1) Q).filter χ).card := by
  classical
  rw [card_codeFlagExt_filter (φ := χ'), Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  by_cases hc : χ K
  · rw [if_pos hc, mul_one,
      card_filter_congr _ (fun L => L ≤ K ∧ χ' (L, K)) (fun L => L ≤ K)
        (fun L => ⟨fun h => h.1, fun h => ⟨h, (hχ (L, K)).2 hc⟩⟩)]
    exact card_flags_of_mem_codeExt hJ hq₀ hs hdvd hQ hK
  · rw [if_neg hc, mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun L hL => hc ((hχ (L, K)).1 (Finset.mem_filter.1 hL).2.2)

/-- **Marginalising the flag law onto the upper space.**  A conditional probability on
`codeFlagExt` whose conditioning *and* event factor through the upper coordinate is the
corresponding probability on `C_J(e+1)`; the flag count cancels. -/
theorem condProb_codeFlagExt_snd {t e q₀ R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hq₀ : q₀ ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQ : CodeAt J Es R q₀ Q)
    (φ ψ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => φ pr.2) (fun pr => ψ pr.2)
      = (((codeExt J Es R (e + 1) Q).filter fun K => φ K ∧ ψ K).card : ℝ)
        / (((codeExt J Es R (e + 1) Q).filter φ).card : ℝ) := by
  classical
  have hHpos : 0 < 2 ^ (e + 1 - q₀) - 1 := by
    have h1 : 1 ≤ e + 1 - q₀ := by omega
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (e + 1 - q₀) := Nat.pow_le_pow_right (by norm_num) h1
    simp only [pow_one] at h2
    omega
  have hfil : ((codeFlagExt J Es R e (e + 1) Q).filter fun pr => φ pr.2).filter
        (fun pr => ψ pr.2)
      = (codeFlagExt J Es R e (e + 1) Q).filter fun pr => φ pr.2 ∧ ψ pr.2 := by
    ext pr
    simp only [Finset.mem_filter]
    tauto
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, hfil,
    card_codeFlagExt_snd hJ hq₀ hs hdvd hQ (fun K => φ K ∧ ψ K) _ (fun pr => Iff.rfl),
    card_codeFlagExt_snd hJ hq₀ hs hdvd hQ φ _ (fun pr => Iff.rfl),
    Nat.cast_mul, Nat.cast_mul]
  refine mul_div_mul_left _ _ ?_
  have : (0 : ℝ) < ((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ) := by exact_mod_cast hHpos
  exact ne_of_gt this

/-- `p₀` is the number of upper spaces inside `W`. -/
theorem flagP0_eq_card {t e R : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    flagP0 J Es R e Q W = (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W).card : ℝ) := by
  classical
  rw [flagP0, Finset.univ_eq_attach,
    Finset.sum_attach (codeExt J Es R (e + 1) Q) (fun K => if K ≤ W then (1 : ℝ) else 0),
    Finset.sum_boole]

/-- `a₀` is the number of upper spaces inside `W` at which `F` agrees fully with `f`. -/
theorem flagA0_eq_card {t e R : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) :
    flagA0 J Es R e Q W F f
      = (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ spaceAgree W F f K).card : ℝ) := by
  classical
  rw [flagA0, Finset.univ_eq_attach,
    Finset.sum_attach (codeExt J Es R (e + 1) Q)
      (fun K => if K ≤ W ∧ spaceAgree W F f K then (1 : ℝ) else 0),
    Finset.sum_boole]

/-- **The maximum defining `η` is attained.**  Among the extensions `(W', g)` of `(W, f)` —
`W ≤ W' ≤ 𝒱(ℰ')`, `g` any functional on `W'` — the full-agreement probability conditioned on
`σ(𝒜) ⊆ W'` attains its maximum.

The maximum is taken over a `Finset` of pairs `(W', g)` with `g` a functional on the **ambient**
space: every functional on `W'` extends (`LinearMap.exists_extend`), so nothing is lost, and the
index type stays non-dependent — a `Σ W', (W')^*` index would force `HEq` bookkeeping. -/
theorem exists_eta_max {t e R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2) :
    ∃ (W' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (_ : W ≤ W')
      (g : W' →ₗ[ZMod 2] ZMod 2), W' ≤ packetSpace Es ∧
      ∀ (W'' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
        (g'' : W'' →ₗ[ZMod 2] ZMod 2), W ≤ W'' → W'' ≤ packetSpace Es →
        condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W'') (upperAgree W'' F g'')
          ≤ condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W')
              (upperAgree W' F g) := by
  classical
  have : Fintype (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := Fintype.ofFinite _
  have : Fintype (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  set Cand : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)) :=
    Finset.univ.filter (fun c => W ≤ c.1 ∧ c.1 ≤ packetSpace Es) with hCand
  set val : (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)) → ℝ :=
    (fun c => condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ c.1)
      (upperAgree c.1 F (c.2.domRestrict c.1))) with hval
  obtain ⟨ftilde, -⟩ := LinearMap.exists_extend f
  have hmemW : ((W, ftilde) : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)) ∈ Cand :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hW⟩
  have hne : (Cand.image val).Nonempty := ⟨val (W, ftilde), Finset.mem_image_of_mem _ hmemW⟩
  obtain ⟨c₀, hc₀mem, hc₀⟩ := Finset.mem_image.1 ((Cand.image val).max'_mem hne)
  refine ⟨c₀.1, (Finset.mem_filter.1 hc₀mem).2.1, c₀.2.domRestrict c₀.1,
    (Finset.mem_filter.1 hc₀mem).2.2, ?_⟩
  intro W'' g'' hWW'' hW''
  obtain ⟨gt, hgt⟩ := LinearMap.exists_extend g''
  have hmem : ((W'', gt) : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
      (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)) ∈ Cand :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hWW'', hW''⟩
  have h1 : gt.domRestrict W'' = g'' := hgt
  rw [← h1]
  show val (W'', gt) ≤ val c₀
  rw [hc₀]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)

/-- **`hEta0`**: `η ≥ a₀/p₀`, because `(W, f)` is itself one of the candidates. -/
theorem flagEta_hEta0 {t e q₀ R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hq₀ : q₀ ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hQ : CodeAt J Es R q₀ Q) (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2) {η : ℝ}
    (hmax : ∀ (W'' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      (g'' : W'' →ₗ[ZMod 2] ZMod 2), W ≤ W'' → W'' ≤ packetSpace Es →
      condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W'') (upperAgree W'' F g'')
        ≤ η) :
    flagA0 J Es R e Q W F f ≤ η * flagP0 J Es R e Q W := by
  classical
  have hm := condProb_codeFlagExt_snd hJ hq₀ hs hdvd hQ (fun K => K ≤ W) (spaceAgree W F f)
  have hratio : (((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F f K).card : ℝ)
      / (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W).card : ℝ) ≤ η := by
    rw [← hm]
    exact hmax W f le_rfl hW
  rw [flagA0_eq_card, flagP0_eq_card]
  rcases Nat.eq_zero_or_pos (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W).card)
    with hB | hB
  · have hsub : ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ spaceAgree W F f K)
        ⊆ ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W) := by
      intro K hK
      rw [Finset.mem_filter] at hK ⊢
      exact ⟨hK.1, hK.2.1⟩
    have hA : ((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F f K).card = 0 :=
      Nat.le_zero.1 (hB ▸ Finset.card_le_card hsub)
    rw [hA, hB]
    simp
  · have hBR : (0 : ℝ) < (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W).card : ℝ) := by
      exact_mod_cast hB
    rw [div_le_iff₀ hBR] at hratio
    linarith

namespace FlagEta

/-! ### The card forms of the remaining three masses, and the linear algebra `hEtaY`/`havg` need

These helpers are collected in the namespace `Hardness.FourToOne.Inner.FlagEta` rather than in
`Hardness.FourToOne.Inner` itself, because their names are generic enough to clash with
declarations of sibling modules. -/

/-- `a₁` is the number of upper spaces inside `W` at which `F` agrees with `f` on `Q` but not
fully. -/
theorem flagA1_eq_card {t e R : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) :
    flagA1 J Es R e hQW F f
      = (((codeExt J Es R (e + 1) Q).filter
          fun K => K ≤ W ∧ ¬ spaceAgree W F f K ∧ prefixAgree hQW F f K).card : ℝ) := by
  classical
  rw [flagA1, Finset.univ_eq_attach,
    Finset.sum_attach (codeExt J Es R (e + 1) Q)
      (fun K => if K ≤ W ∧ ¬ spaceAgree W F f K ∧ prefixAgree hQW F f K then (1 : ℝ) else 0),
    Finset.sum_boole]

/-- `p_Y` is the number of upper spaces whose one-dimensional extension of `W` is `Y`. -/
theorem flagPY_eq_card {t e R : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (y : oneDimExtIndex Es W) :
    flagPY J Es R e Q W y
      = (((codeExt J Es R (e + 1) Q).filter fun K => extOf Es W K = some y).card : ℝ) := by
  classical
  rw [flagPY, Finset.univ_eq_attach,
    Finset.sum_attach (codeExt J Es R (e + 1) Q)
      (fun K => if extOf Es W K = some y then (1 : ℝ) else 0),
    Finset.sum_boole]

/-- `a_Y` is the number of those at which `F` agrees with `f` on the hyperplane `K ⊓ W`. -/
theorem flagAY_eq_card {t e R : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) (y : oneDimExtIndex Es W) :
    flagAY J Es R e Q W F f y
      = (((codeExt J Es R (e + 1) Q).filter
          fun K => extOf Es W K = some y ∧ flagAgree W F f (K ⊓ W, K)).card : ℝ) := by
  classical
  rw [flagAY, Finset.univ_eq_attach,
    Finset.sum_attach (codeExt J Es R (e + 1) Q)
      (fun K => if extOf Es W K = some y ∧ flagAgree W F f (K ⊓ W, K) then (1 : ℝ) else 0),
    Finset.sum_boole]

/-- **Over `𝔽₂` a functional is determined by its kernel up to `0`.**  If `ψ` vanishes wherever
the functional `h` does, and `h u = 1`, then `ψ = ψ(u) · h`, i.e. `ψ` is `0` or `h`. -/
theorem eq_zero_or_eq_of_vanishing {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (ψ h : M →ₗ[ZMod 2] ZMod 2) {u : M} (hu : h u = 1)
    (hker : ∀ x : M, h x = 0 → ψ x = 0) : ψ = 0 ∨ ψ = h := by
  have key : ∀ x : M, ψ x = h x * ψ u := by
    intro x
    have h0 : h (x - h x • u) = 0 := by
      rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
    have hz := hker _ h0
    rw [map_sub, map_smul, smul_eq_mul] at hz
    exact sub_eq_zero.1 hz
  have hbin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hbin (ψ u) with hc | hc
  · left
    refine LinearMap.ext fun x => ?_
    rw [key x, hc, mul_zero, LinearMap.zero_apply]
  · right
    refine LinearMap.ext fun x => ?_
    rw [key x, hc, mul_one]

/-- **The annihilator count.**  The ambient functionals vanishing on `S` number
`2^{dim V − dim S}`, in the product form that needs no truncated subtraction.

The counted `Finset` is passed as an argument with its membership characterisation rather than
written as a `Finset.filter` in the statement: at a *concrete* ambient space the predicate
`∀ x ∈ S, g x = 0` synthesizes `Fintype.decidableForallFintype`, while in this lemma — where `M`
carries no `Fintype` — it synthesizes `Classical.propDecidable`, and unifying the two filters
sends `whnf` into a multiset comparison that never returns. -/
theorem card_vanishing_mul_pow {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [FiniteDimensional (ZMod 2) M] [Fintype (M →ₗ[ZMod 2] ZMod 2)]
    (S : Submodule (ZMod 2) M) (T : Finset (M →ₗ[ZMod 2] ZMod 2))
    (hT : ∀ g : M →ₗ[ZMod 2] ZMod 2, g ∈ T ↔ ∀ x ∈ S, g x = 0) :
    T.card * 2 ^ Module.finrank (ZMod 2) S = 2 ^ Module.finrank (ZMod 2) M := by
  classical
  have h1 : Nat.card {ψ : M →ₗ[ZMod 2] ZMod 2 // ∀ x ∈ S, ψ x = 0}
      = 2 ^ Module.finrank (ZMod 2) S.dualAnnihilator := by
    rw [show {ψ : M →ₗ[ZMod 2] ZMod 2 // ∀ x ∈ S, ψ x = 0} = {ψ // ψ ∈ S.dualAnnihilator} from by
      simp [Submodule.mem_dualAnnihilator]]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
    simp
  have h2 : T.card = Nat.card {ψ : M →ₗ[ZMod 2] ZMod 2 // ∀ x ∈ S, ψ x = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    rw [hT g, Finset.mem_filter]
    simp
  rw [h2, h1, ← pow_add, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq]

end FlagEta

/-- **`hEtaY`**: `η ≥ (a₀ + a_Y/2)/(p₀ + p_Y)`, by averaging over the two extensions of `f` to a
one-dimensional extension `Y` of `W`. -/
theorem flagEta_hEtaY {t e q₀ R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hq₀ : q₀ ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hQ : CodeAt J Es R q₀ Q) (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2) {η : ℝ}
    (hmax : ∀ (W'' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      (g'' : W'' →ₗ[ZMod 2] ZMod 2), W ≤ W'' → W'' ≤ packetSpace Es →
      condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W'') (upperAgree W'' F g'')
        ≤ η) (y : oneDimExtIndex Es W) :
    flagA0 J Es R e Q W F f + flagAY J Es R e Q W F f y / 2
      ≤ η * (flagP0 J Es R e Q W + flagPY J Es R e Q W y) := by
  -- Write `Yv` for the subspace underlying `y`, so `W ≤ Yv ≤ 𝒱(ℰ')` and `dim Yv = dim W + 1`.
  -- (1) `p₀ + p_Y` counts the upper spaces inside `Yv`;  (2) `f` has exactly two extensions
  -- `g₁, g₂ = g₁ + h` to `Yv`, where `h` cuts `W` out of `Yv`;  (3) an upper space inside `W`
  -- at which `F` agrees fully with `f` is counted by *both* candidates, and an upper space
  -- leaving `W` into `Yv` whose table entry agrees with `f` on `K ⊓ W` is counted by at least
  -- one of them, because `F[K] - g₁|_K` vanishes on `K ⊓ W = ker(h|_K)` and is therefore `0` or
  -- `h|_K` (`FlagEta.eq_zero_or_eq_of_vanishing`).
  classical
  obtain ⟨⟨Yv, hYdim⟩, hYmem⟩ := y
  obtain ⟨hWY, hYP⟩ := Grassmann.mem_zoom.1 hYmem
  have hYdim' : Module.finrank (ZMod 2) Yv = Module.finrank (ZMod 2) W + 1 := hYdim
  set yy : oneDimExtIndex Es W := ⟨⟨Yv, hYdim⟩, hYmem⟩ with hyy
  -- an ambient functional restricting to `f` on `W`
  obtain ⟨ftil, hftil⟩ := LinearMap.exists_extend f
  have hftilW : ∀ (x : F2Vec (Fin t × ι × ι)) (hx : x ∈ W), ftil x = f ⟨x, hx⟩ := fun x hx =>
    LinearMap.congr_fun hftil ⟨x, hx⟩
  -- a vector of `Yv` outside `W`, and an ambient functional cutting `W` out of `Yv`
  obtain ⟨u₀, hu₀Y, hu₀W⟩ : ∃ u ∈ Yv, u ∉ W := by
    by_contra hcon
    push_neg at hcon
    have hmono : Module.finrank (ZMod 2) Yv ≤ Module.finrank (ZMod 2) W :=
      Submodule.finrank_mono (show Yv ≤ W from hcon)
    omega
  obtain ⟨htil, htilu, htilW⟩ := Submodule.exists_le_ker_of_notMem hu₀W
  have htilW' : ∀ x ∈ W, htil x = 0 := fun x hx => LinearMap.mem_ker.1 (htilW hx)
  -- `W` is exactly the kernel of `htil` inside `Yv`
  have hkerW : ∀ x ∈ Yv, htil x = 0 → x ∈ W := by
    have hWX : W ≤ Yv ⊓ LinearMap.ker htil := le_inf hWY htilW
    have hne : (Yv ⊓ LinearMap.ker htil) ≠ Yv := by
      intro hEq
      refine htilu (LinearMap.mem_ker.1 ?_)
      have hmem : u₀ ∈ Yv ⊓ LinearMap.ker htil := by rw [hEq]; exact hu₀Y
      exact (Submodule.mem_inf.1 hmem).2
    have hrank : Module.finrank (ZMod 2) ↥(Yv ⊓ LinearMap.ker htil)
        < Module.finrank (ZMod 2) Yv :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
    have hmono : Module.finrank (ZMod 2) W
        ≤ Module.finrank (ZMod 2) ↥(Yv ⊓ LinearMap.ker htil) := Submodule.finrank_mono hWX
    have hEq : W = Yv ⊓ LinearMap.ker htil := Submodule.eq_of_le_of_finrank_eq hWX (by omega)
    intro x hx hz
    rw [hEq]
    exact Submodule.mem_inf.2 ⟨hx, LinearMap.mem_ker.2 hz⟩
  -- the two extensions of `f` to `Yv`
  set g₁ : Yv →ₗ[ZMod 2] ZMod 2 := ftil.domRestrict Yv with hg₁
  set g₂ : Yv →ₗ[ZMod 2] ZMod 2 := (ftil + htil).domRestrict Yv with hg₂
  have hres₁ : ∀ {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hKW : K ≤ W) (hKY : K ≤ Yv),
      restrictFunctional hKY g₁ = restrictFunctional hKW f := by
    intro K hKW hKY
    exact LinearMap.ext fun z => hftilW (z : F2Vec (Fin t × ι × ι)) (hKW z.2)
  have hres₂ : ∀ {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hKW : K ≤ W) (hKY : K ≤ Yv),
      restrictFunctional hKY g₂ = restrictFunctional hKW f := by
    intro K hKW hKY
    refine LinearMap.ext fun z => ?_
    show ftil (z : F2Vec (Fin t × ι × ι)) + htil (z : F2Vec (Fin t × ι × ι)) = _
    rw [htilW' _ (hKW z.2), add_zero]
    exact hftilW (z : F2Vec (Fin t × ι × ι)) (hKW z.2)
  -- `extOf` names this `y` exactly at the upper spaces inside `Yv` but not inside `W`
  have hext_iff : ∀ {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}, K ≤ packetSpace Es →
      (extOf Es W K = some yy ↔ (K ≤ Yv ∧ ¬ K ≤ W)) := by
    intro K hKP
    constructor
    · intro hK
      have hd := finrank_sup_of_extOf hK
      refine ⟨?_, not_le_of_finrank_sup hd⟩
      rw [extOf, dif_pos ⟨hW, hKP, hd⟩] at hK
      have h2 := Option.some_injective _ hK
      have h3 : W ⊔ K = Yv := congrArg (fun z : oneDimExtIndex Es W =>
        (z.1 : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))) h2
      exact h3 ▸ le_sup_right
    · rintro ⟨hKY, hnle⟩
      have hlt : W < W ⊔ K := lt_of_le_of_ne le_sup_left fun hEq => hnle (hEq ▸ le_sup_right)
      have h1 : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) ↥(W ⊔ K) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have h2 : Module.finrank (ZMod 2) ↥(W ⊔ K) ≤ Module.finrank (ZMod 2) Yv :=
        Submodule.finrank_mono (sup_le hWY hKY)
      rw [hYdim'] at h2
      have hd : Module.finrank (ZMod 2) ↥(W ⊔ K) = Module.finrank (ZMod 2) W + 1 := by omega
      rw [extOf, dif_pos ⟨hW, hKP, hd⟩, hyy]
      exact congrArg some (Subtype.ext (Grassmann.GrVertex.ext
        (Submodule.eq_of_le_of_finrank_eq (sup_le hWY hKY) (by rw [hd, hYdim']))))
  -- lifting full agreement from `(W, f)` to the two candidates
  have hlift : ∀ {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}, K ≤ W → spaceAgree W F f K →
      spaceAgree Yv F g₁ K ∧ spaceAgree Yv F g₂ K := by
    intro K hKW hsa
    obtain ⟨h, hF⟩ := hsa
    exact ⟨⟨hKW.trans hWY, by rw [hF, hres₁ h (hKW.trans hWY)]⟩,
      ⟨hKW.trans hWY, by rw [hF, hres₂ h (hKW.trans hWY)]⟩⟩
  -- the dichotomy at an upper space leaving `W` into `Yv`
  have hdicho : ∀ K ∈ codeExt J Es R (e + 1) Q, extOf Es W K = some yy →
      flagAgree W F f (K ⊓ W, K) →
      (K ≤ Yv ∧ spaceAgree Yv F g₁ K) ∨ (K ≤ Yv ∧ spaceAgree Yv F g₂ K) := by
    intro K hK hext hag
    have hKP : K ≤ packetSpace Es := CodeAt.le_packetSpace (mem_codeExt.1 hK).1
    obtain ⟨hKY, hnle⟩ := (hext_iff hKP).1 hext
    obtain ⟨h₁, h₂, hagg⟩ := hag
    obtain ⟨φ, hφ⟩ : ∃ φ : K →ₗ[ZMod 2] ZMod 2, F K = some φ := by
      cases hFK : F K with
      | none => rw [hFK] at hagg; simp at hagg
      | some φ => exact ⟨φ, rfl⟩
    rw [hφ, Option.map_some] at hagg
    have hagg' : restrictFunctional h₁ φ = restrictFunctional h₂ f := Option.some_injective _ hagg
    set ψ : K →ₗ[ZMod 2] ZMod 2 := φ - restrictFunctional hKY g₁ with hψ
    have hψker : ∀ z : K, htil (z : F2Vec (Fin t × ι × ι)) = 0 → ψ z = 0 := by
      intro z hz
      have hzW : (z : F2Vec (Fin t × ι × ι)) ∈ W := hkerW _ (hKY z.2) hz
      have hzinf : (z : F2Vec (Fin t × ι × ι)) ∈ K ⊓ W := Submodule.mem_inf.2 ⟨z.2, hzW⟩
      have hzz : φ z = f ⟨(z : F2Vec (Fin t × ι × ι)), hzW⟩ :=
        LinearMap.congr_fun hagg' ⟨(z : F2Vec (Fin t × ι × ι)), hzinf⟩
      have hg1z : (restrictFunctional hKY g₁) z = f ⟨(z : F2Vec (Fin t × ι × ι)), hzW⟩ :=
        hftilW _ hzW
      rw [hψ]
      simp only [LinearMap.sub_apply]
      rw [hzz, hg1z, sub_self]
    obtain ⟨v, hvK, hvW⟩ : ∃ v ∈ K, v ∉ W := by
      by_contra hcon
      push_neg at hcon
      exact hnle hcon
    have hv1 : htil v = 1 := by
      have hbin : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact hbin _ fun hz => hvW (hkerW v (hKY hvK) hz)
    rcases FlagEta.eq_zero_or_eq_of_vanishing ψ (htil.domRestrict K)
      (u := (⟨v, hvK⟩ : K)) hv1 (fun z hz => hψker z hz) with hz | hz
    · left
      refine ⟨hKY, hKY, ?_⟩
      rw [hψ] at hz
      rw [hφ, sub_eq_zero.1 hz]
    · right
      refine ⟨hKY, hKY, ?_⟩
      rw [hφ]
      refine congrArg some (LinearMap.ext fun z => ?_)
      have hzz := LinearMap.congr_fun hz z
      rw [hψ] at hzz
      simp only [LinearMap.sub_apply] at hzz
      have hg1z : (restrictFunctional hKY g₁) z = ftil (z : F2Vec (Fin t × ι × ι)) := rfl
      have hg2z : (restrictFunctional hKY g₂) z
          = ftil (z : F2Vec (Fin t × ι × ι)) + htil (z : F2Vec (Fin t × ι × ι)) := rfl
      have hhz : (htil.domRestrict K) z = htil (z : F2Vec (Fin t × ι × ι)) := rfl
      rw [hg1z, hhz] at hzz
      rw [hg2z]
      linear_combination hzz
  -- Step 1: the mass count
  have hP : (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W).card : ℝ)
        + (((codeExt J Es R (e + 1) Q).filter fun K => extOf Es W K = some yy).card : ℝ)
      = (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv).card : ℝ) := by
    have hnat : ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W).card
          + ((codeExt J Es R (e + 1) Q).filter fun K => extOf Es W K = some yy).card
        = ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hKP : K ≤ packetSpace Es := CodeAt.le_packetSpace (mem_codeExt.1 hK).1
      by_cases h1 : K ≤ W
      · have e1 : extOf Es W K = none := extOf_eq_none_of_le h1
        simp [h1, h1.trans hWY, e1]
      · by_cases h2 : K ≤ Yv
        · have e2 := (hext_iff hKP).2 ⟨h2, h1⟩
          simp [h1, h2, e2]
        · have e3 : extOf Es W K ≠ some yy := fun hcon => h2 ((hext_iff hKP).1 hcon).1
          simp [h1, h2, e3]
    exact_mod_cast hnat
  -- Step 3: the agreement count
  have hA : 2 * (((codeExt J Es R (e + 1) Q).filter
          fun K => K ≤ W ∧ spaceAgree W F f K).card : ℝ)
        + (((codeExt J Es R (e + 1) Q).filter
          fun K => extOf Es W K = some yy ∧ flagAgree W F f (K ⊓ W, K)).card : ℝ)
      ≤ (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv ∧ spaceAgree Yv F g₁ K).card : ℝ)
        + (((codeExt J Es R (e + 1) Q).filter
          fun K => K ≤ Yv ∧ spaceAgree Yv F g₂ K).card : ℝ) := by
    have hnat : 2 * ((codeExt J Es R (e + 1) Q).filter
            fun K => K ≤ W ∧ spaceAgree W F f K).card
          + ((codeExt J Es R (e + 1) Q).filter
            fun K => extOf Es W K = some yy ∧ flagAgree W F f (K ⊓ W, K)).card
        ≤ ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv ∧ spaceAgree Yv F g₁ K).card
          + ((codeExt J Es R (e + 1) Q).filter
            fun K => K ≤ Yv ∧ spaceAgree Yv F g₂ K).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun K hK => ?_
      by_cases hAc : K ≤ W ∧ spaceAgree W F f K
      · have e1 : extOf Es W K = none := extOf_eq_none_of_le hAc.1
        have hr := hlift hAc.1 hAc.2
        have e2 : ¬ (extOf Es W K = some yy ∧ flagAgree W F f (K ⊓ W, K)) := by
          rintro ⟨hc, -⟩
          rw [e1] at hc
          simp at hc
        rw [if_pos hAc, if_neg e2, if_pos ⟨hAc.1.trans hWY, hr.1⟩,
          if_pos ⟨hAc.1.trans hWY, hr.2⟩]
        omega
      · by_cases hBc : extOf Es W K = some yy ∧ flagAgree W F f (K ⊓ W, K)
        · rcases hdicho K hK hBc.1 hBc.2 with hr | hr
          · simp only [if_neg hAc, if_pos hBc, if_pos hr, mul_zero, zero_add]
            omega
          · simp only [if_neg hAc, if_pos hBc, if_pos hr, mul_zero, zero_add]
            omega
        · simp [hAc, hBc]
    exact_mod_cast hnat
  -- the two candidates, through the marginal law
  have hm₁ := condProb_codeFlagExt_snd hJ hq₀ hs hdvd hQ (fun K => K ≤ Yv) (spaceAgree Yv F g₁)
  have hm₂ := condProb_codeFlagExt_snd hJ hq₀ hs hdvd hQ (fun K => K ≤ Yv) (spaceAgree Yv F g₂)
  have hr₁ : (((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ Yv ∧ spaceAgree Yv F g₁ K).card : ℝ)
      / (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv).card : ℝ) ≤ η := by
    rw [← hm₁]
    exact hmax Yv g₁ hWY hYP
  have hr₂ : (((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ Yv ∧ spaceAgree Yv F g₂ K).card : ℝ)
      / (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv).card : ℝ) ≤ η := by
    rw [← hm₂]
    exact hmax Yv g₂ hWY hYP
  rw [flagA0_eq_card, FlagEta.flagAY_eq_card, flagP0_eq_card, FlagEta.flagPY_eq_card, hP]
  rcases Nat.eq_zero_or_pos (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv).card)
    with hB | hB
  · have hsub₁ : ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv ∧ spaceAgree Yv F g₁ K).card
        = 0 := by
      refine Nat.le_zero.1 (hB ▸ Finset.card_le_card fun K hK => ?_)
      rw [Finset.mem_filter] at hK ⊢
      exact ⟨hK.1, hK.2.1⟩
    have hsub₂ : ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv ∧ spaceAgree Yv F g₂ K).card
        = 0 := by
      refine Nat.le_zero.1 (hB ▸ Finset.card_le_card fun K hK => ?_)
      rw [Finset.mem_filter] at hK ⊢
      exact ⟨hK.1, hK.2.1⟩
    rw [hsub₁, hsub₂] at hA
    rw [hB]
    push_cast at hA ⊢
    have h0 : (0 : ℝ) ≤ (((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F f K).card : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (((codeExt J Es R (e + 1) Q).filter
        fun K => extOf Es W K = some yy ∧ flagAgree W F f (K ⊓ W, K)).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  · have hBR : (0 : ℝ) < (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ Yv).card : ℝ) := by
      exact_mod_cast hB
    rw [div_le_iff₀ hBR] at hr₁ hr₂
    linarith

/-- **`havg`**: `a₀ + a₁ ≤ η (H+1) p₀`, the averaging bound that removes the hypothesis
`2/H ≤ δ`. -/
theorem flagEta_havg {t e q₀ R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hq₀ : q₀ ≤ e) (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hQW : Q ≤ W) (hQ : CodeAt J Es R q₀ Q) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) {η : ℝ}
    (hmax : ∀ (W'' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      (g'' : W'' →ₗ[ZMod 2] ZMod 2), W ≤ W'' → W'' ≤ packetSpace Es →
      condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W'') (upperAgree W'' F g'')
        ≤ η) :
    flagA0 J Es R e Q W F f + flagA1 J Es R e hQW F f
      ≤ η * (((2 ^ (e + 1 - q₀) - 1 : ℕ) + 1 : ℝ) * flagP0 J Es R e Q W) := by
  -- Average the candidate `(W, f + g|_W)` over the **ambient** functionals `g` vanishing on `Q`.
  -- Parametrising the shift by an ambient functional rather than by one on `W` is what makes the
  -- extension step free: a `ψ` on `K` with `ψ|_Q = 0` extends to an ambient `g` with `g|_K = ψ`
  -- (`LinearMap.exists_extend`), and since `Q ≤ K` that `g` automatically vanishes on `Q` — the
  -- trap being that an extension of a `ψ` on a space *not* containing `Q` need not.
  --
  -- Two counts, both instances of `FlagEta.card_vanishing_mul_pow`:
  --  * `|Amb| · 2^{q₀} = 2^{dim 𝒱}` for `Amb = {g | g|_Q = 0}`;
  --  * for an upper space `K ≤ W` above `Q` at which `F[K]` agrees with `f` on `Q`, the `g ∈ Amb`
  --    with `(f + g|_W)|_K = F[K]` form a coset of `{g | g|_K = 0}`, of size `2^{dim 𝒱 - (e+1)}`.
  -- Hence `cnt K · 2^{e+1-q₀} = |Amb|`, and summing over the `a₀ + a₁` such `K` against
  -- `hEta0` at `f + g|_W` gives `(a₀ + a₁)·|Amb| ≤ 2^{e+1-q₀}·|Amb|·η·p₀`.
  classical
  have hq₀le : q₀ ≤ e + 1 := by omega
  have hsq₀ : 0 < satMult R q₀ := by
    rw [satMult_of_le hq₀le hdvd]
    positivity
  have hQrank : Module.finrank (ZMod 2) Q = q₀ := CodeAt.finrank_eq' hJ hsq₀ hQ
  have hfin : Fintype (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  set Amb : Finset (F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2) :=
    Finset.univ.filter (fun g => ∀ x ∈ Q, g x = 0) with hAmb
  have hAmbcard : Amb.card * 2 ^ q₀
      = 2 ^ Module.finrank (ZMod 2) (F2Vec (Fin t × ι × ι)) := by
    rw [← hQrank]
    refine FlagEta.card_vanishing_mul_pow (M := F2Vec (Fin t × ι × ι)) Q Amb fun g => ?_
    rw [hAmb, Finset.mem_filter]
    simp
  have hAmbpos : 0 < Amb.card := by
    refine Finset.card_pos.2 ⟨0, ?_⟩
    rw [hAmb]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x _ => rfl⟩
  -- the fibre count at a prefix-agreeing upper space inside `W`
  have hcnt : ∀ K ∈ codeExt J Es R (e + 1) Q, K ≤ W → prefixAgree hQW F f K →
      (Amb.filter fun g => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card
        * 2 ^ (e + 1 - q₀) = Amb.card := by
    intro K hK hKW hpa
    have hKrank : Module.finrank (ZMod 2) K = e + 1 :=
      CodeAt.finrank_eq hJ hs (Nat.succ_pos e) (mem_codeExt.1 hK).1
    obtain ⟨hQK, φ, hφ, hφQ⟩ := hpa
    obtain ⟨g₀, hg₀⟩ := LinearMap.exists_extend (φ - restrictFunctional hKW f)
    have hg₀val : ∀ (x : F2Vec (Fin t × ι × ι)) (hx : x ∈ K),
        g₀ x = φ ⟨x, hx⟩ - f ⟨x, hKW hx⟩ := fun x hx =>
      LinearMap.congr_fun hg₀ ⟨x, hx⟩
    have hg₀Q : ∀ x ∈ Q, g₀ x = 0 := by
      intro x hx
      have hval : φ ⟨x, hQK hx⟩ = f ⟨x, hKW (hQK hx)⟩ := LinearMap.congr_fun hφQ ⟨x, hx⟩
      rw [hg₀val x (hQK hx)]
      exact sub_eq_zero.2 hval
    have hg₀Amb : g₀ ∈ Amb := by
      rw [hAmb]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg₀Q⟩
    -- membership in the fibre is the restriction equation
    have hiff : ∀ g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2,
        (spaceAgree W F (f + g.domRestrict W) K
          ↔ ∀ (x : F2Vec (Fin t × ι × ι)) (hx : x ∈ K),
              g x = φ ⟨x, hx⟩ - f ⟨x, hKW hx⟩) := by
      intro g
      constructor
      · rintro ⟨h, hF⟩ x hx
        rw [hφ] at hF
        have hres : φ = restrictFunctional h (f + g.domRestrict W) := Option.some_injective _ hF
        have hval : φ ⟨x, hx⟩ = f ⟨x, hKW hx⟩ + g x := LinearMap.congr_fun hres ⟨x, hx⟩
        rw [hval]
        ring
      · intro hg
        refine ⟨hKW, ?_⟩
        rw [hφ]
        refine congrArg some (LinearMap.ext fun z => ?_)
        have hgz : g (z : F2Vec (Fin t × ι × ι))
            = φ z - f ⟨(z : F2Vec (Fin t × ι × ι)), hKW z.2⟩ := hg _ z.2
        have hrhs : (restrictFunctional hKW (f + g.domRestrict W)) z
            = f ⟨(z : F2Vec (Fin t × ι × ι)), hKW z.2⟩ + g (z : F2Vec (Fin t × ι × ι)) := rfl
        rw [hrhs, hgz]
        ring
    -- the fibre is a coset of the annihilator of `K`
    have hbij : (Amb.filter fun g => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card
        = (Finset.univ.filter fun g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2 =>
            ∀ x ∈ K, g x = 0).card := by
      refine Finset.card_nbij' (fun g => g - g₀) (fun g => g + g₀) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_coe, Finset.mem_filter] at hg
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        have h1 : g x = φ ⟨x, hx⟩ - f ⟨x, hKW hx⟩ := (hiff g).1 hg.2.2 x hx
        have h2 : g₀ x = φ ⟨x, hx⟩ - f ⟨x, hKW hx⟩ := hg₀val x hx
        simp only [LinearMap.sub_apply, h1, h2, sub_self]
      · intro g hg
        rw [Finset.mem_coe, Finset.mem_filter] at hg
        have hgK : ∀ x ∈ K, g x = 0 := hg.2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, hKW, (hiff (g + g₀)).2 fun x hx => ?_⟩
        · rw [hAmb, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
          have h1 : g x = 0 := hgK x (hQK hx)
          have h2 : g₀ x = 0 := hg₀Q x hx
          simp only [LinearMap.add_apply, h1, h2, add_zero]
        · have h1 : g x = 0 := hgK x hx
          have h2 : g₀ x = φ ⟨x, hx⟩ - f ⟨x, hKW hx⟩ := hg₀val x hx
          simp only [LinearMap.add_apply, h1, h2, zero_add]
      · intro g _
        exact sub_add_cancel g g₀
      · intro g _
        exact add_sub_cancel_right g g₀
    have hAnn : (Finset.univ.filter fun g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2 =>
          ∀ x ∈ K, g x = 0).card * 2 ^ (e + 1)
        = 2 ^ Module.finrank (ZMod 2) (F2Vec (Fin t × ι × ι)) := by
      rw [← hKrank]
      refine FlagEta.card_vanishing_mul_pow (M := F2Vec (Fin t × ι × ι)) K _ fun g => ?_
      rw [Finset.mem_filter]
      simp
    rw [hbij]
    refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos q₀) ?_
    calc (Finset.univ.filter fun g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2 =>
            ∀ x ∈ K, g x = 0).card * 2 ^ (e + 1 - q₀) * 2 ^ q₀
        = (Finset.univ.filter fun g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2 =>
            ∀ x ∈ K, g x = 0).card * 2 ^ (e + 1) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
      _ = 2 ^ Module.finrank (ZMod 2) (F2Vec (Fin t × ι × ι)) := hAnn
      _ = Amb.card * 2 ^ q₀ := hAmbcard.symm
  -- `a₀ + a₁` is the number of prefix-agreeing upper spaces inside `W`
  have hPA : (((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ spaceAgree W F f K).card : ℝ)
        + (((codeExt J Es R (e + 1) Q).filter
          fun K => K ≤ W ∧ ¬ spaceAgree W F f K ∧ prefixAgree hQW F f K).card : ℝ)
      = (((codeExt J Es R (e + 1) Q).filter
          fun K => K ≤ W ∧ prefixAgree hQW F f K).card : ℝ) := by
    have hnat : ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ spaceAgree W F f K).card
          + ((codeExt J Es R (e + 1) Q).filter
            fun K => K ≤ W ∧ ¬ spaceAgree W F f K ∧ prefixAgree hQW F f K).card
        = ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ prefixAgree hQW F f K).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hQK : Q ≤ K := (mem_codeExt.1 hK).2
      by_cases h1 : K ≤ W
      · by_cases h2 : spaceAgree W F f K
        · have h3 : prefixAgree hQW F f K := by
            obtain ⟨h, hF⟩ := h2
            exact ⟨hQK, restrictFunctional h f, hF, LinearMap.ext fun z => rfl⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    exact_mod_cast hnat
  -- the double count
  have hswap : ∑ g ∈ Amb, ((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card
      = ∑ K ∈ codeExt J Es R (e + 1) Q, (Amb.filter
        fun g => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hkey : ((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ prefixAgree hQW F f K).card * Amb.card
      ≤ 2 ^ (e + 1 - q₀) * ∑ g ∈ Amb, ((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card := by
    rw [hswap, Finset.mul_sum]
    calc ((codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ prefixAgree hQW F f K).card
          * Amb.card
        = ∑ _K ∈ (codeExt J Es R (e + 1) Q).filter
            fun K => K ≤ W ∧ prefixAgree hQW F f K, Amb.card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ K ∈ (codeExt J Es R (e + 1) Q).filter fun K => K ≤ W ∧ prefixAgree hQW F f K,
            2 ^ (e + 1 - q₀) * (Amb.filter
              fun g => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card := by
          refine Finset.sum_congr rfl fun K hK => ?_
          have hK' := Finset.mem_filter.1 hK
          rw [mul_comm]
          exact (hcnt K hK'.1 hK'.2.1 hK'.2.2).symm
      _ ≤ ∑ K ∈ codeExt J Es R (e + 1) Q, 2 ^ (e + 1 - q₀) * (Amb.filter
            fun g => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- each candidate is bounded by `η p₀`
  have hsum_le : (∑ g ∈ Amb, ((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card : ℝ)
      ≤ (Amb.card : ℝ) * (η * flagP0 J Es R e Q W) := by
    calc ∑ g ∈ Amb, (((codeExt J Es R (e + 1) Q).filter
            fun K => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card : ℝ)
        ≤ ∑ _g ∈ Amb, (η * flagP0 J Es R e Q W) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have h := flagEta_hEta0 hJ hq₀ hs hdvd hW hQ F (f + g.domRestrict W) hmax
          rwa [flagA0_eq_card] at h
      _ = (Amb.card : ℝ) * (η * flagP0 J Es R e Q W) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- putting the three together
  have hone : 1 ≤ 2 ^ (e + 1 - q₀) := Nat.one_le_two_pow
  have hD : (((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ) + 1) = ((2 ^ (e + 1 - q₀) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hone]
    norm_num
  rw [flagA0_eq_card, FlagEta.flagA1_eq_card, hPA, hD]
  have hAmbposR : (0 : ℝ) < (Amb.card : ℝ) := by exact_mod_cast hAmbpos
  have hkeyR : (((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ prefixAgree hQW F f K).card : ℝ) * (Amb.card : ℝ)
      ≤ ((2 ^ (e + 1 - q₀) : ℕ) : ℝ) * (∑ g ∈ Amb, ((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ spaceAgree W F (f + g.domRestrict W) K).card : ℝ) := by
    exact_mod_cast hkey
  have hstep : (((codeExt J Es R (e + 1) Q).filter
        fun K => K ≤ W ∧ prefixAgree hQW F f K).card : ℝ) * (Amb.card : ℝ)
      ≤ (((2 ^ (e + 1 - q₀) : ℕ) : ℝ) * (η * flagP0 J Es R e Q W)) * (Amb.card : ℝ) := by
    have hpos : (0 : ℝ) ≤ ((2 ^ (e + 1 - q₀) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hpos]
  have hfinal := le_of_mul_le_mul_right hstep hAmbposR
  linarith

/-- **The `η` of Lemma 6.25, attained.** `η` is the largest full-agreement probability
obtainable from an extension `(W', g)` of `(W, f)`, and it satisfies the three inequalities
required by `flagAgreement_le_four_of_avg`:

* `hEta0`: `η ≥ a₀/p₀`, i.e. `(W, f)` is itself one of the candidates;
* `hEtaY`: `η ≥ (a₀ + a_Y/2)/(p₀ + p_Y)`, by averaging over the **two** extensions of `f` to a
  one-dimensional extension `Y` of `W`: an upper space `K ⊄ W` with `K ⊆ Y` has
  `g₁|_K ≠ g₂|_K` (they differ by the nonzero functional on `Y` vanishing on `W`, which is
  nonzero on `K`), and both restrict to `f` on `K ⊓ W`, so exactly one of the two agrees with
  `F[K]`;
* `havg`: `a₀ + a₁ ≤ η (H+1) p₀`, by averaging over the `2^{dim W - q₀}` functionals `f + h`
  with `h|_Q = 0`: each `K ⊆ W` whose table entry agrees with `f` on `Q` is caught by exactly
  `2^{dim W - (e+1)}` of them, since restriction `(W/Q)^* → (K/Q)^*` is onto. This is the
  inequality that removes the hypothesis `2/H ≤ δ`; see the section docstring above. -/
theorem exists_eta_flagAgreement {t e q₀ w R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hw : 2 * q₀ + 2 * w < e)
    (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hW : W ≤ packetSpace Es)
    (hQW : Q ≤ W) (hQ : CodeAt J Es R q₀ Q)
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2) :
    ∃ (W' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (_ : W ≤ W')
      (g : W' →ₗ[ZMod 2] ZMod 2) (η : ℝ),
      W' ≤ packetSpace Es ∧
      η = condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W')
            (upperAgree W' F g) ∧
      flagA0 J Es R e Q W F f ≤ η * flagP0 J Es R e Q W ∧
      (∀ y : oneDimExtIndex Es W,
        flagA0 J Es R e Q W F f + flagAY J Es R e Q W F f y / 2
          ≤ η * (flagP0 J Es R e Q W + flagPY J Es R e Q W y)) ∧
      flagA0 J Es R e Q W F f + flagA1 J Es R e hQW F f
        ≤ η * (((2 ^ (e + 1 - q₀) - 1 : ℕ) + 1 : ℝ) * flagP0 J Es R e Q W) := by
  obtain ⟨W', hWW', g, hW'sub, hmax⟩ :=
    exists_eta_max (J := J) (Es := Es) (e := e) (R := R) (Q := Q) hW F f
  have hq₀ : q₀ ≤ e := by omega
  exact ⟨W', hWW', g, _, hW'sub, rfl,
    flagEta_hEta0 hJ hq₀ hs hdvd hW hQ F f hmax,
    fun y => flagEta_hEtaY hJ hq₀ hs hdvd hW hQ F f hmax y,
    flagEta_havg hJ hq₀ hs hdvd hW hQW hQ F f hmax⟩

/-- **Lemma 6.25's flag-count step**: extension of agreement, stated purely over the flag law.

Sampling a flag `Q ⊆ L ⊆ L'` uniformly from `codeFlagExt` (which, by
`condProb_satAdvice_flag_eq`, is exactly the conditional law of `(σ(𝒜_{[ℓ]}), σ(𝒜))` given
`σ(𝒜_{[q₀]}) = Q`), restricted agreement with `f` on `L`, conditioned on `L ⊆ W`, is at most
four times the best full agreement obtainable on the upper space by extending `f`.

`exists_extension_of_agreement` is this statement transported to the advice sampler by
`condProb_and_of_finsetProb`; everything else in §6.2.5 is here.

The proof is `flagAgreement_le_four_of_avg` instantiated at
* `S` = the upper spaces `codeExt J Es R (e+1) Q` with the uniform weight `ρ ≡ 1`,
* `flags K` = the level-`e` codes `L` with `Q ≤ L ≤ K`, of which there are
  `H = 2^{e+1-q₀} - 1` (`card_codeFlags`),
* `Y` = the one-dimensional extensions of `W` inside `𝒱(ℰ')`, of which there are `2^w - 1`
  (`card_oneDimExtensions`), so that `hcard` is `two_mul_pow_sub_one_le_flagCount`,
* `ext K` = `W + K` when that is one-dimensional over `W`, `none` otherwise,
with the six geometric hypotheses supplied by `flags_le_of_le`, `extOf_eq_none_of_le`,
`one_le_card_flags_le_W`, `card_flags_agree_inW_le`, `card_flags_agree_ext_le` and
`card_flags_le_W_eq_zero`, and with `η` (and its three defining inequalities) supplied by
`exists_eta_flagAgreement`. -/
theorem exists_extension_of_flagAgreement {t e q₀ w R : ℕ} {J : Finset (Fin t)}
    {Es : Fin t → Finset ι} (hJ : J.Nonempty) (hw : 2 * q₀ + 2 * w < e)
    (hs : 0 < satMult R (e + 1)) (hdvd : 2 ^ (e + 1) ∣ R)
    {W Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (hQW : Q ≤ W) (hQ : CodeAt J Es R q₀ Q)
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2)
    (hne : ((codeFlagExt J Es R e (e + 1) Q).filter fun pr => pr.1 ≤ W).Nonempty) :
    ∃ (W' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (_ : W ≤ W')
      (g : W' →ₗ[ZMod 2] ZMod 2), W' ≤ packetSpace Es ∧
      condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.1 ≤ W) (flagAgree W F f)
        ≤ 4 * condProb (codeFlagExt J Es R e (e + 1) Q) (fun pr => pr.2 ≤ W')
            (upperAgree W' F g) := by
  classical
  have hq₀e : q₀ ≤ e := by omega
  have hHpos : 0 < 2 ^ (e + 1 - q₀) - 1 := by
    have h1 : 1 ≤ e + 1 - q₀ := by omega
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (e + 1 - q₀) := Nat.pow_le_pow_right (by norm_num) h1
    simp only [pow_one] at h2
    omega
  have hHR : (0 : ℝ) < ((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ) := by exact_mod_cast hHpos
  -- `hN_none`: an upper space leaving `W` by more than one dimension has no flag inside `W`
  have hNnone : ∀ s : {K // K ∈ codeExt J Es R (e + 1) Q}, ¬ (s.1 ≤ W) →
      extOf Es W s.1 = none →
      (((codeExt J Es R e Q).filter fun L => L ≤ s.1).filter
        fun L => L ≤ W ∧ flagAgree W F f (L, s.1)).card = 0 := by
    intro s hsW hnone
    have hKpk : s.1 ≤ packetSpace Es := CodeAt.le_packetSpace (mem_codeExt.1 s.2).1
    have hzero := card_flags_le_W_eq_zero (Q := Q) hJ hs hdvd hsW
      (finrank_sup_ne_of_extOf_eq_none hW hKpk hnone) s.2
    refine Nat.le_zero.1 (le_trans (Finset.card_le_card ?_) (le_of_eq hzero))
    intro L hL
    rw [Finset.mem_filter] at hL ⊢
    exact ⟨hL.1, hL.2.1⟩
  -- `hDpos`: the conditioning has positive mass, by `hne`
  have hDpos : 0 < ∑ s : {K // K ∈ codeExt J Es R (e + 1) Q},
      (1 : ℝ) * ((((codeExt J Es R e Q).filter fun L => L ≤ s.1).filter
        fun L => L ≤ W).card : ℝ) / ((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ) := by
    obtain ⟨pr, hpr⟩ := hne
    rw [Finset.mem_filter] at hpr
    obtain ⟨⟨hL1, hQL⟩, ⟨hK1, hQK⟩, hLK⟩ := mem_codeFlagExt.1 hpr.1
    refine Finset.sum_pos' (fun s _ => by positivity)
      ⟨⟨pr.2, mem_codeExt.2 ⟨hK1, hQK⟩⟩, Finset.mem_univ _, ?_⟩
    have hmem : pr.1 ∈ ((codeExt J Es R e Q).filter fun L => L ≤ pr.2).filter
        fun L => L ≤ W :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_codeExt.2 ⟨hL1, hQL⟩, hLK⟩, hpr.2⟩
    have hc : (0 : ℝ) < ((((codeExt J Es R e Q).filter fun L => L ≤ pr.2).filter
        fun L => L ≤ W).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
    rw [one_mul]
    exact div_pos hc hHR
  -- `η`, attained
  obtain ⟨W', hWW', g, η, hW'sub, hηdef, hEta0, hEtaY, havg⟩ :=
    exists_eta_flagAgreement hJ hw hs hdvd hW hQW hQ F f
  refine ⟨W', hWW', g, hW'sub, ?_⟩
  rw [← hηdef]
  have hmain := flagAgreement_le_four_of_avg
    (S := {K // K ∈ codeExt J Es R (e + 1) Q})
    (T := Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Y := oneDimExtIndex Es W)
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (fun s => (codeExt J Es R e Q).filter fun L => L ≤ s.1)
    (2 ^ (e + 1 - q₀) - 1) hHpos
    (fun s => card_flags_of_mem_codeExt hJ hq₀e hs hdvd hQ s.2)
    (fun L => L ≤ W) (fun s => s.1 ≤ W) (fun s => extOf Es W s.1)
    (fun s L => flagAgree W F f (L, s.1))
    (fun s => spaceAgree W F f s.1) (fun s => prefixAgree hQW F f s.1)
    (fun _ s => flagAgree W F f (s.1 ⊓ W, s.1))
    (fun s hsW L hL => flags_le_of_le hsW hL)
    (fun s hsW => extOf_eq_none_of_le hsW)
    (fun s y hy => one_le_card_flags_le_W hJ hs hdvd hQW s.2 (finrank_sup_of_extOf hy))
    (fun s hsW hnf => card_flags_agree_inW_le hJ hs hdvd hQW F f s.2 hsW hnf)
    (fun s y hy => card_flags_agree_ext_le hJ hs hdvd F f s.2 (finrank_sup_of_extOf hy))
    hNnone
    (flagP0 J Es R e Q W) (flagA0 J Es R e Q W F f) (flagA1 J Es R e hQW F f) η
    (flagPY J Es R e Q W) (flagAY J Es R e Q W F f)
    rfl rfl rfl (fun y => rfl) (fun y => rfl)
    (hηdef ▸ condProb_nonneg _ _ _) hEta0 hEtaY havg
    (two_mul_card_oneDimExtIndex_le hW hcodim hw) hDpos
  refine le_trans (le_of_eq ?_) hmain
  rw [condProb_codeFlagExt_eq (H := 2 ^ (e + 1 - q₀) - 1) hHpos]
  congr 1
  · rw [Finset.univ_eq_attach,
      Finset.sum_attach (codeExt J Es R (e + 1) Q)
        (fun K => (1 : ℝ) * ((((codeExt J Es R e Q).filter fun L => L ≤ K).filter
            fun L => L ≤ W ∧ flagAgree W F f (L, K)).card : ℝ)
          / ((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ))]
    exact Finset.sum_congr rfl fun K _ => by rw [one_mul, card_filter_filter_eq]
  · rw [Finset.univ_eq_attach,
      Finset.sum_attach (codeExt J Es R (e + 1) Q)
        (fun K => (1 : ℝ) * ((((codeExt J Es R e Q).filter fun L => L ≤ K).filter
            fun L => L ≤ W).card : ℝ)
          / ((2 ^ (e + 1 - q₀) - 1 : ℕ) : ℝ))]
    exact Finset.sum_congr rfl fun K _ => by rw [one_mul, card_filter_filter_eq]


/-- **Lemma 6.25 of TR26-179** (extension of agreement). Under `s ≥ 2ℓ` and `ℓ > 2q₀ + 2w`, let
`W ⊆ 𝒱(ℰ')` have codimension `w` and `Q ⊆ W`. If a table `F[·]` agrees with a linear function
`f : W → 𝔽₂` on `σ(𝒜_{[ℓ]})` with probability at least `δ` (`0 < δ < 1`), conditioned on
`σ(𝒜_{[q₀]}) = Q` and `σ(𝒜_{[ℓ]}) ⊆ W`, then there are a subspace `W'` with `W ⊆ W' ⊆ 𝒱(ℰ')`
and a linear `g : W' → 𝔽₂` with which `F[σ(𝒜)]` agrees with probability at least `δ/4`,
conditioned on `σ(𝒜_{[q₀]}) = Q` and `σ(𝒜) ⊆ W'`.

Note on the source: Equation (6.9) is *not displayed* in TR26-179 (the equation body is missing
from the text); the conclusion below is reconstructed from the proof, which defines `η` as the
maximum of the left-hand side of (6.9) over subspaces `W'` of codimension at most `w` and
`g ∈ (W')^*`, and ends with `4η ≥ δ`.

**Which sampler.** The statement is over the *saturated* collection
`𝒜*_{c}(ℰ', ℓ+1, s)` (`satAdviceFinset`), not over the raw `𝒜_c` (`adviceFinset`) that the
paper writes. The reason: the joint flag law (`condProb_satAdvice_flag_eq`) is a statement about
the saturated collection, the raw-versus-saturated comparison error `2^{-|E'_c|/2}` of
Proposition 6.23 does not vanish, and absorbing it into the slack `4/(3 + H⁻¹) > 4/3` left by
`flagAgreement_numerator_le_three_add` would need a `δ`-dependent instance-size hypothesis
(`2^{-|E'_c|/2}/P[Q ∧ σ(𝒜_{[ℓ]}) ⊆ W] ≲ δ`), strictly stronger than Proposition 6.23's own
`hsize`. The saturated form needs no size hypothesis at all: `δ > 0` in `hagree` forces the
conditioning event to be non-null. The raw form follows by composing this with
`tv_condProb_sigmaAdv_le` at level `ℓ+1`, at the cost of its error term. -/
theorem exists_extension_of_agreement {t ℓ s q₀ w : ℕ} (hs : 2 * ℓ ≤ s)
    (hℓ : 2 * q₀ + 2 * w < ℓ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (c : Fin t) (Es : Fin t → Finset ι) (hEs : ∀ j, (Es j).Nonempty)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hQW : Q ≤ W)
    (hQ : MGr (critOne c) Es q₀ (2 ^ (ℓ + 1 - q₀) * s) Q)
    (F : PacketTable t ι) (f : W →ₗ[ZMod 2] ZMod 2)
    (hagree :
      δ ≤ condProb (satAdviceFinset (q := advLength (ℓ + 1) s) (ℓ + 1) s (critOne c) Es)
        (fun A =>
          sigmaAdv (critOne c) (2 ^ (ℓ + 1 - q₀) * s)
              (subAdvice (by omega : q₀ ≤ ℓ + 1)
                (advLength_sub_le (by omega : q₀ ≤ ℓ + 1)) A) = Q ∧
            sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * s)
              (subAdvice (by omega : ℓ ≤ ℓ + 1)
                (advLength_sub_le (by omega : ℓ ≤ ℓ + 1)) A) ≤ W)
        (fun A =>
          ∃ h₁ : sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * s)
              (subAdvice (by omega : ℓ ≤ ℓ + 1)
                (advLength_sub_le (by omega : ℓ ≤ ℓ + 1)) A)
              ≤ sigmaAdv (critOne c) s A,
            ∃ h₂ : sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * s)
              (subAdvice (by omega : ℓ ≤ ℓ + 1)
                (advLength_sub_le (by omega : ℓ ≤ ℓ + 1)) A) ≤ W,
              (F (sigmaAdv (critOne c) s A)).map (restrictFunctional h₁)
                = some (restrictFunctional h₂ f))) :
    ∃ (W' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hWW' : W ≤ W')
      (g : W' →ₗ[ZMod 2] ZMod 2),
      W' ≤ packetSpace Es ∧
        δ / 4 ≤ condProb (satAdviceFinset (q := advLength (ℓ + 1) s) (ℓ + 1) s (critOne c) Es)
          (fun A =>
            sigmaAdv (critOne c) (2 ^ (ℓ + 1 - q₀) * s)
                (subAdvice (by omega : q₀ ≤ ℓ + 1)
                  (advLength_sub_le (by omega : q₀ ≤ ℓ + 1)) A) = Q ∧
              sigmaAdv (critOne c) s A ≤ W')
          (fun A =>
            ∃ h : sigmaAdv (critOne c) s A ≤ W',
              F (sigmaAdv (critOne c) s A) = some (restrictFunctional h g)) := by
  classical
  have hJ : (critOne c).Nonempty := ⟨c, Finset.mem_singleton_self c⟩
  obtain ⟨R, hRdvd, hsd⟩ : ∃ R : ℕ, 2 ^ (ℓ + 1) ∣ R ∧ satMult R (ℓ + 1) = s :=
    ⟨2 ^ (ℓ + 1) * s, ⟨s, rfl⟩, satMult_of_eq rfl⟩
  subst hsd
  have hq₀e : q₀ ≤ ℓ + 1 := by omega
  have hle : ℓ ≤ ℓ + 1 := by omega
  have hq₀ℓ : q₀ ≤ ℓ := by omega
  have hspos : 0 < satMult R (ℓ + 1) := by omega
  have hQcode : CodeAt (critOne c) Es R q₀ Q := by
    show MGr (critOne c) Es q₀ (satMult R q₀) Q
    rw [satMult_of_le hq₀e hRdvd]
    exact hQ
  -- Proposition 6.17: the two prefix spans, named as `Mspan`s
  have hlowq : ∀ A : MixedAdvice ι t (ℓ + 1) (advLength (ℓ + 1) (satMult R (ℓ + 1))),
      sigmaAdv (critOne c) (2 ^ (ℓ + 1 - q₀) * satMult R (ℓ + 1))
              (subAdvice hq₀e (advLength_sub_le hq₀e) A)
        = Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hq₀e) := fun A =>
    (Mspan_lowSpace (critOne c) (satMult R (ℓ + 1)) hq₀e (advLength_sub_le hq₀e) le_rfl A).symm
  have hlowl : ∀ A : MixedAdvice ι t (ℓ + 1) (advLength (ℓ + 1) (satMult R (ℓ + 1))),
      Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hle)
        = sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A) := fun A =>
    Mspan_lowSpace (critOne c) (satMult R (ℓ + 1)) hle (advLength_sub_le hle) le_rfl A
  -- `hagree`, with the level-`q₀` prefix span named and the flag statistic exposed
  have hagree' : δ ≤ condProb (satAdviceFinset (q := advLength (ℓ + 1) (satMult R (ℓ + 1)))
          (ℓ + 1) (satMult R (ℓ + 1)) (critOne c) Es)
      (fun A => Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hq₀e) = Q ∧
        (fun pr : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
        Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) => pr.1 ≤ W) (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A))
      (fun A => flagAgree W F f (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A)) := by
    refine le_trans hagree (le_of_eq (condProb_congr_fun _ ?_ rfl))
    funext A
    rw [hlowq A]
  -- the conditioning event is non-null, which is what replaces a block-size hypothesis
  have hpos : 0 < condProb (satAdviceFinset (q := advLength (ℓ + 1) (satMult R (ℓ + 1)))
          (ℓ + 1) (satMult R (ℓ + 1)) (critOne c) Es)
      (fun A => Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hq₀e) = Q ∧
        (fun pr : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
        Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) => pr.1 ≤ W) (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A))
      (fun A => flagAgree W F f (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A)) := lt_of_lt_of_le hδ₀ hagree'
  obtain ⟨A₀, hA₀S, hA₀C, hA₀E⟩ := exists_mem_of_condProb_pos hpos
  have hneA : ∃ A₁ : MixedAdvice ι t (ℓ + 1) (advLength (ℓ + 1) (satMult R (ℓ + 1))),
      IsSatAdvice (ℓ + 1) (satMult R (ℓ + 1)) (critOne c) Es A₁ ∧
        Mspan (critOne c) (satMult R (ℓ + 1)) A₁ (lowSpace (hq₀ℓ.trans hle)) = Q :=
    ⟨A₀, mem_satAdviceFinset.1 hA₀S, hA₀C.1⟩
  -- the joint flag law, pushed along the flag statistic
  have hflaw : ∀ S' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) ×
        Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop,
      condProb (satAdviceFinset (q := advLength (ℓ + 1) (satMult R (ℓ + 1)))
          (ℓ + 1) (satMult R (ℓ + 1)) (critOne c) Es)
          (fun A => Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hq₀e) = Q)
          (fun A => S' (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A))
        = finsetProb (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) S' := by
    intro S'
    refine Eq.trans (condProb_congr_fun _ rfl ?_)
      (condProb_satAdvice_flag_eq (J := critOne c) (Es := Es) (p := q₀) (e := ℓ) (d := ℓ + 1)
        (R := R) hJ hq₀ℓ hle (by omega) hspos hRdvd hneA (fun L K => S' (L, K)))
    funext A
    rw [hlowl A]
  have hCne : finsetProb (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) (fun pr => pr.1 ≤ W) ≠ 0 := by
    rw [← hflaw fun pr => pr.1 ≤ W]
    exact ne_of_gt (condProb_pos _ _ _ hA₀S hA₀C.1 hA₀C.2)
  have htrans := condProb_and_of_finsetProb (satAdviceFinset (q := advLength (ℓ + 1) (satMult R (ℓ + 1)))
          (ℓ + 1) (satMult R (ℓ + 1)) (critOne c) Es)
      (fun A => Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hq₀e) = Q)
      (fun A => (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A))
      (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) (fun pr => pr.1 ≤ W) (flagAgree W F f) hflaw hCne
  have hflagAgree : δ ≤ condProb (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) (fun pr => pr.1 ≤ W) (flagAgree W F f) := by
    rw [← htrans]
    exact hagree'
  have hextne : ((codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q).filter fun pr => pr.1 ≤ W).Nonempty :=
    filter_nonempty_of_condProb_pos (lt_of_lt_of_le hδ₀ hflagAgree)
  -- the flag-count step of §6.2.5
  obtain ⟨W', hWW', g, hW'sub, hbound⟩ := exists_extension_of_flagAgreement
    (J := critOne c) (Es := Es) (e := ℓ) (q₀ := q₀) (w := w) (R := R) hJ hℓ hspos hRdvd hW
    hcodim hQW hQcode F f hextne
  have hfinal : δ / 4 ≤ condProb (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) (fun pr => pr.2 ≤ W') (upperAgree W' F g) := by
    linarith [hflagAgree, hbound]
  have hCne2 : finsetProb (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) (fun pr => pr.2 ≤ W') ≠ 0 :=
    finsetProb_ne_zero
      (filter_nonempty_of_condProb_pos (E := upperAgree W' F g)
        (lt_of_lt_of_le (by linarith) hfinal))
  have htrans2 := condProb_and_of_finsetProb (satAdviceFinset (q := advLength (ℓ + 1) (satMult R (ℓ + 1)))
          (ℓ + 1) (satMult R (ℓ + 1)) (critOne c) Es)
      (fun A => Mspan (critOne c) (satMult R (ℓ + 1)) A (lowSpace hq₀e) = Q)
      (fun A => (sigmaAdv (critOne c) (2 ^ (ℓ + 1 - ℓ) * satMult R (ℓ + 1))
              (subAdvice hle (advLength_sub_le hle) A),
            sigmaAdv (critOne c) (satMult R (ℓ + 1)) A))
      (codeFlagExt (critOne c) Es R ℓ (ℓ + 1) Q) (fun pr => pr.2 ≤ W') (upperAgree W' F g) hflaw hCne2
  refine ⟨W', hWW', g, hW'sub, le_trans hfinal (le_of_eq (Eq.trans htrans2.symm
    (condProb_congr_fun _ ?_ rfl)))⟩
  funext A
  rw [hlowq A]

end

end Hardness.FourToOne.Inner
