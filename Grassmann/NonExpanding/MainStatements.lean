import Grassmann.NonExpanding.Level1.Main
import Grassmann.NonExpanding.Appendix.E
import Grassmann.NonExpanding.Appendix.C
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Headline statements of §1 and §3 of TR17-094

This file states and proves the headline results of Dinur, Khot, Kindler, Minzer and Safra, *On
Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC TR17-094): Hypothesis 1.7, the informal
main results (Theorems 1.8 and 1.9), and Theorems 3.5, 3.6 and 3.7 of §3. Theorem 3.3 and
Corollary 3.4 (`theorem33`, `corollary34`) are proved in `Grassmann.NonExpanding.Level1.Main`.
Hypothesis 1.1 and Theorem 1.3 concern labellings by linear functions and are in
`Grassmann.NonExpanding.Appendix.D`.

The proofs here combine results proved in other modules: §6 for Theorem 3.5
(`Grassmann.NonExpanding.Level1.Improved`), §7 and §E.2 for Theorem 3.7
(`Grassmann.NonExpanding.Level2.Main`, `Grassmann.NonExpanding.Appendix.E`), Appendix C for
Theorem 3.6 (`Grassmann.NonExpanding.Appendix.C`), and the spectral reduction of §3.1
(`Grassmann.NonExpanding.Weights`) for Theorems 1.8 and 1.9. `hypothesis17` derives
Hypothesis 1.7 from Theorem 1.8 of Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), formalized as `Grassmann.Pseudorandom.theorem18`.

**Source notes on the statements** (E51–E53 in `Grassmann/NonExpanding/ERRATA.md`):

* **Theorem 3.7** never introduces `F` or `η`, so as printed its
  hypotheses are incomplete.  Theorem 7.17 together with §E.2 supply
  the intended statement, and that is what `theorem37` below states.  Its dimension
  hypothesis is Theorem 7.17's, `60ℓ⁴ + 10log₂(1/δ) + ℓ ≤ k`: without it `theorem37` would
  be strictly stronger than the theorem it is derived from, and these are the constants
  `equation21` needs (`Grassmann/NonExpanding/ERRATA.md` E79).  The other apparent gap (Theorem 7.17 wants
  `δ ≤ ε`, while Theorem 3.7's threshold `2^17 δ^{4/3} < η` only gives `ε > δ/2`) is not real:
  when `ε < δ`, `(2,ε)`-pseudorandomness upgrades to `(2,δ)` and Theorem 7.17 at `ε = δ` already
  yields `η ≤ 2^17 δ^{4/3}`, contradicting the threshold.
* **Theorem 3.5** is printed with `ε < 1` in §3 and restated with `ε ≤ 1` in §6.
  We state the printed `ε < 1`; the boundary case `ε = 1` is vacuous (see `theorem35`).
* **Theorem 2.25** is printed with `k ≥ 13ℓ² + 1` in §2.4.2 and restated with
  `k ≥ 5ℓ² + 1` in Appendix A; see `Grassmann.NonExpanding.ApproxProjections`.

Theorems 1.8, 1.9 and 3.6 are stated in the "for large enough `ℓ`, then large enough `m`"
shape used by `Grassmann.Pseudorandom.theorem18`, which is how this library renders the
papers' `k ≫ ℓ ≫ 1`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Why the paper's constants are bound existentially

Theorems 3.3 and 3.5 read "There exists `c₀ > 0` / `ℓ₀ > 0` such that the following holds …
if `k ≥ 6ℓ + 2log(1/η) + c₀` then …".  The constant has to be quantified *outside* the
ambient space, otherwise the dimension hypothesis is vacuous: with `c₀` universally
quantified one may take `c₀ = k - 6ℓ - 2log(1/η)`, the hypothesis becomes `k ≤ k`, and the
statement collapses to its conclusion with no lower bound on `k` at all.

So `theorem35` and `theorem37` below open with `∃ ℓ₀`, and `theorem33` and `corollary34` (in
`Grassmann.NonExpanding.Level1.Main`) with `∃ c₀`; each then re-quantifies the ambient `W`, following `Grassmann.Pseudorandom.theorem18`'s shape.  The variables `V`,
`ell` declared above are therefore not used by these theorems.
-/

/-- **TR17-094 Theorem 3.5**.  The quantitative improvement of Theorem 3.3: there is `ℓ₀`
such that for `ℓ > ℓ₀`, a Boolean `F` of density `δ` with level-one weight `η ≥ δ^{2-ε}`
(`ε < 1`, `72 < ε³·log₂(1/δ)`, `k ≥ 30ℓ⁴ + 100/ε³ + 4log₂(1/δ)`) is not
`(1, 2^{-80/ε²} η^{1+ε/4}/δ)`-pseudorandom.

`ε < 1` is the printed hypothesis; the declaration uses that form even though
`ε ≤ 1` appears in the restatement in §6 (E53).  The boundary is vacuous either way (at
`ε = 1` the hypotheses force `δ ≤ η ≤ δ - δ²`, which is impossible), so nothing is lost, but
the printed form is the one to state.

**Corrections to the printed statement from §6.3's argument.**

* **The `ε` condition** is `72 < ε³·log₂(1/δ)`, not the printed `√(40/log₂(1/δ)) < ε`
  (errata E68).  Proposition 6.7 reaches its contradiction through
  `δ^{2m/(m+1)} ≤ δ^{2-1/(m+1)}`, which is backwards for `δ < 1`; with the correct exponent
  `2m/(m+1) = 2 - 2/(m+1)` the contradiction needs `ε³log₂(1/δ)` bounded below, not
  `ε²log₂(1/δ)`.
  The corrected scale is the one the dimension hypothesis already uses (`100/ε³`).
  The constant `72` also accounts for erratum E72: equation (11) gives
  `2^{4m²+11m+3}`, and `eps_sq_mul_C_lt` bounds `ε²(4m²+11m+3)` by `72`.
* **The dimension hypothesis** has the extra term `+ 4log₂(1/δ)` (errata E71).  Lemma 6.4,
  the lower bound the whole of §6.3 is compared against, assumes `k ≥ 27ℓ⁴ + 2log(1/η)`; the
  printed `k ≥ 30ℓ⁴ + 100/ε³` does not imply it, because `log(1/η)` is not bounded by any
  function of `ℓ` and `ε`.  With `η ≥ δ^{2-ε}` and `ε ≤ 1`, `2log₂(1/η) ≤ 4log₂(1/δ)`, so the
  strengthened form does imply it.
* **The pseudorandomness constant** is `2^{-80/ε²}`, not the printed `2^{-20/ε²}`
  (errata E69).  `R` is the largest level-one zoom deviation, so a *lower* bound `R ≥ c`
  refutes `(1, ε₀)`-pseudorandomness only for `ε₀ < c`, and §6.3's last display proves
  `R ≥ 2^{-80/ε²}η^{1+ε/4}/δ`.  Keeping equation (11)'s constant rather than bounding it by
  `16m²` sharpens that to `2^{-36/ε²}` (`section63_log` at `B = 72`), still short of
  `2^{-20/ε²}`.  The printed constant may nonetheless be true (the chain discards a factor
  `η^{m/2}/δ^{m-1}` that grows like `2^{Θ(log₂(1/δ))}`), but it is not what §6.3
  establishes.

These changes strengthen the side conditions and weaken the pseudorandomness constant;
the qualitative dependence of the level-one weight on `δ^{2-ε}` remains the same.

**Proof outline.**  `equation11` is proved in `Grassmann.NonExpanding.Level1.Improved`;
Proposition 6.7 rules out `r = m` (`prop67_log`), the two cases at the end of §6.3 give
`log₂ R ≥ (1+ε/4)log₂η - log₂δ - 36/ε²` (`section63_log` at `B = 72`), and that contradicts
`R = 2^{-80/ε²}η^{1+ε/4}/δ`.  Everything is done in logarithmic coordinates, where
equation (11) is linear. -/
theorem theorem35 :
    ∃ ell0 : ℕ,
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        ell0 < ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eta eps : ℝ, grMu F = delta → levelWeight Fc 1 = eta →
          0 < delta → 0 < eta → eps < 1 →
          72 < eps ^ 3 * Real.logb 2 (1 / delta) →
          30 * (ell : ℝ) ^ 4 + 100 / eps ^ 3 + 4 * Real.logb 2 (1 / delta)
            ≤ (Module.finrank F2 W : ℝ) →
          delta ^ (2 - eps) ≤ eta →
          ¬ PseudorandomFun ell 1
              ((2 : ℝ) ^ (-(80 : ℝ) / eps ^ 2) * eta ^ (1 + eps / 4) / delta) F := by
  classical
  refine ⟨10, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eta eps hmu heta hdpos hepos heps1
    hepscond hdim hde hpr
  have hb2 : (1 : ℝ) < 2 := by norm_num
  -- `0 < ε` and `δ < 1`, both forced by the `ε` condition.
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) (fun L => by
      rcases hbool L with h | h <;> rw [h] <;> norm_num)
    rw [hmu] at h
    exact (abs_le.mp h).2
  have hLam0 : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg hb2 (by rw [le_div_iff₀ hdpos]; linarith)
  have heps0 : 0 < eps := by
    by_contra hcon
    push Not at hcon
    have h3 : eps ^ 3 ≤ 0 := by nlinarith [sq_nonneg eps]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h3 hLam0]
  have hLampos : 0 < Real.logb 2 (1 / delta) := by
    rcases hLam0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at hepscond
      linarith
  have hd1' : delta < 1 := by
    rcases hd1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hLampos
      simp at hLampos
  have heta_le : eta ≤ delta := by
    have h := levelWeight_one_le_grMu (V := W) (ell := ell) (by omega) hbool hFc
    rw [heta, hmu] at h
    exact h
  have heta1 : eta < 1 := lt_of_le_of_lt heta_le hd1'
  -- `m = ⌈2/ε⌉` and the threshold `R`.
  set m : ℕ := ⌈2 / eps⌉₊ with hmdef
  have hm : 2 / eps ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) < 2 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
  set R : ℝ := (2 : ℝ) ^ (-(80 : ℝ) / eps ^ 2) * eta ^ (1 + eps / 4) / delta with hRdef
  have hRpos : 0 < R := by rw [hRdef]; positivity
  -- The threshold is at most `η/δ`, which is what makes equation (7)'s error absorbable.
  have hRle : R ≤ eta / delta := by
    rw [hRdef, div_le_div_iff_of_pos_right hdpos]
    have h1 : (2 : ℝ) ^ (-(80 : ℝ) / eps ^ 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have : (0 : ℝ) < eps ^ 2 := by positivity
      rw [div_nonpos_iff]
      exact Or.inr ⟨by linarith, this.le⟩
    have h2 : eta ^ (1 + eps / 4) = eta * eta ^ (eps / 4) := by
      rw [Real.rpow_add hepos, Real.rpow_one]
    have h3 : eta ^ (eps / 4) ≤ 1 :=
      Real.rpow_le_one hepos.le heta1.le (by positivity)
    rw [h2]
    calc (2 : ℝ) ^ (-(80 : ℝ) / eps ^ 2) * (eta * eta ^ (eps / 4))
        ≤ 1 * (eta * 1) := by
          refine mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 hepos.le) ?_ (by norm_num)
          exact mul_nonneg hepos.le (Real.rpow_nonneg hepos.le _)
      _ = eta := by ring
  obtain ⟨r, hrle, h11⟩ := equation11 (V := W) hell hbool hFc hmu heta hdpos hepos
    heps0 heps1 hdim hde hRpos hRle hpr hm hm'
  -- Logarithmic coordinates.
  set a : ℝ := Real.logb 2 eta with hadef
  set d : ℝ := Real.logb 2 delta with hddef
  set rho : ℝ := Real.logb 2 R with hrhodef
  have ha0 : a < 0 := Real.logb_neg hb2 hepos heta1
  have hd0 : d < 0 := Real.logb_neg hb2 hdpos hd1'
  have hLam : Real.logb 2 (1 / delta) = -d := by rw [one_div, Real.logb_inv, hddef]
  have hde_log : (2 - eps) * d ≤ a := by
    have h := Real.logb_le_logb_of_le hb2
      (show (0 : ℝ) < delta ^ (2 - eps) by positivity) hde
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hdpos] at h
  have hrho_val : rho = -(80 : ℝ) / eps ^ 2 + (1 + eps / 4) * a - d := by
    rw [hrhodef, hRdef, Real.logb_div (by positivity) hdpos.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hepos]
  -- Equation (11) in logarithmic form.
  have hLHSlog : Real.logb 2
        (eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) * delta ^ (2 * m)))
      = (2 * (m : ℝ) + 1) * a - (4 * (m : ℝ) ^ 2 + 11 * (m : ℝ) + 3) - 2 * (m : ℝ) * d := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one hb2]
    push_cast
    ring
  have hRHSlog : Real.logb 2 (R ^ (2 * m) * (eta / R ^ 2) ^ r)
      = 2 * (m : ℝ) * rho + (r : ℝ) * (a - 2 * rho) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_div hepos.ne' (by positivity), Real.logb_pow]
    push_cast
    ring
  have h11log : (2 * (m : ℝ) + 1) * a - (4 * (m : ℝ) ^ 2 + 11 * (m : ℝ) + 3) - 2 * (m : ℝ) * d
      ≤ 2 * (m : ℝ) * rho + (r : ℝ) * (a - 2 * rho) := by
    have h := Real.logb_le_logb_of_le hb2
      (show (0 : ℝ) < eta ^ (2 * m + 1)
          / ((2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) * delta ^ (2 * m)) by positivity) h11
    rwa [hLHSlog, hRHSlog] at h
  -- Proposition 6.7: `r ≠ m`.
  have hrne : r ≠ m := by
    intro hEq
    refine prop67_log (m := m) heps0 heps1 hm hm' (by norm_num)
      (eps_sq_mul_C_lt heps0 heps1 hm hm')
      (Lam := Real.logb 2 (1 / delta)) (by rw [hLam, neg_neg]) hepscond hde_log ?_
    have hcast : (r : ℝ) = (m : ℝ) := by rw [hEq]
    rw [hcast] at h11log
    nlinarith [h11log]
  have hrm1 : (r : ℝ) ≤ (m : ℝ) - 1 := by
    have : r + 1 ≤ m := by omega
    have hc : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr this
    push_cast at hc
    linarith
  -- The two cases at the end of §6.3.
  have hfin := section63_log (m := m) (r := r) heps0 heps1 hm hm' (by norm_num)
    (eps_sq_mul_C_lt heps0 heps1 hm hm') hd0 ha0 hde_log
    (Nat.cast_nonneg r) hrm1 h11log
  rw [hrho_val] at hfin
  have hepssq : (0 : ℝ) < eps ^ 2 := by positivity
  field_simp at hfin
  linarith

/-- **TR17-094 Theorem 3.7**, with the hypotheses the printed statement omits
supplied from Theorem 7.17; see `Grassmann/NonExpanding/ERRATA.md` E52.  There is `ℓ₀` such that
for `ℓ ≥ ℓ₀` and `k ≥ 60ℓ⁴ + 10log₂(1/δ) + ℓ`, a Boolean `F` of density `δ > 0` with level-two
weight `η > 2^17 δ^{4/3}` is not `(2, 2^{-52}(η/δ)³)`-pseudorandom. -/
theorem theorem37 :
    ∃ ell0 : ℕ,
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        ell0 ≤ ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eta : ℝ, grMu F = delta → levelWeight Fc 2 = eta → 0 < delta →
          60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ)
            ≤ (Module.finrank F2 W : ℝ) →
          (2 : ℝ) ^ (17 : ℕ) * delta ^ ((4 : ℝ) / 3) < eta →
          ¬ PseudorandomFun ell 2 ((2 : ℝ) ^ (-(52 : ℤ)) * (eta / delta) ^ 3) F := by
  -- §7.5's Theorem 7.17 plus §E.2's `theorem717_implies_theorem37`.
  obtain ⟨c0, _, h34⟩ := corollary34
  refine ⟨max 12 ⌈c0⌉₊, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eta hmu heta hdpos hdim hbig hpr
  have hell12 : 12 ≤ ell := le_trans (le_max_left _ _) hell
  have hceil : ⌈c0⌉₊ ≤ ell := le_trans (le_max_right _ _) hell
  have hc0 : c0 ≤ (ell : ℝ) := by
    have h1 : c0 ≤ (⌈c0⌉₊ : ℝ) := Nat.le_ceil c0
    have h2 : ((⌈c0⌉₊ : ℕ) : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hceil
    linarith
  have hepos : 0 < eta := lt_trans (by positivity) hbig
  set eps : ℝ := (2 : ℝ) ^ (-(52 : ℤ)) * (eta / delta) ^ 3 with hepsdef
  have hepspos : 0 < eps := by rw [hepsdef]; positivity
  rcases lt_or_ge eps delta with hde | hde
  · -- `ε < δ`: pseudorandomness upgrades to `(2, δ)`, and Theorem 7.17 at `ε = δ`
    -- contradicts the threshold `2^17 δ^{4/3} < η` outright.
    have h717 := theorem717 (V := W) (ell := ell) h34 hc0 (by omega) hbool hFc hmu hdpos
      (le_refl delta) hdim (hpr.mono_eps (le_of_lt hde))
    rw [heta] at h717
    have hsplit : delta * delta ^ ((1 : ℝ) / 3) = delta ^ ((4 : ℝ) / 3) := by
      have h1 : delta * delta ^ ((1 : ℝ) / 3)
          = delta ^ ((1 : ℝ)) * delta ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hdpos]
      norm_num
    rw [mul_assoc, hsplit] at h717
    linarith
  · -- Theorem 7.17 applies directly; §E.2 turns its bound into a contradiction.
    have h717 := theorem717 (V := W) (ell := ell) h34 hc0 (by omega) hbool hFc hmu hdpos
      hde hdim hpr
    rw [heta] at h717
    refine theorem717_implies_theorem37 (c := eps ^ ((1 : ℝ) / 3)) hdpos hepos ?_ hepsdef
      h717
    rw [← Real.rpow_natCast (eps ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (le_of_lt hepspos)]
    norm_num

/-! ## §1: Hypothesis 1.7 and the informal main results -/

section Section1

/-- **TR17-094 Hypothesis 1.7**: for every `η > 0` there are `δ, ε > 0` and `r` such that,
for all large enough `ℓ` and then all large enough `m`, every `(r, ε)`-pseudorandom set `S` of
vertices of `G(F₂^{ℓ+m}, ℓ)` with density at most `δ` has expansion at least `1 - η`.

The paper poses this as an open question. Khot, Minzer and Safra (ECCC TR18-006) proved it;
`hypothesis17` below derives this statement from their Theorem 1.8. -/
def Hypothesis17 : Prop :=
  ∀ eta : ℝ, 0 < eta →
    ∃ (delta eps : ℝ) (r : ℕ), 0 < delta ∧ 0 < eps ∧
      ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
        ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
          ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
            Module.finrank F2 W = ell + m →
            ∀ S : Finset (GrVertex ell W), grDensity S ≤ delta →
              GrPseudorandom S r eps → 1 - eta ≤ grExpansion m S

/-- **TR17-094's Hypothesis 1.7 holds**, by Theorem 1.8 of Khot–Minzer–Safra (ECCC TR18-006,
`Grassmann.Pseudorandom.theorem18`).  Theorems 1.8 and 1.9 below (expansion `3/4` under
`(1, ε)`-pseudorandomness and `7/8` under `(2, ε)`, which are what TR17-094 itself proves)
are this paper's own results, proved by its own argument.

Two mismatches between the two statements, and how each is absorbed:

* TR18-006 is *contrapositive*: it takes `Φ(S) ≤ α` and produces a zoom pair on which `S`
  is dense, where Hypothesis 1.7 assumes pseudorandomness and concludes `Φ(S) ≥ 1 - η`.
  Taking `α = 1 - η` matches the two, but the produced density `ε ≤ μ_{A,B}(S)` and
  pseudorandomness's `μ_{A,B}(S) ≤ ε` are both *non-strict*, so at the same `ε` they are
  consistent rather than contradictory.  Halving — asserting `(r, ε/2)`-pseudorandomness —
  makes them contradict, which is why `eps / 2` appears in the proof.
* Hypothesis 1.7 also asks `S` to be small (`grDensity S ≤ δ`).  TR18-006 needs no density
  bound at all, so the proof takes `δ = 1`, which every `S` satisfies. -/
theorem hypothesis17 : Hypothesis17.{u} := by
  intro eta heta
  rcases le_or_gt 1 eta with h1 | h1
  · -- For `η ≥ 1` the conclusion `1 - η ≤ Φ(S)` holds trivially, since `Φ ≥ 0`.
    exact ⟨1, 1, 0, one_pos, one_pos, 0, fun ell _ => ⟨0, fun m _ W _ _ _ _ hk S _ _ => by
      have := grExpansion_nonneg (V := W) (ell := ell) hk S
      linarith⟩⟩
  obtain ⟨eps, r, heps, ell0, hmain⟩ :=
    Grassmann.Pseudorandom.theorem18.{u} (α := 1 - eta) (by linarith) (by linarith)
  refine ⟨1, eps / 2, r, one_pos, by linarith, ell0, fun ell hell => ?_⟩
  obtain ⟨m0, hm⟩ := hmain ell hell
  refine ⟨m0, fun m hmm W _ _ _ _ hk S _ hpr => ?_⟩
  by_contra hcon
  -- `Φ(S) < 1 - η` feeds Theorem 1.8, whose zoom pair is dense; pseudorandomness caps it.
  obtain ⟨A, B, hAB, hbudget, hdense⟩ :=
    hm m hmm W hk S (le_of_lt (lt_of_not_ge hcon))
  have hcap := hpr A B hAB hbudget
  linarith

/-! ### The quantifier order in Theorems 1.8 and 1.9

The printed statements say "For sufficiently small `δ, η > 0`, there exists `ε > 0` …".
Read as two independent thresholds that is false, and the paper says why three pages
earlier: `Φ(S) ≤ 1 - δ` always, so a set of density `δ` can never have expansion
`≥ 3/4 - η` unless `δ ≲ η`.  The smallness of `δ` must therefore be allowed to depend on
`η`.  See `Grassmann/NonExpanding/ERRATA.md` E58.

The two theorems below take the reading `∀ η, ∃ δ₀, ∀ δ ≤ δ₀, ∃ ε, …`.  The inequalities
`expansion_ge_of_levelOne_cap` and `expansion_ge_of_levelTwo_cap` in
`Grassmann.NonExpanding.Weights` give the exact bound behind each, with no `o(1)`:

* level one:  `Φ(S) ≥ 3/4 - (3/4)δ - (1/4)(W^{=1}/δ)`;
* level two:  `Φ(S) ≥ 7/8 - (7/8)δ - (3/8)(W^{=1}/δ) - (1/8)(W^{=2}/δ)`.
-/

/-- **TR17-094 Theorem 1.8**, the informal version of Theorems 3.3 and 3.5: for every `η > 0`
there is `δ₀ > 0` such that for every `0 < δ ≤ δ₀` there is `ε > 0` with the following
property. For all large enough `ℓ` and then all large enough `m`, every set `S` of density `δ`
in `G(F₂^{ℓ+m}, ℓ)` whose indicator is `(1, ε)`-pseudorandom has expansion at least `3/4 - η`. -/
theorem theorem18_expansion :
    ∀ eta : ℝ, 0 < eta →
      ∃ delta0 : ℝ, 0 < delta0 ∧
        ∀ delta : ℝ, 0 < delta → delta ≤ delta0 →
          ∃ eps : ℝ, 0 < eps ∧
            ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
              ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
                ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
                  Module.finrank F2 W = ell + m →
                  ∀ S : Finset (GrVertex ell W), grDensity S = delta →
                    PseudorandomFun ell 1 eps (grIndicator S) →
                    3 / 4 - eta ≤ grExpansion m S := by
  -- Apply `expansion_ge_of_levelOne_cap` with Corollary 3.4's cap
  -- `W^{=1} ≤ √(200ε)·δ`, with `Fc` from `exists_levelDecomposition`.
  intro eta heta
  obtain ⟨c0, hc0, h34⟩ := corollary34
  -- `ε = η²/50` makes `√(200ε) = 2η`, so the level-one loss is `η/2`;
  -- `δ ≤ η/3` makes the density loss at most `η/4`;
  -- `δ ≤ (η²/225)^{3/2}` is Corollary 3.4's threshold `ε ≥ (9/2)δ^{2/3}`.
  refine ⟨min (eta / 3) ((eta ^ 2 / 225) ^ ((3 : ℝ) / 2)), by positivity, ?_⟩
  intro delta hdpos hdle
  have hd3 : delta ≤ eta / 3 := le_trans hdle (min_le_left _ _)
  have hd225 : delta ≤ (eta ^ 2 / 225) ^ ((3 : ℝ) / 2) := le_trans hdle (min_le_right _ _)
  refine ⟨eta ^ 2 / 50, by positivity, 11, ?_⟩
  intro ell hell
  refine ⟨⌈(5 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0⌉₊ + (7 * ell ^ 2 + 1), ?_⟩
  intro m hm W _ _ _ _ hk S hd hpr
  -- The two dimension side conditions.
  have hcast : ((⌈(5 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0⌉₊ : ℕ) : ℝ)
      ≥ (5 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 := Nat.le_ceil _
  have hmle : ((⌈(5 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_add_right_le hm
  have hdim : (6 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0
      ≤ (Module.finrank F2 W : ℝ) := by
    rw [hk]
    push_cast
    linarith
  have hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 W := by rw [hk]; omega
  -- Corollary 3.4's threshold, from `δ ≤ (η²/225)^{3/2}`.
  have heps : (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eta ^ 2 / 50 := by
    have hmono : delta ^ ((2 : ℝ) / 3)
        ≤ ((eta ^ 2 / 225) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (le_of_lt hdpos) hd225 (by norm_num)
    have hcollapse : ((eta ^ 2 / 225) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = eta ^ 2 / 225 := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ eta ^ 2 / 225)]
      norm_num
    rw [hcollapse] at hmono
    linarith
  -- The level-one cap.
  obtain ⟨Fc, hFc⟩ := exists_levelDecomposition (V := W) (ell := ell) (grIndicator S)
  have hbool : ∀ L, grIndicator S L = 0 ∨ grIndicator S L = 1 := by
    intro L
    unfold grIndicator
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hmu : grMu (grIndicator S) = delta := by rw [grMu_grIndicator, hd]
  have hcap := h34 W ell (by omega) (grIndicator S) hbool Fc hFc delta (eta ^ 2 / 50)
    hmu hdpos hdim heps hpr
  have hsqrt : Real.sqrt (200 * (eta ^ 2 / 50)) = 2 * eta := by
    rw [show (200 : ℝ) * (eta ^ 2 / 50) = (2 * eta) ^ 2 from by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt] at hcap
  -- Apply the level-one expansion bound.
  have hSne : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | h
    · rw [grDensity, Finset.card_empty] at hd
      simp only [Nat.cast_zero, zero_div] at hd
      exact absurd hd.symm (ne_of_gt hdpos)
    · exact h
  have hexp := expansion_ge_of_levelOne_cap (V := W) (ell := ell) (m := m) (by omega) hk
    (by omega) hspec hSne hd hFc hcap
  -- `3/4 - (3/4)δ - (1/4)(2ηδ/δ) ≥ 3/4 - η/4 - η/2 ≥ 3/4 - η`.
  have hdiv : 2 * eta * delta / delta = 2 * eta := by
    field_simp
  rw [hdiv] at hexp
  linarith

/-- **TR17-094 Theorem 1.9**, the informal version of Theorem 3.7: for every `η > 0` there is
`δ₀ > 0` such that for every `0 < δ ≤ δ₀` there is `ε > 0` with the following property. For
all large enough `ℓ` and then all large enough `m`, every set `S` of density `δ` in
`G(F₂^{ℓ+m}, ℓ)` whose indicator is `(2, ε)`-pseudorandom has expansion at least `7/8 - η`. -/
theorem theorem19_expansion :
    ∀ eta : ℝ, 0 < eta →
      ∃ delta0 : ℝ, 0 < delta0 ∧
        ∀ delta : ℝ, 0 < delta → delta ≤ delta0 →
          ∃ eps : ℝ, 0 < eps ∧
            ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
              ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
                ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
                  Module.finrank F2 W = ell + m →
                  ∀ S : Finset (GrVertex ell W), grDensity S = delta →
                    PseudorandomFun ell 2 eps (grIndicator S) →
                    7 / 8 - eta ≤ grExpansion m S := by
  -- Apply `expansion_ge_of_levelTwo_cap`, with Theorem 3.7's cap on `W^{=2}` and, through
  -- Claim 7.8, which turns `(2,ε)`- into `(1,ε)`-pseudorandomness — Corollary 3.4's cap
  -- on `W^{=1}`.
  intro eta heta
  obtain ⟨c0, hc0, h34⟩ := corollary34
  obtain ⟨ell1, h37⟩ := theorem37
  -- `ε = min(η²/450, η³/2^46)`: the first makes the level-one loss `η/4`, the second makes
  -- Theorem 3.7's alternative case give `W^{=2}/δ < 4η`.
  set eps0 : ℝ := min (eta ^ 2 / 450) (eta ^ 3 / 2 ^ 46) with heps0
  have heps0pos : 0 < eps0 := by rw [heps0]; positivity
  refine ⟨min (min 1 (min (2 * eta / 7) ((eta / 2 ^ 15) ^ 3)))
    ((2 * eps0 / 9) ^ ((3 : ℝ) / 2)), by positivity, ?_⟩
  intro delta hdpos hdle
  have hd1 : delta ≤ 1 := le_trans hdle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd7 : delta ≤ 2 * eta / 7 :=
    le_trans hdle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hd15 : delta ≤ (eta / 2 ^ 15) ^ 3 :=
    le_trans hdle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hd9 : delta ≤ (2 * eps0 / 9) ^ ((3 : ℝ) / 2) := le_trans hdle (min_le_right _ _)
  refine ⟨eps0, heps0pos, max 11 ell1, ?_⟩
  intro ell hell
  have hell11 : 11 ≤ ell := le_trans (le_max_left _ _) hell
  have hell1 : ell1 ≤ ell := le_trans (le_max_right _ _) hell
  refine ⟨⌈60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ) + 6 * (ell : ℝ)
    + 3 * Real.logb 2 (1 / delta) + c0⌉₊ + (7 * ell ^ 2 + 1), ?_⟩
  intro m hm W _ _ _ _ hk S hd hpr2
  -- The dimension side conditions.
  have hlogd : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  have hcast : ((⌈60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ) + 6 * (ell : ℝ)
      + 3 * Real.logb 2 (1 / delta) + c0⌉₊ : ℕ) : ℝ)
      ≥ 60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ) + 6 * (ell : ℝ)
        + 3 * Real.logb 2 (1 / delta) + c0 := Nat.le_ceil _
  have hmle : ((⌈60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ) + 6 * (ell : ℝ)
      + 3 * Real.logb 2 (1 / delta) + c0⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_add_right_le hm
  have hkR : ((Module.finrank F2 W : ℕ) : ℝ) = (ell : ℝ) + (m : ℝ) := by rw [hk]; push_cast; ring
  have hdim37 : 60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ)
      ≤ (Module.finrank F2 W : ℝ) := by
    rw [hkR]
    have : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
    linarith
  have hdim34 : (6 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0
      ≤ (Module.finrank F2 W : ℝ) := by
    rw [hkR]
    have h4 : (0 : ℝ) ≤ 27 * (ell : ℝ) ^ 4 := by positivity
    linarith
  have hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 W := by rw [hk]; omega
  -- The level decomposition, and the two caps.
  obtain ⟨Fc, hFc⟩ := exists_levelDecomposition (V := W) (ell := ell) (grIndicator S)
  have hbool : ∀ L, grIndicator S L = 0 ∨ grIndicator S L = 1 := by
    intro L
    unfold grIndicator
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hmu : grMu (grIndicator S) = delta := by rw [grMu_grIndicator, hd]
  have hpr1 : PseudorandomFun ell 1 eps0 (grIndicator S) := claim78 (by omega) (grIndicator S) hpr2
  have heps34 : (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps0 := by
    have hmono : delta ^ ((2 : ℝ) / 3)
        ≤ ((2 * eps0 / 9) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (le_of_lt hdpos) hd9 (by norm_num)
    have hcollapse : ((2 * eps0 / 9) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = 2 * eps0 / 9 := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * eps0 / 9)]
      norm_num
    rw [hcollapse] at hmono
    linarith
  have hcap1 := h34 W ell (by omega) (grIndicator S) hbool Fc hFc delta eps0
    hmu hdpos hdim34 heps34 hpr1
  -- The level-two cap `W^{=2} ≤ 4ηδ`, by cases on Theorem 3.7's threshold.
  have hcube : delta ^ ((1 : ℝ) / 3) ≤ eta / 2 ^ 15 := by
    have hmono : delta ^ ((1 : ℝ) / 3) ≤ ((eta / 2 ^ 15) ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (le_of_lt hdpos) hd15 (by norm_num)
    have hcollapse : ((eta / 2 ^ 15) ^ 3) ^ ((1 : ℝ) / 3) = eta / 2 ^ 15 := by
      rw [← Real.rpow_natCast (eta / 2 ^ 15) 3,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ eta / 2 ^ 15)]
      norm_num
    rwa [hcollapse] at hmono
  have hcap2 : levelWeight Fc 2 ≤ 4 * eta * delta := by
    by_cases hcase : (2 : ℝ) ^ (17 : ℕ) * delta ^ ((4 : ℝ) / 3) < levelWeight Fc 2
    · -- Theorem 3.7 applies, so `ε` must exceed `2^{-52}(W^{=2}/δ)³`.
      have hno := h37 W ell hell1 (grIndicator S) hbool Fc hFc delta (levelWeight Fc 2)
        hmu rfl hdpos hdim37 hcase
      have hlt : (2 : ℝ) ^ (-(52 : ℤ)) * (levelWeight Fc 2 / delta) ^ 3 < eps0 := by
        by_contra hcon
        push Not at hcon
        exact hno (hpr2.mono_eps hcon)
      have h46 : eps0 ≤ eta ^ 3 / 2 ^ 46 := le_trans (min_le_right _ _) (le_refl _)
      have hzp : (2 : ℝ) ^ (-(52 : ℤ)) = 1 / 2 ^ (52 : ℕ) := by norm_num
      rw [hzp] at hlt
      have hcube3 : (levelWeight Fc 2 / delta) ^ 3 < (4 * eta) ^ 3 := by nlinarith
      have hlt' : levelWeight Fc 2 / delta < 4 * eta :=
        lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube3
      rw [div_lt_iff₀ hdpos] at hlt'
      linarith
    · -- Otherwise `W^{=2} ≤ 2^17 δ^{4/3} = 2^17 δ · δ^{1/3} ≤ 4ηδ`.
      push Not at hcase
      have hsplit : delta ^ ((4 : ℝ) / 3) = delta * delta ^ ((1 : ℝ) / 3) := by
        have h1 : delta * delta ^ ((1 : ℝ) / 3)
            = delta ^ ((1 : ℝ)) * delta ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hdpos]
        norm_num
      rw [hsplit] at hcase
      nlinarith [hcube, hdpos.le, Real.rpow_pos_of_pos hdpos ((1 : ℝ) / 3)]
  -- Apply the level-two expansion bound.
  have hSne : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | h
    · rw [grDensity, Finset.card_empty] at hd
      simp only [Nat.cast_zero, zero_div] at hd
      exact absurd hd.symm (ne_of_gt hdpos)
    · exact h
  have hexp := expansion_ge_of_levelTwo_cap (V := W) (ell := ell) (m := m) (by omega) hk
    (by omega) hspec hSne hd hFc hcap1 hcap2
  have hdiv1 : Real.sqrt (200 * eps0) * delta / delta = Real.sqrt (200 * eps0) := by field_simp
  have hdiv2 : 4 * eta * delta / delta = 4 * eta := by field_simp
  rw [hdiv1, hdiv2] at hexp
  -- `√(200ε) ≤ 2η/3` because `ε ≤ η²/450`.
  have hs : Real.sqrt (200 * eps0) ≤ 2 * eta / 3 := by
    have h450 : eps0 ≤ eta ^ 2 / 450 := min_le_left _ _
    have hle : 200 * eps0 ≤ (2 * eta / 3) ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at h
  linarith

/-- **TR17-094 Theorem 3.6**.  A matching example: there are constants `c₁ ≤ c₁'`, `c₂`,
`c₃ > 0` such that for every `0 < δ ≤ 1/4`, all large enough `ℓ` and then all large enough
`m`, some set `S` has density between `c₁δ` and `c₁'δ`, level-one weight at least `c₂δ²`, and a
`(1, c₃ 2^{-ℓ/2})`-pseudorandom indicator.  So `δ²` weight on the first level is necessary to
conclude non-pseudorandomness, and Theorem 3.5 is tight in that respect.

The density conclusion is stated as a two-sided `Θ(δ)` bound, matching the paper's gloss and
the correction recorded in erratum E78.
An exact equality `grDensity S = c₁·δ` would be false: the left side is rational, whereas
`c₁` is fixed before the universally quantified `δ`, so an irrational choice of `c₁·δ`
cannot be attained by any finite Grassmann graph.

The parameter `δ` also has to be bounded above.  Since `μ(S) ≤ 1`, the lower bound
`c₁δ ≤ μ(S)` is impossible for sufficiently large `δ`; the theorem therefore assumes
`delta ≤ 1/4`.

The proof is `appendixC_engine` (in `Grassmann.NonExpanding.Appendix.C`) run at `min δ (1/16)`:
Appendix C's argument needs `2δ ≤ 1/8` for Proposition C.3, and shrinking `δ` by a factor of at
most `4` costs only constants.  The constants produced are
`c₁ = 1/8`, `c₁' = 3`, `c₂ = 1/16384`, `c₃ = 2`. -/
theorem theorem36 :
    ∃ c1 c1' c2 c3 : ℝ, 0 < c1 ∧ c1 ≤ c1' ∧ 0 < c2 ∧ 0 < c3 ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 / 4 →
        ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
          ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
            ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
              Module.finrank F2 W = ell + m →
              ∃ (S : Finset (GrVertex ell W)) (Fc : ℕ → GrVertex ell W → ℝ),
                IsLevelFamily ell (grIndicator S) Fc ∧
                c1 * delta ≤ grDensity S ∧ grDensity S ≤ c1' * delta ∧
                c2 * delta ^ 2 ≤ levelWeight Fc 1 ∧
                PseudorandomFun ell 1 (c3 * (2 : ℝ) ^ (-(ell : ℝ) / 2)) (grIndicator S) := by
  classical
  refine ⟨1 / 8, 3, 1 / 16384, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro delta hd0 hd4
  set d : ℝ := min delta (1 / 16) with hddef
  have hd0' : 0 < d := lt_min hd0 (by norm_num)
  have hd16 : d ≤ 1 / 16 := min_le_right _ _
  have hdle : d ≤ delta := min_le_left _ _
  have hdge : delta / 4 ≤ d := by
    rw [hddef, le_min_iff]
    constructor <;> linarith
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (1024 / d ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max n1 2, ?_⟩
  intro ell hell0
  have hell : 2 ≤ ell := le_trans (le_max_right _ _) hell0
  have hpowlt : (1024 : ℝ) / d ^ 2 < (2 : ℝ) ^ ell := by
    refine lt_of_lt_of_le hn1 ?_
    exact pow_le_pow_right₀ (by norm_num) (le_trans (le_max_left _ _) hell0)
  have hsq : 32 / d ≤ Real.sqrt ((2 : ℝ) ^ ell) := by
    have hnn : (0 : ℝ) ≤ 32 / d := by positivity
    rw [show (32 : ℝ) / d = Real.sqrt ((32 / d) ^ 2) from (Real.sqrt_sq hnn).symm]
    refine Real.sqrt_le_sqrt ?_
    have : (32 / d) ^ 2 = 1024 / d ^ 2 := by
      rw [div_pow]
      norm_num
    rw [this]
    linarith
  obtain ⟨n2, hn2⟩ := pow_unbounded_of_one_lt
    (4096 * ((2 : ℝ) ^ ell * (2 : ℝ) ^ (13 * ell ^ 4)) / d ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * n2 + 27 * ell ^ 4 + 8 * ell + 8, ?_⟩
  intro m hm W _ _ _ _ hdim
  have hk8 : 8 * ell + 8 ≤ Module.finrank F2 W := by omega
  have hk27 : 27 * ell ^ 4 ≤ Module.finrank F2 W := by omega
  have hhalf : n2 ≤ Module.finrank F2 W / 2 := by omega
  have herr : (2 : ℝ) ^ ell
      * (4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 W / 2))
    ≤ d ^ 2 / 1024 := by
    have hZ : 4096 * ((2 : ℝ) ^ ell * (2 : ℝ) ^ (13 * ell ^ 4)) / d ^ 2
        < (2 : ℝ) ^ (Module.finrank F2 W / 2) := by
      refine lt_of_lt_of_le hn2 ?_
      exact pow_le_pow_right₀ (by norm_num) hhalf
    have hZpos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank F2 W / 2) := by positivity
    have hZ' : 4096 * ((2 : ℝ) ^ ell * (2 : ℝ) ^ (13 * ell ^ 4))
        < (2 : ℝ) ^ (Module.finrank F2 W / 2) * d ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hZ
      linarith
    have hgoal : (2 : ℝ) ^ ell
        * (4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 W / 2))
        = (4 * ((2 : ℝ) ^ ell * (2 : ℝ) ^ (13 * ell ^ 4)))
          / (2 : ℝ) ^ (Module.finrank F2 W / 2) := by
      field_simp
    rw [hgoal, div_le_div_iff₀ hZpos (by norm_num)]
    nlinarith [hZ']
  obtain ⟨S, hlo, hhi, hE, hpr⟩ := appendixC_engine (V := W) hell hd0' hd16 hk8 hsq
  obtain ⟨Fc, hFc1, hFc2⟩ := exists_levelDecomposition (V := W) (ell := ell) (grIndicator S)
  have hFc : IsLevelFamily ell (grIndicator S) Fc := ⟨hFc1, hFc2⟩
  have hw := levelWeight_lower (V := W) hell hk27 hFc hE herr
  refine ⟨S, Fc, hFc, ?_, ?_, ?_, hpr⟩
  · linarith
  · linarith
  · have hsq2 : delta ^ 2 ≤ 16 * d ^ 2 := by nlinarith
    linarith

end Section1

end Grassmann.NonExpanding
