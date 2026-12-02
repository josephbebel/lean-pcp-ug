import Grassmann.NonExpanding.Level1.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The level-one argument for Theorem 3.3 (TR17-094 §5.2–§5.4)

This file proves Theorem 3.3 and Corollary 3.4 of Dinur, Khot, Kindler, Minzer and Safra,
*On Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC TR17-094): a Boolean function `F`
on `ℓ`-dimensional subspaces of density `δ` whose level-one weight `η` is at least `30 δ^{4/3}`
has a zoom-in or a zoom-out on which its density rises by `η²/(100δ²)`.

Lemma 5.6 (§5.2) opens the fourth moment `E_L[F_{=1}[L]⁴]` as a sum over quadruples of points of
`L`, partitioned by their linear dependencies.  The terms `A₁, …, A₆` of equation (4) are: the
diagonal `A₁ = [ℓ 1] E_x[f⁴]`, the "paired" terms `A₂, A₃, A₆` which are `O(η²)`, the
dependent term `A₄` (three independent points and a fourth in their span), and the fully
independent `A₅`, which vanishes because `f_{=1}` has mean zero.  So either `A₁` or `A₄` must be
large.

Lemma 5.7 (§5.3) converts the `A₄` alternative into a zoom-out: the third-order correlation
`E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)] = ∑_φ f̂(φ)⁴` is large, so some single Fourier coefficient is
large, and by Lemma 4.2 that is a hyperplane on which `F` is denser.

Section 5.4 puts the two together to prove Theorem 3.3 (`theorem33_dichotomy`, `theorem33`),
and Corollary 3.4 (`corollary34`) is its contrapositive.

## Main results

* `equation4`: equation (4) with the bounds of §5.2 applied.
* `lemma56`, `lemma57`: Lemmas 5.6 and 5.7.
* `level1_zoomIn_of_fourthMoment`: the first alternative of Lemma 5.6 gives a heavy zoom-in.
* `theorem33_dichotomy`, `theorem33`, `corollary34`: Theorem 3.3 and Corollary 3.4.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Level1

variable [Fintype V] [DecidableEq V]

/-! ### The constant `c₀` of Lemmas 5.6 and 5.7 is quantified first

As for Theorem 3.3, the paper's `c₀` has to be quantified outside the ambient space, or the
dimension hypothesis is vacuous.  Both lemmas therefore open with `∃ c₀ > 0` and then quantify
over the space `W`.
-/

/-- **TR17-094 equation (4)**, with the bounds of §5.2 applied: for `ℓ > 10`, Boolean `F` with
level-one weight `η`, any `δ > 0` with `η ≥ 30δ^{4/3}`, and `k ≥ 6ℓ + 2 log₂(1/η) + 20`,
`E_L[F_{=1}[L]⁴] ≤ [ℓ 1]·E_x[f_{=1}⁴] + [ℓ 1]³·E_{x,y,z}[f_{=1}(x)f_{=1}(y)f_{=1}(z)f_{=1}(x+y+z)]
+ η⁵/(1024δ⁴)`.

Opening `E_L[F_{=1}[L]⁴]` over quadruples of points of `L` and partitioning by their linear
dependencies gives six terms `A₁, …, A₆`.  Of these, `A₁ = [ℓ 1]·E_x[f_{=1}⁴]` is the
diagonal; `A₄` is the dependent term, which §5.3 identifies with
`[ℓ 1]³·E_{x,y,z}[f_{=1}(x)f_{=1}(y)f_{=1}(z)f_{=1}(x+y+z)]`; `A₅ = 0` because `f_{=1}` has
mean zero (Lemma 2.19); and `|A₂|, |A₃|, |A₆| = O(η²)`, which `η ≥ 30δ^{4/3}` makes at most
half of Claim 5.4's lower bound `η⁵/(512δ⁴)`.

**Errata E65, E66** (`Grassmann/NonExpanding/ERRATA.md`).  The printed partition is incomplete:
it omits the quadruples `{x,x,y,z}` with `x, y, z` independent, and its six sums are displayed
without the expansion's multinomial coefficients.  Restoring them turns the `2η²` at the end of
§5.2 into `9η²`, which is why the hypothesis here is `30`, not the printed `15`.

Lemma 5.6, Theorem 3.3, Corollary 3.4 and Theorem 1.8 are derived from this inequality.
-/
theorem equation4 (hell : 10 < ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (heta : levelWeight Fc 1 = eta)
    (hdpos : 0 < delta) (hepos : 0 < eta)
    (hbig : 30 * delta ^ ((4 : ℝ) / 3) ≤ eta)
    (hdim : (6 * ell : ℝ) + 2 * Real.logb 2 (1 / eta) + 20
      ≤ (Module.finrank F2 V : ℝ)) :
    Probability.avg (fun L => Fc 1 L ^ 4)
      ≤ (gauss2 ell 1 : ℝ) * Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 4)
        + (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun p : V × V × V =>
            pointFun (fOne ell F) p.1 * pointFun (fOne ell F) p.2.1
              * pointFun (fOne ell F) p.2.2
              * pointFun (fOne ell F) (p.1 + p.2.1 + p.2.2))
        + eta ^ 5 / (1024 * delta ^ 4) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set g := fOne ell F with hgdef
  -- `η ≤ 1` makes `log₂(1/η) ≥ 0`, so `hdim` gives `6ℓ + 20 ≤ k`.
  have heta1 : eta ≤ 1 := by
    rw [← heta]
    exact levelWeight_one_le_one (by omega) hbool hFc
  have hlogb : 0 ≤ Real.logb 2 (1 / eta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hepos]; linarith)
  have hkbig : 6 * ell + 20 ≤ k := by
    have h : ((6 * ell + 20 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have hkl : ell < k := by omega
  -- The level-one objects.
  have hFc1 : Fc 1 = levelLift 1 ell g := levelFamily_one (by omega) hkl hFc
  have hzero : ∑ L1 : GrVertex 1 V, g L1 = 0 := sum_fOne_eq_zero (by omega) hkl F
  have hMg : ∀ L1, |g L1| ≤ 4 := abs_fOne_le_four (by omega) hkl hbool
  rw [hFc1]
  refine le_trans (avg_levelLift_pow_four_bound_sharp (by omega) (by omega) g hzero hMg) ?_
  -- Positivity of the Gaussian binomials involved.
  have hk1nn : (0 : ℝ) ≤ (gauss2 k 1 : ℝ) := by positivity
  have hk2pos : (0 : ℝ) < (gauss2 k 2 : ℝ) := by
    have := gauss2_pos (k := k) (i := 2) (by omega)
    exact_mod_cast this
  have hk2ne : (gauss2 k 2 : ℝ) ≠ 0 := ne_of_gt hk2pos
  have hk3pos : (0 : ℝ) < (gauss2 k 3 : ℝ) := by
    have := gauss2_pos (k := k) (i := 3) (by omega)
    exact_mod_cast this
  have hl1pos : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    have := gauss2_pos (k := ell) (i := 1) (by omega)
    exact_mod_cast this
  have hl2nn : (0 : ℝ) ≤ (gauss2 ell 2 : ℝ) := by positivity
  have hl3nn : (0 : ℝ) ≤ (gauss2 ell 3 : ℝ) := by positivity
  have hPpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- `∑ g² = [k 1] · E[g²]`.
  have : Nonempty (GrVertex 1 V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  set A : ℝ := Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) with hAdef
  have hcard1 : (Fintype.card (GrVertex 1 V) : ℝ) = (gauss2 k 1 : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hsum2 : ∑ L1 : GrVertex 1 V, g L1 ^ 2 = (gauss2 k 1 : ℝ) * A := by
    rw [hAdef, ← hcard1]
    exact sum_eq_card_mul_avg _
  have hAnn : (0 : ℝ) ≤ A := Probability.avg_nonneg fun L1 => sq_nonneg _
  have hA16 : A ≤ 16 := by
    have hbnd : ∀ L1 : GrVertex 1 V, |g L1 ^ 2| ≤ 16 := by
      intro L1
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (g L1), sq_abs (g L1), hMg L1]
    exact le_trans (le_abs_self _) (abs_avg_le (by norm_num) hbnd)
  have hsum4nn : (0 : ℝ) ≤ ∑ L1 : GrVertex 1 V, g L1 ^ 4 :=
    Finset.sum_nonneg fun L _ => by positivity
  have hsum4 : ∑ L1 : GrVertex 1 V, g L1 ^ 4 ≤ 256 * (gauss2 k 1 : ℝ) := by
    have h16 := sum_pow_four_le_sixteen_sum_sq g hMg
    rw [hsum2] at h16
    nlinarith [h16, hk1nn, hA16, hAnn]
  -- The dimension hypothesis, in multiplicative form.
  have hdimpow : (2 : ℝ) ^ (6 * ell + 20) ≤ eta ^ 2 * (2 : ℝ) ^ k := by
    refine dim_pow_bound_gen (6 * ell + 20) k eta hepos ?_
    push_cast
    linarith
  have hdimeta : (2 : ℝ) ^ (6 * ell + 20) ≤ eta * (2 : ℝ) ^ k :=
    le_mul_of_le_sq_mul hepos heta1 (by positivity) hdimpow
  -- `A₂`'s main term.
  have hA2 : (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ)
        * (9 * (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2)
      ≤ (21 / 2) * ((16641 / 16384) * eta ^ 2) := by
    have hrw : (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ)
          * (9 * (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2)
        = 9 * ((gauss2 ell 2 : ℝ) * (gauss2 k 1 : ℝ) ^ 2 / (gauss2 k 2 : ℝ)) * A ^ 2 := by
      rw [hsum2]
      field_simp
      try ring
    rw [hrw]
    refine equation4_A2_main (gauss2 ell 1 : ℝ) (gauss2 ell 2 : ℝ) (gauss2 k 1 : ℝ)
      (gauss2 k 2 : ℝ) A eta ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ k)
      hk2pos hl2nn hl1pos hAnn (le_of_lt hepos)
      (gauss2_one_sq_le_seven_two (by omega)) (gauss2_two_le_one_sq ell) ?_ (by positivity) ?_
    · have hcl := claim55 (V := V) (ell := ell) (by omega) hkl hbool hFc heta
      have := (abs_le.mp hcl).2
      rw [← hgdef, ← hAdef] at this
      linarith
    · -- `[ℓ 1]·2^{4ℓ}/2^k ≤ η/128`
      have hL1 : (gauss2 ell 1 : ℝ) ≤ (2 : ℝ) ^ ell := gauss2_one_le_two_pow ell
      rw [← mul_div_assoc, div_le_div_iff₀ hPpos (by norm_num : (0 : ℝ) < 128)]
      have e1 : (2 : ℝ) ^ ell * (2 : ℝ) ^ (4 * ell) * 128 = (2 : ℝ) ^ (5 * ell + 7) := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← pow_add, ← pow_add]
        congr 1
        omega
      have e2 : (2 : ℝ) ^ (5 * ell + 7) ≤ (2 : ℝ) ^ (6 * ell + 20) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [hL1, pow_pos (show (0 : ℝ) < 2 by norm_num) (4 * ell), e1, e2, hdimeta]
  -- `A₄`'s degenerate slop.
  have hE3 : (gauss2 ell 3 : ℝ) / (gauss2 k 3 : ℝ)
        * (891 * (4 : ℝ) ^ 4 * (gauss2 k 2 : ℝ))
      ≤ (3 / 20) * eta ^ 2 := by
    refine equation4_E3_bound _ (gauss2 ell 3 : ℝ) (gauss2 k 2 : ℝ) (gauss2 k 3 : ℝ)
      ((2 : ℝ) ^ k) eta ((2 : ℝ) ^ (3 * ell)) ((2 : ℝ) ^ (3 * ell + 20))
      hk3pos hl3nn (le_of_lt hk2pos) hPpos (by positivity) (by norm_num)
      (gauss2_two_mul_two_pow_le (by omega)) ?_ ?_ ?_
    · have hnat : gauss2 ell 3 ≤ 2 ^ (3 * ell) :=
        le_trans (gauss2_le_two_pow_tight ell 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hnat
    · have hcomb : (2 : ℝ) ^ (3 * ell) * (2 : ℝ) ^ (3 * ell + 20) = (2 : ℝ) ^ (6 * ell + 20) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hcomb]
      exact hdimpow
    · have hmono : (2 : ℝ) ^ (53 : ℕ) ≤ (2 : ℝ) ^ (3 * ell + 20) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h53 : (85155840 : ℝ) ≤ (2 : ℝ) ^ (53 : ℕ) := by norm_num
      linarith
  -- `A₂`'s `∑ g⁴` part.
  have hE2r : (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ)
        * (7 * ∑ L1 : GrVertex 1 V, g L1 ^ 4)
      ≤ (3 / 20) * eta ^ 2 := by
    refine equation4_E2rest_bound _ (gauss2 ell 2 : ℝ) (gauss2 k 1 : ℝ) (gauss2 k 2 : ℝ)
      (∑ L1 : GrVertex 1 V, g L1 ^ 4) ((2 : ℝ) ^ k) eta ((2 : ℝ) ^ (2 * ell))
      ((2 : ℝ) ^ (4 * ell + 20))
      hk2pos hl2nn hPpos (by positivity) rfl hsum4nn hsum4
      (gauss2_one_mul_two_pow_le (by omega)) ?_ ?_ ?_
    · have hnat : gauss2 ell 2 ≤ 2 ^ (2 * ell) :=
        le_trans (gauss2_le_two_pow_tight ell 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hnat
    · have hcomb : (2 : ℝ) ^ (2 * ell) * (2 : ℝ) ^ (4 * ell + 20) = (2 : ℝ) ^ (6 * ell + 20) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hcomb]
      exact hdimpow
    · have hmono : (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (4 * ell + 20) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h20 : (95574 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      linarith
  have hbud : (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ)
        * (9 * (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2)
      + ((gauss2 ell 3 : ℝ) / (gauss2 k 3 : ℝ) * (891 * (4 : ℝ) ^ 4 * (gauss2 k 2 : ℝ))
        + (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ) * (7 * ∑ L1 : GrVertex 1 V, g L1 ^ 4))
      ≤ 11 * eta ^ 2 :=
    equation4_budget eta _ _ hA2 (by linarith [hE3, hE2r])
  have hfin := final_chain eta delta _ hdpos (eta_cube_ge eta delta hdpos hbig) hbud
  have hsplit : (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ)
        * (9 * (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2
            + 7 * ∑ L1 : GrVertex 1 V, g L1 ^ 4)
      = (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ) * (9 * (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2)
        + (gauss2 ell 2 : ℝ) / (gauss2 k 2 : ℝ) * (7 * ∑ L1 : GrVertex 1 V, g L1 ^ 4) := by
    ring
  linarith [hfin, hsplit]

/-- **TR17-094 Lemma 5.6**.  There is `c₀ > 0` such that for Boolean `F` with
`η = W^{=1}[F] ≥ 30 δ^{4/3}`, `ℓ > 10` and `k ≥ 6ℓ + 2 log₂(1/η) + c₀`, at least one of

1. `E_x[f_{=1}⁴(x)] ≥ (1/2048) η⁵ / ([ℓ 1] δ⁴)`;
2. `E_{x,y,z}[f_{=1}(x) f_{=1}(y) f_{=1}(z) f_{=1}(x+y+z)] ≥ (1/2048) η⁵ / ([ℓ 1]³ δ⁴)`

holds.

**Errata E54, E66** (`Grassmann/NonExpanding/ERRATA.md`).  Lemma 5.6 is printed with
`η ≥ 15 δ^{4/3}` while Theorem 3.3 assumes `η ≥ 30 δ^{4/3}`.  E66 shows the `15` is a slip:
equation (4) is displayed without the multinomial coefficients of the expansion, and with them
restored the `2η²` at the end of §5.2 becomes `9η²`, which needs `η ≥ 20.95 δ^{4/3}`.  This
lemma and `equation4` therefore assume Theorem 3.3's constant `30`. -/
theorem lemma56 :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        10 < ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eta : ℝ, grMu F = delta → levelWeight Fc 1 = eta →
          0 < delta → 0 < eta →
          30 * delta ^ ((4 : ℝ) / 3) ≤ eta →
          (6 * ell : ℝ) + 2 * Real.logb 2 (1 / eta) + c0 ≤ (Module.finrank F2 W : ℝ) →
          (1 / 2048 : ℝ) * eta ^ 5 / ((gauss2 ell 1 : ℝ) * delta ^ 4)
              ≤ Probability.avg (fun L1 : GrVertex 1 W => fOne ell F L1 ^ 4)
            ∨ (1 / 2048 : ℝ) * eta ^ 5 / ((gauss2 ell 1 : ℝ) ^ 3 * delta ^ 4)
              ≤ Probability.avg (fun p : W × W × W =>
                  pointFun (fOne ell F) p.1 * pointFun (fOne ell F) p.2.1
                    * pointFun (fOne ell F) p.2.2
                    * pointFun (fOne ell F) (p.1 + p.2.1 + p.2.2)) := by
  refine ⟨20, by norm_num, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eta hmu heta hdpos hepos h15 hdim
  classical
  set A : ℝ := Probability.avg (fun L1 : GrVertex 1 W => fOne ell F L1 ^ 4) with hAdef
  set B : ℝ := Probability.avg (fun p : W × W × W =>
    pointFun (fOne ell F) p.1 * pointFun (fOne ell F) p.2.1
      * pointFun (fOne ell F) p.2.2
      * pointFun (fOne ell F) (p.1 + p.2.1 + p.2.2)) with hBdef
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (by omega : 1 ≤ ell)
  have h54 := claim54 (V := W) (ell := ell) (by omega) hbool hFc hmu heta hdpos hepos
  have h4 := equation4 (V := W) (ell := ell) hell hbool hFc heta hdpos hepos h15 hdim
  -- `[ℓ 1]·A + [ℓ 1]³·B ≥ η⁵/(1024 δ⁴)`.
  have hsum : eta ^ 5 / (1024 * delta ^ 4)
      ≤ (gauss2 ell 1 : ℝ) * A + (gauss2 ell 1 : ℝ) ^ 3 * B := by
    have hsplit : eta ^ 5 / (512 * delta ^ 4)
        = eta ^ 5 / (1024 * delta ^ 4) + eta ^ 5 / (1024 * delta ^ 4) := by
      field_simp
      ring
    linarith [h54, h4, hsplit]
  -- One of the two terms is at least half of the sum.
  rcases le_or_gt ((gauss2 ell 1 : ℝ) ^ 3 * B) ((gauss2 ell 1 : ℝ) * A) with hcase | hcase
  · refine Or.inl ?_
    have hhalf : eta ^ 5 / (2048 * delta ^ 4) ≤ (gauss2 ell 1 : ℝ) * A := by
      have hd : eta ^ 5 / (1024 * delta ^ 4)
          = 2 * (eta ^ 5 / (2048 * delta ^ 4)) := by
        field_simp
        ring
      linarith [hsum, hd]
    rw [hAdef] at hhalf ⊢
    rw [div_le_iff₀ (by positivity)] at hhalf ⊢
    · nlinarith [hhalf, hg1]
  · refine Or.inr ?_
    have hhalf : eta ^ 5 / (2048 * delta ^ 4) ≤ (gauss2 ell 1 : ℝ) ^ 3 * B := by
      have hd : eta ^ 5 / (1024 * delta ^ 4)
          = 2 * (eta ^ 5 / (2048 * delta ^ 4)) := by
        field_simp
        ring
      linarith [hsum, hd, hcase]
    rw [hBdef] at hhalf ⊢
    rw [div_le_iff₀ (by positivity)] at hhalf ⊢
    · nlinarith [hhalf, pow_pos hg1 3]

/-! ### Lemma 5.7's ingredients

The steps of the proof of Lemma 5.7, one named lemma per step:

* `zoomAvg_nonneg`: a zoom of a nonnegative function is nonnegative (this is what lets the
  absolute value be dropped at the end);
* `abs_fourierCoeff_sub_le`: `|f̂ - ĝ| ≤ ‖f - g‖_∞`, the transfer from `f_{=1}` to
  `f_{≈1}` given by Claim 2.26;
* `fourierCoeff_zero`: `f̂(0) = E[f]`, so a mean-zero `f` has `f̂(0) = 0` and the
  maximising character is nonzero;
* `avg_sq_pointFun_le`: `E_{x ∈ V}[f̃²] ≤ E_{L₁}[f²]`, since `f̃` extends `f` by `0`;
* `exists_fourier_sq_ge`: `∑_φ f̂⁴ ≤ (max_φ f̂²)·∑_φ f̂²`, so some `f̂(φ)²` is at least the
  ratio.
-/

omit [DecidableEq V] in
/-- A zoom of a nonnegative function is nonnegative — including on the empty slice, where
`avgOn` is `0` by convention. -/
theorem zoomAvg_nonneg (Q W : Submodule F2 V) {F : GrVertex ell V → ℝ}
    (hF : ∀ L, 0 ≤ F L) : 0 ≤ zoomAvg ell Q W F := by
  classical
  unfold zoomAvg Probability.avgOn
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun L _ => hF L) (Nat.cast_nonneg _)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem abs_f2Sign (a : F2) : |f2Sign a| = 1 := by
  unfold f2Sign
  split_ifs <;> norm_num

omit [DecidableEq V] in
/-- `|f̂(φ) - ĝ(φ)| ≤ ‖f - g‖_∞`: the Fourier coefficients move by at most the sup-norm
distance, since `|χ_φ| = 1`. See the norm comparison in source note E55. -/
theorem abs_fourierCoeff_sub_le {f g : V → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (h : ∀ x, |f x - g x| ≤ M) (φ : V →ₗ[F2] F2) :
    |fourierCoeff f φ - fourierCoeff g φ| ≤ M := by
  have hrw : fourierCoeff f φ - fourierCoeff g φ
      = Probability.avg (fun x : V => (f x - g x) * f2Sign (φ x)) := by
    unfold fourierCoeff Probability.avg
    rw [← sub_div, ← Finset.sum_sub_distrib]
    exact congrArg (· / (Fintype.card V : ℝ))
      (Finset.sum_congr rfl fun x _ => by ring)
  rw [hrw]
  refine abs_avg_le hM0 fun x => ?_
  rw [abs_mul, abs_f2Sign, mul_one]
  exact h x

omit [DecidableEq V] in
/-- `f̂(0) = E[f]`, because `χ_0 ≡ 1`. -/
theorem fourierCoeff_zero (f : V → ℝ) : fourierCoeff f 0 = Probability.avg f := by
  unfold fourierCoeff
  exact congrArg _ (funext fun x => by
    rw [show ((0 : V →ₗ[F2] F2) x) = 0 from rfl, f2Sign_zero, mul_one])

/-- `E_{x ∈ V}[f̃(x)²] ≤ E_{L₁}[f(L₁)²]`: the extension `f̃` of `f` to `V` by `f̃(0) = 0`
has the same total square mass spread over `2^k` rather than `2^k - 1` points. -/
theorem avg_sq_pointFun_le (hk : 0 < Module.finrank F2 V) (g : GrVertex 1 V → ℝ) :
    Probability.avg (fun x : V => pointFun g x ^ 2)
      ≤ Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) := by
  classical
  set k := Module.finrank F2 V with hkdef
  have hsq : ∀ x : V, pointFun g x ^ 2 = pointFun (fun L1 => g L1 ^ 2) x := by
    intro x
    unfold pointFun
    split_ifs
    · norm_num
    · rfl
  have hsum : ∑ x : V, pointFun g x ^ 2 = ∑ L1 : GrVertex 1 V, g L1 ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => hsq x, sum_pointFun]
  have hcV : (Fintype.card V : ℝ) = (2 : ℝ) ^ k := by
    have h : Nat.card V = 2 ^ k := card_eq_two_pow_finrank
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  have hc1 : (Fintype.card (GrVertex 1 V) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, gauss2_one_real]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_one] at this
    linarith
  have hS : (0 : ℝ) ≤ ∑ L1 : GrVertex 1 V, g L1 ^ 2 :=
    Finset.sum_nonneg fun L1 _ => sq_nonneg _
  unfold Probability.avg
  rw [hsum, hcV, hc1]
  exact div_le_div_of_nonneg_left hS hpos (by linarith)

omit [DecidableEq V] in
/-- `∑_φ f̂(φ)⁴ ≤ (max_φ f̂(φ)²)·∑_φ f̂(φ)²`, so some character carries square weight at
least the ratio.  This is the first step of the proof of Lemma 5.7. -/
theorem exists_fourier_sq_ge (f : V → ℝ) :
    ∃ φ : V →ₗ[F2] F2,
      ∑ ψ : V →ₗ[F2] F2, fourierCoeff f ψ ^ 4
        ≤ fourierCoeff f φ ^ 2 * ∑ ψ : V →ₗ[F2] F2, fourierCoeff f ψ ^ 2 := by
  classical
  have hne : (Finset.univ : Finset (V →ₗ[F2] F2)).Nonempty :=
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨φ, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V →ₗ[F2] F2))
      (fun ψ => fourierCoeff f ψ ^ 2) hne
  refine ⟨φ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ => ?_
  have h : fourierCoeff f ψ ^ 4 = fourierCoeff f ψ ^ 2 * fourierCoeff f ψ ^ 2 := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (hmax ψ (Finset.mem_univ _)) (sq_nonneg _)

omit [DecidableEq V] in
/-- A zoom-out of a nonnegative function is nonnegative. -/
theorem zoomOut_nonneg (W : Submodule F2 V) {F : GrVertex ell V → ℝ}
    (hF : ∀ L, 0 ≤ F L) : 0 ≤ zoomOut ell W F :=
  zoomAvg_nonneg ⊥ W hF

/-- The arithmetic step of the proof of Lemma 5.7: from `ε ≤ (3/2)·η·G²·P` one gets
`(529/400)·(ε/(2η))/G² ≤ P`, which is `|f̂(φ)| ≥ (23/20)·√(ε/(2η))/G` after taking roots.
The constant `23/20 < 2/√3` leaves room for the transfer error. -/
theorem lemma57_arith {eps eta G P : ℝ} (heta : 0 < eta) (hG : 0 < G) (hP : 0 ≤ P)
    (h : eps ≤ 3 / 2 * eta * G ^ 2 * P) :
    529 / 400 * (eps / (2 * eta)) / G ^ 2 ≤ P := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < G ^ 2)]
  have h2 : 529 / 400 * (eps / (2 * eta)) = 529 / 800 * eps / eta := by ring
  rw [h2, div_le_iff₀ heta]
  nlinarith [h, mul_nonneg (mul_nonneg hP (sq_nonneg G)) heta.le]

/-- Lemma 5.7's dimension hypothesis at `c₀ = 5`, in the form the error absorption needs:
`2^{2ℓ+2}/2^k ≤ δ/8`.  The constant is exactly tight — `2^{2ℓ+5}/δ ≤ 2^k` is what
`k ≥ 2ℓ + log₂(1/δ) + 5` says. -/
theorem lemma57_dimension {k ell : ℕ} {delta : ℝ} (hdpos : 0 < delta)
    (hdim : 2 * (ell : ℝ) + Real.logb 2 (1 / delta) + 5 ≤ (k : ℝ)) :
    (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ k ≤ delta / 8 := by
  have hmono : (2 : ℝ) ^ (2 * (ell : ℝ) + Real.logb 2 (1 / delta) + 5)
      ≤ (2 : ℝ) ^ ((k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hdim
  have h1 : (2 : ℝ) ^ (2 * (ell : ℝ)) = (2 : ℝ) ^ (2 * ell) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * ell)]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℝ) ^ (Real.logb 2 (1 / delta)) = 1 / delta :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h3 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
    norm_num
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), h1, h2, h3,
    Real.rpow_natCast] at hmono
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlpos : (0 : ℝ) < (2 : ℝ) ^ (2 * ell) := by positivity
  rw [div_le_iff₀ hkpos, show (2 : ℝ) ^ (2 * ell + 2) = 4 * (2 : ℝ) ^ (2 * ell) from by
    rw [pow_add]; ring]
  have hkey : 32 * (2 : ℝ) ^ (2 * ell) ≤ delta * (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_left hmono hdpos.le
    rwa [show delta * ((2 : ℝ) ^ (2 * ell) * (1 / delta) * 32)
      = 32 * (2 : ℝ) ^ (2 * ell) from by field_simp] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  linarith [hkey]

/-- **TR17-094 Lemma 5.7**.  There is `c₀ > 0` such that, for Boolean `F` of density `δ` with
level-one weight `η`, if `ε ≥ 4δ²η`, `k ≥ 2ℓ + log₂(1/δ) + c₀` and
`ε ≤ [ℓ 1]³·E_{x,y,z}[f_{=1}(x)f_{=1}(y)f_{=1}(z)f_{=1}(x+y+z)]`, then some hyperplane `U`
has `μ_{U,out}(F) ≥ δ + √(ε/(2η))`.

**Source note E55** (`Grassmann/NonExpanding/ERRATA.md`). The proof subtracts
`‖f_{≈1} - f_{=1}‖₁`. Claim 2.26 bounds it via `‖·‖₁ ≤ ‖·‖_∞` under the
uniform probability measure on `V`.

**Erratum E56** (`Grassmann/NonExpanding/ERRATA.md`).  The printed dimension hypothesis
`k ≥ 2ℓ + log(1/δ) + c₀` cannot absorb Claim 5.5's *additive* `O(2^{4ℓ-k})` error.  At
level `1` the error is multiplicative: `claim55_le` proves `E[f_{=1}²] ≤ 1.5 η/[ℓ 1]` from
`k ≥ ℓ + 3` alone, so the printed hypothesis is ample. -/
theorem lemma57 :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        0 < ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eta eps : ℝ, grMu F = delta → levelWeight Fc 1 = eta →
          0 < delta → 0 < eta →
          4 * delta ^ 2 * eta ≤ eps →
          (2 * ell : ℝ) + Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
          eps ≤ (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun p : W × W × W =>
              pointFun (fOne ell F) p.1 * pointFun (fOne ell F) p.2.1
                * pointFun (fOne ell F) p.2.2
                * pointFun (fOne ell F) (p.1 + p.2.1 + p.2.2)) →
          ∃ U : Submodule F2 W, submoduleCodim U = 1 ∧
            delta + Real.sqrt (eps / (2 * eta)) ≤ zoomOut ell U F := by
  refine ⟨5, by norm_num, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eta eps hmu heta hdpos hepos h4de hdim hcorr
  classical
  set k := Module.finrank F2 W with hkdef
  -- `δ ≤ 1`, so `log(1/δ) ≥ 0` and the dimension hypothesis already gives `k ≥ 2ℓ + 5`.
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [hmu] at h
    exact (abs_le.mp h).2
  have hlog0 : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  have hkbig : 2 * ell + 5 ≤ k := by
    have h : ((2 * ell + 5 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have hkl : ell < k := by omega
  have hk3 : ell + 3 ≤ k := by omega
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  have hepspos : (0 : ℝ) < eps := lt_of_lt_of_le (by positivity) h4de
  set f : W → ℝ := pointFun (fOne ell F) with hfdef
  set fa : W → ℝ := pointFun (fApprox ell F 1) with hfadef
  -- (1)  The correlation is `∑_φ f̂(φ)⁴`.
  rw [fourier_fourth_convolution f] at hcorr
  -- (2)  Parseval plus Claim 5.5: `∑_φ f̂(φ)² ≤ (3/2)·η/[ℓ 1]`.
  have hpars : ∑ φ : W →ₗ[F2] F2, fourierCoeff f φ ^ 2
      ≤ 3 / 2 * eta / (gauss2 ell 1 : ℝ) := by
    rw [← fourier_parseval f]
    exact le_trans (avg_sq_pointFun_le (by omega) (fOne ell F))
      (claim55_le hell hk3 hbool hFc heta)
  -- (3)  Some character carries square weight at least `(2/3)·ε/(η[ℓ 1]²)`.
  obtain ⟨φ, hφ4⟩ := exists_fourier_sq_ge f
  have hsq2 : (0 : ℝ) ≤ fourierCoeff f φ ^ 2 := sq_nonneg _
  have hkey : eps ≤ 3 / 2 * eta * (gauss2 ell 1 : ℝ) ^ 2 * fourierCoeff f φ ^ 2 := by
    have h1 : ∑ ψ : W →ₗ[F2] F2, fourierCoeff f ψ ^ 4
        ≤ fourierCoeff f φ ^ 2 * (3 / 2 * eta / (gauss2 ell 1 : ℝ)) :=
      le_trans hφ4 (mul_le_mul_of_nonneg_left hpars hsq2)
    have h2 := le_trans hcorr
      (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (gauss2 ell 1 : ℝ) ^ 3))
    have heq : (gauss2 ell 1 : ℝ) ^ 3
        * (fourierCoeff f φ ^ 2 * (3 / 2 * eta / (gauss2 ell 1 : ℝ)))
        = 3 / 2 * eta * (gauss2 ell 1 : ℝ) ^ 2 * fourierCoeff f φ ^ 2 := by
      field_simp
    linarith [heq ▸ h2]
  -- (4)  `T = √(ε/(2η))` exceeds `δ`, and `(23/20)·T/[ℓ 1] ≤ |f̂(φ)|`.
  set T : ℝ := Real.sqrt (eps / (2 * eta)) with hTdef
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTsq : T ^ 2 = eps / (2 * eta) := Real.sq_sqrt (by positivity)
  have hT2 : 2 * delta ^ 2 ≤ T ^ 2 := by
    rw [hTsq, le_div_iff₀ (by positivity)]
    nlinarith [h4de]
  have hTgt : delta < T := by nlinarith [hT2, hT0, hdpos]
  have habs : 23 / 20 * T / (gauss2 ell 1 : ℝ) ≤ |fourierCoeff f φ| := by
    have hnn : (0 : ℝ) ≤ 23 / 20 * T / (gauss2 ell 1 : ℝ) := by positivity
    have hexp : (23 / 20 * T / (gauss2 ell 1 : ℝ)) ^ 2
        = 529 / 400 * (eps / (2 * eta)) / (gauss2 ell 1 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hTsq]
      ring
    have hsqle : (23 / 20 * T / (gauss2 ell 1 : ℝ)) ^ 2 ≤ fourierCoeff f φ ^ 2 := by
      rw [hexp]
      exact lemma57_arith hepos hg1 hsq2 hkey
    have h := Real.sqrt_le_sqrt hsqle
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq_eq_abs] at h
  -- (5)  The maximising character is nonzero, since `f` has mean zero.
  have hPpos : (0 : ℝ) < fourierCoeff f φ ^ 2 := by
    rcases lt_or_ge 0 (fourierCoeff f φ ^ 2) with h | h
    · exact h
    · exfalso
      have hA : (0 : ℝ) < 3 / 2 * eta * (gauss2 ell 1 : ℝ) ^ 2 := by positivity
      nlinarith [hkey, hepspos, hA, h]
  have hφne : φ ≠ 0 := by
    intro h0
    rw [h0, fourierCoeff_zero] at hPpos
    have hz : Probability.avg f = 0 := by
      rw [hfdef]
      unfold Probability.avg
      rw [sum_pointFun, sum_fOne_eq_zero hell hkl F, zero_div]
    rw [hz] at hPpos
    norm_num at hPpos
  -- (6)  Claim 2.26 transfers the coefficient from `f_{=1}` to `f_{≈1}`.
  set err : ℝ := (2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ k with herrdef
  have herr0 : (0 : ℝ) ≤ err := by positivity
  have hclose : ∀ x : W, |f x - fa x| ≤ err := by
    intro x
    rw [hfdef, hfadef]
    unfold pointFun
    split_ifs with h
    · simpa using herr0
    · have hc := claim226 hell hkl F 1 (by norm_num) hbnd
        (⟨Submodule.span F2 ({x} : Set W), finrank_span_singleton (K := F2) h⟩ :
          GrVertex 1 W)
      rw [mul_one] at hc
      exact hc
  have hdiff : |fourierCoeff f φ - fourierCoeff fa φ| ≤ err :=
    abs_fourierCoeff_sub_le herr0 hclose φ
  have hfa_ge : 23 / 20 * T / (gauss2 ell 1 : ℝ) - err ≤ |fourierCoeff fa φ| := by
    have h := abs_sub_abs_le_abs_sub (fourierCoeff f φ) (fourierCoeff fa φ)
    linarith [habs, hdiff, h]
  -- (7)  Lemma 4.2 turns the coefficient into a zoom-out.
  set U : Submodule F2 W := assocHyperplane φ with hUdef
  have h42 := lemma42 (V := W) hell hkl F hφne
  set c : ℝ := (gauss2 (k - 1) ell : ℝ)
    / ((gauss2 k ell : ℝ) - (gauss2 (k - 1) ell : ℝ)) with hcdef
  have hc0 : (0 : ℝ) ≤ c := lemma42_coeff_nonneg hell hkl
  have hcle : c ≤ 1 / (gauss2 ell 1 : ℝ) := lemma42_coeff_le hell hkl
  set D : ℝ := zoomOut ell U F - delta with hDdef
  have hD : fourierCoeff fa φ = c * D := by rw [h42, hDdef, hmu]
  have hGc : (gauss2 ell 1 : ℝ) * c ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hcle (le_of_lt hg1)
    rwa [mul_one_div, div_self (ne_of_gt hg1)] at h
  have habsD : (gauss2 ell 1 : ℝ) * |fourierCoeff fa φ| ≤ |D| := by
    rw [hD, abs_mul, abs_of_nonneg hc0]
    nlinarith [abs_nonneg D, hGc]
  -- (8)  The transfer error is at most `δ/8`, and `δ < T`, so `|D| ≥ T`.
  have hGle : (gauss2 ell 1 : ℝ) ≤ (2 : ℝ) ^ ell := by
    rw [gauss2_one_real]
    linarith
  have hGerr : (gauss2 ell 1 : ℝ) * err ≤ delta / 8 := by
    have hstep : (gauss2 ell 1 : ℝ) * err ≤ (2 : ℝ) ^ ell * err :=
      mul_le_mul_of_nonneg_right hGle herr0
    have heq : (2 : ℝ) ^ ell * err = (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ k := by
      rw [herrdef, show 2 * ell + 2 = ell + (ell + 2) from by omega, pow_add]
      ring
    have hdimb := lemma57_dimension (k := k) (ell := ell) hdpos hdim
    linarith [hstep, heq ▸ hstep, hdimb]
  have hDge : T ≤ |D| := by
    have h1 : (gauss2 ell 1 : ℝ) * (23 / 20 * T / (gauss2 ell 1 : ℝ) - err)
        ≤ (gauss2 ell 1 : ℝ) * |fourierCoeff fa φ| :=
      mul_le_mul_of_nonneg_left hfa_ge (le_of_lt hg1)
    have h2 : (gauss2 ell 1 : ℝ) * (23 / 20 * T / (gauss2 ell 1 : ℝ) - err)
        = 23 / 20 * T - (gauss2 ell 1 : ℝ) * err := by
      field_simp
    linarith [habsD, h2 ▸ h1, hGerr, hTgt, hT0]
  -- (9)  `μ_{U,out}(F) ≥ 0`, so the sign of `D` is forced.
  have hz0 : (0 : ℝ) ≤ zoomOut ell U F :=
    zoomOut_nonneg U (fun L => by rcases hbool L with h | h <;> simp [h])
  refine ⟨U, submoduleCodim_assocHyperplane hφne, ?_⟩
  rcases lt_or_ge D 0 with hDneg | hDnn
  · exfalso
    rw [abs_of_neg hDneg] at hDge
    rw [hDdef] at hDneg hDge
    linarith [hTgt, hz0]
  · rw [abs_of_nonneg hDnn] at hDge
    rw [hDdef] at hDge
    linarith

/-! ## §5.4: proof of Theorem 3.3 -/

omit [DecidableEq V] in
/-- A zoom-in of a nonnegative function is nonnegative. -/
theorem zoomIn_nonneg (Q : Submodule F2 V) {F : GrVertex ell V → ℝ}
    (hF : ∀ L, 0 ≤ F L) : 0 ≤ zoomIn ell Q F :=
  zoomAvg_nonneg Q ⊤ hF

/-- The dimension bound used in the zoom-in case (`level1_zoomIn_of_fourthMoment`):
`2^{ℓ+2-k} ≤ η²/1024` whenever `k ≥ ℓ + 2 log₂(1/η) + 12`.  Exactly tight, like
`lemma57_dimension`. -/
theorem level1_dimension {k ell : ℕ} {eta : ℝ} (hepos : 0 < eta)
    (hdim : (ell : ℝ) + 2 * Real.logb 2 (1 / eta) + 12 ≤ (k : ℝ)) :
    (2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ k ≤ eta ^ 2 / 1024 := by
  have hmono : (2 : ℝ) ^ ((ell : ℝ) + 2 * Real.logb 2 (1 / eta) + 12)
      ≤ (2 : ℝ) ^ ((k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hdim
  have hL : (2 : ℝ) ^ (Real.logb 2 (1 / eta)) = 1 / eta :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h2L : (2 : ℝ) ^ (2 * Real.logb 2 (1 / eta)) = (1 / eta) ^ 2 := by
    rw [show (2 : ℝ) * Real.logb 2 (1 / eta)
      = Real.logb 2 (1 / eta) + Real.logb 2 (1 / eta) from by ring,
      Real.rpow_add (by norm_num), hL]
    ring
  have h12 : (2 : ℝ) ^ ((12 : ℕ) : ℝ) = 4096 := by
    rw [Real.rpow_natCast]
    norm_num
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2L,
    Real.rpow_natCast, show (12 : ℝ) = ((12 : ℕ) : ℝ) from by norm_num, h12,
    Real.rpow_natCast] at hmono
  have hkey : 4096 * (2 : ℝ) ^ ell ≤ eta ^ 2 * (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_left hmono (sq_nonneg eta)
    rwa [show eta ^ 2 * ((2 : ℝ) ^ ell * (1 / eta) ^ 2 * 4096)
      = 4096 * (2 : ℝ) ^ ell from by field_simp] at h
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1024),
    show (2 : ℝ) ^ (ell + 2) = 4 * (2 : ℝ) ^ ell from by rw [pow_add]; ring]
  linarith [hkey]

/-- `E[g] > 0` forces a point where `g > 0`. -/
theorem exists_pos_of_avg_pos {α : Type*} [Fintype α] {g : α → ℝ} (h : 0 < Probability.avg g) :
    ∃ a : α, 0 < g a := by
  by_contra hcon
  have hall : ∀ a : α, g a ≤ 0 := fun a => by
    by_contra ha
    exact hcon ⟨a, not_le.mp ha⟩
  have hs : ∑ a : α, g a ≤ 0 := Finset.sum_nonpos fun a _ => hall a
  have : Probability.avg g ≤ 0 := by
    unfold Probability.avg
    exact div_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg _)
  linarith

/-- `δ < η²/(100δ²)` under Theorem 3.3's threshold `η ≥ 30 δ^{4/3}`, since
`η² ≥ 900 δ^{8/3} ≥ 900 δ³`.  This is what forces the sign of `f_{≈1}` at the heavy
point. -/
theorem level1_threshold_gt {delta eta : ℝ} (hdpos : 0 < delta) (hd1 : delta ≤ 1)
    (hbig : 30 * delta ^ ((4 : ℝ) / 3) ≤ eta) :
    delta < eta ^ 2 / (100 * delta ^ 2) := by
  have hpow2 : (delta ^ ((4 : ℝ) / 3)) ^ 2 = delta ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (delta ^ ((4 : ℝ) / 3)) 2, ← Real.rpow_mul (le_of_lt hdpos)]
    norm_num
  have hmono : delta ^ (3 : ℝ) ≤ delta ^ ((8 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (by norm_num)
  have hd3 : delta ^ (3 : ℝ) = delta ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast delta 3]
    norm_num
  have heta2 : 900 * delta ^ (3 : ℕ) ≤ eta ^ 2 := by
    have h1 : (30 * delta ^ ((4 : ℝ) / 3)) ^ 2 ≤ eta ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbig 2
    rw [mul_pow, hpow2] at h1
    rw [← hd3]
    norm_num at h1
    linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [heta2, pow_pos hdpos 3]

omit [DecidableEq V] in
/-- The first alternative of `lemma56` yields a heavy point, i.e. a zoom-in (the first case of
the proof of Theorem 3.3 in TR17-094 §5.4): if `E_x[f_{=1}⁴] ≥ (1/2048) η⁵/([ℓ 1] δ⁴)`, then
some line `L₁` has `μ_{L₁,in}(F) ≥ δ + η²/(100δ²)`.

The dimension bound `hdim` controls the error in transferring the heavy point
from `f_{=1}` to `f_{≈1}` by Claim 2.26. Theorem 3.3 supplies this bound through
`k ≥ 6ℓ + 2 log(1/η) + c₀` with its absolute constant sufficiently large
(see E62 in `Grassmann/NonExpanding/ERRATA.md`). -/
theorem level1_zoomIn_of_fourthMoment (hell : 10 < ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc 1 = eta)
    (hdpos : 0 < delta) (hepos : 0 < eta)
    (hbig : 30 * delta ^ ((4 : ℝ) / 3) ≤ eta)
    (hdim : (ell : ℝ) + 2 * Real.logb 2 (1 / eta) + 12 ≤ (Module.finrank F2 V : ℝ))
    (hfourth : (1 / 2048 : ℝ) * eta ^ 5 / ((gauss2 ell 1 : ℝ) * delta ^ 4)
      ≤ Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 4)) :
    ∃ L1 : GrVertex 1 V,
      delta + eta ^ 2 / (100 * delta ^ 2) ≤ zoomIn ell (L1 : Submodule F2 V) F := by
  classical
  set k := Module.finrank F2 V with hkdef
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [hdelta] at h
    exact (abs_le.mp h).2
  -- `η ≤ δ ≤ 1` by Parseval's first two terms.
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hdelta]
  have hpar : delta ^ 2 + eta ≤ delta := by
    have h := levelWeight_zero_add_one_le (V := V) (ell := ell) (by omega) hFc
    rwa [levelWeight_zero hFc, hdelta, heta, hnorm] at h
  have hed : eta ≤ delta := by nlinarith [sq_nonneg delta]
  have hlog0 : 0 ≤ Real.logb 2 (1 / eta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hepos]; linarith)
  have hkbig : ell + 12 ≤ k := by
    have h : ((ell + 12 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have hkl : ell < k := by omega
  have hk3 : ell + 3 ≤ k := by omega
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  -- `E[f₁²] ≤ 2η/[ℓ 1]` (Claim 5.5 at level one).
  have hsecond : Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 2)
      ≤ 2 * eta / (gauss2 ell 1 : ℝ) := by
    have h := claim55_le (V := V) (ell := ell) (by omega) hk3 hbool hFc heta
    have hmono : 3 / 2 * eta / (gauss2 ell 1 : ℝ) ≤ 2 * eta / (gauss2 ell 1 : ℝ) := by
      rw [div_le_div_iff₀ hg1 hg1]
      nlinarith [hepos, hg1]
    linarith
  -- The averaged gap `E[f⁴ - (η⁴/8192δ⁴)·f²] ≥ η⁵/(4096 δ⁴ [ℓ 1]) > 0`.
  set cc : ℝ := eta ^ 4 / (8192 * delta ^ 4) with hccdef
  have hcc0 : (0 : ℝ) < cc := by rw [hccdef]; positivity
  have hQpos : (0 : ℝ) < eta ^ 5 / ((gauss2 ell 1 : ℝ) * delta ^ 4) := by positivity
  have havgsub : Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 4
        - cc * fOne ell F L1 ^ 2)
      = Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 4)
        - cc * Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 2) := by
    unfold Probability.avg
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hpos : 0 < Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 4
      - cc * fOne ell F L1 ^ 2) := by
    rw [havgsub]
    have hcb : cc * Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 2)
        ≤ cc * (2 * eta / (gauss2 ell 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsecond hcc0.le
    have heq : cc * (2 * eta / (gauss2 ell 1 : ℝ))
        = 1 / 4096 * (eta ^ 5 / ((gauss2 ell 1 : ℝ) * delta ^ 4)) := by
      rw [hccdef]
      field_simp
      ring
    have hfr : (1 / 2048 : ℝ) * eta ^ 5 / ((gauss2 ell 1 : ℝ) * delta ^ 4)
        = 1 / 2048 * (eta ^ 5 / ((gauss2 ell 1 : ℝ) * delta ^ 4)) := by ring
    rw [hfr] at hfourth
    linarith [heq ▸ hcb, hfourth, hQpos]
  -- A heavy point.
  obtain ⟨L1, hL1⟩ := exists_pos_of_avg_pos hpos
  have hp4 : fOne ell F L1 ^ 4 = (fOne ell F L1 ^ 2) ^ 2 := by ring
  have hcl : cc < fOne ell F L1 ^ 2 := by
    nlinarith [hL1, hp4, sq_nonneg (fOne ell F L1)]
  have hcmp : (eta ^ 2 / (91 * delta ^ 2)) ^ 2 < cc := by
    rw [hccdef, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hepos 4, pow_pos hdpos 4]
  have habs1 : eta ^ 2 / (91 * delta ^ 2) < |fOne ell F L1| := by
    have hnn : (0 : ℝ) ≤ eta ^ 2 / (91 * delta ^ 2) := by positivity
    nlinarith [hcmp, hcl, abs_nonneg (fOne ell F L1), sq_abs (fOne ell F L1), hnn]
  -- Claim 2.26 transfers the heavy point to `f_{≈1}`.
  set err : ℝ := (2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ k with herrdef
  have hclose : |fOne ell F L1 - fApprox ell F 1 L1| ≤ err := by
    have h := claim226 (V := V) (ell := ell) (by omega) hkl F 1 (by norm_num) hbnd L1
    rwa [mul_one] at h
  have habs2 : eta ^ 2 / (91 * delta ^ 2) - err ≤ |fApprox ell F 1 L1| := by
    have h := abs_sub_abs_le_abs_sub (fOne ell F L1) (fApprox ell F 1 L1)
    linarith [habs1, hclose, h]
  have hgap : eta ^ 2 / (100 * delta ^ 2) ≤ eta ^ 2 / (91 * delta ^ 2) - err := by
    have h1 : eta ^ 2 / (91 * delta ^ 2) - eta ^ 2 / (100 * delta ^ 2)
        = 9 * eta ^ 2 / (9100 * delta ^ 2) := by
      field_simp
      ring
    have h2 : err ≤ eta ^ 2 / 1024 := level1_dimension (k := k) (ell := ell) hepos hdim
    have h3 : eta ^ 2 / 1024 ≤ 9 * eta ^ 2 / (9100 * delta ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg eta, hdpos, hd1, hepos]
    linarith
  -- The sign is forced: `μ_{L₁,in}(F) ≥ 0` and `η²/(100δ²) > δ`.
  have hfa : fApprox ell F 1 L1 = zoomIn ell (L1 : Submodule F2 V) F - delta := by
    rw [fApprox_one F L1, hdelta]
  have hz0 : (0 : ℝ) ≤ zoomIn ell (L1 : Submodule F2 V) F :=
    zoomIn_nonneg _ (fun L => by rcases hbool L with h | h <;> simp [h])
  have hthr : delta < eta ^ 2 / (100 * delta ^ 2) := level1_threshold_gt hdpos hd1 hbig
  refine ⟨L1, ?_⟩
  rcases lt_or_ge (fApprox ell F 1 L1) 0 with hneg | hnn
  · exfalso
    rw [abs_of_neg hneg, hfa] at habs2
    linarith [hgap, hz0, hthr]
  · rw [abs_of_nonneg hnn, hfa] at habs2
    linarith [hgap]

/-- **TR17-094 Theorem 3.3, as proved in §5.4**.  There is `c₀ > 0` such that, for `ℓ > 10`,
Boolean `F` of density `δ` with level-one weight `η ≥ 30 δ^{4/3}` and
`k ≥ 6ℓ + 2 log₂(1/η) + c₀`, either some zoom-in or some zoom-out on a hyperplane has density
at least `δ + η²/(100δ²)`.  This is the disjunction stated at the start of §5. -/
theorem theorem33_dichotomy :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        10 < ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eta : ℝ, grMu F = delta → levelWeight Fc 1 = eta →
          0 < delta → 0 < eta →
          30 * delta ^ ((4 : ℝ) / 3) ≤ eta →
          (6 * ell : ℝ) + 2 * Real.logb 2 (1 / eta) + c0 ≤ (Module.finrank F2 W : ℝ) →
          (∃ L1 : GrVertex 1 W,
              delta + eta ^ 2 / (100 * delta ^ 2) ≤ zoomIn ell (L1 : Submodule F2 W) F)
            ∨ (∃ U : Submodule F2 W, submoduleCodim U = 1 ∧
              delta + eta ^ 2 / (100 * delta ^ 2) ≤ zoomOut ell U F) := by
  obtain ⟨c1, hc1, h56⟩ := lemma56
  obtain ⟨c2, hc2, h57⟩ := lemma57
  refine ⟨c1 + c2 + 12, by linarith, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eta hmu heta hdpos hepos hbig hdim
  have hd43 : (0 : ℝ) < delta ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hdpos _
  -- `η ≤ δ ≤ 1` from Parseval's first two terms and Booleanness.
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hmu]
  have hpar : delta ^ 2 + eta ≤ delta := by
    have h := levelWeight_zero_add_one_le (V := W) (ell := ell) (by omega) hFc
    rwa [levelWeight_zero hFc, hmu, heta, hnorm] at h
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) (fun L => by
      rcases hbool L with h | h <;> rw [h] <;> norm_num)
    rw [hmu] at h
    exact (abs_le.mp h).2
  have hed : eta ≤ delta := by nlinarith [sq_nonneg delta]
  have hlogd : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  have hloge : Real.logb 2 (1 / delta) ≤ Real.logb 2 (1 / eta) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    rw [div_le_div_iff₀ hdpos hepos]
    linarith
  -- Lemma 5.6's threshold, which by `Grassmann/NonExpanding/ERRATA.md` E66 is Theorem 3.3's own.
  have h15 : 30 * delta ^ ((4 : ℝ) / 3) ≤ eta := by linarith
  have hdim1 : (6 * ell : ℝ) + 2 * Real.logb 2 (1 / eta) + c1
      ≤ (Module.finrank F2 W : ℝ) := by linarith
  have hdimZ : (ell : ℝ) + 2 * Real.logb 2 (1 / eta) + 12
      ≤ (Module.finrank F2 W : ℝ) := by
    have hell0 : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
    linarith
  rcases h56 W ell hell F hbool Fc hFc delta eta hmu heta hdpos hepos h15 hdim1 with h1 | h2
  · exact Or.inl (level1_zoomIn_of_fourthMoment (V := W) hell hbool hFc hmu heta hdpos
      hepos hbig hdimZ h1)
  · -- Second alternative: Lemma 5.7 at `ε = η⁵/(2048 δ⁴)`, for which `√(ε/(2η)) = η²/(64δ²)`.
    refine Or.inr ?_
    set epsv : ℝ := (1 / 2048 : ℝ) * eta ^ 5 / delta ^ 4 with hepsv
    have hgpos : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
      exact_mod_cast gauss2_pos (by omega)
    have hcorr : epsv ≤ (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun p : W × W × W =>
        pointFun (fOne ell F) p.1 * pointFun (fOne ell F) p.2.1
          * pointFun (fOne ell F) p.2.2
          * pointFun (fOne ell F) (p.1 + p.2.1 + p.2.2)) := by
      have hg3 : (0 : ℝ) < (gauss2 ell 1 : ℝ) ^ 3 := by positivity
      have h := mul_le_mul_of_nonneg_left h2 (le_of_lt hg3)
      have heq : (gauss2 ell 1 : ℝ) ^ 3
          * ((1 / 2048 : ℝ) * eta ^ 5 / ((gauss2 ell 1 : ℝ) ^ 3 * delta ^ 4))
          = (1 / 2048 : ℝ) * eta ^ 5 / delta ^ 4 := by
        field_simp
      rw [heq] at h
      rw [hepsv]
      exact h
    -- `4δ²η ≤ ε`, because `η⁴ ≥ 810000 δ^{16/3} ≥ 8192 δ⁶`.
    have hpow4 : (delta ^ ((4 : ℝ) / 3)) ^ 4 = delta ^ ((16 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (delta ^ ((4 : ℝ) / 3)) 4,
        ← Real.rpow_mul (le_of_lt hdpos)]
      norm_num
    have hmono : delta ^ (6 : ℝ) ≤ delta ^ ((16 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (by norm_num)
    have hd6 : delta ^ (6 : ℝ) = delta ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast delta 6]
      norm_num
    have heta4 : 8192 * delta ^ (6 : ℕ) ≤ eta ^ 4 := by
      have h1 : (30 * delta ^ ((4 : ℝ) / 3)) ^ 4 ≤ eta ^ 4 :=
        pow_le_pow_left₀ (by positivity) hbig 4
      rw [mul_pow, hpow4] at h1
      rw [← hd6]
      have hY : (0 : ℝ) ≤ delta ^ (6 : ℝ) := Real.rpow_nonneg hdpos.le _
      norm_num at h1
      linarith
    have h4de : 4 * delta ^ 2 * eta ≤ epsv := by
      rw [hepsv, le_div_iff₀ (by positivity)]
      nlinarith [heta4, hdpos, hepos, pow_pos hdpos 6]
    have hdim2 : (2 * ell : ℝ) + Real.logb 2 (1 / delta) + c2
        ≤ (Module.finrank F2 W : ℝ) := by
      have : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
      linarith
    obtain ⟨U, hU, hUz⟩ := h57 W ell (by omega) F hbool Fc hFc delta eta epsv hmu heta
      hdpos hepos h4de hdim2 hcorr
    refine ⟨U, hU, le_trans ?_ hUz⟩
    -- `√(ε/(2η)) = η²/(64δ²) ≥ η²/(100δ²)`.
    have hsq : epsv / (2 * eta) = (eta ^ 2 / (64 * delta ^ 2)) ^ 2 := by
      rw [hepsv]
      field_simp
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    have : eta ^ 2 / (100 * delta ^ 2) ≤ eta ^ 2 / (64 * delta ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg delta, hdpos]
    linarith

/-- **TR17-094 Theorem 3.3**.  There is `c₀ > 0` such that, for `ℓ > 10` and
`k ≥ 6ℓ + 2 log₂(1/η) + c₀`, a Boolean `F` of density `δ` with level-one weight
`η ≥ 30 δ^{4/3}` is not `(1, η²/(200δ²))`-pseudorandom. -/
theorem theorem33 :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        10 < ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eta : ℝ, grMu F = delta → levelWeight Fc 1 = eta →
          0 < delta → 0 < eta →
          (6 * ell : ℝ) + 2 * Real.logb 2 (1 / eta) + c0 ≤ (Module.finrank F2 W : ℝ) →
          30 * delta ^ ((4 : ℝ) / 3) ≤ eta →
          ¬ PseudorandomFun ell 1 (eta ^ 2 / (200 * delta ^ 2)) F := by
  -- `theorem33_dichotomy` (§5.4) produces a zoom-in or a zoom-out of density
  -- `δ + η²/(100δ²)`, which is twice the deviation `(1, η²/(200δ²))`-pseudorandomness allows.
  obtain ⟨c0, hc0, hdich⟩ := theorem33_dichotomy
  refine ⟨c0, hc0, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eta hmu heta hdpos hepos hdim hbig hpr
  -- `η ≤ δ ≤ 1`, which makes `log₂(1/η) ≥ 0` and hence `ℓ + 1 ≤ k`.
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hmu]
  have hpar : delta ^ 2 + eta ≤ delta := by
    have h := levelWeight_zero_add_one_le (V := W) (ell := ell) (by omega) hFc
    rwa [levelWeight_zero hFc, hmu, heta, hnorm] at h
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) (fun L => by
      rcases hbool L with h | h <;> rw [h] <;> norm_num)
    rw [hmu] at h
    exact (abs_le.mp h).2
  have hed : eta ≤ 1 := by nlinarith [sq_nonneg delta]
  have hloge : 0 ≤ Real.logb 2 (1 / eta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hepos]; linarith)
  have hkbig : (ell : ℝ) + 1 ≤ (Module.finrank F2 W : ℝ) := by
    have hl : (11 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : 11 ≤ ell)
    linarith
  have hkell : ell + 1 ≤ Module.finrank F2 W := by exact_mod_cast hkbig
  have hpos : 0 < eta ^ 2 / (200 * delta ^ 2) := by positivity
  have htwice : eta ^ 2 / (100 * delta ^ 2) = 2 * (eta ^ 2 / (200 * delta ^ 2)) := by
    field_simp
    ring
  rcases hdich W ell hell F hbool Fc hFc delta eta hmu heta hdpos hepos hbig hdim with
    ⟨L1, hL1⟩ | ⟨U, hU, hUz⟩
  · -- A heavy zoom-in.
    have hb := hpr (L1 : Submodule F2 W) ⊤ le_top (by rw [L1.2]; omega)
      (by rw [finrank_top]; omega) (by rw [L1.2]; simp)
    rw [← zoomIn_def, hmu] at hb
    have h := (abs_le.mp hb).2
    linarith [hL1, h, hpos, htwice]
  · -- A heavy zoom-out.
    have hUrank : ell ≤ Module.finrank F2 U := by
      unfold submoduleCodim at hU
      have h := Submodule.finrank_le U
      omega
    have hb := hpr ⊥ U bot_le (by simp) hUrank (by simp [hU])
    rw [← zoomOut_def, hmu] at hb
    have h := (abs_le.mp hb).2
    linarith [hUz, h, hpos, htwice]

/-- **TR17-094 Corollary 3.4**, the contrapositive of Theorem 3.3.  There is `c₀ > 0` such
that, for `ℓ > 10`, `k ≥ 6ℓ + 3 log₂(1/δ) + c₀` and `ε ≥ (9/2) δ^{2/3}`, a Boolean
`(1, ε)`-pseudorandom `F` of density `δ` has level-one weight at most `√(200ε)·δ`. -/
theorem corollary34 :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (ell : ℕ),
        10 < ell →
        ∀ (F : GrVertex ell W → ℝ), (∀ L, F L = 0 ∨ F L = 1) →
        ∀ (Fc : ℕ → GrVertex ell W → ℝ), IsLevelFamily ell F Fc →
        ∀ delta eps : ℝ, grMu F = delta → 0 < delta →
          (6 * ell : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
          (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
          PseudorandomFun ell 1 eps F →
          levelWeight Fc 1 ≤ Real.sqrt (200 * eps) * delta := by
  obtain ⟨c0, hc0, h33⟩ := theorem33
  refine ⟨c0, hc0, ?_⟩
  intro W _ _ _ _ ell hell F hbool Fc hFc delta eps hmu hdpos hdim heps hpr
  set eta : ℝ := levelWeight Fc 1 with hetadef
  by_contra hcon
  push Not at hcon
  -- `ε ≥ (9/2)δ^{2/3} > 0`, and `η > √(200ε)δ ≥ 0`.
  have hd23 : (0 : ℝ) < delta ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hdpos _
  have hd43 : (0 : ℝ) < delta ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hdpos _
  have hepspos : 0 < eps := lt_of_lt_of_le (by linarith) heps
  have hetapos : 0 < eta := lt_of_le_of_lt (by positivity) hcon
  -- `30 δ^{4/3} ≤ √(200ε) δ`: square both sides and use `ε ≥ (9/2)δ^{2/3}`.
  have hsq : (30 * delta ^ ((4 : ℝ) / 3)) ^ 2 ≤ (Real.sqrt (200 * eps) * delta) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 200 * eps)]
    have h1 : (delta ^ ((4 : ℝ) / 3)) ^ 2 = delta ^ ((2 : ℝ) / 3) * delta ^ 2 := by
      rw [← Real.rpow_natCast (delta ^ ((4 : ℝ) / 3)) 2,
        ← Real.rpow_mul (le_of_lt hdpos), ← Real.rpow_natCast delta 2,
        ← Real.rpow_add hdpos]
      norm_num
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right heps (sq_nonneg delta), sq_nonneg delta]
  have h30 : 30 * delta ^ ((4 : ℝ) / 3) ≤ eta := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
    linarith
  -- `δ ≤ 1`, because `F` is Boolean.
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) (fun L => by
      rcases hbool L with h | h <;> rw [h] <;> norm_num)
    rw [hmu] at h
    exact (abs_le.mp h).2
  have hlogd : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  -- `2 log₂(1/η) ≤ (8/3) log₂(1/δ) ≤ 3 log₂(1/δ)`.
  have hle43 : delta ^ ((4 : ℝ) / 3) ≤ eta := by linarith
  have hlogeta : Real.logb 2 (1 / eta) ≤ (4 / 3 : ℝ) * Real.logb 2 (1 / delta) := by
    rw [one_div, one_div, Real.logb_inv, Real.logb_inv]
    have h1 : Real.logb 2 (delta ^ ((4 : ℝ) / 3)) = (4 / 3 : ℝ) * Real.logb 2 delta := by
      unfold Real.logb
      rw [Real.log_rpow hdpos]
      ring
    have hkey : (4 / 3 : ℝ) * Real.logb 2 delta ≤ Real.logb 2 eta := by
      rw [← h1]
      exact Real.logb_le_logb_of_le (by norm_num) hd43 hle43
    linarith
  have hdim2 : (6 * ell : ℝ) + 2 * Real.logb 2 (1 / eta) + c0
      ≤ (Module.finrank F2 W : ℝ) := by linarith
  -- `ε < η²/(200δ²)`, so `mono_eps` upgrades the hypothesis to what Theorem 3.3 refutes.
  have h0 : (0 : ℝ) ≤ Real.sqrt (200 * eps) * delta := by positivity
  have hlt : 200 * eps * delta ^ 2 < eta ^ 2 := by
    nlinarith [mul_self_lt_mul_self h0 hcon,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 200 * eps)]
  have hepsle : eps ≤ eta ^ 2 / (200 * delta ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact h33 W ell hell F hbool Fc hFc delta eta hmu hetadef.symm hdpos hetapos hdim2 h30
    (hpr.mono_eps hepsle)

end Level1

end Grassmann.NonExpanding
