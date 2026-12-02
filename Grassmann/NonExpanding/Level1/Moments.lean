import Grassmann.NonExpanding.Weights
import Grassmann.NonExpanding.ApproxProjections
import Grassmann.NonExpanding.Hypercube
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Moments of the level-one part: Lemma 5.1, Claims 5.2–5.5 and equation (4)

This file proves the moment estimates of §5 of Dinur, Khot, Kindler, Minzer and Safra, *On
Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC TR17-094), for a Boolean `F` on the
`ℓ`-dimensional subspaces of `V = F₂^k`, with `δ = μ(F)` and `η = W^{=1}[F]`.  The idea is that
a Boolean `F` forces its level-one part `F_{=1}` to oscillate between the two far-apart values
`-δ` and `1-δ`, so its fourth moment is much larger than the square of its second moment.

* **Equation (4), the fourth-moment expansion of §5.2.**  `∑_L F_{=1}[L]⁴` is sorted by the
  dimension `d` of the span of four lines into fibre sums `S_d` (`spanFiberSum`).  Mean-zero
  removes `d = 4`, `d = 0` is empty, `S₁` is the paper's `A₁`, `S₂` is evaluated exactly
  (`spanFiberSum_two_closed`), and `S₃` equals the third-order correlation
  `∑_{x,y,z} f(x)f(y)f(z)f(x+y+z)` up to an explicit degenerate error
  (`abs_spanFiberSum_three_sub_correlation_bound`).  The assembled bounds are
  `avg_levelLift_pow_four_bound` and `avg_levelLift_pow_four_bound_sharp`; the scalar
  arithmetic of the final chain of §5.2 is also here (`equation4_budget` and its inputs).
  The paper's partition in equation (4) misses one pattern of quadruples (erratum E65,
  `quadLevel_missing_pattern`), and its constant `2η²` for `A₂` becomes `9η²` (erratum E66).
* **Lemma 5.1** (`lemma51`), relating `‖G_r‖₂²` to `E_{L_r}[g_r²]`, in the generality the
  paper gives it (it is reused at level `2` in §7).
* **Claim 5.2** (`claim52`), **Lemma 5.3** (`lemma53`), **Claim 5.4** (`claim54`) and the
  Markov argument they share with Lemma 6.3 (`markov_boolean_core`).
* **Claim 5.5** (`claim55`, and `claim55_le` in the multiplicative form of erratum E56).

Probabilities over the vertex set are written as `grDensity` of the corresponding `Finset`,
matching Definition 1.4.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Moments

variable [Fintype V] [DecidableEq V]

/-! ## §5.2's fourth-moment expansion: the diagonal

`sum_levelLift_pow_four_level` opens `∑_L F_{=i}[L]⁴` over quadruples of `i`-spaces.  The
paper's `A₁` is the part where all four coincide.
-/

omit [DecidableEq V] in
open Classical in
/-- The quadruples with all four spaces equal are the image of the diagonal. -/
theorem filter_quadLevel_diagonal {i : ℕ} :
    (Finset.univ.filter (fun q : QuadLevel i V =>
        q.2.1 = q.1 ∧ q.2.2.1 = q.1 ∧ q.2.2.2 = q.1))
      = Finset.univ.image (fun Li : GrVertex i V => ((Li, Li, Li, Li) : QuadLevel i V)) := by
  ext q
  obtain ⟨a, b, c, d⟩ := q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  aesop

/-! ### The split by span dimension, and why `A₅` disappears

Sorting the quadruples of `sum_levelLift_pow_four_level` by `d = dim(span)` turns the
expansion into `∑_d [k-d, ℓ-d]·S_d`, and — because `∑_{L_i} g = 0` for the level functions
`f_{=i}` (`sum_fOne_eq_zero` at `i = 1`) — the fibre sums themselves add to `(∑ g)⁴ = 0`.
So an arbitrary constant may be subtracted from every coefficient.  Taking it to be the
top-dimensional coefficient is what the paper records as "`A₅ = 0`".
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `S_d`: the sum of `g(L₁)g(L₂)g(L₃)g(L₄)` over the quadruples of `i`-spaces whose span has
dimension exactly `d`. -/
def spanFiberSum {i : ℕ} (g : GrVertex i V → ℝ) (d : ℕ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : QuadLevel i V =>
      Module.finrank F2 (quadLevelSpan q) = d), quadLevelProduct g q

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The fibre sums add up to `(∑_{L_i} g)⁴`. -/
theorem sum_spanFiberSum {i : ℕ} (g : GrVertex i V → ℝ) :
    ∑ d ∈ Finset.range (4 * i + 1), spanFiberSum g d
      = (∑ Li : GrVertex i V, g Li) ^ 4 := by
  classical
  have hmaps : ∀ q ∈ (Finset.univ : Finset (QuadLevel i V)),
      Module.finrank F2 (quadLevelSpan q) ∈ Finset.range (4 * i + 1) := by
    intro q _
    rw [Finset.mem_range]
    have := finrank_quadLevelSpan_le (V := V) q
    omega
  simp only [spanFiberSum]
  rw [Finset.sum_fiberwise_of_maps_to hmaps (fun q => quadLevelProduct g q)]
  rw [sum_pow_four_of_finset Finset.univ g]
  simp only [quadLevelProduct, Fintype.sum_prod_type]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The expansion, sorted by span dimension. -/
theorem sum_levelLift_pow_four_fiber {i : ℕ} (g : GrVertex i V → ℝ) :
    ∑ L : GrVertex ell V, levelLift i ell g L ^ 4
      = ∑ d ∈ Finset.range (4 * i + 1),
          (if d ≤ ell then (gauss2 (Module.finrank F2 V - d) (ell - d) : ℝ) else 0)
            * spanFiberSum g d := by
  classical
  have hmaps : ∀ q ∈ (Finset.univ : Finset (QuadLevel i V)),
      Module.finrank F2 (quadLevelSpan q) ∈ Finset.range (4 * i + 1) := by
    intro q _
    rw [Finset.mem_range]
    have := finrank_quadLevelSpan_le (V := V) q
    omega
  rw [sum_levelLift_pow_four_level g,
    ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun q => quadLevelProduct g q * ((grSlice ell (quadLevelSpan q) ⊤).card : ℝ))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [spanFiberSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_filter] at hq
  by_cases hd : d ≤ ell
  · rw [ite_eq_left hd, card_grSlice_top ell _ (by rw [hq.2]; omega), hq.2, mul_comm]
  · rw [ite_eq_right hd, card_grSlice_top_eq_zero ell _ (by rw [hq.2]; omega)]
    simp

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The coefficient shift** (the exact form of "`A₅ = 0`").  When `∑_{L_i} g = 0`
the fibre sums add to `0`, so any constant may be subtracted from every coefficient, in
particular the top-dimensional one, which removes the fully-independent term. -/
theorem sum_levelLift_pow_four_shift {i : ℕ} (g : GrVertex i V → ℝ)
    (hzero : ∑ Li : GrVertex i V, g Li = 0) (C : ℝ) :
    ∑ L : GrVertex ell V, levelLift i ell g L ^ 4
      = ∑ d ∈ Finset.range (4 * i + 1),
          ((if d ≤ ell then (gauss2 (Module.finrank F2 V - d) (ell - d) : ℝ) else 0) - C)
            * spanFiberSum g d := by
  classical
  have hzero4 : ∑ d ∈ Finset.range (4 * i + 1), spanFiberSum g d = 0 := by
    rw [sum_spanFiberSum g, hzero]
    ring
  have hsplit : ∑ d ∈ Finset.range (4 * i + 1),
      ((if d ≤ ell then (gauss2 (Module.finrank F2 V - d) (ell - d) : ℝ) else 0) - C)
        * spanFiberSum g d
      = (∑ d ∈ Finset.range (4 * i + 1),
          (if d ≤ ell then (gauss2 (Module.finrank F2 V - d) (ell - d) : ℝ) else 0)
            * spanFiberSum g d)
        - C * ∑ d ∈ Finset.range (4 * i + 1), spanFiberSum g d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit, hzero4, mul_zero, sub_zero, sum_levelLift_pow_four_fiber]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`A₁`, the diagonal of the fourth-moment expansion**.  The quadruples with all
four spaces equal contribute `[k-i, ℓ-i]·∑_{L_i} g(L_i)⁴`. -/
theorem sum_quadLevel_diagonal {i : ℕ} (hil : i ≤ ell) (g : GrVertex i V → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : QuadLevel i V =>
        q.2.1 = q.1 ∧ q.2.2.1 = q.1 ∧ q.2.2.2 = q.1),
        quadLevelProduct g q * ((grSlice ell (quadLevelSpan q) ⊤).card : ℝ)
      = (gauss2 (Module.finrank F2 V - i) (ell - i) : ℝ)
          * ∑ Li : GrVertex i V, g Li ^ 4 := by
  classical
  rw [filter_quadLevel_diagonal, Finset.sum_image
    (fun a _ b _ h => congrArg Prod.fst h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun Li _ => ?_
  have hspan : quadLevelSpan ((Li, Li, Li, Li) : QuadLevel i V)
      = (Li : Submodule F2 V) := by
    rw [quadLevelSpan]
    simp
  rw [hspan, card_grSlice_top ell _ (by rw [Li.2]; omega), Li.2]
  show g Li * g Li * g Li * g Li
      * ((gauss2 (Module.finrank F2 V - i) (ell - i) : ℕ) : ℝ)
    = ((gauss2 (Module.finrank F2 V - i) (ell - i) : ℕ) : ℝ) * g Li ^ 4
  ring


open Boolean
omit [DecidableEq V] in
open Classical in
/-- At level `1` a quadruple spans a line exactly when its four lines coincide. -/
theorem filter_span_dim_one :
    (Finset.univ.filter (fun q : QuadLevel 1 V =>
        Module.finrank F2 (quadLevelSpan q) = 1))
      = Finset.univ.filter (fun q : QuadLevel 1 V =>
          q.2.1 = q.1 ∧ q.2.2.1 = q.1 ∧ q.2.2.2 = q.1) := by
  classical
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hcomp : ∀ A : GrVertex 1 V, (A : Submodule F2 V) ≤ quadLevelSpan q →
        (A : Submodule F2 V) = quadLevelSpan q := fun A hA =>
      Submodule.eq_of_le_of_finrank_eq hA (by rw [A.2, h])
    have e1 := hcomp q.1 (le_trans le_sup_left le_sup_left)
    have e2 := hcomp q.2.1 (le_trans le_sup_right le_sup_left)
    have e3 := hcomp q.2.2.1 (le_trans le_sup_left le_sup_right)
    have e4 := hcomp q.2.2.2 (le_trans le_sup_right le_sup_right)
    exact ⟨Subtype.ext (e2.trans e1.symm), Subtype.ext (e3.trans e1.symm),
      Subtype.ext (e4.trans e1.symm)⟩
  · rintro ⟨h1, h2, h3⟩
    have hq : quadLevelSpan q = (q.1 : Submodule F2 V) := by
      rw [quadLevelSpan, h1, h2, h3]
      simp
    rw [hq]
    exact q.1.2

omit [DecidableEq V] in
open Classical in
/-- **`A₁` as a fibre sum.**  At level `1` the `d = 1` fibre is `∑_{L₁} g(L₁)⁴`. -/
theorem spanFiberSum_one (g : GrVertex 1 V → ℝ) :
    spanFiberSum g 1 = ∑ L1 : GrVertex 1 V, g L1 ^ 4 := by
  classical
  rw [spanFiberSum, filter_span_dim_one, filter_quadLevel_diagonal,
    Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
  exact Finset.sum_congr rfl fun L1 _ => by
    show g L1 * g L1 * g L1 * g L1 = g L1 ^ 4
    ring


open Boolean
omit [DecidableEq V] in
open Classical in
/-- No quadruple of `i`-spaces spans the zero space once `i ≥ 1`. -/
theorem spanFiberSum_zero {i : ℕ} (hi : 1 ≤ i) (g : GrVertex i V → ℝ) :
    spanFiberSum g 0 = 0 := by
  classical
  rw [spanFiberSum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_filter] at hq
  exfalso
  have hle : Module.finrank F2 (q.1 : Submodule F2 V)
      ≤ Module.finrank F2 (quadLevelSpan q) :=
    Submodule.finrank_mono (le_trans le_sup_left le_sup_left)
  rw [q.1.2, hq.2] at hle
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Equation (4)'s three surviving groups**.  At level `1`, with `∑ g = 0`, the
fourth-moment expansion collapses to the span-dimension `1, 2, 3` fibres, each coefficient
shifted by the `4`-dimensional one — the `d = 0` fibre is empty and the `d = 4` fibre is what
the shift removes.

`S₁` is the paper's `A₁`; `S₂` is `A₂ + A₃ + A₆`; and `S₃` is `A₄` together with the pattern
equation (4) omits (`Grassmann/NonExpanding/ERRATA.md` E65). -/
theorem sum_levelLift_pow_four_one (hell : 4 ≤ ell) (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ L : GrVertex ell V, levelLift 1 ell g L ^ 4
      = ((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
            - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          * ∑ L1 : GrVertex 1 V, g L1 ^ 4
        + ((gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)
            - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)) * spanFiberSum g 2
        + ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ)
            - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)) * spanFiberSum g 3 := by
  classical
  have h0 : (0 : ℕ) ≤ ell := Nat.zero_le _
  have h1 : (1 : ℕ) ≤ ell := by omega
  have h2 : (2 : ℕ) ≤ ell := by omega
  have h3 : (3 : ℕ) ≤ ell := by omega
  have h4 : (4 : ℕ) ≤ ell := hell
  rw [sum_levelLift_pow_four_shift g hzero
    ((gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)),
    show 4 * 1 + 1 = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    spanFiberSum_zero (by omega) g, spanFiberSum_one g]
  simp only [h0, h1, h2, h3, h4, ite_true]
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`S₂` in closed form** — the paper's `A₂ + A₃ + A₆`.  A quadruple of lines spans a plane
`P` exactly when all four lie in `P` and they are not all equal, so `S₂` is the fourth moment
of `g`'s lift over the *planes*, minus the diagonal counted once per plane through a line. -/
theorem spanFiberSum_two (g : GrVertex 1 V → ℝ) :
    spanFiberSum g 2
      = ∑ P : GrVertex 2 V, levelLift 1 2 g P ^ 4
        - (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) * ∑ L1 : GrVertex 1 V, g L1 ^ 4 := by
  classical
  have h := sum_levelLift_pow_four_fiber (V := V) (ell := 2) (i := 1) g
  rw [show 4 * 1 + 1 = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    spanFiberSum_zero (by omega) g, spanFiberSum_one g] at h
  norm_num at h
  linarith [h]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`S₃` in closed form** — the paper's `A₄` together with the pattern equation (4) omits
(`Grassmann/NonExpanding/ERRATA.md` E65).  Same argument one dimension up. -/
theorem spanFiberSum_three (g : GrVertex 1 V → ℝ) :
    spanFiberSum g 3
      = ∑ T : GrVertex 3 V, levelLift 1 3 g T ^ 4
        - (gauss2 (Module.finrank F2 V - 1) 2 : ℝ) * ∑ L1 : GrVertex 1 V, g L1 ^ 4
        - (gauss2 (Module.finrank F2 V - 2) 1 : ℝ) * spanFiberSum g 2 := by
  classical
  have h := sum_levelLift_pow_four_fiber (V := V) (ell := 3) (i := 1) g
  rw [show 4 * 1 + 1 = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    spanFiberSum_zero (by omega) g, spanFiberSum_one g] at h
  norm_num at h
  linarith [h]

omit [DecidableEq V] in
/-- `[k-r, ℓ-r]·[k r] = [ℓ r]·[k ℓ]`, the identity that turns a slice count into the
level-`r` weight.  This is `gauss2_subset_subset` read through `card_grVertex_eq_gauss2`. -/
theorem gauss2_slice_card_mul {r : ℕ} (hrl : r ≤ ell) :
    (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
        * (Fintype.card (GrVertex r V) : ℝ)
      = (gauss2 ell r : ℝ) * (Fintype.card (GrVertex ell V) : ℝ) := by
  classical
  have hNl : Fintype.card (GrVertex ell V) = gauss2 (Module.finrank F2 V) ell := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hNr : Fintype.card (GrVertex r V) = gauss2 (Module.finrank F2 V) r := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  rw [hNl, hNr]
  have h : ((gauss2 (Module.finrank F2 V) ell * gauss2 ell r : ℕ) : ℝ)
      = ((gauss2 (Module.finrank F2 V) r
          * gauss2 (Module.finrank F2 V - r) (ell - r) : ℕ) : ℝ) := by
    exact_mod_cast gauss2_subset_subset (Module.finrank F2 V) ell r hrl
  push_cast at h
  linear_combination -h

omit [DecidableEq V] in
/-- **The fibre coefficient, as a ratio of Gaussian binomials.**
`[k-r, ℓ-r] / #Gr(V, ℓ) = [ℓ r] / [k r]`. -/
theorem gauss2_slice_ratio {r : ℕ} (hrl : r ≤ ell) (hlk : ell ≤ Module.finrank F2 V) :
    (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
        / (Fintype.card (GrVertex ell V) : ℝ)
      = (gauss2 ell r : ℝ) / (gauss2 (Module.finrank F2 V) r : ℝ) := by
  have hcardr : (Fintype.card (GrVertex r V) : ℝ)
      = (gauss2 (Module.finrank F2 V) r : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hcardl : (Fintype.card (GrVertex ell V) : ℝ)
      = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hposl : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    rw [hcardl]
    have := gauss2_pos (k := Module.finrank F2 V) (i := ell) hlk
    exact_mod_cast this
  have hposr : (0 : ℝ) < (gauss2 (Module.finrank F2 V) r : ℝ) := by
    have := gauss2_pos (k := Module.finrank F2 V) (i := r) (by omega)
    exact_mod_cast this
  rw [div_eq_div_iff hposl.ne' hposr.ne']
  have h := gauss2_slice_card_mul (V := V) (ell := ell) hrl
  rw [hcardr] at h
  linarith [h]


open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Equation (4) as an exact identity**.  The `d = 1` fibre becomes the paper's
`A₁ = [ℓ 1]·E_{L₁}[g⁴]` on the nose; everything else is the `d = 2, 3` fibres and the
`d = 4` shift, all divided by `#Gr(V, ℓ)`. -/
theorem avg_levelLift_pow_four_one (hell : 4 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    Probability.avg (fun L : GrVertex ell V => levelLift 1 ell g L ^ 4)
      = (gauss2 ell 1 : ℝ) * Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 4)
        + (((gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)
              - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)) * spanFiberSum g 2
            + ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ)
              - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)) * spanFiberSum g 3
            - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)
              * ∑ L1 : GrVertex 1 V, g L1 ^ 4)
          / (Fintype.card (GrVertex ell V) : ℝ) := by
  classical
  have hNl : Fintype.card (GrVertex ell V) = gauss2 (Module.finrank F2 V) ell := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hNr : Fintype.card (GrVertex 1 V) = gauss2 (Module.finrank F2 V) 1 := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hNlpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    rw [hNl]
    exact_mod_cast gauss2_pos hk
  have hNrpos : (0 : ℝ) < (Fintype.card (GrVertex 1 V) : ℝ) := by
    rw [hNr]
    exact_mod_cast gauss2_pos (by omega)
  have hratio := gauss2_slice_card_mul (V := V) (ell := ell) (r := 1) (by omega)
  rw [Probability.avg, Probability.avg, sum_levelLift_pow_four_one hell g hzero]
  field_simp
  linear_combination (∑ L1 : GrVertex 1 V, g L1 ^ 4) * hratio

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The level-`ℓ` fourth moment in closed form.**  For a mean-zero `g` on lines,
`∑_L (∑_{L₁ ⊆ L} g)⁴` is an explicit Gaussian-binomial combination of the same fourth moment
at ambient dimensions `1`, `2` and `3`.

This is `sum_levelLift_pow_four_one` with both fibre sums eliminated by `spanFiberSum_two`
and `spanFiberSum_three`.  Structurally it says everything about `E_L[F_{=1}[L]⁴]` is already
visible inside `3`-dimensional spaces: a quadruple of lines spans at most `4` dimensions, and
mean-zero kills the `4`-dimensional part. -/
theorem sum_levelLift_pow_four_closed (hell : 4 ≤ ell) (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ L : GrVertex ell V, levelLift 1 ell g L ^ 4
      = (((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
            - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          - (gauss2 (Module.finrank F2 V - 1) 1 : ℝ)
            * ((gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)
              - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          + ((gauss2 (Module.finrank F2 V - 2) 1 : ℝ)
                * (gauss2 (Module.finrank F2 V - 1) 1 : ℝ)
              - (gauss2 (Module.finrank F2 V - 1) 2 : ℝ))
            * ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ)
              - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)))
          * ∑ L1 : GrVertex 1 V, g L1 ^ 4
        + (((gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)
              - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
            - (gauss2 (Module.finrank F2 V - 2) 1 : ℝ)
              * ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ)
                - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ)))
          * ∑ P : GrVertex 2 V, levelLift 1 2 g P ^ 4
        + ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ)
            - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          * ∑ T : GrVertex 3 V, levelLift 1 3 g T ^ 4 := by
  rw [sum_levelLift_pow_four_one hell g hzero, spanFiberSum_three g, spanFiberSum_two g]
  ring


/-! ### Sums over lines as sums over vectors, for an arbitrary codomain

`sum_pointFun` converts a sum of *reals* over lines into a sum over vectors.  §5.2 needs the
same conversion applied to each coordinate of a quadruple, where the summand is not a real but
a function of the remaining coordinates, so the codomain has to be arbitrary.
-/

/-- **`sum_pointFun` for an arbitrary codomain.**  Summing over lines is summing over nonzero
vectors: over `F₂` each line has exactly one (`bijective_span_singleton`). -/
theorem sum_grVertex_one {β : Type*} [AddCommMonoid β] (F : GrVertex 1 V → β) :
    ∑ L : GrVertex 1 V, F L
      = ∑ x : V, if h : x = 0 then (0 : β)
          else F ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) h⟩ := by
  classical
  have h0 : (∑ x : V, if h : x = 0 then (0 : β)
        else F ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) h⟩)
      = ∑ x ∈ Finset.univ.erase (0 : V), if h : x = 0 then (0 : β)
          else F ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) h⟩ := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset V)
      (fun x : V => if h : x = 0 then (0 : β)
        else F ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) h⟩)
      (Finset.mem_univ (0 : V))]
    simp
  rw [h0]
  symm
  refine Finset.sum_bij
    (fun (x : V) (hx : x ∈ Finset.univ.erase (0 : V)) =>
      (⟨Submodule.span F2 ({x} : Set V),
        finrank_span_singleton (K := F2) (Finset.mem_erase.mp hx).1⟩ : GrVertex 1 V))
    (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a1 ha1 a2 ha2 h
    exact congrArg Subtype.val
      (bijective_span_singleton.1 (a₁ := ⟨a1, (Finset.mem_erase.mp ha1).1⟩)
        (a₂ := ⟨a2, (Finset.mem_erase.mp ha2).1⟩) (Subtype.ext (congrArg Subtype.val h)))
  · intro b _
    obtain ⟨x, hx⟩ := bijective_span_singleton.2 b
    exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, by rw [← hx]⟩
  · intro a ha
    rw [dite_eq_right (Finset.mem_erase.mp ha).1]


omit [Fintype V] [DecidableEq V] in
/-- The span of a quadruple of *lines* is the span of the four vectors that name them. -/
theorem quadLevelSpan_lines (x y z w : V) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hw : w ≠ 0) :
    quadLevelSpan
        ((⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) hx⟩,
          ⟨Submodule.span F2 ({y} : Set V), finrank_span_singleton (K := F2) hy⟩,
          ⟨Submodule.span F2 ({z} : Set V), finrank_span_singleton (K := F2) hz⟩,
          ⟨Submodule.span F2 ({w} : Set V), finrank_span_singleton (K := F2) hw⟩)
            : QuadLevel 1 V)
      = Submodule.span F2 ({x, y, z, w} : Set V) := by
  rw [quadLevelSpan]
  show (Submodule.span F2 ({x} : Set V) ⊔ Submodule.span F2 ({y} : Set V))
      ⊔ (Submodule.span F2 ({z} : Set V) ⊔ Submodule.span F2 ({w} : Set V))
    = Submodule.span F2 ({x, y, z, w} : Set V)
  rw [← Submodule.span_union, ← Submodule.span_union, ← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

omit [Fintype V] in
/-- `pointFun g` at a nonzero vector is `g` at its line. -/
theorem pointFun_of_ne {g : GrVertex 1 V → ℝ} {x : V} (hx : x ≠ 0) :
    pointFun g x
      = g ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) hx⟩ := by
  rw [pointFun, dite_eq_right hx]


/-- Peeling one line-coordinate of a sum into a vector-coordinate.  The `x = 0` term is
where `pointFun`'s convention `f(0) = 0` does its work. -/
theorem sum_grVertex_one_of {β : Type*} [AddCommMonoid β] (Ψ : GrVertex 1 V → β) (Φ : V → β)
    (h0 : Φ 0 = 0)
    (hne : ∀ (x : V) (hx : x ≠ 0),
      Φ x = Ψ ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) hx⟩) :
    ∑ L : GrVertex 1 V, Ψ L = ∑ x : V, Φ x := by
  rw [sum_grVertex_one Ψ]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst hx
    rw [dite_eq_left rfl, h0]
  · rw [dite_eq_right hx, hne x hx]

open Boolean
open Classical in
/-- **The fibre sums over vectors.**  The span-dimension fibre `S_d` of the fourth-moment
expansion, written as a sum over quadruples of *vectors* instead of quadruples of lines.

The proof applies `sum_grVertex_one_of` four times, peeling from the outside; the `x = 0` terms
match because `pointFun g 0 = 0` makes the vector-side summand vanish there.  This puts `S₂`
and `S₃` in the form in which §5.2's estimates are stated, in particular the paper's
`E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)]`, which `fourier_fourth_convolution` identifies with
`∑_φ f̂(φ)⁴`. -/
theorem spanFiberSum_eq_points (g : GrVertex 1 V → ℝ) (d : ℕ) :
    spanFiberSum g d
      = ∑ p : V × V × V × V,
          (if Module.finrank F2
              (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = d
            then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
            else 0) := by
  classical
  rw [spanFiberSum, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine sum_grVertex_one_of (V := V) (β := ℝ) _ _ ?_ ?_
  · simp
  · intro x hx
    refine (sum_grVertex_one_of (V := V) (β := ℝ) _ _ ?_ ?_).symm
    · simp
    · intro y hy
      refine (sum_grVertex_one_of (V := V) (β := ℝ) _ _ ?_ ?_).symm
      · simp
      · intro z hz
        refine (sum_grVertex_one_of (V := V) (β := ℝ) _ _ ?_ ?_).symm
        · simp
        · intro w hw
          rw [quadLevelSpan_lines x y z w hx hy hz hw, quadLevelProduct,
            pointFun_of_ne hx, pointFun_of_ne hy, pointFun_of_ne hz, pointFun_of_ne hw]


/-! ### Identifying the correlation term

Over `F₂` a quadruple spanning a `3`-space has zero sum exactly when it is of the paper's
`{a, b, c, a+b+c}` type — the `4`-sets `{a, b, a+b, c}` sum to `c ≠ 0`, and a quadruple with
a repeat and zero sum has a repeated *pair*, so spans only a plane.  Those zero-sum
quadruples are parameterized by their first three coordinates, which is exactly the shape of
the paper's `E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)]`.
-/

/-- Quadruples summing to zero are parameterized by their first three coordinates. -/
theorem sum_filter_add_eq_zero {β : Type*} [AddCommMonoid β] (G : V × V × V × V → β) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V =>
        p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0), G p
      = ∑ t : V × V × V, G (t.1, t.2.1, t.2.2, t.1 + t.2.1 + t.2.2) := by
  classical
  have key : ∀ p : V × V × V × V, p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 →
      p.1 + p.2.1 + p.2.2.1 = p.2.2.2 := by
    rintro ⟨a, b, c, d⟩ h
    simp only at h ⊢
    have h2 := congrArg (fun v => v + d) h
    simpa [add_assoc, add_self_eq_zero_f2] using h2
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1, p.2.2.1))
    (fun t => (t.1, t.2.1, t.2.2, t.1 + t.2.1 + t.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro t _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show t.1 + t.2.1 + t.2.2 + (t.1 + t.2.1 + t.2.2) = 0
    exact add_self_eq_zero_f2 _
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, d⟩ := p
    have hkey := key (a, b, c, d) hp.2
    simp only at hkey ⊢
    rw [hkey]
  · intro t _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, d⟩ := p
    have hkey := key (a, b, c, d) hp.2
    simp only at hkey ⊢
    rw [hkey]

omit [Fintype V] [DecidableEq V] in
/-- The fourth point of a zero-sum quadruple adds nothing to the span. -/
theorem span_quad_sum (x y z : V) :
    Submodule.span F2 ({x, y, z, x + y + z} : Set V)
      = Submodule.span F2 ({x, y, z} : Set V) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (by intro v hv; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv ⊢; tauto))
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · exact add_mem (add_mem (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))


open Boolean
open Classical in
/-- **`S₃` split along the zero-sum condition.**  The zero-sum half is exactly the paper's
`∑_{x,y,z} f(x)f(y)f(z)f(x+y+z)` restricted to independent triples — the paper's `A₄` with
`u = x+y+z`.  The other half is the `{a, b, a+b, c}` type, which dies by mean-zero. -/
theorem spanFiberSum_three_split (g : GrVertex 1 V → ℝ) :
    spanFiberSum g 3
      = (∑ t ∈ Finset.univ.filter (fun t : V × V × V =>
            Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3),
          pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2
            * pointFun g (t.1 + t.2.1 + t.2.2))
        + ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V =>
            ¬ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0)),
          (if Module.finrank F2
                (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3
            then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
            else 0) := by
  classical
  rw [spanFiberSum_eq_points g 3,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V × V × V))
      (fun p : V × V × V × V => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0)
      (fun p => if Module.finrank F2
            (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3
          then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
          else 0)]
  congr 1
  rw [sum_filter_add_eq_zero (V := V)
    (fun p => if Module.finrank F2
          (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3
        then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
        else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [span_quad_sum t.1 t.2.1 t.2.2]


/-! ### The mean-zero factorization §5.2 uses four times

Every remaining estimate of §5.2 ends the same way: after the sum over
generic-position tuples is replaced by the sum over all of `V^s`, one coordinate appears in
exactly one factor, so the sum factors through `∑_x f_{=1}(x) = 0`.  The paper uses this for
`A₄`'s `u ∈ {x+y, x+z, y+z}` part, for `A₅` and for `A₆`; it is also what disposes of the
pattern equation (4) omits (see `Grassmann/NonExpanding/ERRATA.md` E65).
-/

/-- **The factorization.**  A sum over `V × α` whose *first* coordinate enters only through a
single `pointFun g` vanishes when `g` has mean zero. -/
theorem sum_pointFun_mul_eq_zero {α : Type*} [Fintype α] (F : α → ℝ)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p : V × α, pointFun g p.1 * F p.2 = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ v : V, ∑ a : α, pointFun g v * F a = pointFun g v * ∑ a : α, F a :=
    fun v => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.sum_mul, sum_pointFun g, hzero, zero_mul]

/-- **`A₅`'s vanishing**.  Over all of `V⁴` the product of four `pointFun`s has a
free first coordinate, so it vanishes by `sum_pointFun_mul_eq_zero`. -/
theorem sum_pointFun_pow_four_eq_zero (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p : V × V × V × V,
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
    (sum_pointFun_mul_eq_zero (V := V) (α := V × V × V)
      (fun q => pointFun g q.1 * pointFun g q.2.1 * pointFun g q.2.2) g hzero)
  ring

open Classical in
/-- Reindexing the `A` family with split `{1,2} | {3,4}`. -/
theorem sum_familyA12 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V =>
        p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2),
          pointFun g q.1 ^ 2 * pointFun g q.2 ^ 2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.1)) (fun q => (q.1, q.1, q.2, q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    rw [e1, e2]
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    rw [← e1, ← e2]
    ring


open Classical in
/-- Reindexing the `A13` family. -/
theorem sum_familyA13 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2), pointFun g q.1 ^ 2 * pointFun g q.2 ^ 2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1)) (fun q => (q.1, q.2, q.1, q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2
    subst e1
    subst e2
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    ring

open Classical in
/-- Reindexing the `A14` family. -/
theorem sum_familyA14 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2), pointFun g q.1 ^ 2 * pointFun g q.2 ^ 2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1)) (fun q => (q.1, q.2, q.2, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2
    subst e1
    subst e2
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    ring

open Classical in
/-- Reindexing the `B4` family. -/
theorem sum_familyB4 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.2.2), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2), pointFun g q.1 ^ 3 * pointFun g q.2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.2)) (fun q => (q.1, q.1, q.1, q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2
    subst e1
    subst e2
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    ring

open Classical in
/-- Reindexing the `B3` family. -/
theorem sum_familyB3 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2), pointFun g q.1 ^ 3 * pointFun g q.2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.1)) (fun q => (q.1, q.1, q.2, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2
    subst e1
    subst e2
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    ring

open Classical in
/-- Reindexing the `B2` family. -/
theorem sum_familyB2 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2), pointFun g q.1 ^ 3 * pointFun g q.2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1)) (fun q => (q.1, q.2, q.1, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2
    subst e1
    subst e2
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    ring

open Classical in
/-- Reindexing the `B1` family. -/
theorem sum_familyB1 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2), pointFun g q.1 ^ 3 * pointFun g q.2 := by
  classical
  refine Finset.sum_nbij' (fun p => (p.2.1, p.1)) (fun q => (q.2, q.1, q.1, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2.symm⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, rfl, rfl, hq.2.symm⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2
    subst e1
    subst e2
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2, -⟩ := hp
    simp only at e1 e2 ⊢
    subst e1
    subst e2
    ring

open Classical in
/-- Reindexing the `C12` family: it is a bijection onto all of `V × V`. -/
theorem sum_familyC12 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.1 + p.2.2.1 + p.2.2.2 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V, pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.1)) (fun q => (q.1, q.1, q.2, q.1 + q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, add_self_eq_zero_f2 _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2
    have h4 : e = a + c := (add_eq_zero_iff_eq_f2 (a + c) e).mp e2
    subst e1
    subst h4
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2 ⊢
    have h4 : e = a + c := (add_eq_zero_iff_eq_f2 (a + c) e).mp e2
    subst e1
    subst h4
    ring

open Classical in
/-- Reindexing the `C13` family: it is a bijection onto all of `V × V`. -/
theorem sum_familyC13 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1 ∧ p.1 + p.2.1 + p.2.2.2 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V, pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1)) (fun q => (q.1, q.2, q.1, q.1 + q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, add_self_eq_zero_f2 _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2
    have h4 : e = a + b := (add_eq_zero_iff_eq_f2 (a + b) e).mp e2
    subst e1
    subst h4
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2 ⊢
    have h4 : e = a + b := (add_eq_zero_iff_eq_f2 (a + b) e).mp e2
    subst e1
    subst h4
    ring

open Classical in
/-- Reindexing the `C14` family: it is a bijection onto all of `V × V`. -/
theorem sum_familyC14 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V, pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1)) (fun q => (q.1, q.2, q.1 + q.2, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, add_self_eq_zero_f2 _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2
    have h4 : c = a + b := (add_eq_zero_iff_eq_f2 (a + b) c).mp e2
    subst e1
    subst h4
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2 ⊢
    have h4 : c = a + b := (add_eq_zero_iff_eq_f2 (a + b) c).mp e2
    subst e1
    subst h4
    ring

open Classical in
/-- Reindexing the `C23` family: it is a bijection onto all of `V × V`. -/
theorem sum_familyC23 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.1 ∧ p.2.1 + p.1 + p.2.2.2 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V, pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  refine Finset.sum_nbij' (fun p => (p.2.1, p.1)) (fun q => (q.2, q.1, q.1, q.1 + q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, add_self_eq_zero_f2 _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2
    have h4 : e = b + a := (add_eq_zero_iff_eq_f2 (b + a) e).mp e2
    subst e1
    subst h4
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2 ⊢
    have h4 : e = b + a := (add_eq_zero_iff_eq_f2 (b + a) e).mp e2
    subst e1
    subst h4
    ring

open Classical in
/-- Reindexing the `C24` family: it is a bijection onto all of `V × V`. -/
theorem sum_familyC24 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.2 ∧ p.2.1 + p.1 + p.2.2.1 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V, pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  refine Finset.sum_nbij' (fun p => (p.2.1, p.1)) (fun q => (q.2, q.1, q.1 + q.2, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, add_self_eq_zero_f2 _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2
    have h4 : c = b + a := (add_eq_zero_iff_eq_f2 (b + a) c).mp e2
    subst e1
    subst h4
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2 ⊢
    have h4 : c = b + a := (add_eq_zero_iff_eq_f2 (b + a) c).mp e2
    subst e1
    subst h4
    ring

open Classical in
/-- Reindexing the `C34` family: it is a bijection onto all of `V × V`. -/
theorem sum_familyC34 (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.2.1 = p.2.2.2 ∧ p.2.2.1 + p.1 + p.2.1 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V, pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  refine Finset.sum_nbij' (fun p => (p.2.2.1, p.1)) (fun q => (q.2, q.1 + q.2, q.1, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl, add_self_eq_zero_f2 _⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2
    have h4 : b = c + a := (add_eq_zero_iff_eq_f2 (c + a) b).mp e2
    subst e1
    subst h4
    rfl
  · intro q _
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b, c, e⟩ := p
    obtain ⟨-, e1, e2⟩ := hp
    simp only at e1 e2 ⊢
    have h4 : b = c + a := (add_eq_zero_iff_eq_f2 (c + a) b).mp e2
    subst e1
    subst h4
    ring


open Classical in
/-- **The `{a, b, a+b, c}` type vanishes.**  A span-`3` quadruple with nonzero total sum has
exactly one *position*-triple summing to zero — its coplanar triple.  Constraining that
triple and leaving the fourth coordinate free makes the sum factor through
`∑_x f(x) = 0`.

Stated for the first three positions; the other three cases are the same up to reindexing.
This is the paper's argument for `A₄`, which it runs for `u ∈ {x+y, x+z, y+z}`. -/
theorem sum_filter_triple_add_eq_zero (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 + p.2.1 + p.2.2.1 = 0),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  have hre : ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 + p.2.1 + p.2.2.1 = 0),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V × V,
          pointFun g q.1
            * (pointFun g q.2.1 * pointFun g q.2.2 * pointFun g (q.2.1 + q.2.2)) := by
    refine Finset.sum_nbij' (fun p => (p.2.2.2, p.1, p.2.1))
      (fun q => (q.2.1, q.2.2, q.2.1 + q.2.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_univ _
    · intro q _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show q.2.1 + q.2.2 + (q.2.1 + q.2.2) = 0
      exact add_self_eq_zero_f2 _
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨a, b, c, e⟩ := p
      have h : a + b = c := by
        have h2 := congrArg (fun v => v + c) hp.2
        simpa [add_assoc, add_self_eq_zero_f2] using h2
      simp only at h ⊢
      rw [h]
    · intro q _
      rfl
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨a, b, c, e⟩ := p
      have h : a + b = c := by
        have h2 := congrArg (fun v => v + c) hp.2
        simpa [add_assoc, add_self_eq_zero_f2] using h2
      simp only at h ⊢
      rw [h]
      ring
  rw [hre]
  exact sum_pointFun_mul_eq_zero (V := V) (α := V × V)
    (fun r => pointFun g r.1 * pointFun g r.2 * pointFun g (r.1 + r.2)) g hzero


open Classical in
/-- Positions `1, 2, 4` version of `sum_filter_triple_add_eq_zero`. -/
theorem sum_filter_triple_add_eq_zero_124 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 + p.2.1 + p.2.2.2 = 0),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_triple_add_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)) (fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring

open Classical in
/-- Positions `1, 3, 4` version of `sum_filter_triple_add_eq_zero`. -/
theorem sum_filter_triple_add_eq_zero_134 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 + p.2.2.1 + p.2.2.2 = 0),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_triple_add_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1)) (fun q => (q.1, q.2.2.2, q.2.1, q.2.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring

open Classical in
/-- Positions `2, 3, 4` version of `sum_filter_triple_add_eq_zero`. -/
theorem sum_filter_triple_add_eq_zero_234 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 + p.2.2.1 + p.2.2.2 = 0),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_triple_add_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)) (fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring


open Classical in
/-- **The `{x, x, y, z}` type vanishes.**  Erratum E65's missing family — a span-`3`
quadruple whose relation has weight `2`, i.e. with a repeated entry and the other two
independent — carries *no* vanishing position-triple, so the triple identities miss it.
It dies instead by the *pair* constraint: fixing `p₁ = p₂` leaves two free coordinates, and
the sum factors through `∑_x f(x) = 0` twice.

Stated for positions `1, 2`; the other five pairs follow by the same reindexing. -/
theorem sum_filter_pair_eq_eq_zero (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  have hre : ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2
      = ∑ q : V × V × V,
          pointFun g q.1 * (pointFun g q.2.1 * pointFun g q.2.2 ^ 2) := by
    refine Finset.sum_nbij' (fun p => (p.2.2.2, p.2.2.1, p.1))
      (fun q => (q.2.2, q.2.2, q.2.1, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_univ _
    · intro q _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨a, b, c, e⟩ := p
      simp only at hp ⊢
      rw [hp.2]
    · intro q _
      rfl
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨a, b, c, e⟩ := p
      simp only at hp ⊢
      rw [hp.2]
      ring
  rw [hre]
  exact sum_pointFun_mul_eq_zero (V := V) (α := V × V)
    (fun r => pointFun g r.1 * pointFun g r.2 ^ 2) g hzero


open Classical in
/-- Positions `1, 3` version of `sum_filter_pair_eq_eq_zero`. -/
theorem sum_filter_pair_eq_eq_zero_13 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_pair_eq_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) (fun q => (q.1, q.2.2.1, q.2.1, q.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring

open Classical in
/-- Positions `1, 4` version of `sum_filter_pair_eq_eq_zero`. -/
theorem sum_filter_pair_eq_eq_zero_14 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.2),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_pair_eq_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1)) (fun q => (q.1, q.2.2.1, q.2.2.2, q.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring

open Classical in
/-- Positions `2, 3` version of `sum_filter_pair_eq_eq_zero`. -/
theorem sum_filter_pair_eq_eq_zero_23 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.1),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_pair_eq_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)) (fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring

open Classical in
/-- Positions `2, 4` version of `sum_filter_pair_eq_eq_zero`. -/
theorem sum_filter_pair_eq_eq_zero_24 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.2),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_pair_eq_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.2.1, p.2.2.2, p.1, p.2.2.1)) (fun q => (q.2.2.1, q.1, q.2.2.2, q.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring

open Boolean
open Classical in
/-- Positions `3, 4` version of `sum_filter_pair_eq_eq_zero`. -/
theorem sum_filter_pair_eq_eq_zero_34 (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.2.1 = p.2.2.2),
        pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 = 0 := by
  classical
  rw [← sum_filter_pair_eq_eq_zero (V := V) g hzero]
  refine Finset.sum_nbij' (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)) (fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    simp only
    ring


/-! ### Equation (4)'s partition misses a pattern

The paper's six sums in equation (4) partition the ordered quadruples `(a, b, c, d)` of lines by
their multiset and its span.  Running through the possibilities:

| multiset | span | paper's term |
|---|---|---|
| `{x,x,x,x}` | `1` | `A₁` |
| `{x,x,x,y}`, `x ≠ y` | `2` | `A₆` |
| `{x,x,y,y}`, `x ≠ y` | `2` | `A₂` |
| `{x,x,y,z}`, three distinct, coplanar | `2` | `A₃` (relabel: the doubled line is the sum of the other two) |
| `{x,x,y,z}`, three distinct, independent | `3` | **none** |
| `{x,y,z,u}`, four distinct | `3` | `A₄` |
| `{x,y,z,w}`, four distinct | `4` | `A₅` |

`A₄` requires `u ∉ {0, x, y, z}`, so it does not reach the fifth row, and `A₃`'s three lines
are coplanar by construction.  See `Grassmann/NonExpanding/ERRATA.md` E65; `quadLevel_missing_pattern` is the
witness.
-/

/-! ### The relation-weight trichotomy

Over `F₂`, four vectors spanning at most a `3`-space satisfy a relation, and a relation is
nothing but a nonempty subset with zero sum.  Listing the `15` nonempty subsets of a
`4`-element index set gives the classification equation (4) is really sorted by:
a vanishing coordinate, an equal *pair*, a vanishing *triple*, or a vanishing total.
-/

omit [Fintype V] in
/-- Four vectors of `V` spanning at most a `3`-space satisfy one of the `15` possible
`F₂`-relations.  Contrapositive of `LinearIndependent F2 ![a, b, c, e]`, which would force
the span to have dimension `4`. -/
theorem quad_relation_of_finrank_le_three (a b c e : V)
    (h : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0
      ∨ a + b = 0 ∨ a + c = 0 ∨ a + e = 0 ∨ b + c = 0 ∨ b + e = 0 ∨ c + e = 0
      ∨ a + b + c = 0 ∨ a + b + e = 0 ∨ a + c + e = 0 ∨ b + c + e = 0
      ∨ a + b + c + e = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hcon
  have hb : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  have hli : LinearIndependent F2 ![a, b, c, e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hg
    rcases hb (g 0) with e0 | e0 <;> rcases hb (g 1) with e1 | e1 <;>
      rcases hb (g 2) with e2 | e2 <;> rcases hb (g 3) with e3 | e3 <;>
      rw [e0, e1, e2, e3] at hg <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hg <;>
      first
        | (intro i; fin_cases i <;> assumption)
        | exact absurd hg (by assumption)
  have hcard := finrank_span_eq_card hli
  have hrange : Set.range ![a, b, c, e] = ({a, b, c, e} : Set V) := by
    ext x
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  rw [hrange] at hcard
  simp at hcard
  omega


omit [Fintype V] in
/-- Three vectors spanning at most a plane satisfy one of the `7` possible `F₂`-relations. -/
theorem triple_relation_of_finrank_le_two (a b c : V)
    (h : Module.finrank F2 (Submodule.span F2 ({a, b, c} : Set V)) ≤ 2) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ a + b = 0 ∨ a + c = 0 ∨ b + c = 0 ∨ a + b + c = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hcon
  have hb : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  have hli : LinearIndependent F2 ![a, b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at hg
    rcases hb (g 0) with e0 | e0 <;> rcases hb (g 1) with e1 | e1 <;>
      rcases hb (g 2) with e2 | e2 <;>
      rw [e0, e1, e2] at hg <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hg <;>
      first
        | (intro i; fin_cases i <;> assumption)
        | exact absurd hg (by assumption)
  have hcard := finrank_span_eq_card hli
  have hrange : Set.range ![a, b, c] = ({a, b, c} : Set V) := by
    ext x
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  rw [hrange] at hcard
  simp at hcard
  omega

omit [Fintype V] [DecidableEq V] in
/-- Over `F₂` a plane has only the four elements `0, a, b, a+b`. -/
theorem mem_span_pair_f2 {a b x : V} (h : x ∈ Submodule.span F2 ({a, b} : Set V)) :
    x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by
  rw [Submodule.mem_span_pair] at h
  obtain ⟨s, t, hst⟩ := h
  have hb : ∀ y : F2, y = 0 ∨ y = 1 := by decide
  rcases hb s with hs | hs <;> rcases hb t with ht | ht <;> rw [hs, ht] at hst <;>
    simp only [zero_smul, one_smul, zero_add, add_zero] at hst <;> subst hst <;> tauto

omit [DecidableEq V] in
/-- A sub-triple of a quadruple spanning a plane also spans at most a plane. -/
theorem finrank_triple_le_two_of_quad {a b c e x y z : V}
    (h2 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2)
    (hx : x ∈ ({a, b, c, e} : Set V)) (hy : y ∈ ({a, b, c, e} : Set V))
    (hz : z ∈ ({a, b, c, e} : Set V)) :
    Module.finrank F2 (Submodule.span F2 ({x, y, z} : Set V)) ≤ 2 := by
  have hle : Submodule.span F2 ({x, y, z} : Set V)
      ≤ Submodule.span F2 ({a, b, c, e} : Set V) := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl | rfl) <;> exact Submodule.subset_span (by assumption)
  have := Submodule.finrank_mono hle
  omega


omit [Fintype V] in
/-- A pair of vectors spans at most a plane. -/
theorem finrank_span_pair_le_two (x y : V) :
    Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) ≤ 2 := by
  refine le_trans (finrank_span_le_card ({x, y} : Set V)) ?_
  simp only [Set.toFinset_insert, Set.toFinset_singleton]
  exact le_trans (Finset.card_insert_le _ _) (by simp)

/-- **The span drop that makes the trichotomy exclusive.**  If two relations hold at once,
all four vectors land in the span of two of them, so the quadruple spans at most a plane —
and in particular not the `3`-space the fibre `d = 3` asks for. -/
theorem finrank_quad_le_two_of_mem_span_pair {a b c e x y : V}
    (ha : a ∈ Submodule.span F2 ({x, y} : Set V))
    (hb : b ∈ Submodule.span F2 ({x, y} : Set V))
    (hc : c ∈ Submodule.span F2 ({x, y} : Set V))
    (he : e ∈ Submodule.span F2 ({x, y} : Set V)) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 2 := by
  have hle : Submodule.span F2 ({a, b, c, e} : Set V) ≤ Submodule.span F2 ({x, y} : Set V) := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  exact le_trans (Submodule.finrank_mono hle) (finrank_span_pair_le_two x y)


omit [Fintype V] in
/-- A triple of vectors spans at most a `3`-space. -/
theorem finrank_span_triple_le_three (x y z : V) :
    Module.finrank F2 (Submodule.span F2 ({x, y, z} : Set V)) ≤ 3 := by
  refine le_trans (finrank_span_le_card ({x, y, z} : Set V)) ?_
  simp only [Set.toFinset_insert, Set.toFinset_singleton]
  refine le_trans (Finset.card_insert_le _ _) ?_
  have := Finset.card_insert_le y ({z} : Finset V)
  simp only [Finset.card_singleton] at this
  omega

/-- A quadruple lying in the span of three vectors spans at most a `3`-space. -/
theorem finrank_quad_le_three_of_mem_span_triple {a b c e x y z : V}
    (ha : a ∈ Submodule.span F2 ({x, y, z} : Set V))
    (hb : b ∈ Submodule.span F2 ({x, y, z} : Set V))
    (hc : c ∈ Submodule.span F2 ({x, y, z} : Set V))
    (he : e ∈ Submodule.span F2 ({x, y, z} : Set V)) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 := by
  have hle : Submodule.span F2 ({a, b, c, e} : Set V) ≤ Submodule.span F2 ({x, y, z} : Set V) := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl | rfl | rfl) <;> assumption
  exact le_trans (Submodule.finrank_mono hle) (finrank_span_triple_le_three x y z)


/-- Two distinct nonzero vectors span exactly a plane. -/
theorem finrank_span_pair_eq_two {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) = 2 := by
  have hle := finrank_span_pair_le_two (V := V) a b
  have hone : Module.finrank F2 (Submodule.span F2 ({a} : Set V)) = 1 :=
    finrank_span_singleton (K := F2) ha
  have hsub : Submodule.span F2 ({a} : Set V) ≤ Submodule.span F2 ({a, b} : Set V) :=
    Submodule.span_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx])
  have hge : 1 ≤ Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) := by
    have := Submodule.finrank_mono hsub
    omega
  by_contra hne
  have h1 : Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) = 1 := by omega
  have heq : Submodule.span F2 ({a} : Set V) = Submodule.span F2 ({a, b} : Set V) :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [hone, h1])
  have hbmem : b ∈ Submodule.span F2 ({a} : Set V) := by
    rw [heq]
    exact Submodule.subset_span (by simp)
  rw [Submodule.mem_span_singleton] at hbmem
  obtain ⟨t, ht⟩ := hbmem
  rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) t with h | h
  · rw [h, zero_smul] at ht
    exact hb ht.symm
  · rw [h, one_smul] at ht
    exact hab ht

omit [Fintype V] [DecidableEq V] in
/-- A quadruple with all four entries equal spans a line, not a plane. -/
theorem quad_all_eq_contra {a : V} (ha : a ≠ 0)
    (h2 : Module.finrank F2 (Submodule.span F2 ({a, a, a, a} : Set V)) = 2) : False := by
  rw [show ({a, a, a, a} : Set V) = {a} from by simp,
    finrank_span_singleton (K := F2) ha] at h2
  omega

/-- **Covering for the `d = 2` fibre.**  A quadruple of nonzero vectors spanning exactly a
plane falls into one of thirteen patterns: three `2+2` splittings, four `3+1` splittings, and
six of the form "one pair is equal, and that value is the sum of the other two". -/
theorem quad_two_covering {a b c e : V}
    (h2 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    (a = b ∧ c = e ∧ a ≠ c) ∨ (a = c ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = c ∧ a ≠ b)
      ∨ (a = b ∧ b = c ∧ a ≠ e) ∨ (a = b ∧ b = e ∧ a ≠ c)
      ∨ (a = c ∧ c = e ∧ a ≠ b) ∨ (b = c ∧ c = e ∧ a ≠ b)
      ∨ (a = b ∧ a + c + e = 0) ∨ (a = c ∧ a + b + e = 0) ∨ (a = e ∧ a + b + c = 0)
      ∨ (b = c ∧ b + a + e = 0) ∨ (b = e ∧ b + a + c = 0)
      ∨ (c = e ∧ c + a + b = 0) := by
  by_cases hab : a = b
  · subst hab
    have htri := triple_relation_of_finrank_le_two a c e
      (finrank_triple_le_two_of_quad h2 (by simp) (by simp) (by simp))
    rcases htri with h | h | h | h | h | h | h
    · exact absurd h ha
    · exact absurd h hc
    · exact absurd h he
    · have hac : a = c := ((add_eq_zero_iff_eq_f2 a c).mp h).symm
      by_cases hae : a = e
      · exfalso
        subst hac
        subst hae
        exact quad_all_eq_contra ha h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hac, hae⟩)))
    · have hae : a = e := ((add_eq_zero_iff_eq_f2 a e).mp h).symm
      by_cases hac : a = c
      · exfalso
        subst hac
        subst hae
        exact quad_all_eq_contra ha h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hae, hac⟩))))
    · have hce : c = e := ((add_eq_zero_iff_eq_f2 c e).mp h).symm
      by_cases hac : a = c
      · exfalso
        subst hac
        subst hce
        exact quad_all_eq_contra ha h2
      · exact Or.inl ⟨rfl, hce, hac⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))
  · have htri := triple_relation_of_finrank_le_two a b c
      (finrank_triple_le_two_of_quad h2 (by simp) (by simp) (by simp))
    rcases htri with h | h | h | h | h | h | h
    · exact absurd h ha
    · exact absurd h hb
    · exact absurd h hc
    · exact absurd ((add_eq_zero_iff_eq_f2 a b).mp h).symm hab
    · have hac : a = c := ((add_eq_zero_iff_eq_f2 a c).mp h).symm
      have htri2 := triple_relation_of_finrank_le_two a b e
        (finrank_triple_le_two_of_quad h2 (by simp) (by simp) (by simp))
      rcases htri2 with h' | h' | h' | h' | h' | h' | h'
      · exact absurd h' ha
      · exact absurd h' hb
      · exact absurd h' he
      · exact absurd ((add_eq_zero_iff_eq_f2 a b).mp h').symm hab
      · have hae : a = e := ((add_eq_zero_iff_eq_f2 a e).mp h').symm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, hac ▸ hae, hab⟩)))))
      · have hbe : b = e := ((add_eq_zero_iff_eq_f2 b e).mp h').symm
        exact Or.inr (Or.inl ⟨hac, hbe, hab⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, h'⟩))))))))
    · have hbc : b = c := ((add_eq_zero_iff_eq_f2 b c).mp h).symm
      have htri2 := triple_relation_of_finrank_le_two a b e
        (finrank_triple_le_two_of_quad h2 (by simp) (by simp) (by simp))
      rcases htri2 with h' | h' | h' | h' | h' | h' | h'
      · exact absurd h' ha
      · exact absurd h' hb
      · exact absurd h' he
      · exact absurd ((add_eq_zero_iff_eq_f2 a b).mp h').symm hab
      · have hae : a = e := ((add_eq_zero_iff_eq_f2 a e).mp h').symm
        exact Or.inr (Or.inr (Or.inl ⟨hae, hbc, hab⟩))
      · have hbe : b = e := ((add_eq_zero_iff_eq_f2 b e).mp h').symm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hbc ▸ hbe, hab⟩))))))
      · have hbae : b + a + e = 0 := by
          rw [show b + a + e = a + b + e from by abel]
          exact h'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hbae⟩))))))))))
    · have hpair : Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) = 2 :=
        finrank_span_pair_eq_two ha hb hab
      have hsub : Submodule.span F2 ({a, b} : Set V)
          ≤ Submodule.span F2 ({a, b, c, e} : Set V) :=
        Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto)
      have heq : Submodule.span F2 ({a, b} : Set V)
          = Submodule.span F2 ({a, b, c, e} : Set V) :=
        Submodule.eq_of_le_of_finrank_eq hsub (by rw [hpair, h2])
      have hemem : e ∈ Submodule.span F2 ({a, b} : Set V) := by
        rw [heq]
        exact Submodule.subset_span (by simp)
      have hcab : c = a + b := (add_eq_zero_iff_eq_f2 (a + b) c).mp h
      rcases mem_span_pair_f2 hemem with h' | h' | h' | h'
      · exact absurd h' he
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h'.symm, h⟩)))))))))
      · have hbac : b + a + c = 0 := by
          rw [show b + a + c = a + b + c from by abel]
          exact h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h'.symm, hbac⟩)))))))))))
      · have hce : c = e := by rw [hcab, h']
        have hcab' : c + a + b = 0 := by
          rw [show c + a + b = a + b + c from by abel]
          exact h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hce, hcab'⟩))))))))))))


omit [Fintype V] [DecidableEq V] in
/-- Three nonzero vectors summing to zero are pairwise distinct: this is what makes the six
`C`-patterns of `quad_two_covering` carry exactly *three* distinct values. -/
theorem cpattern_distinct {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : u + v + w = 0) : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  refine ⟨?_, ?_, ?_⟩
  · intro huv
    apply hw
    rw [huv] at h
    rwa [add_self_eq_zero_f2, zero_add] at h
  · intro huw
    apply hv
    have h' : u + v + u = 0 := by rw [huw] at h ⊢; exact h
    rw [show u + v + u = v + (u + u) from by abel, add_self_eq_zero_f2, add_zero] at h'
    exact h'
  · intro hvw
    apply hu
    have h' : u + v + v = 0 := by rw [hvw] at h ⊢; exact h
    rwa [add_assoc, add_self_eq_zero_f2, add_zero] at h'


/-- Three nonzero vectors summing to zero span exactly a plane. -/
theorem finrank_span_triple_eq_two_of_sum {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : u + v + w = 0) :
    Module.finrank F2 (Submodule.span F2 ({u, v, w} : Set V)) = 2 := by
  obtain ⟨huv, -, -⟩ := cpattern_distinct hu hv hw h
  have hwuv : w = u + v := (add_eq_zero_iff_eq_f2 (u + v) w).mp h
  have hspan : Submodule.span F2 ({u, v, w} : Set V) = Submodule.span F2 ({u, v} : Set V) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · rw [hwuv]
        exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
  rw [hspan, finrank_span_pair_eq_two hu hv huv]

/-- Each of the thirteen patterns of `quad_two_covering` does span exactly a plane. -/
theorem quad_two_of_pattern {a b c e : V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (H : (a = b ∧ c = e ∧ a ≠ c) ∨ (a = c ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = c ∧ a ≠ b)
      ∨ (a = b ∧ b = c ∧ a ≠ e) ∨ (a = b ∧ b = e ∧ a ≠ c)
      ∨ (a = c ∧ c = e ∧ a ≠ b) ∨ (b = c ∧ c = e ∧ a ≠ b)
      ∨ (a = b ∧ a + c + e = 0) ∨ (a = c ∧ a + b + e = 0) ∨ (a = e ∧ a + b + c = 0)
      ∨ (b = c ∧ b + a + e = 0) ∨ (b = e ∧ b + a + c = 0)
      ∨ (c = e ∧ c + a + b = 0)) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 := by
  have hpairset : ∀ {x y : V}, x ≠ 0 → y ≠ 0 → x ≠ y →
      ({x, y} : Set V) = {a, b, c, e} →
      Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 := by
    intro x y hx hy hxy hset
    rw [← hset, finrank_span_pair_eq_two hx hy hxy]
  have htripleset : ∀ {u v w : V}, u ≠ 0 → v ≠ 0 → w ≠ 0 → u + v + w = 0 →
      ({u, v, w} : Set V) = {a, b, c, e} →
      Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 := by
    intro u v w hu hv hw h hset
    rw [← hset, finrank_span_triple_eq_two_of_sum hu hv hw h]
  rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩
  · subst h1; subst h2; exact hpairset ha hc h3 (by ext x; simp; try tauto)
  · subst h1; subst h2; exact hpairset ha hb h3 (by ext x; simp; try tauto)
  · subst h1; subst h2; exact hpairset ha hb h3 (by ext x; simp; try tauto)
  · subst h1; subst h2; exact hpairset ha he h3 (by ext x; simp; try tauto)
  · subst h1; subst h2; exact hpairset ha hc h3 (by ext x; simp; try tauto)
  · subst h1; subst h2; exact hpairset ha hb h3 (by ext x; simp; try tauto)
  · subst h1; subst h2; exact hpairset ha hb h3 (by ext x; simp; try tauto)
  · subst h1; exact htripleset ha hc he h2 (by ext x; simp; try tauto)
  · subst h1; exact htripleset ha hb he h2 (by ext x; simp; try tauto)
  · subst h1; exact htripleset ha hb hc h2 (by ext x; simp; try tauto)
  · subst h1; exact htripleset hb ha he h2 (by ext x; simp; try tauto)
  · subst h1; exact htripleset hb ha hc h2 (by ext x; simp; try tauto)
  · subst h1; exact htripleset hc ha hb h2 (by ext x; simp; try tauto)


omit [Fintype V] [DecidableEq V] in
/-- `x + (x + y) = y` over `F₂`, in the right-associated shape `simp` normalizes to. -/
theorem add_add_cancel_f2 (x y : V) : x + (x + y) = y := by
  rw [← add_assoc, add_self_eq_zero_f2, zero_add]

open Boolean
set_option maxRecDepth 8000 in
open Classical in
-- The forty cases below are discharged by one uniform `simp_all` set.  Each case needs a
-- different subset of it, so `linter.unusedSimpArgs` fires on almost every line; minimising
-- each list individually would replace one readable repeated tactic with forty subtly
-- different ones.
set_option linter.unusedSimpArgs false in
/-- **The `d = 2` fibre summand splits into thirteen patterns.**  Covering is
`quad_two_covering`; exclusivity holds because the thirteen patterns induce thirteen
*different* equality partitions of the four positions. -/
theorem quad_two_split_pointwise (g : GrVertex 1 V → ℝ) (a b c e : V) :
    (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      = (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = b ∧ c = e ∧ a ≠ c) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = c ∧ b = e ∧ a ≠ b) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = e ∧ b = c ∧ a ≠ b) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = b ∧ b = c ∧ a ≠ e) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = b ∧ b = e ∧ a ≠ c) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = c ∧ c = e ∧ a ≠ b) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (b = c ∧ c = e ∧ a ≠ b) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = b ∧ a + c + e = 0) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = c ∧ a + b + e = 0) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (a = e ∧ a + b + c = 0) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (b = c ∧ b + a + e = 0) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (b = e ∧ b + a + c = 0) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ (c = e ∧ c + a + b = 0) then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0) := by
  classical
  by_cases hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0
  · have hp : pointFun g a * pointFun g b * pointFun g c * pointFun g e = 0 := by
      rcases hz with h | h | h | h <;> subst h <;> simp
    simp [hp]
  push Not at hz
  obtain ⟨ha, hb, hc, he⟩ := hz
  by_cases h2 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2
  · rcases quad_two_covering h2 ha hb hc he with
      H | H | H | H | H | H | H | H | H | H | H | H | H
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2, H3⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2, H3⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2⟩,
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2])]
      ring
    · obtain ⟨H1, H2⟩ := H
      rw [ite_eq_left h2,
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2, hp3⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_right (by rintro ⟨-, hp1, hp2⟩; simp_all [add_assoc, add_comm, add_left_comm, add_self_eq_zero_f2, add_add_cancel_f2]),
        ite_eq_left ⟨h2, H1, H2⟩]
      ring
  · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1)]
    ring


omit [Fintype V] in
/-- The `dim = 2` side condition can be dropped from any pattern that already forces it. -/
theorem drop_dim_cond (g : GrVertex 1 V → ℝ) {a b c e : V} (Q : Prop) [Decidable Q]
    (hQ : a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → Q → Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2) :
    (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 2 ∧ Q then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0) = (if Q then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0) := by
  classical
  by_cases hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0
  · have hp : pointFun g a * pointFun g b * pointFun g c * pointFun g e = 0 := by
      rcases hz with h | h | h | h <;> subst h <;> simp
    simp [hp]
  push Not at hz
  obtain ⟨ha, hb, hc, he⟩ := hz
  by_cases hq : Q
  · rw [ite_eq_left ⟨hQ ha hb hc he hq, hq⟩, ite_eq_left hq]
  · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]


omit [Fintype V] [DecidableEq V] in
/-- The `(2,2)` family, over an arbitrary index type. -/
theorem sum_offdiag_sq_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) :
    ∑ x : ι, ∑ y : ι, (if x = y then 0 else f x ^ 2 * f y ^ 2)
      = (∑ x : ι, f x ^ 2) ^ 2 - ∑ x : ι, f x ^ 4 := by
  have hinner : ∀ x : ι, ∑ y : ι, (if x = y then 0 else f x ^ 2 * f y ^ 2)
      = f x ^ 2 * (∑ y : ι, f y ^ 2) - f x ^ 4 := by
    intro x
    have h : ∑ y : ι, (if x = y then 0 else f x ^ 2 * f y ^ 2)
        = (∑ y : ι, f x ^ 2 * f y ^ 2)
          - ∑ y : ι, (if x = y then f x ^ 2 * f y ^ 2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> simp [hxy]
    rw [h, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ x (fun y => f x ^ 2 * f y ^ 2),
      ite_eq_left (Finset.mem_univ _)]
    ring
  rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sq]

omit [Fintype V] [DecidableEq V] in
/-- The `(3,1)` family, over an arbitrary index type: it needs mean-zero. -/
theorem sum_offdiag_cube_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hzero : ∑ x : ι, f x = 0) :
    ∑ x : ι, ∑ y : ι, (if x = y then 0 else f x ^ 3 * f y)
      = - ∑ x : ι, f x ^ 4 := by
  have hinner : ∀ x : ι, ∑ y : ι, (if x = y then 0 else f x ^ 3 * f y) = - f x ^ 4 := by
    intro x
    have h : ∑ y : ι, (if x = y then 0 else f x ^ 3 * f y)
        = (∑ y : ι, f x ^ 3 * f y)
          - ∑ y : ι, (if x = y then f x ^ 3 * f y else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> simp [hxy]
    rw [h, ← Finset.mul_sum, hzero, mul_zero,
      Finset.sum_ite_eq Finset.univ x (fun y => f x ^ 3 * f y),
      ite_eq_left (Finset.mem_univ _)]
    ring
  rw [Finset.sum_congr rfl fun x _ => hinner x, ← Finset.sum_neg_distrib]

/-- `∑_x f(x)^n` over points equals `∑_L g(L)^n` over lines, for `n ≥ 1`. -/
theorem sum_pointFun_pow (g : GrVertex 1 V → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ x : V, pointFun g x ^ n = ∑ L1 : GrVertex 1 V, g L1 ^ n := by
  classical
  refine (sum_grVertex_one_of (V := V) (β := ℝ) (fun L => g L ^ n)
    (fun x => pointFun g x ^ n) ?_ ?_).symm
  · rw [pointFun_zero]
    exact zero_pow (by omega)
  · intro x hx
    rw [pointFun_of_ne hx]


/-- **The three-distinct family, by Cauchy–Schwarz.**  `|T| ≤ (∑_x f(x)²)²` where
`T = ∑_{a,b} f(a)² f(b) f(a+b)`.  This is the paper's `A₃` bound. -/
theorem abs_sum_cross_le (g : GrVertex 1 V → ℝ) :
    |∑ p : V × V, pointFun g p.1 ^ 2 * pointFun g p.2 * pointFun g (p.1 + p.2)|
      ≤ (∑ x : V, pointFun g x ^ 2) ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
    (fun p => pointFun g p.1 * pointFun g p.2)
    (fun p => pointFun g p.1 * pointFun g (p.1 + p.2))
  have hT : ∑ p : V × V, (pointFun g p.1 * pointFun g p.2)
        * (pointFun g p.1 * pointFun g (p.1 + p.2))
      = ∑ p : V × V, pointFun g p.1 ^ 2 * pointFun g p.2 * pointFun g (p.1 + p.2) :=
    Finset.sum_congr rfl fun p _ => by ring
  have h1 : ∑ p : V × V, (pointFun g p.1 * pointFun g p.2) ^ 2
      = (∑ x : V, pointFun g x ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hstep : ∀ a : V, ∑ b : V, (pointFun g a * pointFun g b) ^ 2
        = pointFun g a ^ 2 * ∑ x : V, pointFun g x ^ 2 := by
      intro a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl fun a _ => hstep a, ← Finset.sum_mul, sq]
  have h2 : ∑ p : V × V, (pointFun g p.1 * pointFun g (p.1 + p.2)) ^ 2
      = (∑ x : V, pointFun g x ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hstep : ∀ a : V, ∑ b : V, (pointFun g a * pointFun g (a + b)) ^ 2
        = pointFun g a ^ 2 * ∑ x : V, pointFun g x ^ 2 := by
      intro a
      have hshift : ∑ b : V, pointFun g (a + b) ^ 2 = ∑ x : V, pointFun g x ^ 2 :=
        Fintype.sum_equiv (Equiv.addLeft a) (fun b => pointFun g (a + b) ^ 2)
          (fun x => pointFun g x ^ 2) (fun b => rfl)
      rw [← hshift, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl fun a _ => hstep a, ← Finset.sum_mul, sq]
  rw [hT, h1, h2] at hcs
  have hS0 : (0 : ℝ) ≤ (∑ x : V, pointFun g x ^ 2) ^ 2 := by positivity
  nlinarith [hcs, sq_abs (∑ p : V × V,
      pointFun g p.1 ^ 2 * pointFun g p.2 * pointFun g (p.1 + p.2)),
    abs_nonneg (∑ p : V × V,
      pointFun g p.1 ^ 2 * pointFun g p.2 * pointFun g (p.1 + p.2)), hS0]


open Classical in
/-- The `A`-family value: `∑_{x ≠ y} f(x)² f(y)² = (∑ g²)² - ∑ g⁴`. -/
theorem sum_A0 (g : GrVertex 1 V → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2),
        pointFun g q.1 ^ 2 * pointFun g q.2 ^ 2
      = (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2 - ∑ L1 : GrVertex 1 V, g L1 ^ 4 := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hflip : ∀ x y : V,
      (if x ≠ y then pointFun g x ^ 2 * pointFun g y ^ 2 else 0)
        = (if x = y then 0 else pointFun g x ^ 2 * pointFun g y ^ 2) := by
    intro x y
    by_cases h : x = y <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hflip x y,
    sum_offdiag_sq_gen (pointFun g), sum_pointFun_pow g 2 (by omega),
    sum_pointFun_pow g 4 (by omega)]

open Boolean
open Classical in
/-- The `B`-family value: `∑_{x ≠ y} f(x)³ f(y) = -∑ g⁴`, by mean-zero. -/
theorem sum_B0 (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ q ∈ Finset.univ.filter (fun q : V × V => q.1 ≠ q.2),
        pointFun g q.1 ^ 3 * pointFun g q.2
      = - ∑ L1 : GrVertex 1 V, g L1 ^ 4 := by
  classical
  have hz : ∑ x : V, pointFun g x = 0 := by rw [sum_pointFun g, hzero]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hflip : ∀ x y : V,
      (if x ≠ y then pointFun g x ^ 3 * pointFun g y else 0)
        = (if x = y then 0 else pointFun g x ^ 3 * pointFun g y) := by
    intro x y
    by_cases h : x = y <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hflip x y,
    sum_offdiag_cube_gen (pointFun g) hz, sum_pointFun_pow g 4 (by omega)]


/-- `drop_dim_cond` summed over all quadruples: the `dim = 2` condition can be dropped from a
family sum whose pattern `Q` forces it. -/
theorem sum_drop_dim (g : GrVertex 1 V → ℝ) (Q : V × V × V × V → Prop) [DecidablePred Q]
    (hQ : ∀ p : V × V × V × V, p.1 ≠ 0 → p.2.1 ≠ 0 → p.2.2.1 ≠ 0 → p.2.2.2 ≠ 0 →
      Q p → Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) :
    ∑ p : V × V × V × V, (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ Q p then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter Q, pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ =>
    drop_dim_cond g (Q p) (fun ha hb hc he hq => hQ p ha hb hc he hq)

open Boolean
open Classical in
/-- **TR17-094's `A₂`, `A₃`, `A₆`, exactly.**  The `d = 2` fibre of the fourth moment is

`S₂ = 3[(∑ g²)² - ∑ g⁴] - 4 ∑ g⁴ + 6 T`,  `T = ∑_{a,b} f(a)² f(b) f(a+b)`,

the three families of `quad_two_split_pointwise`.  The `[k-1, 1] ∑ g⁴` that
`spanFiberSum_two` subtracts has cancelled: it was the `(4,0,0)` term of the plane
expansion, and what survives carries no factor of `2^k`. -/
theorem spanFiberSum_two_closed (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    spanFiberSum g 2
      = 3 * ((∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2 - ∑ L1 : GrVertex 1 V, g L1 ^ 4)
        + 4 * (- ∑ L1 : GrVertex 1 V, g L1 ^ 4)
        + 6 * ∑ q : V × V,
            pointFun g q.1 ^ 2 * pointFun g q.2 * pointFun g (q.1 + q.2) := by
  classical
  have hdA12 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inl hq))
  have hdA13 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inl hq)))
  have hdA14 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.1) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.1)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inl hq))))
  have hdB4 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.2.2) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.2.2), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.1 ≠ p.2.2.2)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inl hq)))))
  have hdB3 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.2.1)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))
  have hdB2 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))))
  have hdB1 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))))
  have hdC12 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.1 ∧ p.1 + p.2.2.1 + p.2.2.2 = 0) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.1 ∧ p.1 + p.2.2.1 + p.2.2.2 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.1 ∧ p.1 + p.2.2.1 + p.2.2.2 = 0)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))))))
  have hdC13 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.2.1 ∧ p.1 + p.2.1 + p.2.2.2 = 0) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.1 ∧ p.1 + p.2.1 + p.2.2.2 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.2.1 ∧ p.1 + p.2.1 + p.2.2.2 = 0)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))))))
  have hdC14 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.1 = p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 = 0) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.1 = p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.1 = p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 = 0)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))))))))
  have hdC23 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.2.1 = p.2.2.1 ∧ p.2.1 + p.1 + p.2.2.2 = 0) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.1 ∧ p.2.1 + p.1 + p.2.2.2 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.2.1 = p.2.2.1 ∧ p.2.1 + p.1 + p.2.2.2 = 0)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))))))))
  have hdC24 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.2.1 = p.2.2.2 ∧ p.2.1 + p.1 + p.2.2.1 = 0) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.1 = p.2.2.2 ∧ p.2.1 + p.1 + p.2.2.1 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.2.1 = p.2.2.2 ∧ p.2.1 + p.1 + p.2.2.1 = 0)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))))))))))
  have hdC34 : ∑ p : V × V × V × V,
      (if (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 2) ∧ (p.2.2.1 = p.2.2.2 ∧ p.2.2.1 + p.1 + p.2.1 = 0) then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => p.2.2.1 = p.2.2.2 ∧ p.2.2.1 + p.1 + p.2.1 = 0), pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 :=
    sum_drop_dim g (fun p => p.2.2.1 = p.2.2.2 ∧ p.2.2.1 + p.1 + p.2.1 = 0)
      (fun p ha hb hc he hq => quad_two_of_pattern ha hb hc he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hq))))))))))))))
  rw [spanFiberSum_eq_points g 2,
    Finset.sum_congr rfl fun (p : V × V × V × V) _ =>
      quad_two_split_pointwise g p.1 p.2.1 p.2.2.1 p.2.2.2]
  simp only [Finset.sum_add_distrib]
  rw [hdA12, hdA13, hdA14, hdB4, hdB3, hdB2, hdB1, hdC12, hdC13, hdC14, hdC23, hdC24, hdC34]
  rw [sum_familyA12 g, sum_familyA13 g, sum_familyA14 g, sum_familyB4 g, sum_familyB3 g, sum_familyB2 g, sum_familyB1 g, sum_familyC12 g, sum_familyC13 g, sum_familyC14 g, sum_familyC23 g, sum_familyC24 g, sum_familyC34 g]
  rw [sum_A0 g, sum_B0 g hzero]
  ring


open Boolean
open Classical in
/-- **TR17-094's `A₂`, `A₃`, `A₆`, sharply bounded.**  `|S₂| ≤ 9 (∑ g²)² + 7 ∑ g⁴`.

Unlike `abs_spanFiberSum_two_le` this carries **no** `[k-1, 1]` factor: the exact evaluation
`spanFiberSum_two_closed` shows that term cancels.  Claim 5.5 turns `(∑ g²)²` into
`η²/[ℓ 1]²`, giving erratum E66's `9η²`. -/
theorem abs_spanFiberSum_two_sharp (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    |spanFiberSum g 2|
      ≤ 9 * (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2 + 7 * ∑ L1 : GrVertex 1 V, g L1 ^ 4 := by
  classical
  rw [spanFiberSum_two_closed g hzero]
  have hT := abs_sum_cross_le (V := V) g
  rw [sum_pointFun_pow g 2 (by omega)] at hT
  have hsq : (0 : ℝ) ≤ (∑ L1 : GrVertex 1 V, g L1 ^ 2) ^ 2 := sq_nonneg _
  have hg4 : (0 : ℝ) ≤ ∑ L1 : GrVertex 1 V, g L1 ^ 4 :=
    Finset.sum_nonneg fun L _ => by positivity
  have hTabs := abs_le.mp hT
  rw [abs_le]
  constructor <;> linarith [hTabs.1, hTabs.2]


/-! ## The index-`2` closed form and equation (4)'s two ratio bounds -/

/-- **The closed form at index `2`.**  `3 [n 2] = (2^n - 1)(2^{n-1} - 1)`. -/
theorem gauss2_two_real (m : ℕ) :
    3 * (gauss2 (m + 2) 2 : ℝ) = ((2 : ℝ) ^ (m + 2) - 1) * ((2 : ℝ) ^ (m + 1) - 1) := by
  have h1 := gauss2_mul_pow_sub_one_real (m + 1) 1
  have h2 : (gauss2 (m + 1) 1 : ℝ) = (2 : ℝ) ^ (m + 1) - 1 := gauss2_one_real (m + 1)
  norm_num at h1
  rw [h2] at h1
  linear_combination h1

/-- `[k 1]² ≤ 7 [k 2]` for `k ≥ 3`: this is the factor that appears when `∑_L g²` is
rewritten as `[k 1] · E[g²]` inside equation (4)'s `A₂` term. -/
theorem gauss2_one_sq_le_seven_two {k : ℕ} (hk : 3 ≤ k) :
    (gauss2 k 1 : ℝ) ^ 2 ≤ 7 * (gauss2 k 2 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h2 := gauss2_two_real m
  have h1 : (gauss2 (m + 2) 1 : ℝ) = (2 : ℝ) ^ (m + 2) - 1 := gauss2_one_real (m + 2)
  have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
  have hge : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hpow] at h2
  rw [h1, hpow]
  nlinarith [h2, hge]

/-- `6 [ℓ 2] ≤ [ℓ 1]²`: the reciprocal factor, from `3 [ℓ 2] = [ℓ 1][ℓ-1, 1]` and
`2[ℓ-1, 1] ≤ [ℓ 1]`. -/
theorem gauss2_two_le_one_sq (ell : ℕ) :
    6 * (gauss2 ell 2 : ℝ) ≤ (gauss2 ell 1 : ℝ) ^ 2 := by
  rcases Nat.lt_or_ge ell 2 with hl | hl
  · have hz : gauss2 ell 2 = 0 := gauss2_eq_zero_of_lt (by omega)
    rw [hz, Nat.cast_zero, mul_zero]
    positivity
  · obtain ⟨m, rfl⟩ : ∃ m, ell = m + 2 := ⟨ell - 2, by omega⟩
    have h2 := gauss2_two_real m
    have h1 : (gauss2 (m + 2) 1 : ℝ) = (2 : ℝ) ^ (m + 2) - 1 := gauss2_one_real (m + 2)
    have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hpow] at h2
    rw [h1, hpow]
    nlinarith [h2, hge]


/-- `[k 1]·2^k ≤ 8 [k 2]`: the ratio `[k 1]/[k 2]` is `O(2^{-k})`, which is what makes the
`∑ g⁴` part of equation (4)'s `A₂` term negligible. -/
theorem gauss2_one_mul_two_pow_le {k : ℕ} (hk : 3 ≤ k) :
    (gauss2 k 1 : ℝ) * (2 : ℝ) ^ k ≤ 8 * (gauss2 k 2 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h2 := gauss2_two_real m
  have h1 : (gauss2 (m + 2) 1 : ℝ) = (2 : ℝ) ^ (m + 2) - 1 := gauss2_one_real (m + 2)
  have e1 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 2) / 2 := by ring
  rw [e1] at h2
  have hTge : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h1]
  have hA : (0 : ℝ) < (2 : ℝ) ^ (m + 2) - 1 := by linarith
  nlinarith [h2, hTge, hA]

/-- `[k 2]·2^k ≤ 56 [k 3]`: likewise for `A₄`'s degenerate error term. -/
theorem gauss2_two_mul_two_pow_le {k : ℕ} (hk : 3 ≤ k) :
    (gauss2 k 2 : ℝ) * (2 : ℝ) ^ k ≤ 56 * (gauss2 k 3 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h3 := gauss2_three_real m
  have h2 := gauss2_two_real (m + 1)
  rw [show m + 1 + 2 = m + 3 from by omega, show m + 1 + 1 = m + 2 from by omega] at h2
  have e2 : (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (m + 3) / 2 := by ring
  have e1 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 3) / 4 := by ring
  rw [e2, e1] at h3
  rw [e2] at h2
  have hTge : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA : (0 : ℝ) < (2 : ℝ) ^ (m + 3) - 1 := by linarith
  have hB : (0 : ℝ) < (2 : ℝ) ^ (m + 3) / 2 - 1 := by linarith
  nlinarith [h2, h3, hTge, hA, hB, mul_pos hA hB]


/-! ### The final chain of §5.2

`E_L[Z⁴] - |A₂| - |A₃| - |A₅| - |A₆| ≥ η⁵/(512δ⁴) - 11η² ≥ η⁵/(1024δ⁴)`, whose `11η²` needs
`η³ ≥ 11·1024 δ⁴`.  Erratum E66 raises the paper's `2η²` to `9η²`, and the fibre
coefficients contribute a further `1.5η²`; `η ≥ 30δ^{4/3}` supplies `η³ ≥ 27000δ⁴`, which is
comfortably more than the `11264δ⁴` needed. -/

/-- `η ≥ 30 δ^{4/3}` gives `η³ ≥ 27000 δ⁴`. -/
theorem eta_cube_ge (eta delta : ℝ) (hd : 0 < delta)
    (hbig : 30 * delta ^ ((4 : ℝ) / 3) ≤ eta) :
    27000 * delta ^ 4 ≤ eta ^ 3 := by
  have hpos : (0 : ℝ) < delta ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  have hr : (delta ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = delta ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (delta ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hd.le]
    norm_num
  have hcube : (30 * delta ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ eta ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hbig 3
  calc (27000 : ℝ) * delta ^ 4 = (30 * delta ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [mul_pow, hr]; norm_num
    _ ≤ eta ^ 3 := hcube

/-- **The final chain of §5.2.**  An error of at most `11η²` fits inside `η⁵/(1024δ⁴)`. -/
theorem final_chain (eta delta X : ℝ) (hd : 0 < delta)
    (hcube : 27000 * delta ^ 4 ≤ eta ^ 3) (hX : X ≤ 11 * eta ^ 2) :
    X ≤ eta ^ 5 / (1024 * delta ^ 4) := by
  have hden : (0 : ℝ) < 1024 * delta ^ 4 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith [hX, hcube, sq_nonneg eta, pow_pos hd 4]


/-- **`A₂`'s main term, in `[ℓ 1]²` form.**  `9·([ℓ 2][k 1]²/[k 2])·A² ≤ (21/2)·[ℓ 1]²A²`,
from `gauss2_one_sq_le_seven_two` and `gauss2_two_le_one_sq`. -/
theorem equation4_A2_ratio (L1 L2 K1 K2 A : ℝ) (hK2 : 0 < K2) (hL2 : 0 ≤ L2)
    (h7 : K1 ^ 2 ≤ 7 * K2) (h6 : 6 * L2 ≤ L1 ^ 2) :
    9 * (L2 * K1 ^ 2 / K2) * A ^ 2 ≤ (21 / 2) * L1 ^ 2 * A ^ 2 := by
  have hstep : L2 * K1 ^ 2 / K2 ≤ 7 * L2 := by
    rw [div_le_iff₀ hK2]
    nlinarith [hL2, h7]
  nlinarith [hstep, sq_nonneg A, h6, sq_nonneg L1]

/-- **Claim 5.5, in the form equation (4) uses it.**  `E[g²] ≤ η/[ℓ 1] + ε` gives
`[ℓ 1]² E[g²]² ≤ (η + [ℓ 1]ε)²`. -/
theorem equation4_claim55_step (L1 A eta eps : ℝ) (hL1 : 0 < L1) (hA : 0 ≤ A)
    (hcl : A ≤ eta / L1 + eps) :
    L1 ^ 2 * A ^ 2 ≤ (eta + L1 * eps) ^ 2 := by
  have h : L1 * A ≤ eta + L1 * eps := by
    have := mul_le_mul_of_nonneg_left hcl hL1.le
    rw [mul_add, mul_div_cancel₀ _ hL1.ne'] at this
    linarith
  nlinarith [h, mul_nonneg hL1.le hA]

/-- If Claim 5.5's error term `t = [ℓ 1]ε` is at most `η/128` (which the dimension hypothesis
gives), then the `(η + t)²` above is at most `(129/128)² η² = (16641/16384) η²`. -/
theorem equation4_slack (eta t : ℝ) (he : 0 ≤ eta) (ht : 0 ≤ t) (hts : t ≤ eta / 128) :
    (eta + t) ^ 2 ≤ (16641 / 16384) * eta ^ 2 := by
  nlinarith [hts, ht, he]


/-- **Adding up the error terms.**  If `A₂`'s main term is at most
`(21/2)(16641/16384) η² ≈ 10.67 η²` and everything else is at most `0.3 η²`, the total is at
most `11 η²`.  "Everything else" is the `∑ g⁴` part of `A₂` and the whole of `A₄`'s
degenerate error term, both of which the dimension hypothesis makes `O(η³/2^{20})`. -/
theorem equation4_budget (eta M R : ℝ)
    (hM : M ≤ (21 / 2) * ((16641 / 16384) * eta ^ 2)) (hR : R ≤ (3 / 10) * eta ^ 2) :
    M + R ≤ 11 * eta ^ 2 := by
  nlinarith [sq_nonneg eta]


/-- `n + 2 log₂(1/η) ≤ 20` gives `2ⁿ ≤ η² 2²⁰`: the case `k = 20` of `dim_pow_bound_gen`. -/
theorem dim_pow_bound (n : ℕ) (eta : ℝ) (he : 0 < eta)
    (hdim : (n : ℝ) + 2 * Real.logb 2 (1 / eta) ≤ (20 : ℝ)) :
    (2 : ℝ) ^ n ≤ eta ^ 2 * (2 : ℝ) ^ (20 : ℕ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hinv : (0 : ℝ) < 1 / eta := by positivity
  have hkey : (2 : ℝ) ^ (2 * Real.logb 2 (1 / eta)) = (1 / eta) ^ (2 : ℕ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hinv]
    norm_num
  have hmono : (2 : ℝ) ^ ((n : ℝ) + 2 * Real.logb 2 (1 / eta)) ≤ (2 : ℝ) ^ (20 : ℝ) :=
    (Real.rpow_le_rpow_left_iff h2).mpr hdim
  rw [Real.rpow_add (by norm_num), hkey, Real.rpow_natCast] at hmono
  have hpos : (0 : ℝ) < eta ^ (2 : ℕ) := by positivity
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ hpos] at hmono
  have h20 : (2 : ℝ) ^ (20 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 20]
    norm_num
  rw [h20] at hmono
  linarith [hmono]

/-- `‖f‖_∞ ≤ 4` gives `∑ f⁴ ≤ 16 ∑ f²`, which is how `abs_fOne_le_four` enters the `∑ g⁴`
part of equation (4)'s `A₂` term. -/
theorem sum_pow_four_le_sixteen_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hM : ∀ i, |f i| ≤ 4) :
    ∑ i, f i ^ 4 ≤ 16 * ∑ i, f i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hM i
  have hsq : f i ^ 2 ≤ 16 := by nlinarith [abs_nonneg (f i), sq_abs (f i), h]
  nlinarith [sq_nonneg (f i), hsq]


/-- **The remaining error terms.**  For `0 < η ≤ 1`, a quantity at most `300000 η³/2²⁰` is
at most `0.3 η²`, the share `equation4_budget` allows for everything except `A₂`'s main term.
The constant `300000` is far above the `225.6` the `∑ g⁴` part contributes and the
`199584/2^{3ℓ}` of `A₄`'s error term. -/
theorem small_term_bound (X eta : ℝ) (he : 0 < eta) (heta1 : eta ≤ 1)
    (hX : X ≤ 300000 * eta ^ 3 / (2 : ℝ) ^ (20 : ℕ)) :
    X ≤ (3 / 10) * eta ^ 2 := by
  have hpow : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
  rw [hpow] at hX
  nlinarith [hX, he, heta1, sq_nonneg eta, pow_pos he 2]


omit [Fintype V] [DecidableEq V] in
/-- **The dimension hypothesis, general form.**  `a + 2 log₂(1/η) ≤ k ⟹ 2^a ≤ η² 2^k`.
At `a = 6ℓ + 20` this is exactly what Lemma 5.6's hypothesis provides. -/
theorem dim_pow_bound_gen (a k : ℕ) (eta : ℝ) (he : 0 < eta)
    (hdim : (a : ℝ) + 2 * Real.logb 2 (1 / eta) ≤ (k : ℝ)) :
    (2 : ℝ) ^ a ≤ eta ^ 2 * (2 : ℝ) ^ k := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hinv : (0 : ℝ) < 1 / eta := by positivity
  have hkey : (2 : ℝ) ^ (2 * Real.logb 2 (1 / eta)) = (1 / eta) ^ (2 : ℕ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hinv]
    norm_num
  have hmono : (2 : ℝ) ^ ((a : ℝ) + 2 * Real.logb 2 (1 / eta)) ≤ (2 : ℝ) ^ ((k : ℝ)) :=
    (Real.rpow_le_rpow_left_iff h2).mpr hdim
  rw [Real.rpow_add (by norm_num), hkey, Real.rpow_natCast, Real.rpow_natCast] at hmono
  have hpos : (0 : ℝ) < eta ^ (2 : ℕ) := by positivity
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ hpos] at hmono
  linarith [hmono]

omit [Fintype V] [DecidableEq V] in
/-- `η ≤ 1` upgrades an `η²` bound to an `η` bound. -/
theorem le_mul_of_le_sq_mul {L E K : ℝ} (he : 0 < E) (he1 : E ≤ 1) (hL : 0 < L)
    (hb : L ≤ E ^ 2 * K) : L ≤ E * K := by
  nlinarith [hb, he, he1, hL]

omit [Fintype V] [DecidableEq V] in
/-- **`A₂`'s main term, end to end.**  Composes `equation4_A2_ratio`,
`equation4_claim55_step` and `equation4_slack` into the single bound
`9·([ℓ2][k1]²/[k2])·E[g²]² ≤ (21/2)(16641/16384) η²`, the first hypothesis of
`equation4_budget`. -/
theorem equation4_A2_main (L1 L2 K1 K2 A eta eps : ℝ) (hK2 : 0 < K2) (hL2 : 0 ≤ L2)
    (hL1 : 0 < L1) (hA : 0 ≤ A) (he : 0 ≤ eta)
    (h7 : K1 ^ 2 ≤ 7 * K2) (h6 : 6 * L2 ≤ L1 ^ 2)
    (hcl : A ≤ eta / L1 + eps) (heps : 0 ≤ L1 * eps) (ht : L1 * eps ≤ eta / 128) :
    9 * (L2 * K1 ^ 2 / K2) * A ^ 2 ≤ (21 / 2) * ((16641 / 16384) * eta ^ 2) := by
  have hstep : L2 * K1 ^ 2 / K2 ≤ 7 * L2 := by
    rw [div_le_iff₀ hK2]
    nlinarith [hL2, h7]
  have s1 : 9 * (L2 * K1 ^ 2 / K2) * A ^ 2 ≤ (21 / 2) * L1 ^ 2 * A ^ 2 := by
    nlinarith [hstep, sq_nonneg A, h6, sq_nonneg L1]
  have h : L1 * A ≤ eta + L1 * eps := by
    have := mul_le_mul_of_nonneg_left hcl hL1.le
    rw [mul_add, mul_div_cancel₀ _ hL1.ne'] at this
    linarith
  have s2 : L1 ^ 2 * A ^ 2 ≤ (eta + L1 * eps) ^ 2 := by
    nlinarith [h, mul_nonneg hL1.le hA]
  have s3 : (eta + L1 * eps) ^ 2 ≤ (16641 / 16384) * eta ^ 2 := by
    nlinarith [ht, heps, he]
  nlinarith [s1, s2, s3]


omit [Fintype V] [DecidableEq V] in
/-- **`A₄`'s degenerate error term is negligible.**  With `K2·P ≤ 56 K3`
(`gauss2_two_mul_two_pow_le`, `P = 2^k`), `L3 ≤ Q` (`[ℓ 3] ≤ 2^{3ℓ}`) and `Q·S ≤ η²P` (the
dimension hypothesis, with `Q·S = 2^{6ℓ+20}`), the term `[ℓ3]/[k3]·228096·[k2]` is at most
`(3/20)η²` as soon as `S = 2^{3ℓ+20} ≥ 85155840`, which `ℓ > 10` gives with room to spare. -/
theorem equation4_E3_bound (E3 L3 K2 K3 P eta Q S : ℝ)
    (hK3 : 0 < K3) (hL3 : 0 ≤ L3) (hK2 : 0 ≤ K2) (hP : 0 < P) (hQ : 0 < Q)
    (hE3 : E3 = L3 / K3 * (228096 * K2))
    (hratio : K2 * P ≤ 56 * K3)
    (hL3le : L3 ≤ Q)
    (hdim : Q * S ≤ eta ^ 2 * P)
    (hSbig : 85155840 ≤ S) :
    E3 ≤ (3 / 20) * eta ^ 2 := by
  have hE3nn : 0 ≤ E3 := by rw [hE3]; positivity
  have hE3' : E3 * K3 = 228096 * (L3 * K2) := by rw [hE3]; field_simp
  have h1 : E3 * K3 * P ≤ 228096 * L3 * (56 * K3) := by
    rw [hE3']
    nlinarith [hL3, hK2, hratio, hP]
  have h2 : E3 * P ≤ 12773376 * L3 := by nlinarith [h1, hK3]
  have h3 : E3 * (Q * S) ≤ E3 * (eta ^ 2 * P) := mul_le_mul_of_nonneg_left hdim hE3nn
  nlinarith [h2, h3, hL3le, hQ, hSbig, hE3nn, hP]

omit [Fintype V] [DecidableEq V] in
/-- **`A₂`'s `∑ g⁴` part is negligible.**  With `∑ g⁴ ≤ 256 [k 1]` (from `‖g‖_∞ ≤ 4` and
`E[g²] ≤ 16`), `K1·P ≤ 8 K2` (`gauss2_one_mul_two_pow_le`) and `L2 ≤ Q2 = 2^{2ℓ}`, the term
`[ℓ2]/[k2]·7·∑g⁴` is at most `(3/20)η²` once `S2 = 2^{4ℓ+20} ≥ 95574`. -/
theorem equation4_E2rest_bound (E2r L2 K1 K2 Y P eta Q2 S2 : ℝ)
    (hK2 : 0 < K2) (hL2 : 0 ≤ L2) (hP : 0 < P) (hQ2 : 0 < Q2)
    (hE2r : E2r = L2 / K2 * (7 * Y))
    (hYnn : 0 ≤ Y) (hY : Y ≤ 256 * K1)
    (hratio : K1 * P ≤ 8 * K2)
    (hL2le : L2 ≤ Q2)
    (hdim : Q2 * S2 ≤ eta ^ 2 * P)
    (hS2big : 95574 ≤ S2) :
    E2r ≤ (3 / 20) * eta ^ 2 := by
  have hE2nn : 0 ≤ E2r := by rw [hE2r]; positivity
  have hE2' : E2r * K2 = 7 * (L2 * Y) := by rw [hE2r]; field_simp
  have hYP : Y * P ≤ 2048 * K2 := by nlinarith [hY, hratio, hP]
  have h1 : E2r * K2 * P ≤ 7 * L2 * (2048 * K2) := by
    have hrw : 7 * (L2 * Y) * P = 7 * L2 * (Y * P) := by ring
    rw [hE2', hrw]
    exact mul_le_mul_of_nonneg_left hYP (by linarith)
  have h2 : E2r * P ≤ 14336 * L2 := by nlinarith [h1, hK2]
  have h3 : E2r * (Q2 * S2) ≤ E2r * (eta ^ 2 * P) := mul_le_mul_of_nonneg_left hdim hE2nn
  nlinarith [h2, h3, hL2le, hQ2, hS2big, hE2nn, hP]


/-! ### Level-one facts used in the arithmetic of equation (4)

The facts below connect `avg_levelLift_pow_four_bound_sharp` with the arithmetic above in the
proof of `equation4`: the passage between a sum over lines and its average, `[ℓ 1] ≤ 2^ℓ`, and
`η ≤ 1`, which `le_mul_of_le_sq_mul` uses to weaken the dimension bound
`2^{6ℓ+20} ≤ η² 2^k` to `2^{6ℓ+20} ≤ η 2^k`; this gives the bound `[ℓ 1]·2^{4ℓ}/2^k ≤ η/128`
on Claim 5.5's error that `equation4_slack` assumes.
-/

omit [DecidableEq V] in
/-- A sum over a nonempty finite type is its average times the cardinality. -/
theorem sum_eq_card_mul_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∑ i, f i = (Fintype.card α : ℝ) * Probability.avg f := by
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := by
    have : 0 < Fintype.card α := Fintype.card_pos
    exact_mod_cast this
  rw [Probability.avg, mul_div_cancel₀ _ hc.ne']

omit [DecidableEq V] in
/-- `[ℓ 1] ≤ 2^ℓ`. -/
theorem gauss2_one_le_two_pow (ell : ℕ) : (gauss2 ell 1 : ℝ) ≤ (2 : ℝ) ^ ell := by
  rw [gauss2_one_real]
  linarith

omit [DecidableEq V] in
/-- **`η ≤ δ`.**  Parseval bounds any single level weight by the total, which for Boolean `F`
is `‖F‖² = μ(F)`.  Besides feeding `levelWeight_one_le_one`, this is what makes hypotheses of
the form `δ^{2-ε} ≤ η` non-vacuous: they force `δ^{2-ε} ≤ δ`, i.e. `ε ≤ 1`. -/
theorem levelWeight_one_le_grMu (hell : 1 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    levelWeight Fc 1 ≤ grMu F := by
  have hmem : (1 : ℕ) ∈ Finset.range (ell + 1) := Finset.mem_range.mpr (by omega)
  have hle : levelWeight Fc 1 ≤ ∑ i ∈ Finset.range (ell + 1), levelWeight Fc i :=
    Finset.single_le_sum (fun i _ => levelWeight_nonneg Fc i) hmem
  rwa [sum_levelWeight F Fc hFc, grNormSq_eq_grMu_of_bool hbool] at hle

omit [DecidableEq V] in
/-- **`η ≤ 1`.**  A level weight is at most the total, which for Boolean `F` is `μ(F) ≤ 1`.
In the proof of `equation4` this lets `le_mul_of_le_sq_mul` turn the dimension bound
`2^{6ℓ+20} ≤ η² 2^k` into `2^{6ℓ+20} ≤ η 2^k`. -/
theorem levelWeight_one_le_one (hell : 1 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    levelWeight Fc 1 ≤ 1 := by
  have hle := levelWeight_one_le_grMu hell hbool hFc
  have hM : ∀ L, |F L| ≤ 1 := by
    intro L
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have h1 : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hM
  have h2 := (abs_le.mp h1).2
  linarith [hle, h2]


omit [Fintype V] [DecidableEq V] in
/-- **The relation is unique.**  Four vectors spanning exactly a `3`-space have a
one-dimensional space of `F₂`-relations, so any two nonzero relations coincide.

This is what makes the trichotomy exclusive in one stroke: an equal pair, a vanishing
triple and a vanishing total are three *different* vectors of `F₂⁴`, so at most one of them
can be the relation. -/
theorem quad_relation_unique {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    {r r' : Fin 4 → F2}
    (hr : ∑ i, r i • ![a, b, c, e] i = 0) (hr' : ∑ i, r' i • ![a, b, c, e] i = 0)
    (hrne : r ≠ 0) (hr'ne : r' ≠ 0) : r = r' := by
  classical
  set v : Fin 4 → V := ![a, b, c, e] with hv
  set phi : (Fin 4 → F2) →ₗ[F2] V := Fintype.linearCombination F2 v with hphi
  have hrange : LinearMap.range phi = Submodule.span F2 (Set.range v) :=
    Fintype.range_linearCombination F2 v
  have hsetrange : Set.range v = ({a, b, c, e} : Set V) := by
    ext x
    simp [hv, Matrix.range_cons, Matrix.range_empty]
    tauto
  have hrk : Module.finrank F2 (LinearMap.range phi) = 3 := by
    rw [hrange, hsetrange, h3]
  have hrn := LinearMap.finrank_range_add_finrank_ker phi
  have hdom : Module.finrank F2 (Fin 4 → F2) = 4 := by simp
  rw [hrk, hdom] at hrn
  have hker : Module.finrank F2 (LinearMap.ker phi) = 1 := by omega
  have hmr : r ∈ LinearMap.ker phi := by
    simp only [LinearMap.mem_ker, hphi, Fintype.linearCombination_apply]
    exact hr
  have hmr' : r' ∈ LinearMap.ker phi := by
    simp only [LinearMap.mem_ker, hphi, Fintype.linearCombination_apply]
    exact hr'
  have hspan : Submodule.span F2 ({r} : Set (Fin 4 → F2)) = LinearMap.ker phi := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hmr
    · rw [hker, finrank_span_singleton hrne]
  rw [← hspan, Submodule.mem_span_singleton] at hmr'
  obtain ⟨t, ht⟩ := hmr'
  rcases (by decide : ∀ x : F2, x = 0 ∨ x = 1) t with h | h
  · rw [h, zero_smul] at ht
    exact absurd ht.symm hr'ne
  · rw [h, one_smul] at ht
    exact ht


/-- Two of the four positions carry the same vector: the weight-`2` relation. -/
def QuadPairEq (a b c e : V) : Prop :=
  a = b ∨ a = c ∨ a = e ∨ b = c ∨ b = e ∨ c = e

/-- Three of the four positions sum to zero: the weight-`3` relation. -/
def QuadTripleZero (a b c e : V) : Prop :=
  a + b + c = 0 ∨ a + b + e = 0 ∨ a + c + e = 0 ∨ b + c + e = 0

/-! ### The eleven relation shapes

Each of the eleven lemmas below exhibits the corresponding vector of `F₂⁴` as a relation of
`(a, b, c, e)`: the six `quadRel_pair*` for the weight-`2` vectors, the four
`quadRel_triple*` for the weight-`3` vectors, and `quadRel_total` for `(1,1,1,1)`.  Combined
with `quad_relation_unique` they make the trichotomy exclusive — two different relation
vectors cannot both annihilate a span-`3` quadruple. -/

omit [Fintype V] [DecidableEq V] in
theorem quadRel_pair12 {a b c e : V} (h : a = b) :
    ∑ i, (![1,1,0,0] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  subst h
  simp [Fin.sum_univ_four, add_self_eq_zero_f2]

omit [Fintype V] [DecidableEq V] in
theorem quadRel_pair13 {a b c e : V} (h : a = c) :
    ∑ i, (![1,0,1,0] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  subst h
  simp [Fin.sum_univ_four, add_self_eq_zero_f2]

omit [Fintype V] [DecidableEq V] in
theorem quadRel_pair14 {a b c e : V} (h : a = e) :
    ∑ i, (![1,0,0,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  subst h
  simp [Fin.sum_univ_four, add_self_eq_zero_f2]

omit [Fintype V] [DecidableEq V] in
theorem quadRel_pair23 {a b c e : V} (h : b = c) :
    ∑ i, (![0,1,1,0] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  subst h
  simp [Fin.sum_univ_four, add_self_eq_zero_f2]

omit [Fintype V] [DecidableEq V] in
theorem quadRel_pair24 {a b c e : V} (h : b = e) :
    ∑ i, (![0,1,0,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  subst h
  simp [Fin.sum_univ_four, add_self_eq_zero_f2]

omit [Fintype V] [DecidableEq V] in
theorem quadRel_pair34 {a b c e : V} (h : c = e) :
    ∑ i, (![0,0,1,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  subst h
  simp [Fin.sum_univ_four, add_self_eq_zero_f2]

omit [Fintype V] [DecidableEq V] in
theorem quadRel_triple123 {a b c e : V} (h : a + b + c = 0) :
    ∑ i, (![1,1,1,0] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  simpa [Fin.sum_univ_four] using h

omit [Fintype V] [DecidableEq V] in
theorem quadRel_triple124 {a b c e : V} (h : a + b + e = 0) :
    ∑ i, (![1,1,0,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  simpa [Fin.sum_univ_four] using h

omit [Fintype V] [DecidableEq V] in
theorem quadRel_triple134 {a b c e : V} (h : a + c + e = 0) :
    ∑ i, (![1,0,1,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  simpa [Fin.sum_univ_four] using h

omit [Fintype V] [DecidableEq V] in
theorem quadRel_triple234 {a b c e : V} (h : b + c + e = 0) :
    ∑ i, (![0,1,1,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  simpa [Fin.sum_univ_four] using h

omit [Fintype V] [DecidableEq V] in
theorem quadRel_total {a b c e : V} (h : a + b + c + e = 0) :
    ∑ i, (![1,1,1,1] : Fin 4 → F2) i • ![a, b, c, e] i = 0 := by
  simpa [Fin.sum_univ_four] using h

omit [Fintype V] [DecidableEq V] in
/-- Two *different* nonzero relations cannot both annihilate a span-`3` quadruple. -/
theorem quad_rel_absurd {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    {r r' : Fin 4 → F2} (hrne : r ≠ 0) (hr'ne : r' ≠ 0) (hne : r ≠ r')
    (hr : ∑ i, r i • ![a, b, c, e] i = 0)
    (hr' : ∑ i, r' i • ![a, b, c, e] i = 0) : False :=
  hne (quad_relation_unique h3 hr hr' hrne hr'ne)

omit [Fintype V] [DecidableEq V] in
/-- A span-`3` quadruple cannot have both an equal pair and a vanishing triple. -/
theorem not_quadPairEq_and_quadTripleZero {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    (hp : QuadPairEq a b c e) (ht : QuadTripleZero a b c e) : False := by
  rcases hp with h | h | h | h | h | h
  · rcases ht with h' | h' | h' | h'
    · exact quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair12 h) (quadRel_triple123 h')
    · exact quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 h) (quadRel_triple124 h')
    · exact quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 h) (quadRel_triple134 h')
    · exact quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 h) (quadRel_triple234 h')
  · rcases ht with h' | h' | h' | h'
    · exact quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair13 h) (quadRel_triple123 h')
    · exact quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 h) (quadRel_triple124 h')
    · exact quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 h) (quadRel_triple134 h')
    · exact quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 h) (quadRel_triple234 h')
  · rcases ht with h' | h' | h' | h'
    · exact quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair14 h) (quadRel_triple123 h')
    · exact quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 h) (quadRel_triple124 h')
    · exact quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 h) (quadRel_triple134 h')
    · exact quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 h) (quadRel_triple234 h')
  · rcases ht with h' | h' | h' | h'
    · exact quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair23 h) (quadRel_triple123 h')
    · exact quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 h) (quadRel_triple124 h')
    · exact quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 h) (quadRel_triple134 h')
    · exact quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 h) (quadRel_triple234 h')
  · rcases ht with h' | h' | h' | h'
    · exact quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair24 h) (quadRel_triple123 h')
    · exact quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 h) (quadRel_triple124 h')
    · exact quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 h) (quadRel_triple134 h')
    · exact quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 h) (quadRel_triple234 h')
  · rcases ht with h' | h' | h' | h'
    · exact quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair34 h) (quadRel_triple123 h')
    · exact quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 h) (quadRel_triple124 h')
    · exact quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 h) (quadRel_triple134 h')
    · exact quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 h) (quadRel_triple234 h')

omit [Fintype V] [DecidableEq V] in
/-- A span-`3` quadruple cannot have both an equal pair and a vanishing total. -/
theorem not_quadPairEq_and_total {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    (hp : QuadPairEq a b c e) (hs : a + b + c + e = 0) : False := by
  rcases hp with h | h | h | h | h | h
  · exact quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_pair12 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_pair13 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_pair14 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_pair23 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_pair24 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_pair34 h) (quadRel_total hs)

omit [Fintype V] [DecidableEq V] in
/-- A span-`3` quadruple cannot have both a vanishing triple and a vanishing total. -/
theorem not_quadTripleZero_and_total {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    (ht : QuadTripleZero a b c e) (hs : a + b + c + e = 0) : False := by
  rcases ht with h | h | h | h
  · exact quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_triple123 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_triple124 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_triple134 h) (quadRel_total hs)
  · exact quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,1,1,1])
      (by decide) (by decide) (by decide) (quadRel_triple234 h) (quadRel_total hs)

omit [Fintype V] in
/-- **Covering.**  A span-`3` quadruple of nonzero vectors with no equal pair and no
vanishing triple has vanishing total: it is of the `{a, b, c, a+b+c}` type the correlation
`E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)]` sums over. -/
theorem quad_total_zero_of_not {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hp : ¬ QuadPairEq a b c e) (ht : ¬ QuadTripleZero a b c e) : a + b + c + e = 0 := by
  rw [QuadPairEq] at hp
  rw [QuadTripleZero] at ht
  push Not at hp ht
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨t1, t2, t3, t4⟩ := ht
  rcases quad_relation_of_finrank_le_three a b c e h3.le with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h ha
  · exact absurd h hb
  · exact absurd h hc
  · exact absurd h he
  · exact absurd ((add_eq_zero_iff_eq_f2 a b).mp h).symm p1
  · exact absurd ((add_eq_zero_iff_eq_f2 a c).mp h).symm p2
  · exact absurd ((add_eq_zero_iff_eq_f2 a e).mp h).symm p3
  · exact absurd ((add_eq_zero_iff_eq_f2 b c).mp h).symm p4
  · exact absurd ((add_eq_zero_iff_eq_f2 b e).mp h).symm p5
  · exact absurd ((add_eq_zero_iff_eq_f2 c e).mp h).symm p6
  · exact absurd h t1
  · exact absurd h t2
  · exact absurd h t3
  · exact absurd h t4
  · exact h

open Boolean
omit [Fintype V] in
open Classical in
/-- **The trichotomy, as a pointwise identity of summands.**  A span-`3` quadruple is of
exactly one of the three shapes, and a quadruple with a zero coordinate contributes nothing,
so the `d = 3` fibre summand splits into three. -/
theorem quad_split_pointwise (g : GrVertex 1 V → ℝ) (a b c e : V) :
    (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      = (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3 ∧ QuadPairEq a b c e then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3 ∧ QuadTripleZero a b c e then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
        + (if Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3 ∧ a + b + c + e = 0 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0) := by
  classical
  -- A vanishing coordinate makes every summand zero.
  by_cases hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0
  · have hp : pointFun g a * pointFun g b * pointFun g c * pointFun g e = 0 := by
      rcases hz with h | h | h | h <;> subst h <;> simp
    simp [hp]
  push Not at hz
  obtain ⟨ha, hb, hc, he⟩ := hz
  by_cases h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3
  · rcases Classical.em (QuadPairEq a b c e) with hpair | hpair
    · rw [ite_eq_left h3, ite_eq_left ⟨h3, hpair⟩,
        ite_eq_right (fun h => not_quadPairEq_and_quadTripleZero h3 hpair h.2),
        ite_eq_right (fun h => not_quadPairEq_and_total h3 hpair h.2)]
      ring
    · rcases Classical.em (QuadTripleZero a b c e) with htri | htri
      · rw [ite_eq_left h3, ite_eq_right (fun h => hpair h.2), ite_eq_left ⟨h3, htri⟩,
          ite_eq_right (fun h => not_quadTripleZero_and_total h3 htri h.2)]
        ring
      · have hs := quad_total_zero_of_not h3 ha hb hc he hpair htri
        rw [ite_eq_left h3, ite_eq_right (fun h => hpair h.2), ite_eq_right (fun h => htri h.2),
          ite_eq_left ⟨h3, hs⟩]
        ring
  · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.1), ite_eq_right (fun h => h3 h.1),
      ite_eq_right (fun h => h3 h.1)]
    ring


open Boolean
omit [Fintype V] in
open Classical in
/-- **The ten constraints, evaluated on a span-`3` quadruple.**  Exactly one of the six
equal-pair and four vanishing-triple conditions holds, unless the quadruple is of the
zero-sum `{a, b, c, a+b+c}` type, in which case none does.  So the ten indicator terms add
up to the indicator of "nonzero total" — which is what turns
`sum_filter_pair_eq_eq_zero` and `sum_filter_triple_add_eq_zero` into a bound on the
non-zero-sum part of the `d = 3` fibre. -/
theorem quad_ten_pointwise (g : GrVertex 1 V → ℝ) {a b c e : V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) = 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    (if a = b then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if a = c then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if a = e then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if b = c then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if b = e then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if c = e then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if a + b + c = 0 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if a + b + e = 0 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if a + c + e = 0 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      + (if b + c + e = 0 then pointFun g a * pointFun g b * pointFun g c * pointFun g e else 0)
      = (if a + b + c + e = 0 then 0 else pointFun g a * pointFun g b * pointFun g c * pointFun g e) := by
  rcases quad_relation_of_finrank_le_three a b c e h3.le with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h ha
  · exact absurd h hb
  · exact absurd h hc
  · exact absurd h he
  · have hrel : a = b := ((add_eq_zero_iff_eq_f2 a b).mp h).symm
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadPairEq_and_total h3 (Or.inl hrel) hs
    rw [ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair12 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : a = c := ((add_eq_zero_iff_eq_f2 a c).mp h).symm
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadPairEq_and_total h3 (Or.inr (Or.inl hrel)) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_pair12 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair13 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : a = e := ((add_eq_zero_iff_eq_f2 a e).mp h).symm
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadPairEq_and_total h3 (Or.inr (Or.inr (Or.inl hrel))) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_pair13 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,0,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair14 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : b = c := ((add_eq_zero_iff_eq_f2 b c).mp h).symm
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadPairEq_and_total h3 (Or.inr (Or.inr (Or.inr (Or.inl hrel)))) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_pair14 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair23 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : b = e := ((add_eq_zero_iff_eq_f2 b e).mp h).symm
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadPairEq_and_total h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrel))))) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_pair23 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,0,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair24 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : c = e := ((add_eq_zero_iff_eq_f2 c e).mp h).symm
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadPairEq_and_total h3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hrel)))))) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_pair24 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,0,1,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_pair34 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : a + b + c = 0 := h
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadTripleZero_and_total h3 (Or.inl hrel) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_pair34 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,0]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple123 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : a + b + e = 0 := h
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadTripleZero_and_total h3 (Or.inr (Or.inl hrel)) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_triple123 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,0,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple124 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : a + c + e = 0 := h
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadTripleZero_and_total h3 (Or.inr (Or.inr (Or.inl hrel))) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_triple124 hx)),
      ite_eq_left hrel,
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,0,1,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple134 hrel) (quadRel_triple234 hx)), ite_eq_right hs]
    ring
  · have hrel : b + c + e = 0 := h
    have hs : ¬ (a + b + c + e = 0) := fun hs =>
      not_quadTripleZero_and_total h3 (Or.inr (Or.inr (Or.inr (hrel)))) hs
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![0,1,1,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_triple234 hrel) (quadRel_triple134 hx)),
      ite_eq_left hrel, ite_eq_right hs]
    ring
  · have hs : a + b + c + e = 0 := h
    rw [ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![1,1,0,0])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_pair12 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![1,0,1,0])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_pair13 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![1,0,0,1])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_pair14 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![0,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_pair23 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![0,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_pair24 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![0,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_pair34 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![1,1,1,0])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_triple123 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![1,1,0,1])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_triple124 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![1,0,1,1])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_triple134 hx)),
      ite_eq_right (fun hx => quad_rel_absurd h3 (r := ![1,1,1,1]) (r' := ![0,1,1,1])
        (by decide) (by decide) (by decide) (quadRel_total hs) (quadRel_triple234 hx)), ite_eq_left hs]
    ring


open Classical in
/-- For `f = pointFun g`, the product `f(a)f(b)f(c)f(e)` of `p = (a, b, c, e)` times the number of
the ten relations of `quad_ten_pointwise` (six equal pairs, four zero-sum triples) that `p`
satisfies. -/
def quadTen (g : GrVertex 1 V → ℝ) (p : V × V × V × V) : ℝ :=
  (if p.1 = p.2.1 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.1 = p.2.2.1 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.1 = p.2.2.2 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.2.1 = p.2.2.1 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.2.1 = p.2.2.2 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.2.2.1 = p.2.2.2 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.1 + p.2.1 + p.2.2.1 = 0 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.1 + p.2.1 + p.2.2.2 = 0 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.1 + p.2.2.1 + p.2.2.2 = 0 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
    + (if p.2.1 + p.2.2.1 + p.2.2.2 = 0 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)

open Boolean
open Classical in
/-- **The ten identities, added up.**  Each of the ten constrained sums vanishes by
mean-zero, so their total does. -/
theorem sum_quadTen_eq_zero (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p : V × V × V × V, quadTen g p = 0 := by
  classical
  simp only [quadTen, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [sum_filter_pair_eq_eq_zero g hzero, sum_filter_pair_eq_eq_zero_13 g hzero, sum_filter_pair_eq_eq_zero_14 g hzero, sum_filter_pair_eq_eq_zero_23 g hzero, sum_filter_pair_eq_eq_zero_24 g hzero, sum_filter_pair_eq_eq_zero_34 g hzero, sum_filter_triple_add_eq_zero g hzero, sum_filter_triple_add_eq_zero_124 g hzero, sum_filter_triple_add_eq_zero_134 g hzero, sum_filter_triple_add_eq_zero_234 g hzero]
  ring


/-- The `pair12` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_pair12 {a b c e : V} (h : a = b) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, c, e}) : Set V) by simp))
    (by rw [← h]; exact (Submodule.subset_span (show a ∈ (({a, c, e}) : Set V) by simp)))
    (Submodule.subset_span (show c ∈ (({a, c, e}) : Set V) by simp))
    (Submodule.subset_span (show e ∈ (({a, c, e}) : Set V) by simp))

/-- The `pair13` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_pair13 {a b c e : V} (h : a = c) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, e}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, e}) : Set V) by simp))
    (by rw [← h]; exact (Submodule.subset_span (show a ∈ (({a, b, e}) : Set V) by simp)))
    (Submodule.subset_span (show e ∈ (({a, b, e}) : Set V) by simp))

/-- The `pair14` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_pair14 {a b c e : V} (h : a = e) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp))
    (by rw [← h]; exact (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp)))

/-- The `pair23` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_pair23 {a b c e : V} (h : b = c) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, e}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, e}) : Set V) by simp))
    (by rw [← h]; exact (Submodule.subset_span (show b ∈ (({a, b, e}) : Set V) by simp)))
    (Submodule.subset_span (show e ∈ (({a, b, e}) : Set V) by simp))

/-- The `pair24` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_pair24 {a b c e : V} (h : b = e) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp))
    (by rw [← h]; exact (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp)))

/-- The `pair34` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_pair34 {a b c e : V} (h : c = e) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp))
    (by rw [← h]; exact (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp)))

/-- The `triple123` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_triple123 {a b c e : V} (h : a + b + c = 0) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, e}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, e}) : Set V) by simp))
    (by
      rw [(add_eq_zero_iff_eq_f2 (a + b) c).mp h]
      exact add_mem (Submodule.subset_span (show a ∈ (({a, b, e}) : Set V) by simp)) (Submodule.subset_span (show b ∈ (({a, b, e}) : Set V) by simp)))
    (Submodule.subset_span (show e ∈ (({a, b, e}) : Set V) by simp))

/-- The `triple124` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_triple124 {a b c e : V} (h : a + b + e = 0) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp))
    (by
      rw [(add_eq_zero_iff_eq_f2 (a + b) e).mp h]
      exact add_mem (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp)) (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp)))

/-- The `triple134` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_triple134 {a b c e : V} (h : a + c + e = 0) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp))
    (by
      rw [(add_eq_zero_iff_eq_f2 (a + c) e).mp h]
      exact add_mem (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp)) (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp)))

/-- The `triple234` relation forces the quadruple into a `3`-space. -/
theorem finrank_le_three_triple234 {a b c e : V} (h : b + c + e = 0) :
    Module.finrank F2 (Submodule.span F2 ({a, b, c, e} : Set V)) ≤ 3 :=
  finrank_quad_le_three_of_mem_span_triple
    (Submodule.subset_span (show a ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp))
    (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp))
    (by
      rw [(add_eq_zero_iff_eq_f2 (b + c) e).mp h]
      exact add_mem (Submodule.subset_span (show b ∈ (({a, b, c}) : Set V) by simp)) (Submodule.subset_span (show c ∈ (({a, b, c}) : Set V) by simp)))

open Boolean
open Classical in
/-- A quadruple spanning a `4`-space carries no relation, so all ten indicators vanish. -/
theorem quadTen_of_four (g : GrVertex 1 V → ℝ) {p : V × V × V × V}
    (h4 : 4 ≤ Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V))) : quadTen g p = 0 := by
  classical
  rw [quadTen, ite_eq_right (fun hx => absurd (finrank_le_three_pair12 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_pair13 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_pair14 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_pair23 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_pair24 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_pair34 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_triple123 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_triple124 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_triple134 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega)),
    ite_eq_right (fun hx => absurd (finrank_le_three_triple234 (a := p.1) (b := p.2.1) (c := p.2.2.1) (e := p.2.2.2) hx) (by omega))]
  ring


open Boolean
open Classical in
/-- The remainder is supported on quadruples spanning at most a plane. -/
theorem sum_quadTen_ne_three (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => ¬ (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3)), quadTen g p
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) ≤ 2), quadTen g p := by
  classical
  refine (Finset.sum_subset ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, by omega⟩
  · intro p hp hnot
    rw [Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact quadTen_of_four g (by omega)

omit [Fintype V] in
/-- `pointFun` commutes with taking absolute values. -/
theorem pointFun_abs (g : GrVertex 1 V → ℝ) (x : V) :
    pointFun (fun L => |g L|) x = |pointFun g x| := by
  by_cases hx : x = 0
  · subst hx
    simp [pointFun]
  · rw [pointFun_of_ne hx, pointFun_of_ne hx]

omit [Fintype V] in
open Classical in
/-- Each of the ten indicators is bounded by the product, so the remainder is at most
`10` times the sum of `|∏ f|` over degenerate quadruples. -/
theorem abs_quadTen_le (g : GrVertex 1 V → ℝ) (p : V × V × V × V) :
    |quadTen g p| ≤ 10 * |pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2| := by
  classical
  have hhi : ∀ (C : Prop) [Decidable C],
      (if C then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0) ≤ |pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2| := by
    intro C _
    by_cases hC : C
    · rw [ite_eq_left hC]
      exact le_abs_self _
    · rw [ite_eq_right hC]
      exact abs_nonneg _
  have hlo : ∀ (C : Prop) [Decidable C],
      -|pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2| ≤ (if C then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0) := by
    intro C _
    by_cases hC : C
    · rw [ite_eq_left hC]
      exact neg_abs_le _
    · rw [ite_eq_right hC]
      simpa using abs_nonneg (pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2)
  rw [quadTen]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [hlo (p.1 = p.2.1), hlo (p.1 = p.2.2.1), hlo (p.1 = p.2.2.2), hlo (p.2.1 = p.2.2.1), hlo (p.2.1 = p.2.2.2), hlo (p.2.2.1 = p.2.2.2), hlo (p.1 + p.2.1 + p.2.2.1 = 0), hlo (p.1 + p.2.1 + p.2.2.2 = 0), hlo (p.1 + p.2.2.1 + p.2.2.2 = 0), hlo (p.2.1 + p.2.2.1 + p.2.2.2 = 0)]
  · linarith [hhi (p.1 = p.2.1), hhi (p.1 = p.2.2.1), hhi (p.1 = p.2.2.2), hhi (p.2.1 = p.2.2.1), hhi (p.2.1 = p.2.2.2), hhi (p.2.2.1 = p.2.2.2), hhi (p.1 + p.2.1 + p.2.2.1 = 0), hhi (p.1 + p.2.1 + p.2.2.2 = 0), hhi (p.1 + p.2.2.1 + p.2.2.2 = 0), hhi (p.2.1 + p.2.2.1 + p.2.2.2 = 0)]

open Boolean
open Classical in
/-- **The degenerate mass, in fibre form.**  Summing `|∏ f|` over quadruples spanning at
most a plane is exactly the `d ≤ 2` part of the fibre decomposition of `|g|` — which
`spanFiberSum_zero`, `spanFiberSum_one` and `spanFiberSum_two` already put in closed form.
No direct count of degenerate quadruples is needed. -/
theorem sum_abs_prod_le_two (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) ≤ 2), |pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2|
      = spanFiberSum (fun L => |g L|) 0 + spanFiberSum (fun L => |g L|) 1
        + spanFiberSum (fun L => |g L|) 2 := by
  classical
  rw [spanFiberSum_eq_points (fun L => |g L|) 0, spanFiberSum_eq_points (fun L => |g L|) 1,
    spanFiberSum_eq_points (fun L => |g L|) 2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have habs : pointFun (fun L => |g L|) p.1 * pointFun (fun L => |g L|) p.2.1
        * pointFun (fun L => |g L|) p.2.2.1 * pointFun (fun L => |g L|) p.2.2.2
      = |pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2| := by
    simp only [pointFun_abs, ← abs_mul]
  rw [habs]
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = d := ⟨_, rfl⟩
  rw [hd]
  rcases Nat.lt_or_ge d 3 with hlt | hge
  · interval_cases d <;> simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring


open Boolean
open Classical in
/-- **The remainder, bounded.**  The `d = 3` fibre's departure from the third-order
correlation is at most `10` times the `d ≤ 2` fibre mass of `|g|`. -/
theorem abs_sum_quadTen_le (g : GrVertex 1 V → ℝ) :
    |∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => ¬ (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3)), quadTen g p|
      ≤ 10 * (spanFiberSum (fun L => |g L|) 0 + spanFiberSum (fun L => |g L|) 1
          + spanFiberSum (fun L => |g L|) 2) := by
  classical
  rw [sum_quadTen_ne_three g, ← sum_abs_prod_le_two g, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact Finset.sum_le_sum fun p _ => abs_quadTen_le g p

open Boolean
omit [Fintype V] in
open Classical in
/-- On a span-`3` quadruple the ten indicators collapse to the indicator of "nonzero
total".  A quadruple with a zero coordinate contributes nothing on either side. -/
theorem quadTen_of_span3 (g : GrVertex 1 V → ℝ) {p : V × V × V × V}
    (h3 : Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3) :
    quadTen g p = if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 then 0 else pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 := by
  classical
  obtain ⟨a, b, c, e⟩ := p
  by_cases hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0
  · have hp : pointFun g a * pointFun g b * pointFun g c * pointFun g e = 0 := by
      rcases hz with h | h | h | h <;> subst h <;> simp
    simp only [quadTen] at *
    simp [hp]
  · push Not at hz
    obtain ⟨ha, hb, hc, he⟩ := hz
    rw [quadTen]
    exact quad_ten_pointwise g h3 ha hb hc he

open Boolean
open Classical in
/-- **The non-zero-sum part of the `d = 3` fibre is a remainder.**  Adding the ten mean-zero
identities and subtracting the span-`3` part leaves only quadruples that fail to span a
`3`-space — and a quadruple carrying a relation spans at most a `3`-space, so those are the
`dim ≤ 2` degenerates the paper counts as `O(2^{cℓ-k})`. -/
theorem sum_span3_nonzero_total (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3),
        (if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 then 0 else pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2)
      = - ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => ¬ (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3)), quadTen g p := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (V × V × V × V))
    (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3) (quadTen g)
  rw [sum_quadTen_eq_zero g hzero] at hsplit
  have hcongr : ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3), quadTen g p
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3),
          (if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 then 0 else pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter] at hq
    exact quadTen_of_span3 g hq.2
  rw [hcongr] at hsplit
  linarith [hsplit]


open Boolean
open Classical in
/-- The two ways of writing "spans a `3`-space and has nonzero total". -/
theorem sum_filter_span3_nonzero_comm (g : GrVertex 1 V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V =>
        ¬ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0)),
        (if Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3 then pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2 else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3),
        (if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 then 0 else pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hd : Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3
  · by_cases hs : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 <;> simp [hd, hs]
  · simp [hd]

open Boolean
open Classical in
/-- **The `d = 3` fibre, closed.**  `S₃` is the third-order correlation over independent
triples, minus a remainder supported on quadruples that do not span a `3`-space.

This is TR17-094's `A₄` with the paper's `24`-versus-`18` multiplicity bookkeeping
(erratum E66) replaced by the relation trichotomy: the `{a,b,a+b,c}` and `{x,x,y,z}` shapes
cancel *exactly*, against a degenerate remainder. -/
theorem spanFiberSum_three_closed (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    spanFiberSum g 3
      = (∑ t ∈ Finset.univ.filter (fun t : V × V × V =>
            Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3),
          pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2
            * pointFun g (t.1 + t.2.1 + t.2.2))
        - ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V => ¬ (Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = 3)), quadTen g p := by
  classical
  rw [spanFiberSum_three_split g, sum_filter_span3_nonzero_comm g,
    sum_span3_nonzero_total g hzero]
  ring


open Boolean
open Classical in
/-- **TR17-094's `A₄`, closed with an explicit error.**  The `d = 3` fibre of the fourth
moment differs from the third-order correlation over independent triples by at most `10`
times the `d ≤ 2` fibre mass of `|g|`; this is the paper's `O(2^{cℓ-k})` error term, made
explicit. -/
theorem abs_spanFiberSum_three_sub_correlation (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    |spanFiberSum g 3
        - ∑ t ∈ Finset.univ.filter (fun t : V × V × V =>
            Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3),
          pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2
            * pointFun g (t.1 + t.2.1 + t.2.2)|
      ≤ 10 * (spanFiberSum (fun L => |g L|) 0 + spanFiberSum (fun L => |g L|) 1
          + spanFiberSum (fun L => |g L|) 2) := by
  classical
  rw [spanFiberSum_three_closed g hzero]
  simpa using abs_sum_quadTen_le g


open Boolean
open Classical in
/-- **From independent triples to all of `V³`.**  The dependent triples contribute at most
the `d ≤ 2` fibre mass of `|g|`: a triple `(x, y, z)` spanning at most a plane gives the
quadruple `(x, y, z, x+y+z)`, whose span is the same plane (`span_quad_sum`).  So the
paper's "at a cost of `O(2^{-k})`" step in §5.2 needs no count of dependent triples either. -/
theorem abs_correlation_sub_independent_le (g : GrVertex 1 V → ℝ) :
    |(∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        - ∑ t ∈ Finset.univ.filter (fun t : V × V × V => Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3), pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)|
      ≤ spanFiberSum (fun L => |g L|) 0 + spanFiberSum (fun L => |g L|) 1
        + spanFiberSum (fun L => |g L|) 2 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V × V))
    (fun t : V × V × V => Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3) (fun t => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
  have hdiff : (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))      - ∑ t ∈ Finset.univ.filter (fun t : V × V × V => Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3), pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)
      = ∑ t ∈ Finset.univ.filter (fun t : V × V × V => ¬ (Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3)), pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2) := by
    rw [← hsplit]
    ring
  rw [hdiff]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h1 : ∑ t ∈ Finset.univ.filter (fun t : V × V × V => ¬ (Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3)), |pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)|
      = ∑ t : V × V × V, (if Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) ≤ 2 then |pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)| else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h3 := finrank_span_triple_le_three t.1 t.2.1 t.2.2
    by_cases hd : Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3
    · rw [ite_eq_right (by simp [hd]), ite_eq_right (by omega)]
    · rw [ite_eq_left (by simpa using hd), ite_eq_left (by omega)]
  rw [h1]
  have h2 : ∑ t : V × V × V, (if Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) ≤ 2 then |pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)| else 0)
      = ∑ p ∈ Finset.univ.filter (fun p : V × V × V × V =>
          p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0),
          (if Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) ≤ 2 then |pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2| else 0) := by
    rw [sum_filter_add_eq_zero (V := V)
      (fun p => if Module.finrank F2 (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) ≤ 2 then |pointFun g p.1 * pointFun g p.2.1 * pointFun g p.2.2.1 * pointFun g p.2.2.2| else 0)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only
    rw [span_quad_sum t.1 t.2.1 t.2.2]
  rw [h2]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => ?_)) ?_
  · positivity
  · rw [← Finset.sum_filter]
    exact le_of_eq (sum_abs_prod_le_two g)


open Boolean
open Classical in
/-- **`A₄`, closed against the full third-order correlation.**  Composing
`abs_spanFiberSum_three_sub_correlation` with `abs_correlation_sub_independent_le`:

`|S₃ − ∑_{x,y,z ∈ V} f(x)f(y)f(z)f(x+y+z)| ≤ 11·(W₀ + W₁ + W₂)`,

with `W_d` the `d`-th fibre mass of `|g|`.  This is the form used for equation (4): the
right-hand sum is `2^{3k}` times `E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)]`. -/
theorem abs_spanFiberSum_three_sub_full_correlation (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    |spanFiberSum g 3 - ∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)|
      ≤ 11 * (spanFiberSum (fun L => |g L|) 0 + spanFiberSum (fun L => |g L|) 1
          + spanFiberSum (fun L => |g L|) 2) := by
  classical
  have h1 := abs_spanFiberSum_three_sub_correlation g hzero
  have h2 := abs_correlation_sub_independent_le g
  have hkey : spanFiberSum g 3 - ∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)
      = (spanFiberSum g 3
          - ∑ t ∈ Finset.univ.filter (fun t : V × V × V => Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3), pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        - ((∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
          - ∑ t ∈ Finset.univ.filter (fun t : V × V × V => Module.finrank F2 (Submodule.span F2 ({t.1, t.2.1, t.2.2} : Set V)) = 3), pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) := by
    ring
  rw [hkey]
  refine le_trans (abs_sub _ _) ?_
  linarith [h1, h2]


omit [DecidableEq V] in
/-- A level lift is bounded by the number of subspaces times the sup norm. -/
theorem abs_levelLift_le {i : ℕ} (h : GrVertex i V → ℝ) {M : ℝ}
    (hM : ∀ Li, |h Li| ≤ M) (L : GrVertex ell V) :
    |levelLift i ell h L| ≤ (gauss2 ell i : ℝ) * M := by
  classical
  rw [levelLift]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun Li _ => hM Li) ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_subVertices]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The degenerate mass is `O(2^{2k})`.**  The `d ≤ 2` fibre mass of `|g|` is at most
`81 M⁴ [k 2]`, where `M` bounds `|g|`: the `d = 2` part is a sum over planes of a fourth
power of a sum of three values, and the `d ≤ 1` part is absorbed by the negative
`[k-1, 1]` term of `spanFiberSum_two`. -/
theorem sum_fibre_mass_le (g : GrVertex 1 V → ℝ) {M : ℝ}
    (hM : ∀ L1, |g L1| ≤ M) (hk : 2 ≤ Module.finrank F2 V) :
    spanFiberSum (fun L => |g L|) 0 + spanFiberSum (fun L => |g L|) 1
        + spanFiberSum (fun L => |g L|) 2
      ≤ 81 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
  classical
  have habs : ∀ L1 : GrVertex 1 V, |(fun L => |g L|) L1| ≤ M := by
    intro L1
    rw [abs_abs]
    exact hM L1
  rw [spanFiberSum_zero (by omega : 1 ≤ 1), spanFiberSum_one, spanFiberSum_two]
  -- the `d ≤ 1` mass is nonnegative and comes with a coefficient at least `1`
  have hg4 : (0 : ℝ) ≤ ∑ L1 : GrVertex 1 V, |g L1| ^ 4 :=
    Finset.sum_nonneg fun L1 _ => by positivity
  have hcoef : (1 : ℝ) ≤ (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) := by
    have h := gauss2_pos (k := Module.finrank F2 V - 1) (i := 1) (by omega)
    exact_mod_cast h
  -- the `d = 2` mass is a sum over planes of a fourth power of three values
  have hplane : ∀ P : GrVertex 2 V,
      levelLift 1 2 (fun L => |g L|) P ^ 4 ≤ 81 * M ^ 4 := by
    intro P
    have hb := abs_levelLift_le (ell := 2) (fun L => |g L|) habs P
    have hg21 : (gauss2 2 1 : ℝ) = 3 := by norm_num [gauss2]
    rw [hg21] at hb
    have h4 : |levelLift 1 2 (fun L => |g L|) P| ^ 4 ≤ (3 * M) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
    calc levelLift 1 2 (fun L => |g L|) P ^ 4
        = |levelLift 1 2 (fun L => |g L|) P| ^ 4 := by
          rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ (3 * M) ^ 4 := h4
      _ = 81 * M ^ 4 := by ring
  have hsum : ∑ P : GrVertex 2 V, levelLift 1 2 (fun L => |g L|) P ^ 4
      ≤ (Fintype.card (GrVertex 2 V) : ℝ) * (81 * M ^ 4) := by
    calc ∑ P : GrVertex 2 V, levelLift 1 2 (fun L => |g L|) P ^ 4
        ≤ ∑ _P : GrVertex 2 V, (81 * M ^ 4) := Finset.sum_le_sum fun P _ => hplane P
      _ = (Fintype.card (GrVertex 2 V) : ℝ) * (81 * M ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcard : (Fintype.card (GrVertex 2 V) : ℝ)
      = (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  rw [hcard] at hsum
  nlinarith [hsum, hg4, hcoef]


open Boolean
open Classical in
/-- **TR17-094's `A₄`, with an explicit `O(2^{2k})` error.**  For mean-zero `g` bounded by
`M`, the `d = 3` fibre of the fourth moment is the full third-order correlation up to
`891 M⁴ [k 2]`.

This is the form §5.2 uses: the correlation is `2^{3k}·E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)]`
while `[k 2] ≈ 2^{2k}/6`, so the error is an `O(2^{-k})` fraction of the main term. -/
theorem abs_spanFiberSum_three_sub_correlation_bound (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) {M : ℝ}
    (hM : ∀ L1, |g L1| ≤ M) (hk : 2 ≤ Module.finrank F2 V) :
    |spanFiberSum g 3 - ∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)|
      ≤ 891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
  have h1 := abs_spanFiberSum_three_sub_full_correlation g hzero
  have h2 := sum_fibre_mass_le g hM hk
  linarith [h1, h2]


open Boolean
open Classical in
/-- **The coefficient step alone.**  `[ℓ 3]/[k 3] · ∑_{V³} F ≤ [ℓ 1]³ · E_{V³}[F]`, from
`gauss2_three_ratio_le` and the nonnegativity of the correlation. -/
theorem correlation_coeff_le (hell : 3 ≤ ell)
    (hlk : ell + 1 ≤ Module.finrank F2 V) (g : GrVertex 1 V → ℝ) :
    (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
        * (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
      ≤ (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) := by
  classical
  have hk3 : (0 : ℝ) < (gauss2 (Module.finrank F2 V) 3 : ℝ) := by
    have := gauss2_pos (k := Module.finrank F2 V) (i := 3) (by omega)
    exact_mod_cast this
  have hnn : (0 : ℝ) ≤ ∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2) :=
    sum_correlation_nonneg (pointFun g)
  have hcardV : (Fintype.card V : ℝ) = (2 : ℝ) ^ Module.finrank F2 V := by
    have h : Nat.card V = 2 ^ Module.finrank F2 V := card_eq_two_pow_finrank
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hcard3 : (Fintype.card (V × V × V) : ℝ) = ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by
    simp only [Fintype.card_prod]
    push_cast
    rw [hcardV]
    ring
  have hpow : (0 : ℝ) < ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by positivity
  have havg : Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
      = (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by
    rw [Probability.avg, hcard3]
  have hcoef : (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
      ≤ (gauss2 ell 1 : ℝ) ^ 3 / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by
    rw [div_le_div_iff₀ hk3 hpow]
    have := gauss2_three_ratio_le (ell := ell) (k := Module.finrank F2 V) hell hlk
    linarith
  rw [havg]
  have hexp : (gauss2 ell 1 : ℝ) ^ 3
      * ((∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3)
      = (gauss2 ell 1 : ℝ) ^ 3 / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3
        * (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) := by
    field_simp
  rw [hexp]
  exact mul_le_mul_of_nonneg_right hcoef hnn


open Boolean
open Classical in
/-- **The `d = 3` fibre's contribution is at most the paper's `A₄`.**  The fibre carries the
coefficient `[ℓ 3]/[k 3]`, the paper's `A₄` carries `[ℓ 1]³/2^{3k}`, and the latter is the
larger (`gauss2_three_ratio_le`).  Because the correlation is nonnegative
(`sum_correlation_nonneg`) the comparison goes the right way. -/
theorem spanFiberSum_three_coeff_le (hell : 3 ≤ ell)
    (hlk : ell + 1 ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0)
    {M : ℝ} (hM : ∀ L1, |g L1| ≤ M) :
    (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ) * spanFiberSum g 3
      ≤ (gauss2 ell 1 : ℝ) ^ 3
          * Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        + (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
            * (891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ)) := by
  classical
  have hk3 : (0 : ℝ) < (gauss2 (Module.finrank F2 V) 3 : ℝ) := by
    have := gauss2_pos (k := Module.finrank F2 V) (i := 3) (by omega)
    exact_mod_cast this
  have hcpos : (0 : ℝ) ≤ (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ) := by
    positivity
  have habs := abs_spanFiberSum_three_sub_correlation_bound g hzero hM (by omega)
  have hS : spanFiberSum g 3
      ≤ (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        + 891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
    have h := (abs_le.mp habs).2
    linarith
  have hnn : (0 : ℝ) ≤ ∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2) :=
    sum_correlation_nonneg (pointFun g)
  -- the ambient cardinality
  have hcardV : (Fintype.card V : ℝ) = (2 : ℝ) ^ Module.finrank F2 V := by
    have h : Nat.card V = 2 ^ Module.finrank F2 V := card_eq_two_pow_finrank
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hcard3 : (Fintype.card (V × V × V) : ℝ) = ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by
    simp only [Fintype.card_prod]
    push_cast
    rw [hcardV]
    ring
  have hpow : (0 : ℝ) < ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by positivity
  have havg : Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
      = (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by
    rw [Probability.avg, hcard3]
  -- the coefficient comparison
  have hcoef : (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
      ≤ (gauss2 ell 1 : ℝ) ^ 3 / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3 := by
    rw [div_le_div_iff₀ hk3 hpow]
    have := gauss2_three_ratio_le (ell := ell) (k := Module.finrank F2 V) hell hlk
    linarith
  rw [havg]
  have hmul : (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
        * (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
      ≤ (gauss2 ell 1 : ℝ) ^ 3 / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3
        * (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) :=
    mul_le_mul_of_nonneg_right hcoef hnn
  have hexp : (gauss2 ell 1 : ℝ) ^ 3
      * ((∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3)
      = (gauss2 ell 1 : ℝ) ^ 3 / ((2 : ℝ) ^ Module.finrank F2 V) ^ 3
        * (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) := by
    field_simp
  rw [hexp]
  nlinarith [hmul, mul_le_mul_of_nonneg_left hS hcpos]


open Boolean
open Classical in
/-- **Equation (4)'s `A₄` term.**  The `d = 3` fibre enters `avg_levelLift_pow_four_one` with
coefficient `([k-3, ℓ-3] - [k-4, ℓ-4]) / #Gr(V, ℓ)`, which is nonnegative
(`gauss2_le_succ_succ`) and at most `[ℓ 3]/[k 3]`. -/
theorem equation4_S3_term (hell : 4 ≤ ell) (hlk : ell + 1 ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0)
    {M : ℝ} (hM : ∀ L1, |g L1| ≤ M) :
    ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          * spanFiberSum g 3 / (Fintype.card (GrVertex ell V) : ℝ)
      ≤ (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        + (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
            * (891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    have hc : (Fintype.card (GrVertex ell V) : ℝ) = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [hc]
    have := gauss2_pos (k := Module.finrank F2 V) (i := ell) (by omega)
    exact_mod_cast this
  have hQ34 : (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ) ≤ (gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) := by
    have h := gauss2_le_succ_succ (a := Module.finrank F2 V - 4) (b := ell - 4) (by omega)
    rw [show Module.finrank F2 V - 4 + 1 = Module.finrank F2 V - 3 from by omega,
      show ell - 4 + 1 = ell - 3 from by omega] at h
    exact_mod_cast h
  have hQ4 : (0 : ℝ) ≤ (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ) := by positivity
  have hcc : (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
      = (gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) :=
    (gauss2_slice_ratio (V := V) (ell := ell) (r := 3) (by omega) (by omega)).symm
  have hc'0 : (0 : ℝ)
      ≤ ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ) :=
    div_nonneg (by linarith) hNpos.le
  have hc'c : ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
        / (Fintype.card (GrVertex ell V) : ℝ)
      ≤ (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ) := by
    rw [hcc]
    have hsplit : ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ)
        = (gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ)
          - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) := by
      ring
    rw [hsplit]
    have hnn4 : (0 : ℝ)
        ≤ (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) :=
      div_nonneg hQ4 hNpos.le
    linarith
  have herr : (0 : ℝ) ≤ 891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ) := by positivity
  have hnn : (0 : ℝ) ≤ ∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2) :=
    sum_correlation_nonneg (pointFun g)
  have habs := abs_spanFiberSum_three_sub_correlation_bound g hzero hM (by omega)
  have hS : spanFiberSum g 3
      ≤ (∑ t : V × V × V, pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2)) + 891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
    have h := (abs_le.mp habs).2
    linarith
  have hmain := correlation_coeff_le (V := V) (ell := ell) (by omega) hlk g
  have hrw : ((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
        * spanFiberSum g 3 / (Fintype.card (GrVertex ell V) : ℝ)
      = (((gauss2 (Module.finrank F2 V - 3) (ell - 3) : ℝ) - (gauss2 (Module.finrank F2 V - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ)) * spanFiberSum g 3 :=
    (div_mul_eq_mul_div _ _ _).symm
  rw [hrw]
  nlinarith [mul_le_mul_of_nonneg_left hS hc'0,
    mul_le_mul_of_nonneg_right hc'c hnn, mul_le_mul_of_nonneg_right hc'c herr, hmain]


omit [DecidableEq V] in
/-- Two distinct lines span a plane. -/
theorem finrank_sup_of_ne {x y : GrVertex 1 V} (hxy : x ≠ y) :
    Module.finrank F2 ((x : Submodule F2 V) ⊔ (y : Submodule F2 V) : Submodule F2 V) = 2 := by
  have hinf : Module.finrank F2
      ((x : Submodule F2 V) ⊓ (y : Submodule F2 V) : Submodule F2 V) = 0 := by
    by_contra hne
    have hle : Module.finrank F2
        ((x : Submodule F2 V) ⊓ (y : Submodule F2 V) : Submodule F2 V) ≤ 1 := by
      have := Submodule.finrank_mono
        (inf_le_left : (x : Submodule F2 V) ⊓ (y : Submodule F2 V) ≤ (x : Submodule F2 V))
      rw [x.2] at this
      exact this
    have h1 : Module.finrank F2
        ((x : Submodule F2 V) ⊓ (y : Submodule F2 V) : Submodule F2 V) = 1 := by omega
    have hx : (x : Submodule F2 V) ⊓ (y : Submodule F2 V) = (x : Submodule F2 V) :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, x.2])
    have hy : (x : Submodule F2 V) ⊓ (y : Submodule F2 V) = (y : Submodule F2 V) :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, y.2])
    exact hxy (Subtype.ext (hx.symm.trans hy))
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (x : Submodule F2 V) (y : Submodule F2 V)
  rw [x.2, y.2, hinf] at h
  omega

/-! ### The `d = 2` fibre

`S₂` is the paper's `A₂`, `A₃`, `A₆`.  It does *not* vanish: its main term
is `3 (∑_x f(x)²)²`, which Claim 5.5 turns into `3η²/[ℓ 1]²`.  The double-counting that
produces it is that **two distinct lines lie in exactly one plane**.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Two distinct lines span a unique plane, so exactly one `P` contains both. -/
theorem card_planes_through_pair {L1 L2 : GrVertex 1 V} (hne : L1 ≠ L2) :
    (Finset.univ.filter (fun P : GrVertex 2 V =>
        (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
          ∧ (L2 : Submodule F2 V) ≤ (P : Submodule F2 V))).card = 1 := by
  classical
  refine Finset.card_eq_one.mpr ⟨⟨(L1 : Submodule F2 V) ⊔ (L2 : Submodule F2 V),
    finrank_sup_of_ne hne⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left, le_sup_right⟩
  · intro P hP
    have hP2 := (Finset.mem_filter.mp hP).2
    refine Subtype.ext ?_
    exact (Submodule.eq_of_le_of_finrank_eq (sup_le hP2.1 hP2.2)
      (by rw [P.2, finrank_sup_of_ne hne])).symm


open Boolean
omit [DecidableEq V] in
open Classical in
/-- The planes through a fixed line number `[k-1, 1]`. -/
theorem card_planes_through_line (L1 : GrVertex 1 V) :
    (Finset.univ.filter (fun P : GrVertex 2 V =>
        (L1 : Submodule F2 V) ≤ (P : Submodule F2 V))).card
      = gauss2 (Module.finrank F2 V - 1) 1 := by
  classical
  have hset : (Finset.univ.filter (fun P : GrVertex 2 V =>
      (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)))
      = grSlice 2 (L1 : Submodule F2 V) ⊤ := by
    ext P
    simp only [mem_grSlice, le_top, and_true]
    exact ⟨fun hP => (Finset.mem_filter.mp hP).2,
      fun hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
  rw [hset, card_grSlice_eq_gauss2 (le_top) (by rw [L1.2]; omega)]
  rw [L1.2, finrank_top]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The plane double count.**  Summing a function of two lines over the pairs inside each
plane counts each pair once for every plane containing both. -/
theorem sum_planes_double_count (F : GrVertex 1 V → GrVertex 1 V → ℝ) :
    ∑ P : GrVertex 2 V, ∑ L1 ∈ subVertices 1 P, ∑ L2 ∈ subVertices 1 P, F L1 L2
      = ∑ L1 : GrVertex 1 V, ∑ L2 : GrVertex 1 V,
          ((Finset.univ.filter (fun P : GrVertex 2 V =>
              (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
                ∧ (L2 : Submodule F2 V) ≤ (P : Submodule F2 V))).card : ℝ) * F L1 L2 := by
  classical
  have hinner : ∀ P : GrVertex 2 V,
      ∑ L1 ∈ subVertices 1 P, ∑ L2 ∈ subVertices 1 P, F L1 L2
        = ∑ L1 : GrVertex 1 V, ∑ L2 : GrVertex 1 V,
            (if (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
                ∧ (L2 : Submodule F2 V) ≤ (P : Submodule F2 V)
              then F L1 L2 else 0) := by
    intro P
    have h1 : subVertices 1 P
        = Finset.univ.filter (fun L : GrVertex 1 V =>
            (L : Submodule F2 V) ≤ (P : Submodule F2 V)) := by
      ext L
      exact ⟨fun hL => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_subVertices.mp hL⟩,
        fun hL => mem_subVertices.mpr (Finset.mem_filter.mp hL).2⟩
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L1 _ => ?_
    by_cases hL1 : (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
    · rw [ite_eq_left hL1, Finset.sum_filter]
      exact Finset.sum_congr rfl fun L2 _ => by
        by_cases hL2 : (L2 : Submodule F2 V) ≤ (P : Submodule F2 V) <;> simp [hL1, hL2]
    · rw [ite_eq_right hL1]
      exact (Finset.sum_eq_zero fun L2 _ => by simp [hL1]).symm
  rw [Finset.sum_congr rfl fun P _ => hinner P, Finset.sum_comm]
  refine Finset.sum_congr rfl fun L1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L2 _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]


open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `d = 2` main term, exactly.**  Since two distinct lines lie in one plane and a
single line lies in `[k-1, 1]` of them,

`∑_P (∑_{L ⊆ P} h_L)² = (∑_L h_L)² + ([k-1, 1] - 1)·∑_L h_L²`.

Applied with `h = |g|²` this is what converts `S₂` into `(∑_x f(x)²)²`, i.e. into Claim 5.5's
`η/[ℓ 1]`. -/
theorem sum_planes_sq_eq (h : GrVertex 1 V → ℝ) :
    ∑ P : GrVertex 2 V, (∑ L ∈ subVertices 1 P, h L) ^ 2
      = (∑ L : GrVertex 1 V, h L) ^ 2
        + ((gauss2 (Module.finrank F2 V - 1) 1 : ℝ) - 1) * ∑ L : GrVertex 1 V, h L ^ 2 := by
  classical
  have hsq : ∀ P : GrVertex 2 V, (∑ L ∈ subVertices 1 P, h L) ^ 2
      = ∑ L1 ∈ subVertices 1 P, ∑ L2 ∈ subVertices 1 P, h L1 * h L2 := by
    intro P
    rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun P _ => hsq P, sum_planes_double_count]
  have hcard : ∀ L1 L2 : GrVertex 1 V,
      ((Finset.univ.filter (fun P : GrVertex 2 V =>
          (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
            ∧ (L2 : Submodule F2 V) ≤ (P : Submodule F2 V))).card : ℝ)
        = if L1 = L2 then (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) else 1 := by
    intro L1 L2
    by_cases hL : L1 = L2
    · subst hL
      rw [ite_eq_left rfl]
      have : (Finset.univ.filter (fun P : GrVertex 2 V =>
          (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
            ∧ (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)))
          = Finset.univ.filter (fun P : GrVertex 2 V =>
              (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)) := by
        ext P
        simp only [Finset.mem_filter, and_self]
      rw [this, card_planes_through_line L1]
    · rw [ite_eq_right hL, card_planes_through_pair hL, Nat.cast_one]
  have hsplit : ∀ L1 L2 : GrVertex 1 V,
      ((Finset.univ.filter (fun P : GrVertex 2 V =>
          (L1 : Submodule F2 V) ≤ (P : Submodule F2 V)
            ∧ (L2 : Submodule F2 V) ≤ (P : Submodule F2 V))).card : ℝ) * (h L1 * h L2)
        = h L1 * h L2
          + (if L1 = L2 then ((gauss2 (Module.finrank F2 V - 1) 1 : ℝ) - 1) * (h L1 * h L2)
              else 0) := by
    intro L1 L2
    rw [hcard L1 L2]
    by_cases hL : L1 = L2
    · rw [ite_eq_left hL, ite_eq_left hL]
      ring
    · rw [ite_eq_right hL, ite_eq_right hL]
      ring
  rw [Finset.sum_congr rfl fun L1 _ => Finset.sum_congr rfl fun L2 _ => hsplit L1 L2]
  simp only [Finset.sum_add_distrib]
  have hdiag : ∀ L1 : GrVertex 1 V,
      ∑ L2 : GrVertex 1 V, (if L1 = L2
          then ((gauss2 (Module.finrank F2 V - 1) 1 : ℝ) - 1) * (h L1 * h L2) else 0)
        = ((gauss2 (Module.finrank F2 V - 1) 1 : ℝ) - 1) * h L1 ^ 2 := by
    intro L1
    rw [Finset.sum_ite_eq Finset.univ L1
      (fun L2 => ((gauss2 (Module.finrank F2 V - 1) 1 : ℝ) - 1) * (h L1 * h L2)),
      ite_eq_left (Finset.mem_univ _)]
    ring
  rw [Finset.sum_congr rfl fun L1 _ => hdiag L1, ← Finset.mul_sum, ← Finset.sum_mul_sum, ← sq]


omit [DecidableEq V] in
open Classical in
/-- Cauchy–Schwarz inside a plane: a level lift's fourth power is at most `9` times the
square of the sum of squares over the plane's three lines. -/
theorem levelLift_pow_four_le (h : GrVertex 1 V → ℝ) (P : GrVertex 2 V) :
    levelLift 1 2 h P ^ 4 ≤ 9 * (∑ L ∈ subVertices 1 P, h L ^ 2) ^ 2 := by
  classical
  have hcs : (∑ L ∈ subVertices 1 P, h L) ^ 2
      ≤ ((subVertices 1 P).card : ℝ) * ∑ L ∈ subVertices 1 P, h L ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hc : ((subVertices 1 P).card : ℝ) = 3 := by
    rw [card_subVertices]
    norm_num [gauss2]
  rw [hc] at hcs
  have hnn : (0 : ℝ) ≤ ∑ L ∈ subVertices 1 P, h L ^ 2 :=
    Finset.sum_nonneg fun L _ => by positivity
  have h4 : levelLift 1 2 h P ^ 4 = ((∑ L ∈ subVertices 1 P, h L) ^ 2) ^ 2 := by
    rw [levelLift]
    ring
  rw [h4]
  nlinarith [hcs, hnn, sq_nonneg ((∑ L ∈ subVertices 1 P, h L) ^ 2)]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `d = 2` fibre mass, in Claim 5.5's vocabulary.**  For `h ≥ 0`,

`∑_P (levelLift h P)⁴ ≤ 9 (∑_L h_L²)² + 9 [k-1, 1] ∑_L h_L⁴`.

The first term is the paper's `A₂` main term; the second is the diagonal, which the
dimension hypothesis of Lemma 5.6 makes negligible. -/
theorem sum_levelLift_pow_four_plane_le (h : GrVertex 1 V → ℝ) :
    ∑ P : GrVertex 2 V, levelLift 1 2 h P ^ 4
      ≤ 9 * (∑ L : GrVertex 1 V, h L ^ 2) ^ 2
        + 9 * (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) * ∑ L : GrVertex 1 V, h L ^ 4 := by
  classical
  have hstep : ∑ P : GrVertex 2 V, levelLift 1 2 h P ^ 4
      ≤ ∑ P : GrVertex 2 V, 9 * (∑ L ∈ subVertices 1 P, h L ^ 2) ^ 2 :=
    Finset.sum_le_sum fun P _ => levelLift_pow_four_le h P
  rw [← Finset.mul_sum] at hstep
  have hsq := sum_planes_sq_eq (V := V) (fun L => h L ^ 2)
  have hpow : ∀ L : GrVertex 1 V, (h L ^ 2) ^ 2 = h L ^ 4 := fun L => by ring
  rw [Finset.sum_congr rfl fun L _ => hpow L] at hsq
  have hg4 : (0 : ℝ) ≤ ∑ L : GrVertex 1 V, h L ^ 4 :=
    Finset.sum_nonneg fun L _ => by positivity
  rw [hsq] at hstep
  nlinarith [hstep, hg4]


open Boolean
open Classical in
/-- A fibre sum is dominated by the fibre sum of `|g|`. -/
theorem abs_spanFiberSum_le (g : GrVertex 1 V → ℝ) (d : ℕ) :
    |spanFiberSum g d| ≤ spanFiberSum (fun L => |g L|) d := by
  classical
  rw [spanFiberSum_eq_points g d, spanFiberSum_eq_points (fun L => |g L|) d]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hd : Module.finrank F2
      (Submodule.span F2 ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Set V)) = d
  · rw [ite_eq_left hd, ite_eq_left hd]
    simp only [pointFun_abs, abs_mul]
    exact le_rfl
  · rw [ite_eq_right hd, ite_eq_right hd, abs_zero]

open Boolean
open Classical in
/-- **TR17-094's `A₂`, `A₃`, `A₆`, bounded.**  The `d = 2` fibre of the fourth moment is at
most `9 (∑_L g_L²)² + 9 [k-1, 1] ∑_L g_L⁴`.

Claim 5.5 turns the first term into `9 η²/[ℓ 1]²` — erratum E66's `9η²`, not the printed
`2η²` — and the dimension hypothesis of Lemma 5.6 kills the second. -/
theorem abs_spanFiberSum_two_le (g : GrVertex 1 V → ℝ) :
    |spanFiberSum g 2|
      ≤ 9 * (∑ L : GrVertex 1 V, g L ^ 2) ^ 2
        + 9 * (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) * ∑ L : GrVertex 1 V, g L ^ 4 := by
  classical
  refine le_trans (abs_spanFiberSum_le g 2) ?_
  have h2 : ∀ L : GrVertex 1 V, |g L| ^ 2 = g L ^ 2 := fun L => sq_abs _
  have h4 : ∀ L : GrVertex 1 V, |g L| ^ 4 = g L ^ 4 := fun L => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [spanFiberSum_two, Finset.sum_congr rfl fun L _ => h4 L]
  have hg4 : (0 : ℝ) ≤ ∑ L : GrVertex 1 V, g L ^ 4 :=
    Finset.sum_nonneg fun L _ => by positivity
  have hcoef : (0 : ℝ) ≤ (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) := by positivity
  have hmain := sum_levelLift_pow_four_plane_le (V := V) (fun L => |g L|)
  rw [Finset.sum_congr rfl fun L _ => h2 L, Finset.sum_congr rfl fun L _ => h4 L] at hmain
  nlinarith [hmain, hg4, hcoef]


/-! ### The three families of the `d = 2` fibre

`spanFiberSum_two`'s `[k-1, 1] ∑ g⁴` is too large to discard — it is about `2^ℓ η`, where the
chain needs `η²` — so it must cancel.  It does: it is exactly the `(4,0,0)` family of the
multinomial expansion of `∑_P (levelLift g P)⁴`.  What survives is

`S₂ = 3 (∑ g²)² - 7 ∑ g⁴ + 6 T`,  `T = ∑_{a,b} g(a)² g(b) g(a+b)`,

the paper's `A₂`, `A₆` and `A₃`.  The three ingredients are proved here.
-/

omit [DecidableEq V] in
/-- **The `(3,1)` family, by mean-zero.**  `∑_{L₁ ≠ L₂} g(L₁)³ g(L₂) = -∑_L g_L⁴`. -/
theorem sum_offdiag_cube (g : GrVertex 1 V → ℝ)
    (hzero : ∑ L : GrVertex 1 V, g L = 0) :
    ∑ L1 : GrVertex 1 V, ∑ L2 : GrVertex 1 V,
        (if L1 = L2 then 0 else g L1 ^ 3 * g L2)
      = - ∑ L : GrVertex 1 V, g L ^ 4 := by
  classical
  have hinner : ∀ L1 : GrVertex 1 V,
      ∑ L2 : GrVertex 1 V, (if L1 = L2 then 0 else g L1 ^ 3 * g L2)
        = - g L1 ^ 4 := by
    intro L1
    have h : ∑ L2 : GrVertex 1 V, (if L1 = L2 then 0 else g L1 ^ 3 * g L2)
        = (∑ L2 : GrVertex 1 V, g L1 ^ 3 * g L2)
          - ∑ L2 : GrVertex 1 V, (if L1 = L2 then g L1 ^ 3 * g L2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L2 _ => ?_
      by_cases hL : L1 = L2 <;> simp [hL]
    rw [h, ← Finset.mul_sum, hzero, mul_zero,
      Finset.sum_ite_eq Finset.univ L1 (fun L2 => g L1 ^ 3 * g L2),
      ite_eq_left (Finset.mem_univ _)]
    ring
  rw [Finset.sum_congr rfl fun L1 _ => hinner L1, ← Finset.sum_neg_distrib]

omit [DecidableEq V] in
/-- **The `(2,2)` family.**  `∑_{L₁ ≠ L₂} g(L₁)² g(L₂)² = (∑_L g_L²)² - ∑_L g_L⁴`. -/
theorem sum_offdiag_sq (g : GrVertex 1 V → ℝ) :
    ∑ L1 : GrVertex 1 V, ∑ L2 : GrVertex 1 V,
        (if L1 = L2 then 0 else g L1 ^ 2 * g L2 ^ 2)
      = (∑ L : GrVertex 1 V, g L ^ 2) ^ 2 - ∑ L : GrVertex 1 V, g L ^ 4 := by
  classical
  have hinner : ∀ L1 : GrVertex 1 V,
      ∑ L2 : GrVertex 1 V, (if L1 = L2 then 0 else g L1 ^ 2 * g L2 ^ 2)
        = g L1 ^ 2 * (∑ L2 : GrVertex 1 V, g L2 ^ 2) - g L1 ^ 4 := by
    intro L1
    have h : ∑ L2 : GrVertex 1 V, (if L1 = L2 then 0 else g L1 ^ 2 * g L2 ^ 2)
        = (∑ L2 : GrVertex 1 V, g L1 ^ 2 * g L2 ^ 2)
          - ∑ L2 : GrVertex 1 V, (if L1 = L2 then g L1 ^ 2 * g L2 ^ 2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L2 _ => ?_
      by_cases hL : L1 = L2 <;> simp [hL]
    rw [h, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ L1 (fun L2 => g L1 ^ 2 * g L2 ^ 2),
      ite_eq_left (Finset.mem_univ _)]
    ring
  rw [Finset.sum_congr rfl fun L1 _ => hinner L1, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sq]


open Boolean
open Classical in
/-- **Equation (4)'s `A₂`, `A₃`, `A₆` term.**  The `d = 2` fibre enters with coefficient
`([k-2, ℓ-2] - [k-4, ℓ-4]) / #Gr(V, ℓ)`, which lies between `0` and `[ℓ 2]/[k 2]`. -/
theorem equation4_S2_term (hell : 4 ≤ ell) (hlk : ell ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) :
    ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          * spanFiberSum g 2 / (Fintype.card (GrVertex ell V) : ℝ)
      ≤ (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ)
          * (9 * (∑ L : GrVertex 1 V, g L ^ 2) ^ 2
              + 9 * (gauss2 ((Module.finrank F2 V) - 1) 1 : ℝ) * ∑ L : GrVertex 1 V, g L ^ 4) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    have hc : (Fintype.card (GrVertex ell V) : ℝ) = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [hc]
    have := gauss2_pos (k := Module.finrank F2 V) (i := ell) hlk
    exact_mod_cast this
  have hQ43 : gauss2 ((Module.finrank F2 V) - 4) (ell - 4) ≤ gauss2 ((Module.finrank F2 V) - 3) (ell - 3) := by
    have h := gauss2_le_succ_succ (a := (Module.finrank F2 V) - 4) (b := ell - 4) (by omega)
    rwa [show (Module.finrank F2 V) - 4 + 1 = (Module.finrank F2 V) - 3 from by omega,
      show ell - 4 + 1 = ell - 3 from by omega] at h
  have hQ32 : gauss2 ((Module.finrank F2 V) - 3) (ell - 3) ≤ gauss2 ((Module.finrank F2 V) - 2) (ell - 2) := by
    have h := gauss2_le_succ_succ (a := (Module.finrank F2 V) - 3) (b := ell - 3) (by omega)
    rwa [show (Module.finrank F2 V) - 3 + 1 = (Module.finrank F2 V) - 2 from by omega,
      show ell - 3 + 1 = ell - 2 from by omega] at h
  have hQ42 : (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) ≤ (gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) := by
    have : gauss2 ((Module.finrank F2 V) - 4) (ell - 4) ≤ gauss2 ((Module.finrank F2 V) - 2) (ell - 2) := le_trans hQ43 hQ32
    exact_mod_cast this
  have hQ4 : (0 : ℝ) ≤ (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) := by positivity
  have hcc : (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ)
      = (gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) :=
    (gauss2_slice_ratio (V := V) (ell := ell) (r := 2) (by omega) hlk).symm
  have hc0 : (0 : ℝ)
      ≤ ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ) :=
    div_nonneg (by linarith) hNpos.le
  have hcle : ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
        / (Fintype.card (GrVertex ell V) : ℝ)
      ≤ (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
    rw [hcc]
    have hsplit : ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ)
        = (gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ)
          - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) := by
      ring
    rw [hsplit]
    have hnn4 : (0 : ℝ)
        ≤ (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) :=
      div_nonneg hQ4 hNpos.le
    linarith
  have hbound := abs_spanFiberSum_two_le (V := V) g
  have hle : spanFiberSum g 2 ≤ |spanFiberSum g 2| := le_abs_self _
  have habs0 : (0 : ℝ) ≤ |spanFiberSum g 2| := abs_nonneg _
  have hrw : ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
        * spanFiberSum g 2 / (Fintype.card (GrVertex ell V) : ℝ)
      = (((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ)) * spanFiberSum g 2 :=
    (div_mul_eq_mul_div _ _ _).symm
  rw [hrw]
  nlinarith [mul_le_mul_of_nonneg_left hle hc0, mul_le_mul_of_nonneg_right hcle habs0,
    mul_le_mul_of_nonneg_left hbound
      (le_trans hc0 hcle)]


open Boolean
open Classical in
/-- **Equation (4)'s `A₂`, `A₃`, `A₆` term, sharply.**  As `equation4_S2_term`, but with
`abs_spanFiberSum_two_sharp` in place of `abs_spanFiberSum_two_le`: no `[k-1, 1]` factor. -/
theorem equation4_S2_term_sharp (hell : 4 ≤ ell) (hlk : ell ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0) :
    ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          * spanFiberSum g 2 / (Fintype.card (GrVertex ell V) : ℝ)
      ≤ (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ)
          * (9 * (∑ L : GrVertex 1 V, g L ^ 2) ^ 2
              + 7 * ∑ L : GrVertex 1 V, g L ^ 4) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    have hc : (Fintype.card (GrVertex ell V) : ℝ) = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [hc]
    have := gauss2_pos (k := Module.finrank F2 V) (i := ell) hlk
    exact_mod_cast this
  have hQ43 : gauss2 ((Module.finrank F2 V) - 4) (ell - 4) ≤ gauss2 ((Module.finrank F2 V) - 3) (ell - 3) := by
    have h := gauss2_le_succ_succ (a := (Module.finrank F2 V) - 4) (b := ell - 4) (by omega)
    rwa [show (Module.finrank F2 V) - 4 + 1 = (Module.finrank F2 V) - 3 from by omega,
      show ell - 4 + 1 = ell - 3 from by omega] at h
  have hQ32 : gauss2 ((Module.finrank F2 V) - 3) (ell - 3) ≤ gauss2 ((Module.finrank F2 V) - 2) (ell - 2) := by
    have h := gauss2_le_succ_succ (a := (Module.finrank F2 V) - 3) (b := ell - 3) (by omega)
    rwa [show (Module.finrank F2 V) - 3 + 1 = (Module.finrank F2 V) - 2 from by omega,
      show ell - 3 + 1 = ell - 2 from by omega] at h
  have hQ42 : (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) ≤ (gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) := by
    have : gauss2 ((Module.finrank F2 V) - 4) (ell - 4) ≤ gauss2 ((Module.finrank F2 V) - 2) (ell - 2) := le_trans hQ43 hQ32
    exact_mod_cast this
  have hQ4 : (0 : ℝ) ≤ (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) := by positivity
  have hcc : (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ)
      = (gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) :=
    (gauss2_slice_ratio (V := V) (ell := ell) (r := 2) (by omega) hlk).symm
  have hc0 : (0 : ℝ)
      ≤ ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ) :=
    div_nonneg (by linarith) hNpos.le
  have hcle : ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
        / (Fintype.card (GrVertex ell V) : ℝ)
      ≤ (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ) := by
    rw [hcc]
    have hsplit : ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ)
        = (gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ)
          - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) := by
      ring
    rw [hsplit]
    have hnn4 : (0 : ℝ)
        ≤ (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) :=
      div_nonneg hQ4 hNpos.le
    linarith
  have hbound := abs_spanFiberSum_two_sharp (V := V) g hzero
  have hle : spanFiberSum g 2 ≤ |spanFiberSum g 2| := le_abs_self _
  have habs0 : (0 : ℝ) ≤ |spanFiberSum g 2| := abs_nonneg _
  have hrw : ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
        * spanFiberSum g 2 / (Fintype.card (GrVertex ell V) : ℝ)
      = (((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          / (Fintype.card (GrVertex ell V) : ℝ)) * spanFiberSum g 2 :=
    (div_mul_eq_mul_div _ _ _).symm
  rw [hrw]
  nlinarith [mul_le_mul_of_nonneg_left hle hc0, mul_le_mul_of_nonneg_right hcle habs0,
    mul_le_mul_of_nonneg_left hbound
      (le_trans hc0 hcle)]


open Boolean
open Classical in
/-- **TR17-094 equation (4), in raw form**.  For mean-zero `g` bounded by `M`,

`E_L[(levelLift g)⁴] ≤ [ℓ 1] E_x[g⁴] + [ℓ 1]³ E_{x,y,z}[g(x)g(y)g(z)g(x+y+z)]
   + [ℓ 3]/[k 3]·891 M⁴ [k 2] + [ℓ 2]/[k 2]·(9 (∑ g²)² + 9 [k-1,1] ∑ g⁴)`.

The first two terms are the paper's `A₁` and `A₄`; the third is the degenerate error term
that `A₄`, `A₅` and erratum E65's missing family collapse to; the fourth is `A₂`, `A₃`, `A₆`.
Claim 5.5 turns `(∑ g²)²` into `η²/[ℓ 1]²`, and the `9` is erratum E66's. -/
theorem avg_levelLift_pow_four_bound (hell : 4 ≤ ell) (hlk : ell + 1 ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0)
    {M : ℝ} (hM : ∀ L1, |g L1| ≤ M) :
    Probability.avg (fun L : GrVertex ell V => levelLift 1 ell g L ^ 4)
      ≤ (gauss2 ell 1 : ℝ) * Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 4)
        + (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        + (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
            * (891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ))
        + (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ)
            * (9 * (∑ L : GrVertex 1 V, g L ^ 2) ^ 2
                + 9 * (gauss2 ((Module.finrank F2 V) - 1) 1 : ℝ) * ∑ L : GrVertex 1 V, g L ^ 4) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    have hc : (Fintype.card (GrVertex ell V) : ℝ) = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [hc]
    have := gauss2_pos (k := Module.finrank F2 V) (i := ell) (by omega)
    exact_mod_cast this
  rw [avg_levelLift_pow_four_one hell (by omega) g hzero]
  have h2 := equation4_S2_term (V := V) (ell := ell) hell (by omega) g
  have h3 := equation4_S3_term (V := V) (ell := ell) hell hlk g hzero hM
  have hg4 : (0 : ℝ) ≤ ∑ L1 : GrVertex 1 V, g L1 ^ 4 :=
    Finset.sum_nonneg fun L _ => by positivity
  have hQ4nn : (0 : ℝ)
      ≤ (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) * (∑ L1 : GrVertex 1 V, g L1 ^ 4)
          / (Fintype.card (GrVertex ell V) : ℝ) := by
    apply div_nonneg _ hNpos.le
    exact mul_nonneg (by positivity) hg4
  have hsplit : (((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          * spanFiberSum g 2
        + ((gauss2 ((Module.finrank F2 V) - 3) (ell - 3) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          * spanFiberSum g 3
        - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) * ∑ L1 : GrVertex 1 V, g L1 ^ 4)
        / (Fintype.card (GrVertex ell V) : ℝ)
      = ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
            * spanFiberSum g 2 / (Fintype.card (GrVertex ell V) : ℝ)
        + ((gauss2 ((Module.finrank F2 V) - 3) (ell - 3) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
            * spanFiberSum g 3 / (Fintype.card (GrVertex ell V) : ℝ)
        - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) * (∑ L1 : GrVertex 1 V, g L1 ^ 4)
            / (Fintype.card (GrVertex ell V) : ℝ) := by
    ring
  rw [hsplit]
  linarith [h2, h3, hQ4nn]


open Boolean
open Classical in
/-- **TR17-094 equation (4), in sharp raw form**.  For mean-zero `g` bounded by `M`,

`E_L[(levelLift g)⁴] ≤ [ℓ 1] E_x[g⁴] + [ℓ 1]³ E_{x,y,z}[g(x)g(y)g(z)g(x+y+z)]
   + [ℓ 3]/[k 3]·891 M⁴ [k 2] + [ℓ 2]/[k 2]·(9 (∑ g²)² + 7 ∑ g⁴)`.

The first two terms are the paper's `A₁` and `A₄`; the third is the degenerate error term
that `A₄`, `A₅` and erratum E65's missing family collapse to; the fourth is `A₂`, `A₃`, `A₆`.
Claim 5.5 turns `(∑ g²)²` into `η²/[ℓ 1]²`, and the `9` is erratum E66's. -/
theorem avg_levelLift_pow_four_bound_sharp (hell : 4 ≤ ell) (hlk : ell + 1 ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ L1 : GrVertex 1 V, g L1 = 0)
    {M : ℝ} (hM : ∀ L1, |g L1| ≤ M) :
    Probability.avg (fun L : GrVertex ell V => levelLift 1 ell g L ^ 4)
      ≤ (gauss2 ell 1 : ℝ) * Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 4)
        + (gauss2 ell 1 : ℝ) ^ 3 * Probability.avg (fun t : V × V × V => pointFun g t.1 * pointFun g t.2.1 * pointFun g t.2.2 * pointFun g (t.1 + t.2.1 + t.2.2))
        + (gauss2 ell 3 : ℝ) / (gauss2 (Module.finrank F2 V) 3 : ℝ)
            * (891 * M ^ 4 * (gauss2 (Module.finrank F2 V) 2 : ℝ))
        + (gauss2 ell 2 : ℝ) / (gauss2 (Module.finrank F2 V) 2 : ℝ)
            * (9 * (∑ L : GrVertex 1 V, g L ^ 2) ^ 2
                + 7 * ∑ L : GrVertex 1 V, g L ^ 4) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    have hc : (Fintype.card (GrVertex ell V) : ℝ) = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [hc]
    have := gauss2_pos (k := Module.finrank F2 V) (i := ell) (by omega)
    exact_mod_cast this
  rw [avg_levelLift_pow_four_one hell (by omega) g hzero]
  have h2 := equation4_S2_term_sharp (V := V) (ell := ell) hell (by omega) g hzero
  have h3 := equation4_S3_term (V := V) (ell := ell) hell hlk g hzero hM
  have hg4 : (0 : ℝ) ≤ ∑ L1 : GrVertex 1 V, g L1 ^ 4 :=
    Finset.sum_nonneg fun L _ => by positivity
  have hQ4nn : (0 : ℝ)
      ≤ (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) * (∑ L1 : GrVertex 1 V, g L1 ^ 4)
          / (Fintype.card (GrVertex ell V) : ℝ) := by
    apply div_nonneg _ hNpos.le
    exact mul_nonneg (by positivity) hg4
  have hsplit : (((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          * spanFiberSum g 2
        + ((gauss2 ((Module.finrank F2 V) - 3) (ell - 3) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
          * spanFiberSum g 3
        - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) * ∑ L1 : GrVertex 1 V, g L1 ^ 4)
        / (Fintype.card (GrVertex ell V) : ℝ)
      = ((gauss2 ((Module.finrank F2 V) - 2) (ell - 2) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
            * spanFiberSum g 2 / (Fintype.card (GrVertex ell V) : ℝ)
        + ((gauss2 ((Module.finrank F2 V) - 3) (ell - 3) : ℝ) - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ))
            * spanFiberSum g 3 / (Fintype.card (GrVertex ell V) : ℝ)
        - (gauss2 ((Module.finrank F2 V) - 4) (ell - 4) : ℝ) * (∑ L1 : GrVertex 1 V, g L1 ^ 4)
            / (Fintype.card (GrVertex ell V) : ℝ) := by
    ring
  rw [hsplit]
  linarith [h2, h3, hQ4nn]


open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The witness for `Grassmann/NonExpanding/ERRATA.md` E65.**  For three independent lines the quadruple
`(x, x, y, z)` has three distinct entries and spans a `3`-space, so it matches none of
equation (4)'s six patterns: `A₁`, `A₂` and `A₆` have at most two distinct entries, `A₃`'s
three lines are coplanar, and `A₄`, `A₅` have four distinct entries. -/
theorem quadLevel_missing_pattern {x y z : GrVertex 1 V}
    (hindep : Module.finrank F2
      (((x : Submodule F2 V) ⊔ (y : Submodule F2 V)) ⊔ (z : Submodule F2 V)
        : Submodule F2 V) = 3) :
    Module.finrank F2 (quadLevelSpan ((x, x, y, z) : QuadLevel 1 V)) = 3
      ∧ ({x, x, y, z} : Finset (GrVertex 1 V)).card = 3 := by
  classical
  have hspan : quadLevelSpan ((x, x, y, z) : QuadLevel 1 V)
      = ((x : Submodule F2 V) ⊔ (y : Submodule F2 V)) ⊔ (z : Submodule F2 V) := by
    rw [quadLevelSpan]
    show ((x : Submodule F2 V) ⊔ (x : Submodule F2 V))
        ⊔ ((y : Submodule F2 V) ⊔ (z : Submodule F2 V))
      = ((x : Submodule F2 V) ⊔ (y : Submodule F2 V)) ⊔ (z : Submodule F2 V)
    rw [sup_idem, sup_assoc]
  refine ⟨by rw [hspan]; exact hindep, ?_⟩
  -- The three lines are pairwise distinct, since any coincidence drops the span to `≤ 2`.
  have hdrop : ∀ {a b c : GrVertex 1 V}, a = b →
      Module.finrank F2 (((a : Submodule F2 V) ⊔ (b : Submodule F2 V))
        ⊔ (c : Submodule F2 V) : Submodule F2 V) ≤ 2 := by
    intro a b c hab
    subst hab
    have hsup : ((a : Submodule F2 V) ⊔ (a : Submodule F2 V)) ⊔ (c : Submodule F2 V)
        = (a : Submodule F2 V) ⊔ (c : Submodule F2 V) := by rw [sup_idem]
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (a : Submodule F2 V) (c : Submodule F2 V)
    rw [a.2, c.2] at h
    rw [hsup]
    omega
  have hxy : x ≠ y := by
    intro h
    have := hdrop (a := x) (b := y) (c := z) h
    omega
  have hxz : x ≠ z := by
    intro h
    subst h
    have hsup : ((x : Submodule F2 V) ⊔ (y : Submodule F2 V)) ⊔ (x : Submodule F2 V)
        = (x : Submodule F2 V) ⊔ (y : Submodule F2 V) := by
      rw [sup_right_comm, sup_idem]
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (x : Submodule F2 V) (y : Submodule F2 V)
    rw [x.2, y.2] at h
    rw [hsup] at hindep
    omega
  have hyz : y ≠ z := by
    intro h
    subst h
    have hsup : ((x : Submodule F2 V) ⊔ (y : Submodule F2 V)) ⊔ (y : Submodule F2 V)
        = (x : Submodule F2 V) ⊔ (y : Submodule F2 V) := by
      rw [sup_assoc, sup_idem]
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (x : Submodule F2 V) (y : Submodule F2 V)
    rw [x.2, y.2] at h
    rw [hsup] at hindep
    omega
  rw [show ({x, x, y, z} : Finset (GrVertex 1 V)) = {x, y, z} from by simp]
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]

omit [DecidableEq V] in
/-- **A zoom-in bound at level `r-1` propagates to every lower dimension.**  By Claim 2.7 the
zoom-in on a `d`-space is an average of the zoom-ins on the `(r-1)`-spaces above it. -/
theorem abs_zoomIn_le_of_pred {r d : ℕ} (hr : 1 ≤ r) (hdr : d < r)
    (g : GrVertex r V → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hzoom : ∀ Lr1 : GrVertex (r - 1) V, |zoomIn r (Lr1 : Submodule F2 V) g| ≤ eps)
    (A : GrVertex d V) : |zoomIn r (A : Submodule F2 V) g| ≤ eps := by
  classical
  rcases Nat.lt_or_ge d (r - 1) with hlt | hge
  · have h27 := claim27 (V := V) (ell := r) (r - 1) (A : Submodule F2 V) g
      (by rw [A.2]; omega) (by omega)
    rw [← h27]
    exact abs_avgOn_le heps fun R' => hzoom R'
  · obtain rfl : d = r - 1 := by omega
    exact hzoom A

/-- The `ℕ` bound behind Lemma 5.1: `[ℓ r]·r·2^{2ℓ²+2ℓ}·2^{2r+2} ≤ 2^{3ℓ²+5ℓ+2}`. -/
theorem lemma51_count {ell r : ℕ} (hrl : r ≤ ell) :
    gauss2 ell r * r * 2 ^ (2 * ell * ell + 2 * ell) * 2 ^ (2 * r + 2)
      ≤ 2 ^ (3 * ell * ell + 5 * ell + 2) := by
  have h1 : gauss2 ell r ≤ 2 ^ (ell * ell) := by
    refine le_trans (gauss2_le_two_pow ell r) (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : r ≤ 2 ^ ell := le_trans hrl (Nat.le_of_lt Nat.lt_two_pow_self)
  have h3 : (2 : ℕ) ^ (2 * r + 2) ≤ 2 ^ (2 * ell + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc gauss2 ell r * r * 2 ^ (2 * ell * ell + 2 * ell) * 2 ^ (2 * r + 2)
      ≤ 2 ^ (ell * ell) * 2 ^ ell * 2 ^ (2 * ell * ell + 2 * ell) * 2 ^ (2 * ell + 2) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) h3
    _ = 2 ^ (3 * ell * ell + 5 * ell + 2) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring

omit [DecidableEq V] in
/-- **TR17-094 Lemma 5.1**.  For `G_r[L] = ∑_{L_r ⊆ L} g_r(L_r)` whose zoom-ins on
`(r-1)`-spaces are all at most `ε` in absolute value,

`|‖G_r‖₂² - [ℓ r] E_{L_r}[g_r²(L_r)]| ≤ 2^{3ℓ²+5ℓ+2}(M ε + 2^{-k} M²)`, where `|g_r| ≤ M`.

**Comparison with the printed estimate.** The paper's error is
`O(r 2^{3rℓ} ε²) + O(2^{4rℓ-k} ‖g_r‖_∞²)`.
The direct lift calculation here gives the asymmetric form `M ε` rather than `ε²`:
`sum_mul_levelLift`
peels one lift, so one factor of the cross term is a raw `g_r(L_r)` rather than a second
zoom-in.  The paper's `ε²` needs the symmetric grouping of the pairs `(L_r, L_r')` by
`L_r ∩ L_r'`.  The constant is likewise `2^{3ℓ²+5ℓ+2}` rather than `2^{4rℓ}`.
Claim 6.2, where the lemma is used, has ample room for both changes: it applies the lemma with
`ε = 2^{10ℓ⁴-k}` and `M = 2^{ℓ³}` and needs an error of at most `2^{13ℓ⁴-k/2}`, with
`k ≥ 27ℓ⁴`. -/
theorem lemma51 {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ ell)
    (hlk : ell ≤ Module.finrank F2 V) (eps M : ℝ) (heps : 0 ≤ eps)
    (g : GrVertex r V → ℝ) (hM : ∀ Lr, |g Lr| ≤ M)
    (hzoom : ∀ Lr1 : GrVertex (r - 1) V, |zoomIn r (Lr1 : Submodule F2 V) g| ≤ eps) :
    |grNormSq (levelLift r ell g)
        - (gauss2 ell r : ℝ) * Probability.avg (fun Lr : GrVertex r V => g Lr ^ 2)|
      ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
          * (M * eps + M ^ 2 / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  have hrk : r ≤ Module.finrank F2 V := by omega
  have hnr : Nonempty (GrVertex r V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos hrk
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM hnr.some)
  -- The three cardinalities.
  have hNl : Fintype.card (GrVertex ell V) = gauss2 (Module.finrank F2 V) ell := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hNr : Fintype.card (GrVertex r V) = gauss2 (Module.finrank F2 V) r := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hD : ∀ Lr : GrVertex r V, (grSlice ell (Lr : Submodule F2 V) ⊤).card
      = gauss2 (Module.finrank F2 V - r) (ell - r) := by
    intro Lr
    rw [card_grSlice_top ell _ (by rw [Lr.2]; omega), Lr.2]
  have hNlpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    rw [hNl]
    exact_mod_cast gauss2_pos hlk
  have hNrpos : (0 : ℝ) < (Fintype.card (GrVertex r V) : ℝ) := by
    rw [hNr]
    exact_mod_cast gauss2_pos hrk
  have hDpos : (0 : ℝ) < (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ) := by
    exact_mod_cast gauss2_pos (by omega)
  have hDne : ∀ Lr : GrVertex r V, (grSlice ell (Lr : Submodule F2 V) ⊤).card ≠ 0 := by
    intro Lr
    rw [hD Lr]
    have h := gauss2_pos (k := Module.finrank F2 V - r) (i := ell - r) (by omega)
    omega
  -- Peel one lift: `∑_L G² = ∑_{L_r} g(L_r) · ∑_{L ⊇ L_r} G[L]`.
  have hpeel : ∑ L : GrVertex ell V, levelLift r ell g L * levelLift r ell g L
      = ∑ Lr : GrVertex r V, g Lr
          * ((gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
              * zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g)) := by
    rw [sum_mul_levelLift r (levelLift r ell g) g]
    refine Finset.sum_congr rfl fun Lr _ => ?_
    congr 1
    rw [zoomIn, zoomAvg, Probability.avgOn, dite_eq_right (hDne Lr), hD Lr]
    field_simp
  -- The zoom-in on `L_r` itself is `g(L_r)` plus the `d < r` groups.
  have hErr : ∀ Lr : GrVertex r V,
      |zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g) - g Lr|
        ≤ (r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (eps + (2 : ℝ) ^ (r + r + 2)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M)) := by
    intro Lr
    have hid := zoomIn_levelLift_sub (V := V) (ell := ell) (i := r) (j := r)
      le_rfl hrl hlk g Lr
    rw [subVertices_self, Finset.sum_singleton] at hid
    have hcpos : (0 : ℝ) < ((grSlice ell (Lr : Submodule F2 V) ⊤).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hDne Lr))
    rw [hid, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hd : ∀ d ∈ Finset.range r,
        |(grWeight (Module.finrank F2 V) ell r r d : ℝ)
          * ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex r V =>
              Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Lr : Submodule F2 V)
                : Submodule F2 V) = d), g Lj|
          ≤ (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
              * ((grSlice ell (Lr : Submodule F2 V) ⊤).card : ℝ)
              * (eps + (2 : ℝ) ^ (r + r + 2)
                  / (2 : ℝ) ^ (Module.finrank F2 V) * M) := by
      intro d hdm
      rw [Finset.mem_range] at hdm
      rw [abs_mul, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ (grWeight (Module.finrank F2 V) ell r r d : ℝ))]
      exact abs_grWeight_group_le (V := V) (ell := ell) (i := r) (j := r) (d := d)
        hdm le_rfl hrl hlk Lr g hM0 hM heps
        (fun A => abs_zoomIn_le_of_pred (V := V) hr hdm g heps hzoom A)
    refine le_trans (Finset.sum_le_sum hd) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf
    rfl
  -- The exact identity for the difference.
  have hidn : (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
      * (Fintype.card (GrVertex r V) : ℝ)
      = (gauss2 ell r : ℝ) * (Fintype.card (GrVertex ell V) : ℝ) := by
    rw [hNl, hNr]
    have h : ((gauss2 (Module.finrank F2 V) ell * gauss2 ell r : ℕ) : ℝ)
        = ((gauss2 (Module.finrank F2 V) r
            * gauss2 (Module.finrank F2 V - r) (ell - r) : ℕ) : ℝ) := by
      exact_mod_cast gauss2_subset_subset (Module.finrank F2 V) ell r hrl
    push_cast at h
    linear_combination -h
  have hA : ∑ L : GrVertex ell V, levelLift r ell g L * levelLift r ell g L
      = (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
        * ((∑ Lr : GrVertex r V, g Lr
            * (zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g) - g Lr))
          + ∑ Lr : GrVertex r V, g Lr ^ 2) := by
    rw [hpeel, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Lr _ => by ring
  have hdiff : grNormSq (levelLift r ell g)
      - (gauss2 ell r : ℝ) * Probability.avg (fun Lr : GrVertex r V => g Lr ^ 2)
      = (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
        * (∑ Lr : GrVertex r V, g Lr
            * (zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g) - g Lr))
        / (Fintype.card (GrVertex ell V) : ℝ) := by
    rw [grNormSq, grInner, Probability.avg, Probability.avg, hA]
    field_simp
    linear_combination (∑ Lr : GrVertex r V, g Lr ^ 2) * hidn
  -- Bound the cross term.
  have hS : |∑ Lr : GrVertex r V, g Lr
        * (zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g) - g Lr)|
      ≤ (Fintype.card (GrVertex r V) : ℝ)
        * (M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (eps + (2 : ℝ) ^ (r + r + 2)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M)))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ Lr : GrVertex r V,
        |g Lr * (zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g) - g Lr)|
        ≤ M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (eps + (2 : ℝ) ^ (r + r + 2)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M))) := by
      intro Lr
      rw [abs_mul]
      exact mul_le_mul (hM Lr) (hErr Lr) (abs_nonneg _) hM0
    refine le_trans (Finset.sum_le_sum fun Lr _ => hterm Lr) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hdiff, abs_div, abs_of_pos hNlpos, abs_mul, abs_of_pos hDpos,
    div_le_iff₀ hNlpos]
  have hBnn : (0 : ℝ) ≤ M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
      * (eps + (2 : ℝ) ^ (r + r + 2)
          / (2 : ℝ) ^ (Module.finrank F2 V) * M))) := by positivity
  have hstep : (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
        * |∑ Lr : GrVertex r V, g Lr
            * (zoomIn ell (Lr : Submodule F2 V) (levelLift r ell g) - g Lr)|
      ≤ (gauss2 ell r : ℝ) * (Fintype.card (GrVertex ell V) : ℝ)
        * (M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (eps + (2 : ℝ) ^ (r + r + 2)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M)))) := by
    calc (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ) * |_|
        ≤ (gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
            * ((Fintype.card (GrVertex r V) : ℝ)
              * (M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
                  * (eps + (2 : ℝ) ^ (r + r + 2)
                      / (2 : ℝ) ^ (Module.finrank F2 V) * M))))) :=
          mul_le_mul_of_nonneg_left hS (le_of_lt hDpos)
      _ = ((gauss2 (Module.finrank F2 V - r) (ell - r) : ℝ)
            * (Fintype.card (GrVertex r V) : ℝ))
          * (M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
              * (eps + (2 : ℝ) ^ (r + r + 2)
                  / (2 : ℝ) ^ (Module.finrank F2 V) * M)))) := by ring
      _ = _ := by rw [hidn]
  refine le_trans hstep ?_
  have hcnt : ((gauss2 ell r : ℕ) : ℝ) * (r : ℝ) * (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
      * (2 : ℝ) ^ (r + r + 2) ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2) := by
    have h := lemma51_count (ell := ell) (r := r) hrl
    have hc : ((gauss2 ell r * r * 2 ^ (2 * ell * ell + 2 * ell)
        * 2 ^ (2 * r + 2) : ℕ) : ℝ)
        ≤ ((2 ^ (3 * ell * ell + 5 * ell + 2) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    rw [show r + r + 2 = 2 * r + 2 from by omega]
    linarith
  have hcnt' : ((gauss2 ell r : ℕ) : ℝ) * (r : ℝ) * (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
      ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + r + 2) := one_le_pow₀ (by norm_num)
    nlinarith [hcnt, mul_nonneg (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg (gauss2 ell r) : (0:ℝ) ≤ _) (Nat.cast_nonneg r : (0:ℝ) ≤ _))
      (le_of_lt (pow_pos (show (0:ℝ) < 2 by norm_num) (2 * ell * ell + 2 * ell))))
      (le_of_lt (pow_pos (show (0:ℝ) < 2 by norm_num) (r + r + 2)))]
  have hepsterm : ((gauss2 ell r : ℕ) : ℝ) * ((r : ℝ)
        * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell) * (M * eps)))
      ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2) * (M * eps) := by
    have hme : (0 : ℝ) ≤ M * eps := mul_nonneg hM0 heps
    nlinarith [mul_le_mul_of_nonneg_right hcnt' hme]
  have hMterm : ((gauss2 ell r : ℕ) : ℝ) * ((r : ℝ)
        * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
          * ((2 : ℝ) ^ (r + r + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M * M)))
      ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
        * (M ^ 2 / (2 : ℝ) ^ (Module.finrank F2 V)) := by
    have hq : (0 : ℝ) ≤ M ^ 2 / (2 : ℝ) ^ (Module.finrank F2 V) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcnt hq
    have heq : ((gauss2 ell r : ℕ) : ℝ) * ((r : ℝ)
          * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * ((2 : ℝ) ^ (r + r + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M * M)))
        = ((gauss2 ell r : ℕ) : ℝ) * (r : ℝ) * (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (2 : ℝ) ^ (r + r + 2)
            * (M ^ 2 / (2 : ℝ) ^ (Module.finrank F2 V)) := by
      field_simp
    rw [heq]
    exact hmul
  have hsum : ((gauss2 ell r : ℕ) : ℝ) * (M * ((r : ℝ)
        * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
          * (eps + (2 : ℝ) ^ (r + r + 2)
              / (2 : ℝ) ^ (Module.finrank F2 V) * M))))
      ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
        * (M * eps + M ^ 2 / (2 : ℝ) ^ (Module.finrank F2 V)) := by
    have hexpand : ((gauss2 ell r : ℕ) : ℝ) * (M * ((r : ℝ)
          * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (eps + (2 : ℝ) ^ (r + r + 2)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M))))
        = ((gauss2 ell r : ℕ) : ℝ) * ((r : ℝ)
              * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell) * (M * eps)))
          + ((gauss2 ell r : ℕ) : ℝ) * ((r : ℝ)
              * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
                * ((2 : ℝ) ^ (r + r + 2)
                    / (2 : ℝ) ^ (Module.finrank F2 V) * M * M))) := by ring
    rw [hexpand, mul_add]
    exact add_le_add hepsterm hMterm
  calc ((gauss2 ell r : ℕ) : ℝ) * (Fintype.card (GrVertex ell V) : ℝ)
        * (M * ((r : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (eps + (2 : ℝ) ^ (r + r + 2)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M))))
      = (((gauss2 ell r : ℕ) : ℝ) * (M * ((r : ℝ)
            * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
              * (eps + (2 : ℝ) ^ (r + r + 2)
                  / (2 : ℝ) ^ (Module.finrank F2 V) * M)))))
          * (Fintype.card (GrVertex ell V) : ℝ) := by ring
    _ ≤ ((2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
          * (M * eps + M ^ 2 / (2 : ℝ) ^ (Module.finrank F2 V)))
        * (Fintype.card (GrVertex ell V) : ℝ) :=
      mul_le_mul_of_nonneg_right hsum (le_of_lt hNlpos)

/-! ## Claims 5.2–5.5 -/

omit [DecidableEq V] in
/-- **TR17-094 Claim 5.2**.  `E_L[F_{=1}[L]²] = W^{=1}[F] = η`. -/
theorem claim52 {Fc : ℕ → GrVertex ell V → ℝ} :
    Probability.avg (fun L => Fc 1 L ^ 2) = levelWeight Fc 1 := by
  unfold levelWeight grNormSq grInner
  exact congrArg _ (funext fun L => sq (Fc 1 L))

/-! ### Lemma 5.3

The paper's proof in four steps, each isolated below:

1. Parseval bounds `W^{=0} + W^{=1}` by `‖F‖₂²`, which for Boolean `F` is `δ`; so
   `δ² + η ≤ δ` (`levelWeight_zero_add_one_le`).
2. Polarization plus `W^{=1} = ⟨F, F_{=1}⟩` gives `E[(F - F_{=1})²] = δ - η`
   (`avg_sub_levelOne_sq`).
3. Markov on that: `Pr[(F - F_{=1})² ≥ 1 - η/(2δ)] ≤ δ - η/2` (`markov_bound_arith`).
4. On `{F = 1}` minus the Markov-bad event, `(1 - F_{=1})² < 1 - 2·η/(4δ)`, which forces
   `F_{=1} ≥ η/(4δ)` (`le_of_sq_sub_lt`).  That set has density `≥ δ - (δ - η/2) = η/2`.

Step 4 replaces the paper's `√(1-x) ≤ 1 - x/2` by the equivalent polynomial inequality
`1 - 2g + g² < 1 - 2u ⟹ u < g - g²/2 ≤ g`, which needs no square root at all. -/

omit [DecidableEq V] in
/-- Parseval's first two terms: `W^{=0} + W^{=1} ≤ ‖F‖₂²`. -/
theorem levelWeight_zero_add_one_le (hell : 1 ≤ ell)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    levelWeight Fc 0 + levelWeight Fc 1 ≤ grNormSq F := by
  classical
  rw [← sum_levelWeight F Fc hFc]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (ell + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => levelWeight_nonneg Fc i)
  rwa [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at h

omit [DecidableEq V] in
/-- **Proof of TR17-094 Lemma 5.3, step 2.**  `E_L[(F[L] - F_{=1}[L])²] = δ - η` for Boolean `F`.

Polarization gives `‖F‖₂² - 2⟨F, F_{=1}⟩ + ‖F_{=1}‖₂²`; the middle term is `2η` by
`levelWeight_eq_inner`, the outer ones are `δ` and `η`. -/
theorem avg_sub_levelOne_sq (hell : 1 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc 1 = eta) :
    Probability.avg (fun L => (F L - Fc 1 L) ^ 2) = delta - eta := by
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hdelta]
  have hinner : ⟪F, Fc 1⟫ = eta := by rw [← levelWeight_eq_inner hFc hell, heta]
  have hself : grNormSq (Fc 1) = eta := by rw [← heta]; rfl
  have hrw : Probability.avg (fun L => (F L - Fc 1 L) ^ 2)
      = grNormSq (fun L => F L - Fc 1 L) := by
    unfold grNormSq grInner
    exact congrArg _ (funext fun L => by ring)
  rw [hrw, grNormSq_sub, hnorm, hinner, hself]
  ring

/-- The Markov step of Lemma 5.3 as pure arithmetic: `b·c ≤ δ - η` with `c = 1 - η/(2δ)`
forces `b ≤ δ - η/2`, because `(δ - η/2)·c - (δ - η) = η²/(4δ) ≥ 0`. -/
theorem markov_bound_arith {delta eta c b : ℝ} (hdpos : 0 < delta)
    (hc : c = 1 - eta / (2 * delta)) (hcpos : 0 < c) (h : b * c ≤ delta - eta) :
    b ≤ delta - eta / 2 := by
  have hgap : (delta - eta / 2) * c - (delta - eta) = eta ^ 2 / (4 * delta) := by
    rw [hc]
    field_simp
    ring
  have hnn : (0 : ℝ) ≤ eta ^ 2 / (4 * delta) := by positivity
  have hkey : delta - eta ≤ (delta - eta / 2) * c := by linarith
  exact le_of_mul_le_mul_right (le_trans h hkey) hcpos

/-- Step 4's polynomial substitute for `√(1-x) ≤ 1 - x/2`:
`(1 - g)² < 1 - 2u` gives `2u < 2g - g² ≤ 2g`. -/
theorem le_of_sq_sub_lt {u g : ℝ} (h : (1 - g) ^ 2 < 1 - 2 * u) : u ≤ g := by
  nlinarith [sq_nonneg g]

/-- `η < 2δ`, so the Markov threshold `1 - η/(2δ)` is positive.  From `δ² + η ≤ δ`. -/
theorem levelOne_lt_two_mul {delta eta : ℝ} (hdpos : 0 < delta)
    (hle : delta ^ 2 + eta ≤ delta) : eta / (2 * delta) < 1 := by
  rw [div_lt_one (by linarith)]
  nlinarith [sq_nonneg delta]

omit [DecidableEq V] in
/-- **TR17-094 Lemma 5.3**.  `Pr_L[F_{=1}[L] ≥ η/(4δ)] ≥ η/2`. -/
theorem lemma53 (hell : 1 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc 1 = eta)
    (hdpos : 0 < delta) :
    eta / 2 ≤ grDensity
      (Finset.univ.filter (fun L : GrVertex ell V => eta / (4 * delta) ≤ Fc 1 L)) := by
  classical
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hdelta]
  -- 1.  Parseval: `δ² + η ≤ δ`.
  have hle : delta ^ 2 + eta ≤ delta := by
    have h := levelWeight_zero_add_one_le hell hFc
    rw [levelWeight_zero hFc, hdelta, heta, hnorm] at h
    exact h
  -- 2.  `E[(F - F_{=1})²] = δ - η`.
  have hvar := avg_sub_levelOne_sq hell hbool hFc hdelta heta
  -- 3.  Markov at the threshold `c = 1 - η/(2δ)`.
  set c : ℝ := 1 - eta / (2 * delta) with hc
  have hcpos : 0 < c := by
    have := levelOne_lt_two_mul hdpos hle
    rw [hc]; linarith
  set B := Finset.univ.filter (fun L : GrVertex ell V => c ≤ (F L - Fc 1 L) ^ 2) with hB
  have hmark : grDensity B * c ≤ delta - eta := by
    rw [← hvar]
    exact grDensity_mul_le_avg (fun L => sq_nonneg _)
      (fun L hL => (Finset.mem_filter.mp hL).2)
  have hBle : grDensity B ≤ delta - eta / 2 := markov_bound_arith hdpos hc hcpos hmark
  -- 4.  On `{F = 1} \ B` the level-one part is at least `η/(4δ)`.
  set A := Finset.univ.filter (fun L : GrVertex ell V => F L = 1) with hA
  have hAd : grDensity A = delta := by rw [hA, ← grMu_eq_grDensity_of_bool hbool, hdelta]
  have hc2u : c = 1 - 2 * (eta / (4 * delta)) := by
    rw [hc]
    field_simp
    ring
  have hsub : A \ B ⊆
      Finset.univ.filter (fun L : GrVertex ell V => eta / (4 * delta) ≤ Fc 1 L) := by
    intro L hL
    rw [Finset.mem_sdiff] at hL
    have hF1 : F L = 1 := (Finset.mem_filter.mp hL.1).2
    have hnb : (F L - Fc 1 L) ^ 2 < c := by
      by_contra hcon
      exact hL.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hcon⟩)
    rw [hF1, hc2u] at hnb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_sq_sub_lt hnb⟩
  calc eta / 2 = delta - (delta - eta / 2) := by ring
    _ ≤ grDensity A - grDensity B := by rw [hAd]; linarith
    _ ≤ grDensity (A \ B) := grDensity_sdiff_ge A B
    _ ≤ _ := grDensity_mono hsub

omit [DecidableEq V] in
/-- **TR17-094 Claim 5.4**.  `E_L[F_{=1}[L]⁴] ≥ η⁵/(512 δ⁴)`. -/
theorem claim54 (hell : 1 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc 1 = eta)
    (hdpos : 0 < delta) (hepos : 0 < eta) :
    eta ^ 5 / (512 * delta ^ 4) ≤ Probability.avg (fun L => Fc 1 L ^ 4) := by
  classical
  set S := Finset.univ.filter (fun L : GrVertex ell V => eta / (4 * delta) ≤ Fc 1 L) with hS
  have hprob : eta / 2 ≤ grDensity S := lemma53 hell hbool hFc hdelta heta hdpos
  have ht0 : (0 : ℝ) ≤ eta / (4 * delta) := by positivity
  have hmarkov : grDensity S * (eta / (4 * delta)) ^ 4 ≤ Probability.avg (fun L => Fc 1 L ^ 4) := by
    refine grDensity_mul_le_avg (fun L => by positivity) ?_
    intro L hL
    have hLmem : eta / (4 * delta) ≤ Fc 1 L := by
      simpa [hS] using hL
    exact pow_le_pow_left₀ ht0 hLmem 4
  have hpow : (eta / 2) * (eta / (4 * delta)) ^ 4 = eta ^ 5 / (512 * delta ^ 4) := by
    field_simp
    ring
  have hmono : (eta / 2) * (eta / (4 * delta)) ^ 4
      ≤ grDensity S * (eta / (4 * delta)) ^ 4 := by
    have : (0 : ℝ) ≤ (eta / (4 * delta)) ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_right hprob this
  linarith [hpow ▸ hmono, hmarkov]

/-! ### The Markov core, shared with Lemma 6.3

Lemma 6.3 runs the *same* four steps against `F_{≈r}` in place of `F_{=1}`, with
`E[(F - F_{≈r})²] ≤ δ - (3/4)η` replacing the exact `δ - η`.  The steps are therefore
factored out here, parameterized by the constant `c` in that bound. -/

omit [DecidableEq V] in
/-- Parseval's level-`0` and level-`r` terms: `W^{=0} + W^{=r} ≤ ‖F‖₂²`. -/
theorem levelWeight_zero_add_le {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ ell)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    levelWeight Fc 0 + levelWeight Fc r ≤ grNormSq F := by
  classical
  rw [← sum_levelWeight F Fc hFc]
  have hsub : ({0, r} : Finset ℕ) ⊆ Finset.range (ell + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => levelWeight_nonneg Fc i)
  rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ r)] at h

omit [DecidableEq V] in
/-- **Step 2 of the proof of TR17-094 Lemma 5.3** at a general level:
`E_L[(F[L] - F_{=r}[L])²] = δ - η`. -/
theorem avg_sub_levelComp_sq {r : ℕ} (hrl : r ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc r = eta) :
    Probability.avg (fun L => (F L - Fc r L) ^ 2) = delta - eta := by
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hdelta]
  have hinner : ⟪F, Fc r⟫ = eta := by rw [← levelWeight_eq_inner hFc hrl, heta]
  have hself : grNormSq (Fc r) = eta := by rw [← heta]; rfl
  have hrw : Probability.avg (fun L => (F L - Fc r L) ^ 2)
      = grNormSq (fun L => F L - Fc r L) := by
    unfold grNormSq grInner
    exact congrArg _ (funext fun L => by ring)
  rw [hrw, grNormSq_sub, hnorm, hinner, hself]
  ring

/-- The Markov step at a general constant: `b·θ ≤ δ - c·η` with `θ = 1 - η/(2δ)` and
`c ≥ 1/2` forces `b ≤ δ - (c - 1/2)·η`, the gap being `(c - 1/2)·η²/(2δ) ≥ 0`. -/
theorem markov_bound_arith' {delta eta cc theta b : ℝ} (hdpos : 0 < delta)
    (hcc : 1 / 2 ≤ cc) (hth : theta = 1 - eta / (2 * delta)) (hthpos : 0 < theta)
    (h : b * theta ≤ delta - cc * eta) :
    b ≤ delta - (cc - 1 / 2) * eta := by
  have hgap : (delta - (cc - 1 / 2) * eta) * theta - (delta - cc * eta)
      = (cc - 1 / 2) * eta ^ 2 / (2 * delta) := by
    rw [hth]
    field_simp
    ring
  have hnn : (0 : ℝ) ≤ (cc - 1 / 2) * eta ^ 2 / (2 * delta) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have hkey : delta - cc * eta ≤ (delta - (cc - 1 / 2) * eta) * theta := by linarith
  exact le_of_mul_le_mul_right (le_trans h hkey) hthpos

omit [DecidableEq V] in
/-- **The core of Lemmas 5.3 and 6.3.**  For Boolean `F` with `μ(F) = δ`, Parseval's
`δ² + η ≤ δ`, and any `G` with `E_L[(F - G)²] ≤ δ - c·η` where `c ≥ 1/2`,

`Pr_L[G[L] ≥ η/(4δ)] ≥ (c - 1/2)·η`.

Lemma 5.3 is `c = 1` (the hypothesis is then an equality) and Lemma 6.3 is `c = 3/4`. -/
theorem markov_boolean_core
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    (G : GrVertex ell V → ℝ)
    {delta eta cc : ℝ} (hdelta : grMu F = delta) (hdpos : 0 < delta)
    (hpar : delta ^ 2 + eta ≤ delta) (hcc : 1 / 2 ≤ cc)
    (hvar : Probability.avg (fun L => (F L - G L) ^ 2) ≤ delta - cc * eta) :
    (cc - 1 / 2) * eta ≤ grDensity
      (Finset.univ.filter (fun L : GrVertex ell V => eta / (4 * delta) ≤ G L)) := by
  classical
  set c : ℝ := 1 - eta / (2 * delta) with hc
  have hcpos : 0 < c := by
    have := levelOne_lt_two_mul hdpos hpar
    rw [hc]; linarith
  set B := Finset.univ.filter (fun L : GrVertex ell V => c ≤ (F L - G L) ^ 2) with hB
  have hmark : grDensity B * c ≤ delta - cc * eta :=
    le_trans (grDensity_mul_le_avg (fun L => sq_nonneg _)
      (fun L hL => (Finset.mem_filter.mp hL).2)) hvar
  have hBle : grDensity B ≤ delta - (cc - 1 / 2) * eta :=
    markov_bound_arith' hdpos hcc hc hcpos hmark
  set A := Finset.univ.filter (fun L : GrVertex ell V => F L = 1) with hA
  have hAd : grDensity A = delta := by rw [hA, ← grMu_eq_grDensity_of_bool hbool, hdelta]
  have hc2u : c = 1 - 2 * (eta / (4 * delta)) := by
    rw [hc]
    field_simp
    ring
  have hsub : A \ B ⊆
      Finset.univ.filter (fun L : GrVertex ell V => eta / (4 * delta) ≤ G L) := by
    intro L hL
    rw [Finset.mem_sdiff] at hL
    have hF1 : F L = 1 := (Finset.mem_filter.mp hL.1).2
    have hnb : (F L - G L) ^ 2 < c := by
      by_contra hcon
      exact hL.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hcon⟩)
    rw [hF1, hc2u] at hnb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_sq_sub_lt hnb⟩
  calc (cc - 1 / 2) * eta = delta - (delta - (cc - 1 / 2) * eta) := by ring
    _ ≤ grDensity A - grDensity B := by rw [hAd]; linarith
    _ ≤ grDensity (A \ B) := grDensity_sdiff_ge A B
    _ ≤ _ := grDensity_mono hsub

/-! ### Claim 5.5

At level `1` Lemma 5.1 is an *exact* identity, with no error term at all.  Write
`s = [k-1, ℓ-1]` for the number of vertices above a line, `t = [k-2, ℓ-2]` for the number
above a plane, `N` and `N₁` for the number of vertices and of lines.  Expanding
`‖∑_{L₁ ⊆ ·} g‖₂²` and collapsing the off-diagonal by `∑ g = 0`
(`sum_grSlice_levelLift_of_sum_eq_zero`) gives

`N·‖G‖₂² = (s - t)·∑_{L₁} g(L₁)²`,

and since `N·[ℓ 1] = s·N₁` (`card_mul_gauss2_one`) this rearranges to

`E_{L₁}[g²] - ‖G‖₂²/[ℓ 1] = (t/s)·E_{L₁}[g²]`.

The error is therefore *exactly* `(t/s)·E[g²]`, and `t/s = (2^{ℓ-1}-1)/(2^{k-1}-1)` is at
most `2^{ℓ+1-k}` (`gauss2_plane_mul_le`).  With `‖f₁‖_∞ ≤ 4` for Boolean `F` this is the
promised `O(2^{4ℓ-k})`. -/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Each line lies below `[k-1, ℓ-1]` vertices and each vertex contains `[ℓ 1]` lines, so
`N · [ℓ 1] = [k-1, ℓ-1] · N₁`. -/
theorem card_mul_gauss2_one (hell : 0 < ell) :
    (Fintype.card (GrVertex ell V) : ℝ) * (gauss2 ell 1 : ℝ)
      = (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
        * (Fintype.card (GrVertex 1 V) : ℝ) := by
  classical
  have hlift : ∀ L : GrVertex ell V,
      levelLift 1 ell (fun _ => (1 : ℝ)) L = (gauss2 ell 1 : ℝ) := fun L => by
    rw [levelLift, Finset.sum_const, card_subVertices, nsmul_eq_mul, mul_one]
  have h := sum_levelLift_one (V := V) (ell := ell) hell (fun _ => (1 : ℝ))
  rw [Finset.sum_congr rfl fun L _ => hlift L, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  exact h

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The exact level-`1` case of Lemma 5.1.**  For mean-zero `g`,
`∑_L (∑_{L₁ ⊆ L} g(L₁))² = ([k-1, ℓ-1] - [k-2, ℓ-2])·∑_{L₁} g(L₁)²`. -/
theorem sum_sq_levelLift_one (hell : 2 ≤ ell) (g : GrVertex 1 V → ℝ)
    (hg : ∑ M : GrVertex 1 V, g M = 0) :
    ∑ L : GrVertex ell V, levelLift 1 ell g L * levelLift 1 ell g L
      = ((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
          - (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ))
        * ∑ L1 : GrVertex 1 V, g L1 ^ 2 := by
  classical
  rw [sum_mul_levelLift (V := V) (ell := ell) 1 (levelLift 1 ell g) g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L1 _ => ?_
  rw [sum_grSlice_levelLift_of_sum_eq_zero hell g hg L1]
  ring

/-- The scalar core of `gauss2_plane_mul_le`: with `A = 2^{a+1}`, `B = 2^{b+1}` and
`2B ≤ A`, one has `2A(B-1) ≤ 4B(A-1)`. -/
theorem plane_line_scalar {A B : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hAB : 2 * B ≤ A) :
    2 * A * (B - 1) ≤ 4 * B * (A - 1) := by
  nlinarith [hA, hB, hAB]

/-- `[k-2, ℓ-2] · 2^k ≤ 2^{ℓ+1} · [k-1, ℓ-1]`, i.e. `t/s ≤ 2^{ℓ+1-k}`.

The incidence recursion `s(2^{ℓ-1} - 1) = (2^{k-1} - 1)t` (`gauss2_mul_pow_sub_one`) turns
this into the scalar inequality `plane_line_scalar`. -/
theorem gauss2_plane_mul_le {k ell : ℕ} (hell : 2 ≤ ell) (hk : ell < k) :
    (gauss2 (k - 2) (ell - 2) : ℝ) * (2 : ℝ) ^ k
      ≤ (2 : ℝ) ^ (ell + 1) * (gauss2 (k - 1) (ell - 1) : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ell = b + 2 := ⟨ell - 2, by omega⟩
  subst ha
  subst hb
  simp only [show a + 2 - 1 = a + 1 from by omega, show a + 2 - 2 = a from by omega,
    show b + 2 - 1 = b + 1 from by omega, show b + 2 - 2 = b from by omega]
  set A : ℝ := (2 : ℝ) ^ (a + 1) with hAdef
  set B : ℝ := (2 : ℝ) ^ (b + 1) with hBdef
  set s : ℝ := (gauss2 (a + 1) (b + 1) : ℝ) with hsdef
  set t : ℝ := (gauss2 a b : ℝ) with htdef
  have hrec : s * (B - 1) = (A - 1) * t := by
    have h := gauss2_mul_pow_sub_one a b
    have h1 : (1 : ℕ) ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
    have h2 : (1 : ℕ) ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have hc : ((gauss2 (a + 1) (b + 1) * (2 ^ (b + 1) - 1) : ℕ) : ℝ)
        = (((2 ^ (a + 1) - 1) * gauss2 a b : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hc
    rw [hAdef, hBdef, hsdef, htdef]
    linarith
  have hA : (2 : ℝ) ≤ A := by
    rw [hAdef]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : (2 : ℝ) ≤ B := by
    rw [hBdef]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hAB : 2 * B ≤ A := by
    rw [hAdef, hBdef, show (2 : ℝ) * 2 ^ (b + 1) = 2 ^ (b + 2) from by rw [pow_succ]; ring]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hApos : (0 : ℝ) < A - 1 := by linarith
  have hpow1 : (2 : ℝ) ^ (a + 2) = 2 * A := by rw [hAdef, pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ (b + 2 + 1) = 4 * B := by
    rw [hBdef, show b + 2 + 1 = (b + 1) + 2 from by omega, pow_succ, pow_succ]; ring
  rw [hpow1, hpow2]
  -- Multiply through by `A - 1 > 0` and substitute the recursion.
  refine le_of_mul_le_mul_right ?_ hApos
  have hleft : t * (2 * A) * (A - 1) = (s * (B - 1)) * (2 * A) := by
    rw [hrec]; ring
  rw [hleft]
  have hscal := plane_line_scalar hA hB hAB
  nlinarith [hs0, hscal]

omit [DecidableEq V] in
/-- **The exact form of Claim 5.5.**  For mean-zero `g` and `ℓ ≥ 2`,
`E_{L₁}[g²] - ‖G‖₂²/[ℓ 1] = (t/s)·E_{L₁}[g²]` with `s = [k-1, ℓ-1]`, `t = [k-2, ℓ-2]`. -/
theorem avg_sq_sub_normSq_div (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hg : ∑ M : GrVertex 1 V, g M = 0) :
    Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2)
        - grNormSq (levelLift 1 ell g) / (gauss2 ell 1 : ℝ)
      = ((gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)
          / (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ))
        * Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set s : ℝ := (gauss2 (k - 1) (ell - 1) : ℝ) with hsdef
  set t : ℝ := (gauss2 (k - 2) (ell - 2) : ℝ) with htdef
  set N : ℝ := (Fintype.card (GrVertex ell V) : ℝ) with hNdef
  set N1 : ℝ := (Fintype.card (GrVertex 1 V) : ℝ) with hN1def
  set c : ℝ := (gauss2 ell 1 : ℝ) with hcdef
  set S : ℝ := ∑ L1 : GrVertex 1 V, g L1 ^ 2 with hSdef
  have hspos : (0 : ℝ) < s := by
    rw [hsdef]; exact_mod_cast gauss2_pos (by omega)
  have hcpos : (0 : ℝ) < c := by
    rw [hcdef]; exact_mod_cast gauss2_pos (by omega)
  have hN1pos : (0 : ℝ) < N1 := by
    rw [hN1def, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact_mod_cast gauss2_pos (by omega)
  have hNpos : (0 : ℝ) < N := by
    rw [hNdef, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact_mod_cast gauss2_pos (by omega)
  have hnorm : grNormSq (levelLift 1 ell g) * N = (s - t) * S := by
    rw [grNormSq, grInner, Probability.avg, div_mul_cancel₀ _ (ne_of_gt hNpos)]
    exact sum_sq_levelLift_one hell g hg
  have havg : Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) = S / N1 := rfl
  have hcount : N * c = s * N1 := card_mul_gauss2_one (by omega)
  rw [havg]
  field_simp
  linear_combination grNormSq (levelLift 1 ell g) * hcount - c * hnorm

omit [DecidableEq V] in
/-- The level-`1` component of `F` is `f₁` lifted: Lemma 2.22 together with the uniqueness
half of `exists_levelComponent`. -/
theorem levelFamily_one (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    Fc 1 = levelLift 1 ell (fOne ell F) := by
  obtain ⟨w, -, huniq⟩ := exists_levelComponent (V := V) (ell := ell) 1 F
  rw [huniq (Fc 1) (hFc.1 1 hell), huniq _ (lemma222 hell hk F)]

omit [DecidableEq V] in
/-- For Boolean `F`, `‖f₁‖_∞ ≤ 4`: the coefficient `(2^k - 2)/(2^k - 2^ℓ)` is at most `2`
and `|μ_{L₁,in}(F) - μ(F)| ≤ 2`. -/
theorem abs_fOne_le_four (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1) (L1 : GrVertex 1 V) :
    |fOne ell F L1| ≤ 4 := by
  set k := Module.finrank F2 V with hkdef
  have hM : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hd : |zoomIn ell (L1 : Submodule F2 V) F - grMu F| ≤ 2 := by
    have h1 : |zoomIn ell (L1 : Submodule F2 V) F| ≤ 1 := abs_zoomIn_le zero_le_one hM
    have h2 : |grMu F| ≤ 1 := abs_avg_le zero_le_one hM
    calc |zoomIn ell (L1 : Submodule F2 V) F - grMu F|
        ≤ |zoomIn ell (L1 : Submodule F2 V) F| + |grMu F| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hlt : (2 : ℝ) ^ ell < (2 : ℝ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hkl : (2 : ℝ) ^ (ell + 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (0 : ℝ) < (2 : ℝ) ^ k - (2 : ℝ) ^ ell := by linarith
  have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ k - 2 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using this
  have hcoef : |((2 : ℝ) ^ k - 2) / ((2 : ℝ) ^ k - (2 : ℝ) ^ ell)| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg hnum (le_of_lt hden)), div_le_iff₀ hden]
    have hexp : (2 : ℝ) ^ (ell + 1) = 2 * (2 : ℝ) ^ ell := by rw [pow_succ]; ring
    linarith [hkl, hexp]
  calc |fOne ell F L1|
      = |((2 : ℝ) ^ k - 2) / ((2 : ℝ) ^ k - 2 ^ ell)|
          * |zoomIn ell (L1 : Submodule F2 V) F - grMu F| := by rw [fOne, abs_mul]
    _ ≤ 2 * 2 := mul_le_mul hcoef hd (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

omit [DecidableEq V] in
/-- The `ℓ = 1` case of Claim 5.5 is an exact identity: `levelLift 1 1 g = g`, so
`E_{L₁}[g²] = ‖G‖₂²`, and `[1 1] = 1`. -/
theorem avg_sq_eq_normSq_of_ell_eq_one (g : GrVertex 1 V → ℝ) :
    Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2)
      = grNormSq (levelLift 1 1 g) / (gauss2 1 1 : ℝ) := by
  classical
  have hlift : ∀ L : GrVertex 1 V, levelLift 1 1 g L = g L := fun L => by
    rw [levelLift, subVertices_self, Finset.sum_singleton]
  have hnorm : grNormSq (levelLift 1 1 g)
      = Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) := by
    unfold grNormSq grInner
    exact congrArg _ (funext fun L => by rw [hlift L]; ring)
  rw [hnorm, gauss2_self, Nat.cast_one, div_one]

omit [DecidableEq V] in
/-- **TR17-094 Claim 5.5**.
`E_x[f_{=1}²(x)] = η/[ℓ 1] + O(2^{4ℓ-k})`.

By Lemma 2.22, `F_{=1} = levelLift 1 ℓ f₁` and `f₁` has zero sum, so
`avg_sq_sub_normSq_div` computes the error *exactly* as `(t/s)·E[f₁²]`; `gauss2_plane_mul_le`
bounds `t/s` by `2^{ℓ+1-k}` and `abs_fOne_le_four` bounds `E[f₁²]` by `16`, giving
`2^{ℓ+5-k} ≤ 2^{4ℓ-k}` for `ℓ ≥ 2`.  At `ℓ = 1` the identity is exact. -/
theorem claim55 (hell : 0 < ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta) :
    |Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 2) - eta / (gauss2 ell 1 : ℝ)|
      ≤ (2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set g := fOne ell F with hgdef
  have hgzero : ∑ M : GrVertex 1 V, g M = 0 := sum_fOne_eq_zero hell hkl F
  have hFc1 : Fc 1 = levelLift 1 ell g := levelFamily_one hell hkl hFc
  have heta' : grNormSq (levelLift 1 ell g) = eta := by rw [← hFc1, ← heta]; rfl
  have hrhs : (0 : ℝ) < (2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ k := by positivity
  rcases eq_or_lt_of_le (show 1 ≤ ell from hell) with h1 | h1
  · -- `ℓ = 1`: exact.
    subst_vars
    rw [avg_sq_eq_normSq_of_ell_eq_one (fOne 1 F), heta', sub_self, abs_zero]
    exact le_of_lt hrhs
  · -- `ℓ ≥ 2`: the error is `(t/s)·E[f₁²]`.
    have hell2 : 2 ≤ ell := h1
    set s : ℝ := (gauss2 (k - 1) (ell - 1) : ℝ) with hsdef
    set t : ℝ := (gauss2 (k - 2) (ell - 2) : ℝ) with htdef
    set A : ℝ := Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) with hAdef
    have hspos : (0 : ℝ) < s := by rw [hsdef]; exact_mod_cast gauss2_pos (by omega)
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hne : Nonempty (GrVertex 1 V) := by
      rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
      exact gauss2_pos (by omega)
    have hA0 : (0 : ℝ) ≤ A := Probability.avg_nonneg fun L1 => sq_nonneg _
    have hbnd : ∀ L1 : GrVertex 1 V, |g L1 ^ 2| ≤ 16 := by
      intro L1
      have habs : |g L1| ≤ 4 := abs_fOne_le_four hell hkl hbool L1
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (g L1), sq_abs (g L1)]
    have hA16 : A ≤ 16 := le_trans (le_abs_self _) (abs_avg_le (by norm_num) hbnd)
    have hid := avg_sq_sub_normSq_div hell2 hkl g hgzero
    rw [heta'] at hid
    -- `t/s ≤ 2^{ℓ+1}/2^k`.
    have hratio : t / s ≤ (2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k := by
      rw [div_le_div_iff₀ hspos (by positivity)]
      have h := gauss2_plane_mul_le (k := k) (ell := ell) hell2 hkl
      rw [← hsdef, ← htdef] at h
      linarith
    have hratio0 : (0 : ℝ) ≤ t / s := div_nonneg ht0 (le_of_lt hspos)
    rw [hid, abs_of_nonneg (mul_nonneg hratio0 hA0)]
    have hstep : t / s * A ≤ ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k) * 16 :=
      mul_le_mul hratio hA16 hA0 (by positivity)
    have hpow : ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k) * 16
        = (2 : ℝ) ^ (ell + 5) / (2 : ℝ) ^ k := by
      rw [show ell + 5 = (ell + 1) + 4 from by omega, pow_add]
      norm_num
      ring
    have hmono : (2 : ℝ) ^ (ell + 5) ≤ (2 : ℝ) ^ (4 * ell) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hfin : (2 : ℝ) ^ (ell + 5) / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hmono (by positivity)
    linarith [hstep, hpow ▸ hstep, hfin]

omit [DecidableEq V] in
/-- The form of Claim 5.5 used in §5.3 and §5.4: the second moment of `f_{=1}` is at
most `1.5 η / [ℓ 1]`, hence also at most `2 η / [ℓ 1]`.

**Erratum E56** (`Grassmann/NonExpanding/ERRATA.md`).  Claim 5.5 is *printed* as an equality with an
additive `O(2^{4ℓ-k})` error, which is then used as these two inequalities; absorbing an
additive error into a constant fraction of `η/[ℓ 1]` would need `k ≳ 5ℓ + log(1/η)`, far
more than Lemma 5.7's printed `k ≥ 2ℓ + log(1/δ) + c₀`.  But at level `1` the error is
*multiplicative*: `avg_sq_sub_normSq_div` gives the exact identity

`E_{L₁}[f₁²]·(1 - t/s) = η/[ℓ 1]`,

and `gauss2_plane_mul_le` bounds `t/s` by `2^{ℓ+1-k} ≤ 1/4` already at `k ≥ ℓ + 3`.  So the
printed dimension hypothesis is ample, and no absorption condition is needed. -/
theorem claim55_le (hell : 0 < ell) (hk : ell + 3 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta) :
    Probability.avg (fun L1 : GrVertex 1 V => fOne ell F L1 ^ 2)
      ≤ (3 / 2) * eta / (gauss2 ell 1 : ℝ) := by
  classical
  have hkl : ell < Module.finrank F2 V := by omega
  have he0 : 0 ≤ eta := heta ▸ levelWeight_nonneg Fc 1
  set k := Module.finrank F2 V with hkdef
  set g := fOne ell F with hgdef
  have hgzero : ∑ M : GrVertex 1 V, g M = 0 := sum_fOne_eq_zero hell hkl F
  have heta' : grNormSq (levelLift 1 ell g) = eta := by
    rw [← levelFamily_one hell hkl hFc, ← heta]; rfl
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (by omega : 1 ≤ ell)
  rcases eq_or_lt_of_le (show 1 ≤ ell from hell) with h1 | h1
  · -- `ℓ = 1`: the identity is exact, `E[f₁²] = η`.
    subst_vars
    rw [avg_sq_eq_normSq_of_ell_eq_one (fOne 1 F), heta', gauss2_self, Nat.cast_one, div_one]
    linarith
  · have hell2 : 2 ≤ ell := h1
    set s : ℝ := (gauss2 (k - 1) (ell - 1) : ℝ) with hsdef
    set t : ℝ := (gauss2 (k - 2) (ell - 2) : ℝ) with htdef
    set A : ℝ := Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) with hAdef
    have hspos : (0 : ℝ) < s := by rw [hsdef]; exact_mod_cast gauss2_pos (by omega)
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hne : Nonempty (GrVertex 1 V) := by
      rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
      exact gauss2_pos (by omega)
    have hA0 : (0 : ℝ) ≤ A := Probability.avg_nonneg fun L1 => sq_nonneg _
    -- `t/s ≤ 2^{ℓ+1-k} ≤ 1/4`.
    have hquarter : 4 * t ≤ s := by
      have h := gauss2_plane_mul_le (k := k) (ell := ell) hell2 hkl
      rw [← hsdef, ← htdef] at h
      have hpow : (2 : ℝ) ^ (ell + 3) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsplit : (2 : ℝ) ^ (ell + 3) = 4 * (2 : ℝ) ^ (ell + 1) := by
        rw [show ell + 3 = (ell + 1) + 2 from by omega, pow_add]; ring
      have h1pos : (0 : ℝ) < (2 : ℝ) ^ (ell + 1) := by positivity
      nlinarith [h, hpow, hsplit, ht0, h1pos]
    -- The exact identity `A·(s - t) = s·η/[ℓ 1]`.
    have hid := avg_sq_sub_normSq_div hell2 hkl g hgzero
    rw [heta'] at hid
    have hclear : A * (s - t) = s * (eta / (gauss2 ell 1 : ℝ)) := by
      have hstep : A - eta / (gauss2 ell 1 : ℝ) = t / s * A := hid
      field_simp at hstep ⊢
      linarith [hstep]
    set E : ℝ := eta / (gauss2 ell 1 : ℝ) with hEdef
    have hE0 : (0 : ℝ) ≤ E := div_nonneg he0 (le_of_lt hg1)
    have hAt : A * (4 * t) ≤ A * s := mul_le_mul_of_nonneg_left hquarter hA0
    have h34 : (3 / 4) * (A * s) ≤ s * E := by nlinarith [hclear, hAt]
    have hAE : A ≤ (4 / 3) * E := by nlinarith [h34, hspos]
    calc A ≤ (4 / 3) * E := hAE
      _ ≤ (3 / 2) * E := by linarith
      _ = (3 / 2) * eta / (gauss2 ell 1 : ℝ) := by rw [hEdef]; ring

end Moments

end Grassmann.NonExpanding
