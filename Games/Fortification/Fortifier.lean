import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card

/-!
# Fortifiers, and why expanders are fortifiers

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Definition 1.5 (fortifiers) and Lemma 2.8 (expanders are fortifiers).

A **fortifier** is a bipartite graph with the property that a random walk started from *any*
sufficiently dense set of left vertices lands close to uniform on the right, close in `ℓ¹`
and in `ℓ²`.

The `ℓ²` clause is what distinguishes a fortifier from an ordinary extractor, and it is the
reason concatenating with a fortifier produces a robust game: BSVV show (Appendix A, an explicit
extractor that does not provide robustness) that `ℓ¹` closeness alone is not enough.

The main result is `isFortifier_of_expander`: a bi-regular bipartite `λ`-expander with
`|W| = |X|` is a `(δ, λ/√δ, λ²/δ)`-fortifier.  The proof is the paper's: decompose the starting
distribution as uniform plus a mean-zero part, apply the spectral bound to the mean-zero part, and
note that the mean-zero part of a `δ`-dense set has squared `ℓ²` norm at most `1/(δ|W|)`.

## Modelling

The graph is given by its **walk kernel** `step w x` (the probability that a random neighbour of
`w` is `x`), which is all the arguments use.  `λ`-expansion is recorded as the property the
proof uses (the walk contracts mean-zero weightings by `λ` in `ℓ²`) rather than derived
from eigenvalues; `UniqueGames.AKKSTV.HasSpectralGap` makes the same modelling choice.
-/

namespace Games.Fortification

open scoped BigOperators

noncomputable section

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W]

/-- The uniform distribution on a finite type. -/
def unifDist (X : Type*) [Fintype X] : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)

/-! ## Walk kernels -/

/-- **A bi-regular bipartite walk kernel.**  `step w x` is the probability that a uniformly
random neighbour of `w` is `x`; bi-regularity says every right vertex receives the same total
weight. -/
structure WalkKernel (W X : Type*) [Fintype W] [Fintype X] where
  /-- Probability that a random neighbour of `w` is `x`. -/
  step : W → X → ℝ
  nonneg : ∀ w x, 0 ≤ step w x
  /-- Each left vertex's neighbour distribution is a probability distribution. -/
  row_sum : ∀ w, ∑ x, step w x = 1
  /-- Bi-regularity: every right vertex receives the same total weight. -/
  col_sum : ∀ x, ∑ w, step w x = (Fintype.card W : ℝ) / (Fintype.card X : ℝ)

namespace WalkKernel

variable (H : WalkKernel W X)

/-- Push a weighting of the left vertices forward along the walk. -/
def push (g : W → ℝ) : X → ℝ := fun x => ∑ w, g w * H.step w x

/-- The distribution reached from a uniformly random element of `S`, followed by one walk step. -/
def fromSet (S : Finset W) : X → ℝ :=
  H.push (fun w => if w ∈ S then 1 / (S.card : ℝ) else 0)

variable [Nonempty W] [Nonempty X]

omit [DecidableEq W] in
/-- **Bi-regularity, restated**: the uniform weighting of the left pushes to the uniform
distribution on the right. -/
theorem push_unif : H.push (unifDist W) = unifDist X := by
  classical
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  funext x
  unfold push unifDist
  rw [← Finset.mul_sum, H.col_sum x]
  field_simp

end WalkKernel

/-! ## Fortifiers -/

/-- **`(δ, ε₁, ε₂)`-fortifier** (BSVV Definition 1.5).

From every nonempty set `S` of left vertices with `|S| ≥ δ|W|`, one walk step lands within `ε₁`
in `ℓ¹` and within `ε₂/|X|` in squared `ℓ²` of uniform.

The `ℓ²` clause is the strengthening over an extractor; it is what the robustness proof
needs. -/
def IsFortifier (H : WalkKernel W X) (δ ε₁ ε₂ : ℝ) : Prop :=
  ∀ S : Finset W, S.Nonempty → δ * (Fintype.card W : ℝ) ≤ (S.card : ℝ) →
    (∑ x, |H.fromSet S x - unifDist X x| ≤ ε₁) ∧
      (∑ x, (H.fromSet S x - unifDist X x) ^ 2 ≤ ε₂ / (Fintype.card X : ℝ))

/-- **`λ`-expansion**, in the form the fortifier proof uses: the walk contracts mean-zero
weightings by a factor `λ` in `ℓ²`. -/
def HasSpectralContraction (H : WalkKernel W X) (lam : ℝ) : Prop :=
  ∀ g : W → ℝ, (∑ w, g w) = 0 →
    (∑ x, (H.push g x) ^ 2) ≤ lam ^ 2 * ∑ w, (g w) ^ 2

/-! ## Expanders are fortifiers -/

section Expander

variable (H : WalkKernel W X) [Nonempty W] [Nonempty X]

/-- The mean-zero part of the starting distribution of a set `S`: the uniform distribution on
`S` minus the uniform distribution on `W`. -/
def dev (S : Finset W) : W → ℝ :=
  fun w => (if w ∈ S then 1 / (S.card : ℝ) else 0) - 1 / (Fintype.card W : ℝ)

omit [Nonempty W] in
private theorem sum_indicator (S : Finset W) (hS : S.Nonempty) :
    (∑ w : W, if w ∈ S then 1 / (S.card : ℝ) else 0) = 1 := by
  classical
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The deviation has mean zero, so the spectral bound applies to it. -/
theorem sum_dev (S : Finset W) (hS : S.Nonempty) : (∑ w, dev S w) = 0 := by
  classical
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold dev
  rw [Finset.sum_sub_distrib, sum_indicator S hS, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one_div, div_self (ne_of_gt hW), sub_self]

/-- **The energy of the deviation**: `∑ dev² = 1/|S| − 1/|W| ≤ 1/|S|`. -/
theorem sum_dev_sq_le (S : Finset W) (hS : S.Nonempty) :
    (∑ w, (dev S w) ^ 2) ≤ 1 / (S.card : ℝ) := by
  classical
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexp : ∀ w : W,
      (dev S w) ^ 2 =
        (if w ∈ S then 1 / (S.card : ℝ) else 0) ^ 2 -
          (2 / (Fintype.card W : ℝ)) * (if w ∈ S then 1 / (S.card : ℝ) else 0) +
            1 / (Fintype.card W : ℝ) ^ 2 := by
    intro w
    unfold dev
    ring
  have hsq : ∀ w : W,
      (if w ∈ S then 1 / (S.card : ℝ) else 0) ^ 2 =
        if w ∈ S then 1 / (S.card : ℝ) ^ 2 else 0 := by
    intro w
    by_cases h : w ∈ S <;> simp [h]
  have h1 : (∑ w : W, (if w ∈ S then 1 / (S.card : ℝ) else 0) ^ 2) = 1 / (S.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun w _ => hsq w), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    field_simp
  have h2 : (∑ w : W, (2 / (Fintype.card W : ℝ)) *
      (if w ∈ S then 1 / (S.card : ℝ) else 0)) = 2 / (Fintype.card W : ℝ) := by
    rw [← Finset.mul_sum, sum_indicator S hS, mul_one]
  have h3 : (∑ _w : W, 1 / (Fintype.card W : ℝ) ^ 2) = 1 / (Fintype.card W : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl (fun w _ => hexp w), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h1, h2, h3]
  have hpos : 0 < 1 / (Fintype.card W : ℝ) := by positivity
  have htwo : 2 / (Fintype.card W : ℝ) = 2 * (1 / (Fintype.card W : ℝ)) := by ring
  rw [htwo]
  linarith

/-- The walk from a set differs from uniform exactly by the pushforward of the deviation. -/
theorem fromSet_sub_unif (S : Finset W) :
    (fun x => H.fromSet S x - unifDist X x) = H.push (dev S) := by
  classical
  funext x
  have hpu : H.push (unifDist W) x = unifDist X x := congrFun H.push_unif x
  show H.push (fun w => if w ∈ S then 1 / (S.card : ℝ) else 0) x - unifDist X x
      = H.push (dev S) x
  rw [← hpu]
  unfold WalkKernel.push
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _hw
  unfold dev unifDist
  ring

/-- **BSVV Lemma 2.8 (expanders are fortifiers).**

A bi-regular bipartite `λ`-expander with `|W| = |X|` is a `(δ, λ/√δ, λ²/δ)`-fortifier, for
`0 ≤ λ` and `0 < δ`.

The `ℓ²` bound is the spectral estimate applied to the mean-zero part; the `ℓ¹` bound follows by
Cauchy–Schwarz, whose factor `√|X|` the `1/|X|` normalization exactly absorbs. -/
theorem isFortifier_of_expander {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hcards : (Fintype.card W : ℝ) = (Fintype.card X : ℝ))
    (hexp : HasSpectralContraction H lam) :
    IsFortifier H δ (lam / Real.sqrt δ) (lam ^ 2 / δ) := by
  classical
  intro S hS hdense
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  -- The `ℓ²` bound.
  have hl2 : (∑ x, (H.fromSet S x - unifDist X x) ^ 2) ≤
      (lam ^ 2 / δ) / (Fintype.card X : ℝ) := by
    have hpt : ∀ x : X, H.fromSet S x - unifDist X x = H.push (dev S) x :=
      fun x => congrFun (fromSet_sub_unif H S) x
    rw [Finset.sum_congr rfl (fun x _ => by rw [hpt x])]
    refine (hexp (dev S) (sum_dev S hS)).trans ?_
    have hdev := sum_dev_sq_le (W := W) S hS
    have hinv : 1 / (S.card : ℝ) ≤ 1 / (δ * (Fintype.card W : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hdense
    have hlam2 : (0 : ℝ) ≤ lam ^ 2 := sq_nonneg lam
    calc
      lam ^ 2 * ∑ w, (dev S w) ^ 2 ≤ lam ^ 2 * (1 / (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hdev hlam2
      _ ≤ lam ^ 2 * (1 / (δ * (Fintype.card W : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv hlam2
      _ = (lam ^ 2 / δ) / (Fintype.card X : ℝ) := by
        rw [hcards]
        field_simp
  refine ⟨?_, hl2⟩
  -- The `ℓ¹` bound, by Cauchy–Schwarz.
  have hcs : (∑ x, |H.fromSet S x - unifDist X x|) ^ 2 ≤
      (Fintype.card X : ℝ) * ∑ x, (H.fromSet S x - unifDist X x) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset X)) (f := fun x => |H.fromSet S x - unifDist X x|)
    have habs : ∀ x : X,
        |H.fromSet S x - unifDist X x| ^ 2 = (H.fromSet S x - unifDist X x) ^ 2 :=
      fun x => sq_abs _
    rw [Finset.sum_congr rfl (fun x _ => habs x)] at h
    simpa [Finset.card_univ] using h
  have hbound : (∑ x, |H.fromSet S x - unifDist X x|) ^ 2 ≤ lam ^ 2 / δ := by
    refine hcs.trans ?_
    calc
      (Fintype.card X : ℝ) * ∑ x, (H.fromSet S x - unifDist X x) ^ 2
          ≤ (Fintype.card X : ℝ) * ((lam ^ 2 / δ) / (Fintype.card X : ℝ)) :=
            mul_le_mul_of_nonneg_left hl2 hX.le
      _ = lam ^ 2 / δ := by field_simp
  have hnn : 0 ≤ ∑ x, |H.fromSet S x - unifDist X x| :=
    Finset.sum_nonneg fun x _ => abs_nonneg _
  -- `(λ/√δ)² = λ²/δ`, so the `ℓ¹` bound follows from the squared bound.
  have hsq : (lam / Real.sqrt δ) ^ 2 = lam ^ 2 / δ := by
    rw [div_pow, Real.sq_sqrt hδ.le]
  have htarget : (0 : ℝ) ≤ lam / Real.sqrt δ := by positivity
  nlinarith [hbound, hnn, htarget, hsq]

end Expander

end

end Games.Fortification
