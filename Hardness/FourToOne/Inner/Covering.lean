import Hardness.FourToOne.Inner.Soundness
import Hardness.FourToOne.Prelim.MixtureBounds
import Grassmann.Counting.Containment
import Grassmann.Graph.StarPseudorandom

/-!
# The covering property of mixed-type subspaces (TR26-179, §6.4.1)

This file formalizes Definitions 6.37, 6.39 and 6.43, Lemmas 6.38, 6.41 and 6.42, Corollary 6.44
and Proposition 6.45 of TR26-179, "On the Hardness of 4-to-1 Games with Perfect Completeness": the
span of the advice vectors of the inner verifier is, conditioned on its prefix, close in total
variation to a uniform subspace of the zoom window.

## Main results

* `halfL1_condDensity_le`: conditioning two laws on a common event `C` multiplies their half-`L¹`
  distance by at most `2 / (mass of C under the second law)`. This generalizes
  `Probability.FDist.tv_cond_eq_prob_le`, which assumes the two masses are equal; the factor `2`
  pays for the mismatch. It is the probabilistic step of Lemma 6.40.
* `pow_inv_le_zoomProb_below`: the window-mass bound
  `P_{L ∈ Gr(V,ℓ)}[L ⊆ U | Q ⊆ L ⊆ W] ≥ 2^{-c(ℓ-q+1)}` in `zoomProb` form, from
  `Grassmann.card_zoom_le_pow_mul_card_zoom_below`; the combinatorial step of Lemma 6.40.
* `prob_not_linearIndependent_le` and `card_sup_span_eq`: the two halves of Lemma 6.41.
* `markov_compl`: the Markov step behind Corollary 6.44.
* `sum_halfL1_packetAdviceProb_le` (Lemma 6.38 for the advice sampler),
  `sum_dinCond_mul_tvdWindow_le` (Lemma 6.42), `prob_isSmooth_ge` (Corollary 6.44) and
  `tvdWindow_top_le` (Proposition 6.45).

Lemma 6.40 itself is not stated in this file; its two ingredients are `halfL1_condDensity_le` and
`pow_inv_le_zoomProb_below`.

## The `TVD` convention

Definitions 6.37 and 6.39 both say "if this event happens with zero probability, let `TVD = 1`".
`tvdWindow` below implements that literally: it is `1` on a null conditioning and otherwise the
half-`L¹` distance between the two densities, both represented as functions on submodules rather
than as `FDist`s on a subtype. This handles null conditioning directly, without an `FDist.cond`
value or a nonemptiness witness in the statement.

## The advice sampler

`sum_halfL1_packetAdviceProb_le` is the instance of `criticalMixture_conditionalTV_le`
(`Hardness.FourToOne.Prelim.MixtureBounds`) at the advice sampler of Definition 6.29, stated at
the advice law of a fixed Alice packet with the critical index and the thinning still random.

The later covering estimates rest on this bound: Lemma 6.41 is
`halfL1_spanLaw_unifWindowLaw_le`, the passage through `D_in^+` is
`dinProb_dInPlus_eq_packetAdviceProb` together with `dinProb_mul_halfL1_sigmaLaw_eq`, and
Lemma 6.42, Corollary 6.44 and Proposition 6.45 follow. Proposition 6.45 is the same argument at
prefix length `0` (`sigmaSub_zero`).
-/

set_option synthInstance.maxSize 4000

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle Grassmann.Pseudorandom
open Probability Boolean Grassmann

noncomputable section

/-! ## §1  Half-`L¹` distance and conditioning

The two laws compared by Definitions 6.37/6.39 live on the same finite index type but are given
by different formulas (a conditional probability of `D_in^+` versus a uniform count), so we compare
densities rather than `FDist`s. All that is used below is that both are nonnegative and that the
second one is a probability density on the conditioning event. -/

section AbstractTV

variable {β : Type*} [Fintype β]

/-- Half the `L¹` distance of two densities — the total variation convention of
`Probability.FDist.tv`. -/
def halfL1 (p q : β → ℝ) : ℝ := (1 / 2) * ∑ b, |p b - q b|

theorem halfL1_nonneg (p q : β → ℝ) : 0 ≤ halfL1 p q := by
  unfold halfL1
  positivity

/-- The mass of `C` under the density `p`. -/
def densMass (p : β → ℝ) (C : β → Prop) : ℝ := ∑ b ∈ Finset.univ.filter C, p b

/-- `p` conditioned on `C`, as a total ratio: `0` outside `C`, and `0` everywhere when `C` is
`p`-null (`x / 0 = 0`). -/
def condDensity (p : β → ℝ) (C : β → Prop) : β → ℝ :=
  fun b => if C b then p b / densMass p C else 0

theorem condDensity_nonneg {p : β → ℝ} (hp : ∀ b, 0 ≤ p b) (C : β → Prop) (b : β) :
    0 ≤ condDensity p C b := by
  unfold condDensity
  split
  · exact div_nonneg (hp b) (Finset.sum_nonneg fun _ _ => hp _)
  · exact le_rfl

theorem sum_condDensity (p : β → ℝ) (C : β → Prop)
    (hC : 0 < densMass p C) : ∑ b, condDensity p C b = 1 := by
  classical
  unfold condDensity
  rw [← Finset.sum_filter]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hC)

/-- The mass of `C` is a sub-sum of the total. -/
theorem densMass_le_of_sum {p : β → ℝ} (hp : ∀ b, 0 ≤ p b) (C : β → Prop) :
    densMass p C ≤ ∑ b, p b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => hp b

/-- `|densMass p C − densMass q C| ≤ 2 · halfL1 p q`: the masses of a common event differ by at
most the `L¹` distance. -/
theorem abs_densMass_sub_le (p q : β → ℝ) (C : β → Prop) :
    |densMass p C - densMass q C| ≤ 2 * halfL1 p q := by
  classical
  unfold densMass halfL1
  have h1 : |∑ b ∈ Finset.univ.filter C, p b - ∑ b ∈ Finset.univ.filter C, q b|
      ≤ ∑ b ∈ Finset.univ.filter C, |p b - q b| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ b ∈ Finset.univ.filter C, |p b - q b|) ≤ ∑ b, |p b - q b| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => abs_nonneg _
  linarith

/-- For densities of equal total mass, the masses of a common event differ by at most their
half-`L¹` distance. -/
theorem abs_densMass_sub_le_halfL1_of_sum_eq {β : Type*} [Fintype β]
    (p q : β → ℝ) (C : β → Prop) (hsum : ∑ b, p b = ∑ b, q b) :
    |densMass p C - densMass q C| ≤ halfL1 p q := by
  classical
  have hz : ∑ b, (p b - q b) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hp := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (f := fun b => p b - q b) C
  have hn : (∑ b ∈ Finset.univ.filter (fun b => ¬ C b), (p b - q b)) =
      -(∑ b ∈ Finset.univ.filter C, (p b - q b)) := by linarith
  have h₁ := Finset.abs_sum_le_sum_abs (fun b => p b - q b) (Finset.univ.filter C)
  have h₂ := Finset.abs_sum_le_sum_abs (fun b => p b - q b) (Finset.univ.filter (fun b => ¬ C b))
  rw [hn, abs_neg] at h₂
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (f := fun b => |p b - q b|) C
  unfold densMass halfL1
  rw [← Finset.sum_sub_distrib]
  linarith

/-- **The conditioning estimate.**  If `p, q ≥ 0` and `densMass q C > 0`, conditioning on `C`
multiplies the half-`L¹` distance by at most `2 / densMass q C`.

`Probability.FDist.tv_cond_eq_prob_le` is the special case in which the two masses are equal; the
extra factor `2` pays for the mass mismatch `|A − B| ≤ 2ε`, and turns the paper's `2^{ℓ₁(w+1)}`
in Lemma 6.40 into `2^{ℓ₁(w+1)+1}`. -/
theorem halfL1_condDensity_le (p q : β → ℝ) (C : β → Prop)
    (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (hqC : 0 < densMass q C) :
    halfL1 (condDensity p C) (condDensity q C) ≤ 2 * halfL1 p q / densMass q C := by
  classical
  set A : ℝ := densMass p C with hA
  set B : ℝ := densMass q C with hB
  set ε : ℝ := halfL1 p q with hε
  have hεnn : 0 ≤ ε := halfL1_nonneg p q
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => hp _
  have hmass : |A - B| ≤ 2 * ε := abs_densMass_sub_le p q C
  have habs : ∑ b, |p b - q b| = 2 * ε := by rw [hε]; unfold halfL1; ring
  -- off `C` both conditioned densities vanish, so the `L¹` sum lives on `C`
  have hrestrict : ∑ b, |condDensity p C b - condDensity q C b|
      = ∑ b ∈ Finset.univ.filter C, |condDensity p C b - condDensity q C b| := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro b _ hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [condDensity, hb]
  rcases eq_or_lt_of_le hAnn with hA0 | hApos
  · -- `C` is `p`-null: the conditioned `p` vanishes identically and the distance is `1/2`
    have hAz : A = 0 := hA0.symm
    have hcp : ∀ b, condDensity p C b = 0 := by
      intro b
      unfold condDensity
      rw [← hA, hAz]
      split <;> simp
    have hsum : ∑ b, condDensity q C b = 1 := sum_condDensity q C hqC
    have hval : halfL1 (condDensity p C) (condDensity q C) = 1 / 2 := by
      unfold halfL1
      have hpt : ∀ b, |condDensity p C b - condDensity q C b| = condDensity q C b := by
        intro b
        rw [hcp b, zero_sub, abs_neg, abs_of_nonneg (condDensity_nonneg hq C b)]
      rw [Finset.sum_congr rfl fun b _ => hpt b, hsum]
      norm_num
    have hBle : B ≤ 2 * ε := by
      have habs2 : |A - B| = B := by rw [hAz, zero_sub, abs_neg, abs_of_nonneg hqC.le]
      rw [habs2] at hmass
      exact hmass
    rw [hval, le_div_iff₀ hqC]
    linarith
  · -- `C` has positive `p`-mass
    have hABpos : (0 : ℝ) < A * B := mul_pos hApos hqC
    have hkey : ∀ b ∈ Finset.univ.filter C,
        |condDensity p C b - condDensity q C b|
          ≤ (A * |p b - q b| + p b * |B - A|) / (A * B) := by
      intro b hb
      have hbC : C b := (Finset.mem_filter.1 hb).2
      have hnum : |B * p b - A * q b| ≤ A * |p b - q b| + p b * |B - A| := by
        have he : B * p b - A * q b = A * (p b - q b) + p b * (B - A) := by ring
        rw [he]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hAnn, abs_of_nonneg (hp b)]
      unfold condDensity
      simp only [if_pos hbC]
      rw [← hA, ← hB]
      have hrw : p b / A - q b / B = (B * p b - A * q b) / (A * B) := by
        field_simp
      rw [hrw, abs_div, abs_of_pos hABpos]
      exact div_le_div_of_nonneg_right hnum hABpos.le
    have hsum : ∑ b ∈ Finset.univ.filter C, |condDensity p C b - condDensity q C b|
        ≤ (∑ b ∈ Finset.univ.filter C, (A * |p b - q b| + p b * |B - A|)) / (A * B) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hkey
    have hnum2 : (∑ b ∈ Finset.univ.filter C, (A * |p b - q b| + p b * |B - A|))
        ≤ A * (2 * ε) + A * (2 * ε) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : (∑ b ∈ Finset.univ.filter C, |p b - q b|) ≤ 2 * ε := by
        rw [← habs]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun b _ _ => abs_nonneg _
      have h2 : (∑ b ∈ Finset.univ.filter C, p b) = A := hA.symm
      have h3 : |B - A| ≤ 2 * ε := by rw [abs_sub_comm]; exact hmass
      rw [h2]
      nlinarith [hAnn, hεnn, h1, h3, abs_nonneg (B - A)]
    have hcollapse : (A * (2 * ε) + A * (2 * ε)) / (A * B) = 2 * (2 * ε / B) := by
      field_simp
      ring
    have hfinal : ∑ b, |condDensity p C b - condDensity q C b| ≤ 2 * (2 * ε / B) := by
      rw [hrestrict, ← hcollapse]
      exact le_trans hsum (div_le_div_of_nonneg_right hnum2 hABpos.le)
    unfold halfL1
    linarith

/-- **Coarsening a weighted conditional total variation, when the reference depends only on the
coarse value.**

`Φ` indexes the fine conditioning (in Lemma 6.42: the tuple `B` of per-block advice prefixes),
`Γ` the coarse one (`Q = σ(B)`), `w` is the law of the fine index, `ν φ` the conditional law of
the observable given `φ`, and `u c` the reference conditional given the coarse value `c`. Then

  `∑_c (mass of the fibre) · d_TV(ν(·|c), u c)  ≤  ∑_φ w φ · d_TV(ν φ, u (σ φ))`.

This lets Lemma 6.42 read Lemma 6.38, whose conditioning is the vector prefix `B`, as a statement
about the subspace `Q = σ(B)`. It is a convexity argument, not a data-processing inequality: it
fails for a reference that varies inside a fibre, and holds because `u` depends on `φ` only through
`σ φ`. A null fibre contributes `0` to both sides. -/
theorem sum_halfL1_coarsen_le {Φ Γ : Type*} [Fintype Φ] [Fintype Γ] [DecidableEq Γ]
    (σ : Φ → Γ) (w : Φ → ℝ) (hw : ∀ φ, 0 ≤ w φ)
    (ν : Φ → β → ℝ) (u : Γ → β → ℝ) :
    ∑ c : Γ, (1 / 2 : ℝ) * ∑ b : β,
        |(∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * ν φ b)
          - (∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * u c b)|
      ≤ ∑ φ : Φ, w φ * halfL1 (ν φ) (u (σ φ)) := by
  classical
  have hfiber : ∀ c : Γ, (1 / 2 : ℝ) * ∑ b : β,
      |(∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * ν φ b)
        - (∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * u c b)|
      ≤ ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * halfL1 (ν φ) (u (σ φ)) := by
    intro c
    have hstep : ∀ b : β,
        |(∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * ν φ b)
          - (∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * u c b)|
          ≤ ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * |ν φ b - u (σ φ) b| := by
      intro b
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun φ hφ => ?_)
      have hσ : σ φ = c := (Finset.mem_filter.1 hφ).2
      rw [hσ, ← mul_sub, abs_mul, abs_of_nonneg (hw φ)]
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset β)) => hstep b
    rw [Finset.sum_comm] at hsum
    have hunfold : ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c), w φ * halfL1 (ν φ) (u (σ φ))
        = (1 / 2 : ℝ) * ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = c),
            ∑ b : β, w φ * |ν φ b - u (σ φ) b| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      unfold halfL1
      rw [← Finset.mul_sum]
      ring
    rw [hunfold]
    linarith
  refine le_trans (Finset.sum_le_sum fun c _ => hfiber c) (le_of_eq ?_)
  exact Finset.sum_fiberwise_of_maps_to (fun φ _ => Finset.mem_univ (σ φ))
    (fun φ => w φ * halfL1 (ν φ) (u (σ φ)))

/-- **The shape in which Lemma 6.41's two halves combine.**  If the reference `U` is uniform on a
nonempty window `Win` and the law `S` is a probability density that is constant on `Win` and puts
total mass `1 - ε` there, then `d_TV(S, U) = ε` exactly.

`card_sup_span_eq` (with `card_sup_span_lift`) shows that the span law is constant on the zoom
window, because the number of tuples hitting a given `L` does not depend on `L`;
`prob_not_linearIndependent_le` bounds the mass off the window by `2^{ℓ-n}`. Constancy makes the
conclusion an equality: the conditional law given independence is exactly uniform, and `ε` is the
failure probability. Nonemptiness of `Win` is needed: for an empty window `U = 0` and
`halfL1 S 0 = 1/2`. -/
theorem halfL1_eq_of_uniform_const [DecidableEq β]
    (S U : β → ℝ) (Win : Finset β) (hWin : Win.Nonempty)
    (hU : ∀ b, U b = if b ∈ Win then ((Win.card : ℝ))⁻¹ else 0)
    (hSnn : ∀ b, 0 ≤ S b) (hS1 : ∑ b, S b = 1)
    (v ε : ℝ) (hSv : ∀ b ∈ Win, S b = v) (hSWin : ∑ b ∈ Win, S b = 1 - ε) :
    halfL1 S U = ε := by
  classical
  have hz : (0 : ℝ) < (Win.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hWin
  have hv : (Win.card : ℝ) * v = 1 - ε := by
    rw [← hSWin, Finset.sum_congr rfl hSv, Finset.sum_const, nsmul_eq_mul]
  have hεnn : 0 ≤ ε := by
    have hle : ∑ b ∈ Win, S b ≤ ∑ b, S b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hSnn b
    rw [hSWin, hS1] at hle; linarith
  have hin : ∀ b ∈ Win, |S b - U b| = ε / (Win.card : ℝ) := by
    intro b hb
    rw [hSv b hb, hU b, if_pos hb]
    have hrw : v - ((Win.card : ℝ))⁻¹ = -(ε / (Win.card : ℝ)) := by
      field_simp
      linarith [hv]
    rw [hrw, abs_neg, abs_of_nonneg (by positivity)]
  have hout : ∀ b ∈ Finset.univ \ Win, |S b - U b| = S b := by
    intro b hb
    have hb' : b ∉ Win := (Finset.mem_sdiff.1 hb).2
    rw [hU b, if_neg hb', sub_zero, abs_of_nonneg (hSnn b)]
  have hsumout : ∑ b ∈ Finset.univ \ Win, S b = ε := by
    have := Finset.sum_sdiff (f := S) (Finset.subset_univ Win)
    rw [hSWin, hS1] at this; linarith
  unfold halfL1
  rw [← Finset.sum_sdiff (f := fun b => |S b - U b|) (Finset.subset_univ Win),
    Finset.sum_congr rfl hout, Finset.sum_congr rfl hin, hsumout,
    Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

end AbstractTV

/-! ## §1b  Translation to `Hardness.FourToOne.Prelim.MixtureBounds`

The abstract part of Lemma 6.38 is `Hardness.FourToOne.criticalMixture_conditionalTV_le`, stated
with `condTV`, `blockFiber`, `prefixMap` and `piDensity`. This file uses
`halfL1`/`densMass`/`condDensity` instead, so that no `FDist.cond` and no nonemptiness proof
enters a statement. The two agree exactly, and this section proves the translation.

It also proves that total variation contracts under a pushforward (`halfL1_pushforward_le`).
Lemma 6.38 compares the whole advice tuple, while Definition 6.39 observes only its span `σ(𝒜)`;
the contraction lets the stronger comparison be applied to the weaker observable. -/

section MixtureAdapter

variable {Ω : Type*} [Fintype Ω]

/-- **Total variation contracts under a pushforward.**  Stated for unnormalised densities, so it
applies to conditional and unconditional laws alike, with no positivity hypothesis. -/
theorem halfL1_pushforward_le {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (f : α → γ) (p q : α → ℝ) :
    halfL1 (fun c => ∑ a ∈ Finset.univ.filter (fun a => f a = c), p a)
        (fun c => ∑ a ∈ Finset.univ.filter (fun a => f a = c), q a)
      ≤ halfL1 p q := by
  classical
  unfold halfL1
  have hstep : ∀ c : γ,
      |(∑ a ∈ Finset.univ.filter (fun a => f a = c), p a)
          - ∑ a ∈ Finset.univ.filter (fun a => f a = c), q a|
        ≤ ∑ a ∈ Finset.univ.filter (fun a => f a = c), |p a - q a| := by
    intro c
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset γ)) => hstep c
  rw [Finset.sum_fiberwise_of_maps_to
    (fun a (_ : a ∈ (Finset.univ : Finset α)) => Finset.mem_univ (f a))
    (fun a => |p a - q a|)] at hsum
  linarith

/-- `densMass` against a fibre event is the `blockFiber` sum of
`Hardness.FourToOne.Prelim.MixtureBounds`. The two `Finset.filter`s use different `Decidable`
instances (the classical one from `densMass`, the `DecidableEq 𝔅` one from `blockFiber`), so the
proof uses `congr` rather than `rfl`. -/
theorem densMass_eq_sum_blockFiber {𝔅 : Type*} [Fintype 𝔅] [DecidableEq 𝔅]
    (p : Ω → ℝ) (bl : Ω → 𝔅) (β₀ : 𝔅) :
    densMass p (fun x => bl x = β₀) = ∑ y ∈ blockFiber bl β₀, p y := by
  classical
  unfold densMass blockFiber
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp

/-- `condTV` is exactly `halfL1` of the two conditional densities. -/
theorem condTV_eq_halfL1_condDensity {𝔅 : Type*} [Fintype 𝔅] [DecidableEq 𝔅]
    (p F : Ω → ℝ) (bl : Ω → 𝔅) (β₀ : 𝔅) :
    condTV p bl F β₀
      = halfL1 (condDensity (fun x => p x * F x) (fun x => bl x = β₀))
          (condDensity p (fun x => bl x = β₀)) := by
  classical
  unfold condTV halfL1
  congr 1
  have hoff : ∀ x ∈ (Finset.univ : Finset Ω), x ∉ blockFiber bl β₀ →
      |condDensity (fun x => p x * F x) (fun x => bl x = β₀) x
        - condDensity p (fun x => bl x = β₀) x| = 0 := by
    intro x _ hx
    rw [mem_blockFiber] at hx
    simp [condDensity, hx]
  rw [← Finset.sum_subset (Finset.subset_univ (blockFiber bl β₀)) hoff]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hbx : bl x = β₀ := mem_blockFiber.1 hx
  rw [condDensity, condDensity, if_pos hbx, if_pos hbx,
    densMass_eq_sum_blockFiber, densMass_eq_sum_blockFiber]

/-- **The abstract part of Lemma 6.38, in terms of `densMass` and `halfL1`.**

`P` is the per-block reference law, `φ_i` the likelihood ratio for replacing block `i` by the
critical law, `K` a uniform bound on the `φ_i`, and `bl` the coordinatewise prefix map. The
conclusion is the `densMass`/`halfL1` form of `Hardness.FourToOne.criticalMixture_conditionalTV_le`:
a bound on the average, over the prefix tuple, of the conditional total variation between the
random-critical-index mixture and the reference product law. A prefix tuple of zero mass
contributes `0`. -/
theorem sum_densMass_mul_halfL1_criticalMixture_le
    {ι A 𝔅 : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype 𝔅] [DecidableEq 𝔅]
    [Nonempty ι] [Nonempty A]
    (P : ι → A → ℝ) (hPnn : ∀ i a, 0 ≤ P i a) (hP : ∀ i, ∑ a, P i a = 1)
    (bl : ι → A → 𝔅) (φ : ι → A → ℝ) (K : ℝ)
    (hφ0 : ∀ i a, 0 ≤ φ i a) (hφK : ∀ i a, φ i a ≤ K) (hφ1 : ∀ i, ∑ a, P i a * φ i a = 1) :
    ∑ β₀ : ι → 𝔅,
        densMass (fun x => piDensity P x * ((∑ i, φ i (x i)) / (Fintype.card ι : ℝ)))
            (fun x => prefixMap bl x = β₀)
          * halfL1
              (condDensity (fun x => piDensity P x * ((∑ i, φ i (x i)) / (Fintype.card ι : ℝ)))
                (fun x => prefixMap bl x = β₀))
              (condDensity (piDensity P) (fun x => prefixMap bl x = β₀))
      ≤ (1 / 2 : ℝ) * Real.sqrt ((K - 1) / (Fintype.card ι : ℝ)) := by
  classical
  refine le_trans (le_of_eq ?_) (criticalMixture_conditionalTV_le P hPnn hP bl φ K hφ0 hφK hφ1)
  refine Finset.sum_congr rfl fun β₀ _ => ?_
  rw [densMass_eq_sum_blockFiber, condTV_eq_halfL1_condDensity]

end MixtureAdapter

/-! ## §2  The window mass (the combinatorial half of Lemma 6.40)

The paper's proof of Lemma 6.40 rests on `P_{L ∈ Gr(V,ℓ₁)}[L ⊆ W | Q ⊆ L] ≥ 2^{-ℓ₁(w+1)}`. Here
it is `Grassmann.card_zoom_le_pow_mul_card_zoom_below` transported to `zoomProb`, with the sharper
exponent `c·(ℓ - q + 1)`, `q = dim Q`. -/

section WindowMass

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-- The zoom window, counted as a `Nat.card` of ambient submodules, is `Grassmann.zoom`. -/
theorem natCard_window_eq_card_zoom (ell : ℕ) (Q W : Submodule F2 V) :
    Nat.card {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W}
      = (zoom ell Q W).card := by
  classical
  rw [← Nat.card_congr (grZoomEquiv ell Q W)]
  show Nat.card (GrZoom V ell Q W) = _
  rw [GrZoom, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  exact Finset.filter_univ_mem _

/-- **The window-mass bound, `zoomProb` form.**  For `Q ≤ U ≤ W` with `U` of codimension `c` in
`W`, `dim Q = q ≤ ℓ ≤ dim U`,

  `P_{L ∈ Gr(V,ℓ)}[L ⊆ U | Q ⊆ L ⊆ W] ≥ 2^{-c(ℓ-q+1)}`.

The hypothesis `ell ≤ finrank U` is needed: without it the inner window is empty. -/
theorem pow_inv_le_zoomProb_below {ell q c : ℕ} {Q U W : Submodule F2 V}
    (hQU : Q ≤ U) (hUW : U ≤ W) (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U) :
    1 / (2 : ℝ) ^ (c * (ell - q + 1))
      ≤ zoomProb ell Q W (fun L => (L : Submodule F2 V) ≤ U) := by
  classical
  rw [zoomProb_eq_natCard_div ell Q W (fun L => L ≤ U)]
  have hnum : Nat.card {L : Submodule F2 V //
      (Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W) ∧ L ≤ U}
      = (zoom ell Q U).card := by
    rw [← natCard_window_eq_card_zoom ell Q U]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun L => ?_)
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, le_trans h3 hUW⟩, h3⟩
  rw [hnum, natCard_window_eq_card_zoom]
  have hcount := card_zoom_le_pow_mul_card_zoom_below hQU hUW hQ hq hU hdim
  have hne : (zoom ell Q W).Nonempty :=
    zoom_nonempty (le_trans hQU hUW) (by rw [hQ]; exact hq) (by omega)
  have hpos : (0 : ℝ) < ((zoom ell Q W).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hne
  rw [div_le_div_iff₀ (by positivity) hpos]
  have hc := (Nat.cast_le (α := ℝ)).2 hcount
  push_cast at hc
  linarith

end WindowMass

/-! ## §2b  Vectors in general position (the combinatorial core of Lemma 6.41)

Lemma 6.41 passes from a tuple of vectors to the subspace it spans, at the cost of the probability
that `q` fixed vectors spanning `Q` together with `ell - q` uniformly random ones fail to be
linearly independent. The count below is the union bound behind that error, stated in the
multiplied-out form `|Bad m| · 2ⁿ ≤ 2^{q+m} · 2^{nm}`, so that the induction involves no truncated
subtraction (`m - 1` and `ell - n` do not occur). -/

section IndepVectors

variable {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X] [Module.Finite F2 X]

omit [Module.Finite F2 X] in
/-- `|X| = 2ⁿ` for an `n`-dimensional `𝔽₂`-space. -/
theorem card_eq_two_pow_of_finrank {n : ℕ} (hn : Module.finrank F2 X = n) :
    Fintype.card X = 2 ^ n := by
  have h : Fintype.card X = Fintype.card F2 ^ Module.finrank F2 X :=
    Module.card_eq_pow_finrank (K := F2) (V := X)
  rw [h, ZMod.card, hn]

omit [AddCommGroup X] [Module F2 X] [Module.Finite F2 X] in
/-- Splitting a count over `Fin (m+1) → X` along the last coordinate.  This is the fibre
decomposition the union bound of Lemma 6.41 runs on. -/
theorem card_filter_snoc (m : ℕ) (P : (Fin (m + 1) → X) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card
      = ∑ c : Fin m → X, (Finset.univ.filter (fun v : X => P (Fin.snoc c v))).card := by
  classical
  let e : ((Fin m → X) × X) ≃ (Fin (m + 1) → X) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun b => (Fin.init b, b (Fin.last m))
      left_inv := by
        rintro ⟨c, v⟩
        simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := by
        intro b
        simp [Fin.snoc_init_self] }
  rw [Finset.card_filter, ← Equiv.sum_comp e (fun b => if P b then (1 : ℕ) else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_filter]
  rfl

/-- **The union bound of Lemma 6.41, counted.**  Write `Bad m` for the tuples `b : Fin m → X`
whose span, together with `Q`, fails to have the full dimension `q + m`. Then

  `|Bad m| · 2ⁿ ≤ 2^{q+m} · 2^{nm}`.

Dividing by the total count `2^{nm}` gives `P[bad] ≤ 2^{q+m-n}`, the form used in Lemma 6.41. -/
theorem card_bad_mul_card_le {n q : ℕ} (hn : Module.finrank F2 X = n)
    (Q : Submodule F2 X) (hQ : Module.finrank F2 Q = q) (m : ℕ) :
    (Finset.univ.filter (fun b : Fin m → X =>
        Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range b)) ≠ q + m)).card * 2 ^ n
      ≤ 2 ^ (q + m) * 2 ^ (n * m) := by
  classical
  induction m with
  | zero =>
      have hempty : (Finset.univ.filter (fun b : Fin 0 → X =>
          Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range b)) ≠ q + 0)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun b _ => ?_
        simp only [not_not]
        rw [Set.range_eq_empty b, Submodule.span_empty, sup_bot_eq, hQ]
        omega
      rw [hempty]
      simp
  | succ m ih =>
      have hcardX : Fintype.card X = 2 ^ n := card_eq_two_pow_of_finrank hn
      -- the per-fibre bound: either the prefix is already bad, or the new vector must land in the
      -- span the prefix already generates
      have hfib : ∀ c : Fin m → X,
          (Finset.univ.filter (fun v : X =>
              Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range (Fin.snoc c v)))
                ≠ q + (m + 1))).card
            ≤ (if Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range c)) ≠ q + m
                then 2 ^ n else 0) + 2 ^ (q + m) := by
        intro c
        by_cases hc : Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range c)) ≠ q + m
        · rw [if_pos hc]
          have hle := Finset.card_filter_le (Finset.univ : Finset X)
            (fun v : X => Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range (Fin.snoc c v)))
              ≠ q + (m + 1))
          rw [Finset.card_univ, hcardX] at hle
          exact le_trans hle (Nat.le_add_right _ _)
        · rw [if_neg hc, zero_add]
          push_neg at hc
          have hsub : (Finset.univ.filter (fun v : X =>
              Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range (Fin.snoc c v)))
                ≠ q + (m + 1)))
              ⊆ Finset.univ.filter
                  (fun v : X => v ∈ Q ⊔ Submodule.span F2 (Set.range c)) := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            by_contra hmem
            refine hv ?_
            have hrw : Q ⊔ Submodule.span F2 (Set.range (Fin.snoc c v))
                = (Q ⊔ Submodule.span F2 (Set.range c)) ⊔ Submodule.span F2 {v} := by
              rw [Fin.range_snoc, Submodule.span_insert]
              ac_rfl
            rw [hrw, Submodule.finrank_sup_span_singleton hmem, hc]
            omega
          calc (Finset.univ.filter (fun v : X =>
                Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range (Fin.snoc c v)))
                  ≠ q + (m + 1))).card
              ≤ (Finset.univ.filter
                  (fun v : X => v ∈ Q ⊔ Submodule.span F2 (Set.range c))).card :=
                Finset.card_le_card hsub
            _ = 2 ^ Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range c)) :=
                Grassmann.card_filter_mem_submodule _
            _ = 2 ^ (q + m) := by rw [hc]
      -- sum the fibre bounds
      have hcardFun : Fintype.card (Fin m → X) = 2 ^ (n * m) := by
        rw [Fintype.card_fun, hcardX, Fintype.card_fin, ← pow_mul]
      have hsum : (Finset.univ.filter (fun b : Fin (m + 1) → X =>
          Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range b)) ≠ q + (m + 1))).card
          ≤ (Finset.univ.filter (fun c : Fin m → X =>
              Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range c)) ≠ q + m)).card * 2 ^ n
            + 2 ^ (n * m) * 2 ^ (q + m) := by
        rw [card_filter_snoc]
        refine le_trans (Finset.sum_le_sum fun c _ => hfib c) ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardFun,
          smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      -- multiply through by `2ⁿ`
      have hpow1 : (2 : ℕ) ^ (q + (m + 1)) = 2 ^ (q + m) * 2 := by
        rw [show q + (m + 1) = (q + m) + 1 from by omega, pow_succ]
      have hpow2 : (2 : ℕ) ^ (n * (m + 1)) = 2 ^ (n * m) * 2 ^ n := by
        rw [Nat.mul_succ, pow_add]
      rw [hpow1, hpow2]
      calc (Finset.univ.filter (fun b : Fin (m + 1) → X =>
            Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range b)) ≠ q + (m + 1))).card * 2 ^ n
          ≤ ((Finset.univ.filter (fun c : Fin m → X =>
              Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range c)) ≠ q + m)).card * 2 ^ n
              + 2 ^ (n * m) * 2 ^ (q + m)) * 2 ^ n := Nat.mul_le_mul_right _ hsum
        _ = ((Finset.univ.filter (fun c : Fin m → X =>
              Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range c)) ≠ q + m)).card * 2 ^ n)
              * 2 ^ n + (2 ^ (n * m) * 2 ^ (q + m)) * 2 ^ n := by ring
        _ ≤ (2 ^ (q + m) * 2 ^ (n * m)) * 2 ^ n + (2 ^ (n * m) * 2 ^ (q + m)) * 2 ^ n :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
        _ = 2 ^ (q + m) * 2 * (2 ^ (n * m) * 2 ^ n) := by ring

omit [Module.Finite F2 X] in
/-- **The symmetry half of Lemma 6.41.**  The number of tuples of `m` vectors that together with
`Q` span a prescribed `L ⊇ Q` of dimension `q + m` is `2^{qm} · orderedBasisCount m`, independent
of `L`.

So, conditioned on the span having the full dimension `ell = q + m`, the subspace
`Q ⊔ span(b)` produced by a uniform tuple `b` is exactly uniform on the zoom window
`{L : Q ≤ L, dim L = ell}`. Together with `prob_not_linearIndependent_le` (the error half) this
is Lemma 6.41 in the form used by Lemma 6.42 and Proposition 6.45.

The proof passes to the quotient by `Q`: `Q ⊔ span(range b) = L` holds exactly when the image tuple
spans `L/Q` in `X ⧸ Q`, the fibres of `X → X ⧸ Q` on tuples have constant size `|Q|^m`
(`Grassmann.card_spanPreimage`), and the spanning tuples of a space of matching dimension are its
ordered bases (`Grassmann.card_spanTuple_eq`). -/
theorem card_sup_span_eq {m q ell : ℕ} {Q L : Submodule F2 X}
    (hQL : Q ≤ L) (hQ : Module.finrank F2 Q = q) (hL : Module.finrank F2 L = ell)
    (hm : q + m = ell) :
    Nat.card {b : Fin m → X // Q ⊔ Submodule.span F2 (Set.range b) = L}
      = 2 ^ (q * m) * Grassmann.orderedBasisCount m := by
  classical
  -- (1) the event is a spanning condition in the quotient
  have hiff : ∀ b : Fin m → X,
      (Q ⊔ Submodule.span F2 (Set.range b) = L)
        ↔ Submodule.span F2 (Set.range (fun i => Q.mkQ (b i))) = Submodule.map Q.mkQ L := by
    intro b
    constructor
    · intro h
      have := congrArg (Submodule.map Q.mkQ) h
      rwa [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
        ← Set.range_comp] at this
    · intro h
      refine Grassmann.eq_of_map_mkQ_eq le_sup_left hQL ?_
      rwa [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
        ← Set.range_comp]
  -- (2) the dimension of the image
  have hdim : Module.finrank F2 ↥(Submodule.map Q.mkQ L) = m := by
    have := Grassmann.finrank_map_mkQ hQL
    omega
  -- (3) the fibre count and the ordered-basis count
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  rw [Grassmann.card_spanPreimage Q.mkQ (Submodule.map Q.mkQ L)
    (by rw [Submodule.range_mkQ]; exact le_top)]
  rw [Grassmann.card_spanTuple_eq (Submodule.map Q.mkQ L) hdim]
  congr 1
  rw [Submodule.ker_mkQ, Grassmann.card_submodule_eq, hQ, ← pow_mul]

omit [Fintype X] [Module.Finite F2 X] in
/-- **Drawing from a subspace is drawing from the ambient space, once the target is fixed.**  For
`L ≤ W`, the tuples in `W` with `Q ⊔ span(b) = L` correspond bijectively to the ambient tuples with
the same property, since every such tuple lies in `L`.

In Lemma 6.41 the advice vectors are drawn from the zoom-out `W = 𝒱(ℰ)`, and this transfers
`card_sup_span_eq` from the ambient space to `W`. The error half `prob_not_linearIndependent_le`
has no fixed target, so there the denominator is `|W|^m`. -/
theorem card_sup_span_lift {m : ℕ} {W Q L : Submodule F2 X} (hL : L ≤ W) :
    Nat.card {b : Fin m → ↥W // Q ⊔ Submodule.span F2 (Set.range fun i => (b i : X)) = L}
      = Nat.card {b : Fin m → X // Q ⊔ Submodule.span F2 (Set.range b) = L} := by
  have hmemW : ∀ b : Fin m → X, Q ⊔ Submodule.span F2 (Set.range b) = L → ∀ i, b i ∈ W := by
    intro b hb i
    refine hL ?_
    rw [← hb]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  refine Nat.card_congr
    { toFun := fun b => ⟨fun i => (b.1 i : X), b.2⟩
      invFun := fun b => ⟨fun i => ⟨b.1 i, hmemW b.1 b.2 i⟩, b.2⟩
      left_inv := fun b => Subtype.ext (funext fun i => Subtype.ext rfl)
      right_inv := fun b => Subtype.ext (funext fun i => rfl) }

end IndepVectors

/-- **Lemma 6.41 of TR26-179**, its combinatorial core: `q` fixed vectors spanning `Q` together
with `ℓ - q` uniformly random vectors of an `n`-dimensional space fail to be linearly independent
with probability at most `2^{ℓ-n}`.

The `i`-th new vector falls in the span of its predecessors with probability `2^{i-n}`, and a union
bound over `i ∈ [q, ℓ)` gives `∑_{i=q}^{ℓ-1} 2^{i-n} ≤ 2^{ℓ-n}`. For `ℓ > n` the bound exceeds
`1`.

This is the error half of Lemma 6.41; its symmetry half, that off this event the span is exactly
uniform on the window, is `card_sup_span_eq` in §2b. -/
theorem prob_not_linearIndependent_le {X : Type*} [AddCommGroup X] [Module F2 X] [Fintype X]
    [Module.Finite F2 X] (n ell q : ℕ) (hn : Module.finrank F2 X = n) (hq : q ≤ ell)
    (Q : Submodule F2 X) (hQ : Module.finrank F2 Q = q) :
    unifProb (Fin (ell - q) → X)
        (fun b => Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range b)) ≠ ell)
      ≤ (2 : ℝ) ^ ((ell : ℤ) - n) := by
  classical
  have hell : q + (ell - q) = ell := by omega
  set m : ℕ := ell - q with hm
  have hcount := card_bad_mul_card_le hn Q hQ m
  rw [hell] at hcount
  rw [unifProb_eq_card_div]
  have hcardFun : Fintype.card (Fin m → X) = 2 ^ (n * m) := by
    rw [Fintype.card_fun, card_eq_two_pow_of_finrank hn, Fintype.card_fin, ← pow_mul]
  rw [hcardFun]
  have hcR : ((Finset.univ.filter (fun b : Fin m → X =>
      Module.finrank F2 ↥(Q ⊔ Submodule.span F2 (Set.range b)) ≠ ell)).card : ℝ)
        * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ell * (2 : ℝ) ^ (n * m) := by
    exact_mod_cast (Nat.cast_le (α := ℝ)).2 hcount
  have hden : (0 : ℝ) < (2 : ℝ) ^ (n * m) := by positivity
  have hnum : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hzp : (2 : ℝ) ^ ((ell : ℤ) - n) = (2 : ℝ) ^ ell / (2 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  rw [hzp, div_le_div_iff₀ (by exact_mod_cast hden) hnum]
  push_cast
  exact hcR

/-! ## §2c  Fibres of a uniform law

Lemma 6.41 compares the law of `L = Q ⊔ span(b)` for a uniform tuple `b` against the uniform law
on the zoom window, so it needs the two facts that make the fibre masses of a statistic under
`unifProb` a probability density: the fibres sum to one, and a sub-collection of them sums to the
probability of landing there. Both are the counting identity `Finset.card_eq_sum_card_fiberwise`,
divided by `|α|`.

They are stated for `unifProb` rather than `FDist.uniform`, so that only `sum_unifProb_fiberwise`
needs a `Nonempty` instance (on an empty `α` every fibre has mass `0` and the sum is `0`). -/

section UnifFibre

variable {α : Type*} [Fintype α] {β : Type*} [Fintype β] [DecidableEq β]

/-- Summing the fibre masses of a statistic over a sub-collection of its values gives the
probability of landing there. -/
theorem sum_unifProb_fiberwise_filter (f : α → β) (s : Finset β) :
    ∑ b ∈ s, unifProb α (fun a => f a = b) = unifProb α (fun a => f a ∈ s) := by
  classical
  rw [unifProb_eq_card_div, Finset.sum_congr rfl fun b _ => unifProb_eq_card_div α _,
    ← Finset.sum_div]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ.filter (fun a => f a ∈ s)) (t := s)
    (fun a ha => (Finset.mem_filter.1 ha).2)]
  push_cast
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; exact hb, h⟩, fun h => h.2⟩

/-- `unifProb` is invariant under propositional equality of the event. -/
theorem unifProb_congr {E F : α → Prop} (h : ∀ a, E a ↔ F a) : unifProb α E = unifProb α F := by
  have hEF : E = F := funext fun a => propext (h a)
  rw [hEF]

/-- The complementary event, on a nonempty sample space (on an empty one both sides are `0`). -/
theorem unifProb_not [Nonempty α] (E : α → Prop) :
    unifProb α (fun a => ¬ E a) = 1 - unifProb α E := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) E
  rw [Finset.card_univ] at hc
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcR : ((Finset.univ.filter E).card : ℝ)
      + ((Finset.univ.filter (fun a => ¬ E a)).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hc
  field_simp
  linarith

/-- The fibre masses of a statistic form a probability density. -/
theorem sum_unifProb_fiberwise [Nonempty α] (f : α → β) :
    ∑ b, unifProb α (fun a => f a = b) = 1 := by
  classical
  rw [sum_unifProb_fiberwise_filter f Finset.univ, unifProb_eq_card_div]
  have hcard : (Finset.univ.filter (fun a : α => f a ∈ (Finset.univ : Finset β)))
      = Finset.univ := by
    ext a; simp
  rw [hcard, Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

end UnifFibre

/-! ## §3  Markov

Corollary 6.44 is Markov's inequality applied to Lemma 6.42's bound, at the threshold
`t^{-1/8} = (t^{-1/4})^{1/2}`. The statement is for an arbitrary finite weighted average, so that
it also serves the three Markov steps of Claim 6.57. -/

section Markov

variable {β : Type*} [Fintype β]

/-- **Markov.**  If a nonnegative `X` has weighted average at most `a` under a probability
density `w`, then the `w`-mass of `{X ≥ b}` is at most `a / b`. -/
theorem markov_ge (w X : β → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hX : ∀ i, 0 ≤ X i) {a b : ℝ} (hb : 0 < b) (hav : ∑ i, w i * X i ≤ a) :
    ∑ i ∈ Finset.univ.filter (fun i => b ≤ X i), w i ≤ a / b := by
  classical
  have hkey : ∑ i ∈ Finset.univ.filter (fun i => b ≤ X i), w i * b
      ≤ ∑ i ∈ Finset.univ.filter (fun i => b ≤ X i), w i * X i := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hi).2 (hw i)
  have hsub : ∑ i ∈ Finset.univ.filter (fun i => b ≤ X i), w i * X i ≤ ∑ i, w i * X i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => mul_nonneg (hw i) (hX i)
  rw [← Finset.sum_mul] at hkey
  rw [le_div_iff₀ hb]
  linarith

/-- The complementary form: the `w`-mass of `{X < b}` is at least `1 − a/b`. -/
theorem markov_compl (w X : β → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) {a b : ℝ} (hb : 0 < b) (hav : ∑ i, w i * X i ≤ a) :
    1 - a / b ≤ ∑ i ∈ Finset.univ.filter (fun i => X i < b), w i := by
  classical
  have hsplit : (∑ i ∈ Finset.univ.filter (fun i => X i < b), w i)
      + ∑ i ∈ Finset.univ.filter (fun i => ¬ X i < b), w i = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hw1
  have hge : ∑ i ∈ Finset.univ.filter (fun i => ¬ X i < b), w i ≤ a / b := by
    have := markov_ge w X hw hX hb hav
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext i
    simp [not_lt]
  linarith

end Markov

/-! ## §3b  The numerical slack in Table 1 for Lemma 6.38

Lemma 6.38's bound is `½√((K-1)/t)`, with `K = 2^{18k²ℓ₁}` the size of one block's advice
alphabet (there is no factor `t` in that exponent; `ERRATA.md` E121). Lemma 6.42 therefore needs
`K ≤ √t`, i.e. `K² ≤ t`, from Condition 3.9.

Table 1 supplies it with large slack, because of the order of its rows: `ℓ₁` is fixed long before
`k`, and `k ≥ ε^{-C}exp(exp ℓ₂)` with `ℓ₂ ≥ Cq₂² ≥ C³ℓ₁⁴`, so `k` is doubly exponential in `ℓ₁`.
The lemmas below derive this from the fields of `Condition39`, and the final `example` checks it
at the witness `condition39Witness`. -/

section Numerics

variable {C : ℝ}

/-- `ℓ₁ ≤ ℓ₂`, via `q₂ ≥ Cℓ₁²` and `ℓ₂ ≥ Cq₂²` with `C ≥ 40` and `ℓ₁ ≥ 1`. -/
theorem cond39_ell₁_le_ell₂ (P : Condition39 C) : (P.ell₁ : ℝ) ≤ (P.ell₂ : ℝ) := by
  have hC1 : (1 : ℝ) ≤ C := P.one_le_C
  have hℓ₁ : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hq₂ : (P.ell₁ : ℝ) ≤ (P.q₂ : ℝ) := by nlinarith [P.q₂_ge]
  have hq₂1 : (1 : ℝ) ≤ (P.q₂ : ℝ) := le_trans hℓ₁ hq₂
  nlinarith [P.ell₂_ge]

/-- `ℓ₁ ≤ k`.  Table 1 chooses `k` after `ℓ₁` and makes it a double exponential in `ℓ₂ ≥ ℓ₁`. -/
theorem cond39_ell₁_le_k (P : Condition39 C) : (P.ell₁ : ℝ) ≤ (P.k : ℝ) := by
  have hℓ₂0 : (0 : ℝ) ≤ (P.ell₂ : ℝ) := Nat.cast_nonneg _
  have h1 : (P.ell₂ : ℝ) ≤ Real.exp (P.ell₂ : ℝ) := by
    have := Real.add_one_le_exp (P.ell₂ : ℝ); linarith
  have h2 : Real.exp (P.ell₂ : ℝ) ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) := Real.exp_le_exp.2 h1
  have hεC : (1 : ℝ) ≤ P.ε ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le
      (by linarith [P.C_pos])
  have h3 : Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ)) := by
    nlinarith [Real.exp_pos (Real.exp (P.ell₂ : ℝ))]
  have h4 := P.k_ge
  have h5 := cond39_ell₁_le_ell₂ P
  linarith

/-- `2 ≤ k`, from `k ≥ exp(exp ℓ₂) ≥ exp ℓ₂ + 1 ≥ 2`. -/
theorem cond39_two_le_k (P : Condition39 C) : (2 : ℝ) ≤ (P.k : ℝ) := by
  have hℓ₂0 : (0 : ℝ) ≤ (P.ell₂ : ℝ) := Nat.cast_nonneg _
  have he1 : (1 : ℝ) ≤ Real.exp (P.ell₂ : ℝ) := Real.one_le_exp hℓ₂0
  have h2 : Real.exp (P.ell₂ : ℝ) + 1 ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) :=
    Real.add_one_le_exp _
  have hεC : (1 : ℝ) ≤ P.ε ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le
      (by linarith [P.C_pos])
  have h3 : Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ P.ε ^ (-C) * Real.exp (Real.exp (P.ell₂ : ℝ)) := by
    nlinarith [Real.exp_pos (Real.exp (P.ell₂ : ℝ))]
  have h4 := P.k_ge
  linarith

/-- **The inequality Lemma 6.42's first error term needs**: `36 ℓ₁ ≤ C k²`.  This is what turns
`K = 2^{18k²ℓ₁}` into `K² ≤ exp(Ck⁴) ≤ t`. -/
theorem thirtySix_mul_ell₁_le_C_mul_sq_k (P : Condition39 C) :
    36 * (P.ell₁ : ℝ) ≤ C * (P.k : ℝ) ^ 2 := by
  have hC : (40 : ℝ) ≤ C := P.hC
  have hk2 : (2 : ℝ) ≤ (P.k : ℝ) := cond39_two_le_k P
  have hkℓ : (P.ell₁ : ℝ) ≤ (P.k : ℝ) := cond39_ell₁_le_k P
  have hℓ0 : (0 : ℝ) ≤ (P.ell₁ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **`K² ≤ t`.**  With `K = 2^{18k²ℓ₁}` this makes Lemma 6.38's `½√((K-1)/t)` at most
`½ t^{-1/4}`, so the paper's constants suffice at `C = 40`. -/
theorem rpow_two_thirtySix_le_t (P : Condition39 C) :
    (2 : ℝ) ^ (36 * (P.k : ℝ) ^ 2 * (P.ell₁ : ℝ)) ≤ (P.t : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (P.k : ℝ) := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ (P.ell₁ : ℝ) := Nat.cast_nonneg _
  have hz0 : (0 : ℝ) ≤ 36 * (P.k : ℝ) ^ 2 * (P.ell₁ : ℝ) := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hstep : (2 : ℝ) ^ (36 * (P.k : ℝ) ^ 2 * (P.ell₁ : ℝ))
      ≤ Real.exp (36 * (P.k : ℝ) ^ 2 * (P.ell₁ : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hz : 36 * (P.k : ℝ) ^ 2 * (P.ell₁ : ℝ) ≤ C * (P.k : ℝ) ^ 4 := by
    have h36 := thirtySix_mul_ell₁_le_C_mul_sq_k P
    nlinarith [sq_nonneg ((P.k : ℝ) ^ 2)]
  exact le_trans hstep (le_trans (Real.exp_le_exp.2 hz) P.t_ge)

/-- The bound `K² ≤ t` holds at `condition39Witness`, an inhabitant of `Condition39`. -/
example : (2 : ℝ) ^ (36 * (condition39Witness.k : ℝ) ^ 2 * (condition39Witness.ell₁ : ℝ))
    ≤ (condition39Witness.t : ℝ) := rpow_two_thirtySix_le_t condition39Witness

end Numerics

/-! ## §3c  Which alphabet the mixture of Lemma 6.38 runs on

Lemma 6.38's constant is `K = |𝒜_j|`, the size of one block's alphabet, and the argument depends
on which alphabet that is.

* The mixture runs on the per-block tensor tuple `(Fin 2ℓ₁ → 𝔽₂^{E_j}⊗𝔽₂^{E_j})`, after the
  critical block's vector advice is pushed through `Lvec`. Then
  `K = 2^{|E_j|² · 2ℓ₁} = 2^{18k²ℓ₁}` at `|E_j| = 3k`: the paper's constant, with no factor `t`
  (`card_tensorTuple_tripled`).
* On the whole `MixedAdvice` type with `P_j` the non-critical block law, the critical block's law
  is not absolutely continuous with respect to `P_c`: under `piAdvice c ℰ'` a non-critical block
  has `vector = 0` almost surely while the critical block has `vector` uniform. So no likelihood
  ratio `φ_c` with `∑ a, P c a * φ c a = 1` exists.
* On the whole `MixedAdvice` type with `P_j` uniform on both halves, absolute continuity holds,
  but `K` becomes `2^{|E_j| · advLength (2ℓ₁) s}`, i.e. `2^{3k · 2s(2^{2ℓ₁}-1)}`, doubly
  exponential in `ℓ₁`, which is too large for Lemma 6.42. -/

section BlockAlphabet

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A coordinate subspace has `2^{|S|}` points. -/
theorem card_coordSubspace (S : Finset κ) :
    Fintype.card ↥(coordSubspace S) = 2 ^ S.card := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(coordSubspace S))
  rw [h, ZMod.card, finrank_coordSubspace]

/-- The per-block alphabet of the corrected instantiation: `m` tensors supported on `E ×ˢ E`. -/
theorem card_tensorTuple (E : Finset κ) (m : ℕ) :
    Fintype.card (Fin m → ↥(coordSubspace (E ×ˢ E))) = 2 ^ (E.card ^ 2 * m) := by
  rw [Fintype.card_fun, card_coordSubspace, Fintype.card_fin, Finset.card_product, ← pow_mul]
  congr 1
  ring

end BlockAlphabet

/-- **The alphabet size.**  At Definition 6.29's parameters (one block's tripled set has `3k`
vertices, Definition 4.1, and the tensor half has `2ℓ₁` entries) the per-block tensor-tuple
alphabet has size exactly `2^{18k²ℓ₁}`. This is the paper's `K`, the alphabet of one block, with
no factor `t` in the exponent (`ERRATA.md` E121). -/
theorem card_tensorTuple_tripled {V : Type*} [Fintype V] [LinearOrder V]
    {H : Hypergraph3 V} {k : ℕ} (E : EdgeChoice H k) (ell₁ : ℕ) :
    Fintype.card (Fin (2 * ell₁) →
        ↥(coordSubspace ((tripledOf E).carrier ×ˢ (tripledOf E).carrier)))
      = 2 ^ (18 * k ^ 2 * ell₁) := by
  rw [card_tensorTuple, Tripled.card_carrier, tripledOf_numTriples]
  congr 1
  ring

/-! ## §3d  `σ(𝒜)` is a function of one tensor tuple per block

This section shows why the mixture of Lemma 6.38 may run on the tensor alphabet of §3c: after
pushing the critical block's vector advice through `Lvec`, only the resulting per-block tensor
tuple matters.

* `sigmaAdv_eq_sigmaOfTuple`: the advice enters `σ(𝒜)` only through the tuple, so the mixture may
  run on `Fin t → (Fin ℓ → 𝔽₂^{ι×ι})` rather than on `MixedAdvice`, avoiding the failure of
  absolute continuity described in §3c.
* `sigmaSub_eq_sigmaOfTuple`: the sub-advice span `Q = σ(𝒜_{[q₀]})` is the same function of the
  coordinatewise `q₀`-prefix of the tuple. So the observable of Lemma 6.38 is a `prefixMap` in the
  sense of `Hardness.FourToOne.Prelim.MixtureBounds`, with `b_j` the truncation `Fin q₀ ↪ Fin ℓ`.

Both hold because `Mvec` is blockwise and `Lvec` is linear in `u`. -/

section EffectiveTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The effective tensor tuple** of Definition 6.13's advice at critical index `c`: the advice
tensors off `c`, and at `c` the `Lvec`-images of the standard basis of `𝔽₂^ℓ`. -/
def effTensor {t ℓ q : ℕ} (c : Fin t) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    Fin t → Fin ℓ → F2Vec (ι × ι) :=
  fun j b => if j = c then Lvec ℓ s (A.vec c) (stdBasis b) else A.tensor j b

/-- The `b`-th row of a tensor tuple, assembled into the packet space: `∑_j block_j (T_j b)`.
At `T = effTensor c s A` this is `ρ(𝒜)_b` (`rhoAdv_eq_rowOfTuple`). -/
def rowOfTuple {t ℓ : ℕ} (T : Fin t → Fin ℓ → F2Vec (ι × ι)) (b : Fin ℓ) :
    F2Vec (Fin t × ι × ι) := ∑ j, block j (T j b)

/-- `σ` as a function of a tensor tuple alone: the span of its rows. -/
def sigmaOfTuple {t ℓ : ℕ} (T : Fin t → Fin ℓ → F2Vec (ι × ι)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  Submodule.span (ZMod 2) (Set.range (rowOfTuple T))

/-- The coordinatewise `q₀`-prefix of a tensor tuple, the `prefixMap` of Lemma 6.38. -/
def truncTuple {t ℓ : ℕ} {q₀ : ℕ} (h : q₀ ≤ ℓ) (T : Fin t → Fin ℓ → F2Vec (ι × ι)) :
    Fin t → Fin q₀ → F2Vec (ι × ι) := fun j b => T j (Fin.castLE h b)

theorem rowOfTuple_truncTuple {t ℓ q₀ : ℕ} (h : q₀ ≤ ℓ) (T : Fin t → Fin ℓ → F2Vec (ι × ι))
    (b : Fin q₀) : rowOfTuple (truncTuple h T) b = rowOfTuple T (Fin.castLE h b) := rfl

@[simp] theorem effTensor_crit {t ℓ q : ℕ} (c : Fin t) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (b : Fin ℓ) : effTensor c s A c b = Lvec ℓ s (A.vec c) (stdBasis b) := if_pos rfl

theorem effTensor_of_ne {t ℓ q : ℕ} {c j : Fin t} (s : ℕ) (A : MixedAdvice ι t ℓ q) (b : Fin ℓ)
    (hj : j ≠ c) : effTensor c s A j b = A.tensor j b := if_neg hj

/-- **Definition 6.14 through the effective tuple.**  `Mvec_{c}(𝒜, u)` is blockwise-uniform in the
tuple: the critical block's `Lvec` expands in the standard basis exactly like a non-critical
block, because `Lvec` is linear in `u`. -/
theorem Mvec_eq_effTensor {t ℓ q : ℕ} (c : Fin t) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (u : F2Vec (Fin ℓ)) :
    Mvec (critOne c) s A u = ∑ j, block j (∑ b : Fin ℓ, u b • effTensor c s A j b) := by
  classical
  have hLvec : Lvec ℓ s (A.vec c) u = ∑ b : Fin ℓ, u b • Lvec ℓ s (A.vec c) (stdBasis b) := by
    conv_lhs => rw [eq_sum_smul_stdBasis u]
    rw [← lvecLin_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, lvecLin_apply]
  have hcompl : (critOne c)ᶜ = Finset.univ.erase c := by
    ext j
    simp [critOne, Finset.mem_erase, Finset.mem_compl]
  rw [Mvec, Finset.sum_singleton, hcompl, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => ?_)
  · congr 1
    rw [hLvec]
    exact Finset.sum_congr rfl fun b _ => by rw [effTensor_crit]
  · congr 1
    exact Finset.sum_congr rfl fun b _ => by
      rw [effTensor_of_ne _ _ _ (Finset.ne_of_mem_erase hj)]

/-- Notation 6.15's `ρ(𝒜)` is the tuple's rows. -/
theorem rhoAdv_eq_rowOfTuple {t ℓ q : ℕ} (c : Fin t) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (b : Fin ℓ) : rhoAdv (critOne c) s A b = rowOfTuple (effTensor c s A) b := by
  classical
  rw [rhoAdv, Mvec_eq_effTensor, rowOfTuple]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_eq_single b]
  · simp [stdBasis]
  · intro b' _ hb'
    simp [stdBasis, Ne.symm hb']
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- **The advice enters `σ(𝒜)` only through the effective tensor tuple**, so Lemma 6.38's mixture
may run on the tensor alphabet of §3c. -/
theorem sigmaAdv_eq_sigmaOfTuple {t ℓ q : ℕ} (c : Fin t) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    sigmaAdv (critOne c) s A = sigmaOfTuple (effTensor c s A) := by
  rw [sigmaAdv_eq_span_rho, sigmaOfTuple]
  congr 1
  exact congrArg Set.range (funext (rhoAdv_eq_rowOfTuple c s A))

/-- The critical block's effective row: the `Lvec`-images of the standard basis of `𝔽₂^ℓ`. -/
def lvecRow (ℓ s : ℕ) {q : ℕ} (a : Fin q → F2Vec ι) : Fin ℓ → F2Vec (ι × ι) :=
  fun b => Lvec ℓ s a (stdBasis b)

/-- **The law of the effective tensor tuple is a product law with the critical block replaced.**
For `S` with `S j = E'_j` off the critical index `c`, pushing `uniformAdvice` forward by
`effTensor c s` gives the product law whose non-critical blocks are uniform on tensors supported in
`S_j ×ˢ S_j` and whose critical block is `critTensorLaw (E'_c) ℓ s q`.

This is the shape `criticalMixture_conditionalTV_le` takes at a fixed critical index. Two
consequences, both used by `sum_dinProb_mul_halfL1_sigmaLaw_le`:

* The un-thinned `ℰ` may be used as the reference at every block, since Definition 6.8 thins only
  the critical block; so the reference law does not depend on the thinning, and is a product law
  once the Alice packet is fixed.
* Absolute continuity holds by shape: the replacement is a `Function.update` on the tensor
  coordinate, where the reference law has full support. On `MixedAdvice` the same update moves
  mass onto the vector half, where the reference has none (§3c). -/
theorem map_effTensor_uniformAdvice {t ℓ q : ℕ} (c : Fin t) (Es' S : Fin t → Finset ι)
    (hS : ∀ j, j ≠ c → S j = Es' j) (s : ℕ) :
    (uniformAdvice (ι := ι) (t := t) (ℓ := ℓ) (q := q) (critOne c) Es').map (effTensor c s)
      = (FDist.pi fun j : Fin t => FDist.iid (uniformCoord (S j ×ˢ S j)) ℓ).bind fun tn =>
          (FDist.iid (uniformCoord (Es' c)) q).map fun a =>
            Function.update tn c (lvecRow ℓ s a) := by
  classical
  rw [← FDist.bind_pure_comp, uniformAdvice_critOne_bind c Es' S hS]
  refine congrArg _ (funext fun tn => ?_)
  rw [← FDist.bind_pure_comp]
  refine congrArg _ (funext fun a => ?_)
  refine congrArg _ ?_
  funext j b
  by_cases hj : j = c
  · subst hj
    simp [lvecRow]
  · rw [effTensor_of_ne _ _ _ hj]
    simp [Function.update_of_ne hj]

/-- **Step 2 of the covering argument, as a probability identity.**  An event that reads the
advice only through its effective tensor tuple (by `sigmaAdv_eq_sigmaOfTuple` and
`sigmaSub_eq_sigmaOfTuple`, every event of §6.4 does) has the same probability under
`𝒜_c(ℰ',ℓ,s)` as under the product law with one block replaced.

This moves the estimate from `MixedAdvice`, where absolute continuity fails (§3c), to the tensor
alphabet, where the mean-one condition `hφ1` holds (`sum_refTensorLaw_mul_densityAgainstRef`). The
hypothesis `∀ j ≠ c, S j = ℰ'_j` is that of `map_effTensor_uniformAdvice`; at a `𝒥_in`-sample it
holds with `S = ℰ` by the first clause of `support_innerJoint`, because Definition 6.8 does not thin
off the critical index. -/
theorem dinProb_uniformAdvice_effTensor {t ℓ q : ℕ} (c : Fin t) (Es' S : Fin t → Finset ι)
    (hS : ∀ j, j ≠ c → S j = Es' j) (s : ℕ) (Ev : (Fin t → Fin ℓ → F2Vec (ι × ι)) → Prop) :
    dinProb (uniformAdvice (ι := ι) (t := t) (ℓ := ℓ) (q := q) (critOne c) Es')
        (fun A => Ev (effTensor c s A))
      = dinProb ((FDist.pi fun j : Fin t => FDist.iid (uniformCoord (S j ×ˢ S j)) ℓ).bind fun tn =>
          (FDist.iid (uniformCoord (Es' c)) q).map fun a =>
            Function.update tn c (lvecRow ℓ s a)) Ev := by
  classical
  rw [← dinProb_map _ (effTensor c s) Ev, map_effTensor_uniformAdvice c Es' S hS s]

/-! ### The critical block's likelihood ratio

The three hypotheses `criticalMixture_conditionalTV_le` asks of `φ_c`, proved for the replacement
law of `map_effTensor_uniformAdvice`. The mean-one condition `hφ1` fails on `MixedAdvice` (§3c);
here it follows from the `lvecRow` pushforward via `critTensorLaw_absolutelyContinuous`, which is
`Lvec_mem_coordSubspace` together with `E' ⊆ E`. -/

/-- The reference law at one block: `ℓ` iid uniform tensors supported in `E ×ˢ E`. -/
def refTensorLaw (E : Finset ι) (ℓ : ℕ) : FDist (Fin ℓ → F2Vec (ι × ι)) :=
  FDist.iid (uniformCoord (E ×ˢ E)) ℓ

/-- The critical block's law: the `Lvec`-pushforward of `q` iid uniform vectors of `𝔽₂^{E'}`,
i.e. the law of the critical coordinate of `map_effTensor_uniformAdvice`. -/
def critTensorLaw (S : Finset ι) (ℓ s q : ℕ) : FDist (Fin ℓ → F2Vec (ι × ι)) :=
  (FDist.iid (uniformCoord S) q).map (lvecRow ℓ s)

/-- The reference law's support: tuples supported in `E ×ˢ E`, each with mass `2^{-|E|²ℓ}`. -/
theorem refTensorLaw_p_ne_zero_iff (E : Finset ι) {ℓ : ℕ} (T : Fin ℓ → F2Vec (ι × ι)) :
    (refTensorLaw E ℓ).p T ≠ 0 ↔ ∀ b, SupportedIn (E ×ˢ E) (T b) := by
  classical
  rw [refTensorLaw, FDist.iid_apply_pointwise, Finset.prod_ne_zero_iff]
  constructor
  · intro h b
    have hb := h b (Finset.mem_univ b)
    rw [uniformCoord_apply] at hb
    by_contra hsupp
    exact hb (by rw [if_neg hsupp])
  · intro h b _
    rw [uniformCoord_apply, if_pos (h b)]
    positivity

/-- **Absolute continuity.**  Every tuple in the support of the critical law is in the support of
the reference: `Lvec` outputs are supported in `E' ×ˢ E'` (`Lvec_mem_coordSubspace`) and
`E' ⊆ E`. -/
theorem critTensorLaw_absolutelyContinuous {E S : Finset ι} (hSE : S ⊆ E) {ℓ s q : ℕ}
    {T : Fin ℓ → F2Vec (ι × ι)} (h : (critTensorLaw S ℓ s q).p T ≠ 0) :
    (refTensorLaw E ℓ).p T ≠ 0 := by
  classical
  rw [critTensorLaw] at h
  obtain ⟨a, ha, haeq⟩ := exists_of_map_p_ne_zero h
  rw [FDist.iid_apply_pointwise, Finset.prod_ne_zero_iff] at ha
  have hmem : ∀ m, advEntry a m ∈ coordSubspace S := by
    intro m
    rw [advEntry]
    split
    · exact mem_coordSubspace_of_uniformCoord_pos (ha _ (Finset.mem_univ _))
    · exact Submodule.zero_mem _
  rw [refTensorLaw_p_ne_zero_iff]
  intro b
  rw [supportedIn_iff, ← haeq, lvecRow]
  exact coordSubspace_mono (Finset.product_subset_product hSE hSE)
    (Lvec_mem_coordSubspace hmem (stdBasis b))

/-- The likelihood ratio `ν(T) / ref(T)` of a law `ν` against the reference law, set to `0` where
the reference vanishes. It is stated for an arbitrary `ν` because the critical block's law in
`D_in^+` is a mixture over the thinning: `E'_c` is random, so `φ_c` is an average of
`critTensorLaw` densities. -/
def densityAgainstRef (E : Finset ι) (ℓ : ℕ) (ν : FDist (Fin ℓ → F2Vec (ι × ι)))
    (T : Fin ℓ → F2Vec (ι × ι)) : ℝ :=
  if (refTensorLaw E ℓ).p T = 0 then 0 else ((ν.p T : ℝ) / ((refTensorLaw E ℓ).p T : ℝ))

/-- The likelihood ratio of the critical block against the reference.  This is Lemma 6.38's `φ_c`
at a fixed thinning. -/
def critDensity (E S : Finset ι) (ℓ s q : ℕ) : (Fin ℓ → F2Vec (ι × ι)) → ℝ :=
  densityAgainstRef E ℓ (critTensorLaw S ℓ s q)

theorem densityAgainstRef_nonneg (E : Finset ι) (ℓ : ℕ) (ν : FDist (Fin ℓ → F2Vec (ι × ι)))
    (T : Fin ℓ → F2Vec (ι × ι)) : 0 ≤ densityAgainstRef E ℓ ν T := by
  rw [densityAgainstRef]
  split
  · exact le_rfl
  · positivity

theorem critDensity_nonneg (E S : Finset ι) (ℓ s q : ℕ) (T : Fin ℓ → F2Vec (ι × ι)) :
    0 ≤ critDensity E S ℓ s q T := densityAgainstRef_nonneg _ _ _ _

/-- If `ν` is absolutely continuous with respect to the reference, the reference times the ratio is
`ν`, pointwise. -/
theorem refTensorLaw_mul_densityAgainstRef {E : Finset ι} {ℓ : ℕ}
    {ν : FDist (Fin ℓ → F2Vec (ι × ι))}
    (hac : ∀ T, ν.p T ≠ 0 → (refTensorLaw E ℓ).p T ≠ 0) (T : Fin ℓ → F2Vec (ι × ι)) :
    ((refTensorLaw E ℓ).p T : ℝ) * densityAgainstRef E ℓ ν T = (ν.p T : ℝ) := by
  rw [densityAgainstRef]
  by_cases h : (refTensorLaw E ℓ).p T = 0
  · rw [if_pos h, h]
    have hc0 : ν.p T = 0 := by
      by_contra hc
      exact hac T hc h
    rw [hc0]
    simp
  · rw [if_neg h, mul_div_cancel₀]
    exact_mod_cast h

theorem refTensorLaw_mul_critDensity {E S : Finset ι} (hSE : S ⊆ E) {ℓ s q : ℕ}
    (T : Fin ℓ → F2Vec (ι × ι)) :
    ((refTensorLaw E ℓ).p T : ℝ) * critDensity E S ℓ s q T = ((critTensorLaw S ℓ s q).p T : ℝ) :=
  refTensorLaw_mul_densityAgainstRef (fun _ h => critTensorLaw_absolutelyContinuous hSE h) T

/-- **`hφ1`: the likelihood ratio has mean one under the reference**, for `ν` absolutely continuous
with respect to the reference. -/
theorem sum_refTensorLaw_mul_densityAgainstRef {E : Finset ι} {ℓ : ℕ}
    {ν : FDist (Fin ℓ → F2Vec (ι × ι))}
    (hac : ∀ T, ν.p T ≠ 0 → (refTensorLaw E ℓ).p T ≠ 0) :
    ∑ T : Fin ℓ → F2Vec (ι × ι),
        ((refTensorLaw E ℓ).p T : ℝ) * densityAgainstRef E ℓ ν T = 1 := by
  classical
  rw [Finset.sum_congr rfl fun T _ => refTensorLaw_mul_densityAgainstRef hac T]
  exact_mod_cast congrArg (fun x : NNReal => (x : ℝ)) ν.mass_one

theorem sum_refTensorLaw_mul_critDensity {E S : Finset ι} (hSE : S ⊆ E) (ℓ s q : ℕ) :
    ∑ T : Fin ℓ → F2Vec (ι × ι),
        ((refTensorLaw E ℓ).p T : ℝ) * critDensity E S ℓ s q T = 1 :=
  sum_refTensorLaw_mul_densityAgainstRef (fun _ h => critTensorLaw_absolutelyContinuous hSE h)

/-- The reference is uniform on its support, so a point of it has mass `2^{-|E|²ℓ}`. -/
theorem refTensorLaw_apply_of_ne_zero {E : Finset ι} {ℓ : ℕ} {T : Fin ℓ → F2Vec (ι × ι)}
    (h : (refTensorLaw E ℓ).p T ≠ 0) :
    ((refTensorLaw E ℓ).p T : ℝ) = ((2 : ℝ) ^ (E.card ^ 2 * ℓ))⁻¹ := by
  classical
  have hsupp : ∀ b, SupportedIn (E ×ˢ E) (T b) := (refTensorLaw_p_ne_zero_iff E T).1 h
  have hvalN : (refTensorLaw E ℓ).p T = ((2 : NNReal) ^ (E.card ^ 2 * ℓ))⁻¹ := by
    rw [refTensorLaw, FDist.iid_apply_pointwise,
      Finset.prod_congr rfl fun b _ => by rw [uniformCoord_apply, if_pos (hsupp b)],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      inv_pow, ← pow_mul]
    congr 2
    ring
  rw [hvalN]
  push_cast
  ring

/-- **`hφK`: the likelihood ratio is at most the size of one block's alphabet**, `K = 2^{|E|²ℓ}`,
which is `2^{18k²ℓ₁}` at `|E| = 3k` (`card_tensorTuple_tripled`). The reference is uniform on its
support, so the bound is `1 / (mass of a point)`, as in `density_le_card_of_uniform`. -/
theorem densityAgainstRef_le (E : Finset ι) (ℓ : ℕ) (ν : FDist (Fin ℓ → F2Vec (ι × ι)))
    (T : Fin ℓ → F2Vec (ι × ι)) : densityAgainstRef E ℓ ν T ≤ 2 ^ (E.card ^ 2 * ℓ) := by
  classical
  rw [densityAgainstRef]
  by_cases h : (refTensorLaw E ℓ).p T = 0
  · rw [if_pos h]
    positivity
  · rw [if_neg h]
    have hnum : (ν.p T : ℝ) ≤ 1 := by
      have h1 : ν.p T ≤ 1 := by
        rw [← ν.mass_one]
        exact Finset.single_le_sum (f := ν.p) (fun _ _ => zero_le') (Finset.mem_univ T)
      exact_mod_cast h1
    rw [refTensorLaw_apply_of_ne_zero h,
      div_le_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (E.card ^ 2 * ℓ))⁻¹),
      mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ (E.card ^ 2 * ℓ)) ≠ 0)]
    exact hnum

theorem critDensity_le (E S : Finset ι) (ℓ s q : ℕ) (T : Fin ℓ → F2Vec (ι × ι)) :
    critDensity E S ℓ s q T ≤ 2 ^ (E.card ^ 2 * ℓ) := densityAgainstRef_le _ _ _ _

/-- **The density of "product law, one block replaced".**  The pmf of
`(FDist.pi P).bind (fun tn => ν.map (Function.update tn c ·))` at `x` is
`ν(x c) · ∏_{j ≠ c} P_j(x j)`: the replaced coordinate contributes `ν`, every other coordinate its
reference factor. Together with the average over a uniform `c` this gives step (ii). It is stated
for an abstract alphabet and replacement law. -/
theorem bind_pi_map_update_apply {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (P : κ' → FDist Ω) (c : κ') (ν : FDist Ω) (x : κ' → Ω) :
    ((FDist.pi P).bind fun tn => ν.map fun T => Function.update tn c T).p x
      = ν.p (x c) * ∏ j ∈ Finset.univ.erase c, (P j).p (x j) := by
  classical
  have hQ : ∀ tn : κ' → Ω, (∀ j, j ≠ c → tn j = x j) ↔ Function.update tn c (x c) = x := by
    intro tn
    constructor
    · intro h
      funext j
      by_cases hj : j = c
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]; exact h j hj
    · intro h j hj
      have := congrFun h j
      rwa [Function.update_of_ne hj] at this
  have hinner : ∀ tn : κ' → Ω,
      (ν.map fun T => Function.update tn c T).p x
        = (if ∀ j, j ≠ c → tn j = x j then ν.p (x c) else 0) := by
    intro tn
    rw [FDist.map_apply]
    by_cases hoff : ∀ j, j ≠ c → tn j = x j
    · rw [if_pos hoff, FDist.probNNReal_congr ν (F := fun a => a = x c) ?_]
      · exact FDist.probNNReal_singleton ν (x c)
      · intro a
        constructor
        · intro hupd
          have := congrFun hupd c
          rwa [Function.update_self] at this
        · rintro rfl
          exact (hQ tn).1 hoff
    · rw [if_neg hoff, FDist.probNNReal]
      refine Finset.sum_eq_zero fun T _ => if_neg fun hupd => hoff fun j hj => ?_
      have := congrFun hupd j
      rwa [Function.update_of_ne hj] at this
  rw [FDist.bind_apply, Finset.sum_congr rfl fun tn _ => by rw [hinner tn]]
  have hsum : (∑ tn : κ' → Ω,
        (FDist.pi P).p tn * if ∀ j, j ≠ c → tn j = x j then ν.p (x c) else 0)
      = (FDist.pi P).probNNReal (fun tn => Function.update tn c (x c) = x) * ν.p (x c) := by
    rw [FDist.probNNReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun tn _ => ?_
    by_cases h : ∀ j, j ≠ c → tn j = x j
    · rw [if_pos h, if_pos ((hQ tn).1 h)]
    · rw [if_neg h, if_neg (fun hc => h ((hQ tn).2 hc)), mul_zero, zero_mul]
  rw [hsum, FDist.pi_probNNReal_update_eq P c (x c) x rfl,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  have hc1 : (P c).probNNReal (fun v => if c = c then True else v = x c) = 1 := by
    rw [FDist.probNNReal_congr (P c) (F := fun _ => True) (fun v => by simp)]
    exact FDist.probNNReal_true _
  have herase : ∀ j ∈ Finset.univ.erase c,
      (P j).probNNReal (fun v => if j = c then True else v = x j) = (P j).p (x j) := by
    intro j hj
    have hjc : j ≠ c := Finset.ne_of_mem_erase hj
    rw [FDist.probNNReal_congr (P j) (F := fun v => v = x j) (fun v => by simp [hjc])]
    exact FDist.probNNReal_singleton _ _
  rw [hc1, one_mul, Finset.prod_congr rfl herase, mul_comm]

/-- **Step (ii-a).**  If `ν` is absolutely continuous with respect to the reference at block `c`,
the law of the product reference with block `c` replaced by `ν` has density
`piDensity P x · φ_c (x c)`, where `φ_c = densityAgainstRef (E c) ℓ ν`. This is the integrand of
`criticalMixture_conditionalTV_le` at a fixed critical index; averaging over a uniform `c` turns
`φ_c` into `(∑_i φ_i)/t`. -/
theorem bind_pi_map_update_eq_piDensity_mul {t' : ℕ} (E : Fin t' → Finset ι) (ℓ : ℕ)
    (c : Fin t') {ν : FDist (Fin ℓ → F2Vec (ι × ι))}
    (hac : ∀ T, ν.p T ≠ 0 → (refTensorLaw (E c) ℓ).p T ≠ 0)
    (x : Fin t' → Fin ℓ → F2Vec (ι × ι)) :
    (((FDist.pi fun j => refTensorLaw (E j) ℓ).bind fun tn =>
          ν.map fun T => Function.update tn c T).p x : ℝ)
      = piDensity (fun j T => ((refTensorLaw (E j) ℓ).p T : ℝ)) x
          * densityAgainstRef (E c) ℓ ν (x c) := by
  classical
  rw [bind_pi_map_update_apply]
  push_cast
  rw [piDensity, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  have key := refTensorLaw_mul_densityAgainstRef hac (x c)
  linear_combination (-(∏ a ∈ Finset.univ.erase c, ((refTensorLaw (E a) ℓ).p (x a) : ℝ))) * key

/-! #### Step (ii-b): averaging out the thinning, and the uniform critical index

Two averages separate the fixed-`c`, fixed-thinning density above from the integrand of
`criticalMixture_conditionalTV_le`: `densityAgainstRef` is affine in the replacement law, so a
mixture of replacements has the mixture of densities, and a uniform critical index turns the single
`φ_c` into `(∑_i φ_i)/t`. -/

/-- Absolute continuity passes to a mixture: if every component of `μ.bind ν` is absolutely
continuous with respect to the reference, so is the mixture. This is used to average out the random
thinning: `E'_c` is not fixed, so `φ_c` is a mixture of `critTensorLaw` densities. -/
theorem absolutelyContinuous_bind {X : Type*} [Fintype X] {E : Finset ι} {ℓ : ℕ} (μ : FDist X)
    (ν : X → FDist (Fin ℓ → F2Vec (ι × ι)))
    (hac : ∀ y T, (ν y).p T ≠ 0 → (refTensorLaw E ℓ).p T ≠ 0) (T : Fin ℓ → F2Vec (ι × ι))
    (h : (μ.bind ν).p T ≠ 0) : (refTensorLaw E ℓ).p T ≠ 0 := by
  obtain ⟨y, -, hy⟩ := exists_of_bind_p_ne_zero h
  exact hac y T hy

/-- **`densityAgainstRef` is affine in the replacement law.**  So the density of a mixture is the
mixture of the densities, and the thinning average may be taken either before or after forming
`φ_c`. -/
theorem densityAgainstRef_bind {X : Type*} [Fintype X] (E : Finset ι) (ℓ : ℕ) (μ : FDist X)
    (ν : X → FDist (Fin ℓ → F2Vec (ι × ι))) (T : Fin ℓ → F2Vec (ι × ι)) :
    densityAgainstRef E ℓ (μ.bind ν) T
      = ∑ y, (μ.p y : ℝ) * densityAgainstRef E ℓ (ν y) T := by
  classical
  rw [densityAgainstRef]
  by_cases h : (refTensorLaw E ℓ).p T = 0
  · rw [if_pos h]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    rw [densityAgainstRef, if_pos h, mul_zero]
  · rw [if_neg h, FDist.bind_apply]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [densityAgainstRef, if_neg h, mul_div_assoc]

/-- **Step (ii-b), the abstract part.**  If each `ν i` is absolutely continuous with respect to the
reference at block `i`, then with a uniform critical index the law of the effective tensor tuple
has density `piDensity P x · (∑_i φ_i (x_i)) / t`, with `φ_i = densityAgainstRef (E i) ℓ (ν i)`.
This is the integrand of `criticalMixture_conditionalTV_le`.

The `1/t` comes from the uniform index; `K` stays at the size of one block's alphabet
(`densityAgainstRef_le`). -/
theorem uniform_bind_pi_map_update_eq {t' : ℕ} [NeZero t'] (E : Fin t' → Finset ι) (ℓ : ℕ)
    (ν : Fin t' → FDist (Fin ℓ → F2Vec (ι × ι)))
    (hac : ∀ i T, (ν i).p T ≠ 0 → (refTensorLaw (E i) ℓ).p T ≠ 0)
    (x : Fin t' → Fin ℓ → F2Vec (ι × ι)) :
    ((((FDist.uniform (Fin t')).bind fun c =>
          (FDist.pi fun j => refTensorLaw (E j) ℓ).bind fun tn =>
            (ν c).map fun T => Function.update tn c T)).p x : ℝ)
      = piDensity (fun j T => ((refTensorLaw (E j) ℓ).p T : ℝ)) x
          * ((∑ i, densityAgainstRef (E i) ℓ (ν i) (x i)) / (Fintype.card (Fin t') : ℝ)) := by
  classical
  rw [FDist.bind_apply]
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [FDist.uniform_apply, bind_pi_map_update_eq_piDensity_mul E ℓ c (hac c) x]
  push_cast
  ring

/-- **The sub-advice span is the same function of the tuple's `q₀`-prefix.**  So Lemma 6.38's
observable `Q = σ(𝒜_{[q₀]})` factors through a `prefixMap` in the sense of
`Hardness.FourToOne.Prelim.MixtureBounds`, with `b_j` the truncation `Fin q₀ ↪ Fin ℓ` at every
block. -/
theorem sigmaSub_eq_sigmaOfTuple {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ} (c : Fin t)
    (ell₁ s q₀ : ℕ) (h : q₀ ≤ 2 * ell₁)
    (A : MixedAdvice (VertexIndex V k) t (2 * ell₁) (advLength (2 * ell₁) s)) :
    sigmaSub c ell₁ s q₀ h A = sigmaOfTuple (truncTuple h (effTensor c s A)) := by
  classical
  rw [sigmaSub, ← Mspan_lowSpace (critOne c) s h (advLength_sub_le h) le_rfl A,
    Mspan_lowSpace_eq_span_rho, sigmaOfTuple]
  congr 1
  refine congrArg Set.range (funext fun b => ?_)
  rw [rowOfTuple_truncTuple, ← rhoAdv_eq_rowOfTuple]

end EffectiveTensor

/-! ## §5  Definitions 6.37, 6.39, 6.43 and the statements of §6.4.1

The two laws compared by Definition 6.39 are represented as densities on the ambient submodules of
`𝒱(ℰ)`, not as `FDist`s: the `D_in^+` side is a conditional probability and the uniform side is a
`zoomProb`, and they have no common `Fintype` structure to be `FDist`s over. `halfL1` from §1 is
the comparison, and the fibre lemmas of §2c make the `D_in^+` side a density. -/

section BlockA

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A `Fintype` instance for the subspaces of the ambient packet space, needed to sum a density
over them. It is local to this file; `Hardness.FourToOne.Inner.ColumnSpace` has its own local
copy. -/
local instance instFintypeSubmoduleCovering {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Fintype (Submodule (ZMod 2) (F2Vec κ)) := by
  classical
  have : Finite (Submodule (ZMod 2) (F2Vec κ)) :=
    Finite.of_injective (fun p : Submodule (ZMod 2) (F2Vec κ) => (p : Set (F2Vec κ)))
      SetLike.coe_injective
  exact Fintype.ofFinite _

/-- **Definition 6.39(1)**: the law of `L = σ(𝒜_{[ℓ]})` under `D_in^+` conditioned on `C`,
as a density on the ambient submodules of the packet space.

`C` is left as a parameter because §6.4 conditions on the Alice-packet (Lemma 6.38), on the
Alice-packet together with `Q` (Definition 6.39), and on those together with the window event
`L ⊆ W` (Lemma 6.40); all three are instances. -/
def sigmaLaw {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (C : DinSample H k t → Prop) (L : Submodule (ZMod 2) (PacketVec V k t)) : ℝ :=
  dinCond μ C (fun z => z.1.2.2 = L)

theorem sigmaLaw_nonneg {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (C : DinSample H k t → Prop) (L : Submodule (ZMod 2) (PacketVec V k t)) :
    0 ≤ sigmaLaw μ C L := dinCond_nonneg _ _ _

theorem sum_sigmaLaw {H : Hypergraph3 V} {k t : ℕ} (μ : FDist (DinSample H k t))
    (C : DinSample H k t → Prop) (hC : 0 < dinProb μ C) :
    ∑ L, sigmaLaw μ C L = 1 :=
  sum_dinCond_fiberwise μ C (fun z => z.1.2.2) hC

/-- **Definition 6.39(2)**: the uniform law on `{L ∈ Gr(𝒱(ℰ),ℓ) : Q ⊆ L ⊆ W}`, as a density on
the ambient submodules. It is `0` off the window, and `0` everywhere when the window is empty
(the `unifProb` convention of `Hardness.FourToOne.Prelim.Grassmann`). -/
def unifWindowLaw {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ} (ell : ℕ)
    (Q W L : Submodule (ZMod 2) (PacketVec V k t)) : ℝ :=
  zoomProb ell Q W (fun K => (K : Submodule F2 (PacketVec V k t)) = L)

theorem unifWindowLaw_nonneg {k t : ℕ} (ell : ℕ)
    (Q W L : Submodule (ZMod 2) (PacketVec V k t)) : 0 ≤ unifWindowLaw ell Q W L :=
  zoomProb_nonneg _ _ _ _

/-- **Definitions 6.37/6.39**: `TVD_{ℰ,𝒰,W}(Q)`, the half-`L¹` distance between `sigmaLaw μ C`
and `unifWindowLaw ell Q W`, with the paper's convention that a null conditioning gives the
value `1`.

Taking `W = 𝒱(ℰ)` gives `TVD_{ℰ,𝒰}(Q)`. The paper's `TVD_{ℰ,𝒰}(B)` of Definition 6.37 is the
same quantity with `ρ` in place of `σ`; it is not defined separately, since Lemma 6.41 converts
between them and is stated below in the `σ` form. -/
def tvdWindow {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ) (μ : FDist (DinSample H k t))
    (C : DinSample H k t → Prop) (Q W : Submodule (ZMod 2) (PacketVec V k t)) : ℝ :=
  if dinProb μ C = 0 then 1
  else halfL1 (sigmaLaw μ C) (unifWindowLaw ell Q W)

theorem tvdWindow_nonneg {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ) (μ : FDist (DinSample H k t))
    (C : DinSample H k t → Prop) (Q W : Submodule (ZMod 2) (PacketVec V k t)) :
    0 ≤ tvdWindow ell μ C Q W := by
  unfold tvdWindow
  split
  · norm_num
  · exact halfL1_nonneg _ _

/-- **Definition 6.43**: `Q` is *smooth* for `(ℰ,𝒰)` when `TVD_{ℰ,𝒰}(Q) ≤ t^{-1/8}`.

The zoom-out is `𝒱(ℰ)`, i.e. `alicePacketSpace pa`, and the conditioning is on the Alice-packet
together with `σ(𝒜_{[q₀]}) = Q`. -/
def IsSmooth {H : Hypergraph3 V} {k t : ℕ} (ell : ℕ) (μ : FDist (DinSample H k t))
    (pa : AlicePacket3 H k t) (Q : Submodule (ZMod 2) (PacketVec V k t)) : Prop :=
  tvdWindow ell μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q) Q (alicePacketSpace pa)
    ≤ (t : ℝ) ^ (-(1 : ℝ) / 8)

/-- Definition 6.43 implies `WindowMass P.ell₁ μ pa Q`, the eventwise window-law bound used by
Lemma 6.51: smoothness rules out both a null conditioning and an empty uniform window at the
threshold `t^{-1/8} < 1/2` given by Condition 3.9. -/
theorem IsSmooth.windowMass {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (μ : FDist (DinSample H P.k P.t)) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule (ZMod 2) (PacketVec V P.k P.t))
    (h : IsSmooth P.ell₁ μ pa Q) : WindowMass P.ell₁ μ pa Q := by
  classical
  let Cnd := fun z : DinSample H P.k P.t => alicePacket3 z.1 = pa ∧ z.2.1 = Q
  have hε : (P.t : ℝ) ^ (-(1 : ℝ) / 8) < 1 / 2 := by
    have hbound := Params67.t_rpow_le_half_four_rpow P
    have hell : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
    have hpow : (4 : ℝ) ^ (-((P.ell₁ : ℝ) ^ 2)) ≤ 1 / 4 := by
      calc
        _ ≤ (4 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = _ := by norm_num
    linarith
  have hC : 0 < dinProb μ Cnd := by
    by_contra hn
    have hz := le_antisymm (not_lt.mp hn) (dinProb_nonneg μ Cnd)
    have hh := h
    change tvdWindow P.ell₁ μ Cnd Q (alicePacketSpace pa) ≤ _ at hh
    rw [tvdWindow, ite_eq_left hz] at hh
    linarith
  have hTV : halfL1 (sigmaLaw μ Cnd) (unifWindowLaw P.ell₁ Q (alicePacketSpace pa)) ≤
      (P.t : ℝ) ^ (-(1 : ℝ) / 8) := by
    change tvdWindow P.ell₁ μ Cnd Q (alicePacketSpace pa) ≤ _ at h
    rwa [tvdWindow, ite_eq_right (ne_of_gt hC)] at h
  have hsumP : ∑ L, sigmaLaw μ Cnd L = 1 := sum_sigmaLaw μ Cnd hC
  have hzne : Nonempty (GrZoom (PacketVec V P.k P.t) P.ell₁ Q (alicePacketSpace pa)) := by
    by_contra hn
    let : IsEmpty (GrZoom (PacketVec V P.k P.t) P.ell₁ Q (alicePacketSpace pa)) :=
      not_nonempty_iff.mp hn
    have hzero (L : Submodule (ZMod 2) (PacketVec V P.k P.t)) :
        unifWindowLaw P.ell₁ Q (alicePacketSpace pa) L = 0 := by
      rw [unifWindowLaw, zoomProb, unifProb_eq_card_div, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    have hhalf : halfL1 (sigmaLaw μ Cnd) (unifWindowLaw P.ell₁ Q (alicePacketSpace pa)) = 1 / 2 := by
      unfold halfL1
      simp only [hzero, sub_zero, abs_of_nonneg (sigmaLaw_nonneg μ Cnd _)]
      rw [hsumP]
      ring
    linarith
  let : Nonempty (GrZoom (PacketVec V P.k P.t) P.ell₁ Q (alicePacketSpace pa)) := hzne
  have hsumU : ∑ L, unifWindowLaw P.ell₁ Q (alicePacketSpace pa) L = 1 :=
    sum_unifProb_fiberwise (fun L : GrZoom (PacketVec V P.k P.t) P.ell₁ Q (alicePacketSpace pa) =>
      (L.1 : Submodule (ZMod 2) (PacketVec V P.k P.t)))
  intro E
  have hpE : densMass (sigmaLaw μ Cnd) E =
      dinCond μ Cnd (fun z => E z.1.2.2) :=
    sum_dinCond_fiberwise_filter μ Cnd (fun z => z.1.2.2) E
  have huE : densMass (unifWindowLaw P.ell₁ Q (alicePacketSpace pa)) E =
      zoomProb P.ell₁ Q (alicePacketSpace pa)
        (fun L => E (L : Submodule (ZMod 2) (PacketVec V P.k P.t))) := by
    unfold densMass unifWindowLaw zoomProb
    rw [sum_unifProb_fiberwise_filter
      (fun L : GrZoom (PacketVec V P.k P.t) P.ell₁ Q (alicePacketSpace pa) =>
        (L.1 : Submodule (ZMod 2) (PacketVec V P.k P.t)))]
    apply unifProb_congr
    intro L
    simp
  rw [← hpE, ← huE]
  exact (abs_densMass_sub_le_halfL1_of_sum_eq _ _ E (hsumP.trans hsumU.symm)).trans hTV

/-- **Clearing the conditioning.**  A `dinProb`-weighted `halfL1` against `sigmaLaw` is a sum of
un-normalised differences. On a null conditioning every term is `0` on both sides, so the identity
needs no positivity hypothesis. The covering estimate is proved in this form, since
`dinProb μ (C ∧ σ = L)` is what the advice law computes. -/
theorem dinProb_mul_halfL1_sigmaLaw_eq {H : Hypergraph3 V} {k t : ℕ}
    (μ : FDist (DinSample H k t)) (C : DinSample H k t → Prop)
    (u : Submodule (ZMod 2) (PacketVec V k t) → ℝ) :
    dinProb μ C * halfL1 (sigmaLaw μ C) u
      = (1 / 2 : ℝ) * ∑ L, |dinProb μ (fun z => C z ∧ z.1.2.2 = L) - dinProb μ C * u L| := by
  classical
  by_cases h : dinProb μ C = 0
  · rw [h, zero_mul]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun L _ => ?_)).symm
    have hz : dinProb μ (fun z => C z ∧ z.1.2.2 = L) = 0 :=
      le_antisymm (h ▸ dinProb_mono μ fun z hz => hz.1) (dinProb_nonneg _ _)
    rw [hz, zero_mul, sub_zero, abs_zero]
  · have hm : 0 < dinProb μ C := lt_of_le_of_ne (dinProb_nonneg _ _) (Ne.symm h)
    rw [halfL1, ← mul_assoc, mul_comm (dinProb μ C) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [show dinProb μ C * |sigmaLaw μ C L - u L|
        = |dinProb μ C * (sigmaLaw μ C L - u L)| by
      rw [abs_mul, abs_of_pos hm]]
    congr 1
    rw [sigmaLaw, dinCond]
    field_simp

/-- **Step 1 of the covering argument: conditioning `D_in^+` on the Alice packet, with the
edge-sequence sum collapsed.**

`dinProb_dInPlus_alicePacket` (in `Hardness.FourToOne.Inner.Soundness`) is
`dinProb_bind₂_firstStage` at `dInPlus`, since the Alice packet `(ℰ,𝒰)` is determined by the first
two stages. It leaves a sum over all edge sequences with an inner filter; only `ℰ = pa.1` survives,
and this lemma performs that collapse.

The `𝒥_in`-sum is not collapsed: the critical index `w.1` and the thinning `w.2.2.1` remain random
inside the fibre, as the covering estimate needs (at a fixed critical index there is no factor
`1/t`). Proposition 6.9 (`innerJoint_map_index_sub`) says `w.1` is uniform there, independently
of `𝒰`.

The remaining `dinProb` is over the advice law; every event of §6.4 is a function of the
`sigmaSub`s of that advice. -/
theorem dinProb_dInPlus_alicePacket_fibre {H : Hypergraph3 V} (k ℓ₁ ℓ₂ t s q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 * ℓ₁) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1) [NeZero t]
    [Nonempty (EdgeChoice H k)] (pa : AlicePacket3 H k t) (E : DinSample H k t → Prop) :
    dinProb (dInPlus H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ) (fun z => alicePacket3 z.1 = pa ∧ E z)
      = ((FDist.pi fun _ : Fin t => FDist.uniform (EdgeChoice H k)).p pa.1 : ℝ)
          * ∑ w ∈ Finset.univ.filter (fun w => w.2.1 = pa.2),
              ((innerJoint (fun j => tripledOf (pa.1 j)) β hβ ℓ₂).p w : ℝ)
                * dinProb (uniformAdvice (ι := VertexIndex V k) (t := t) (ℓ := 2 * ℓ₁)
                    (q := advLength (2 * ℓ₁) s) (critOne w.1) w.2.2.1)
                    (fun A => E ⟨(pa.1, w.2.1, sigmaSub w.1 ℓ₁ s ℓ₁ (by omega) A),
                      (sigmaSub w.1 ℓ₁ s q₀ hq₀ A,
                        (w.2.2.1, w.2.2.2, sigmaSub w.1 ℓ₁ s (ℓ₁ + 1) (by omega) A)), w.1⟩) := by
  classical
  have hfilter : ∀ Es : EdgeSeq H k t, Es = pa.1 →
      (Finset.univ.filter (fun w : Fin t × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) ×
          (Fin t → Finset (VertexIndex V k)) ×
          (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) =>
        ((Es, w.2.1) : AlicePacket3 H k t) = pa))
        = Finset.univ.filter (fun w => w.2.1 = pa.2) := by
    rintro Es rfl
    ext w
    simp [Prod.ext_iff]
  rw [dinProb_dInPlus_alicePacket H k ℓ₁ ℓ₂ t s q₀ hq₀ hℓ₁ β hβ pa E,
    Finset.sum_eq_single pa.1]
  · rw [hfilter pa.1 rfl]
  · intro Es _ hEs
    have hempty : (Finset.univ.filter
        (fun w : Fin t × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) ×
            (Fin t → Finset (VertexIndex V k)) ×
            (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) =>
          ((Es, w.2.1) : AlicePacket3 H k t) = pa)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun w _ hw => hEs (congrArg Prod.fst hw)
    rw [hempty, Finset.sum_empty, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ pa.1) h

/-! ### Lemma 6.41, assembled

`halfL1_eq_of_uniform_const` (§1) gives the form of the conclusion; `card_sup_span_eq` with
`card_sup_span_lift` (§2b) is the constancy half and `prob_not_linearIndependent_le` (§2b) the error
half. Combining them at `unifWindowLaw` needs two transports: the window is exhibited as a
`Finset` on which `unifWindowLaw` is uniform, and the error half, stated for a uniform tuple of an
ambient space, is read for a tuple of the zoom-out `W` by pushing `Q` into `↥W` along
`comap W.subtype` and back along `map W.subtype`. -/

/-- `unifWindowLaw` is the uniform density on the zoom window, in the `Finset` form used by
`halfL1_eq_of_uniform_const`. -/
theorem unifWindowLaw_eq_ite {k t : ℕ} (ell : ℕ)
    (Q W L : Submodule (ZMod 2) (PacketVec V k t)) :
    unifWindowLaw ell Q W L
      = (if L ∈ Finset.univ.filter (fun M : Submodule (ZMod 2) (PacketVec V k t) =>
            Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W) then
          (((Finset.univ.filter (fun M : Submodule (ZMod 2) (PacketVec V k t) =>
            Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W)).card : ℝ))⁻¹
        else 0) := by
  classical
  rw [unifWindowLaw, zoomProb_eq_natCard_div ell Q W (fun M => M = L)]
  have hden : Nat.card {M : Submodule F2 (PacketVec V k t) //
      Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W}
      = (Finset.univ.filter (fun M : Submodule (ZMod 2) (PacketVec V k t) =>
          Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W)).card :=
    (card_filter_eq_natCard _).symm
  have hnum : Nat.card {M : Submodule F2 (PacketVec V k t) //
      (Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W) ∧ M = L}
      = if (Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W) then 1 else 0 := by
    by_cases h : Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W
    · rw [if_pos h]
      haveI : Unique {M : Submodule F2 (PacketVec V k t) //
          (Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W) ∧ M = L} :=
        { default := ⟨L, h, rfl⟩
          uniq := by rintro ⟨M, -, rfl⟩; rfl }
      exact Nat.card_unique
    · rw [if_neg h]
      haveI : IsEmpty {M : Submodule F2 (PacketVec V k t) //
          (Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W) ∧ M = L} :=
        ⟨by rintro ⟨M, hM, rfl⟩; exact h hM⟩
      simp
  rw [hnum, hden]
  by_cases h : Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W
  · rw [if_pos h, if_pos (by simpa using h)]
    norm_num
  · rw [if_neg h, if_neg (by simpa using h)]
    norm_num

/-- **Lemma 6.41 of TR26-179, assembled.**

`Q` is spanned by the first `q` advice rows and the remaining `ell - q` rows are fresh uniform
vectors of the zoom-out `W`; then the law of `L = Q ⊔ span(fresh)` is within `2^{ell - n}` of
`unifWindowLaw ell Q W`, where `n = dim W`.

Conditioned on the fresh vectors being in general position the span is exactly uniform on the
window (`card_sup_span_eq`), so the distance is the probability of falling short of dimension
`ell`, bounded by `prob_not_linearIndependent_le`. The hypothesis `ell ≤ n` makes the window
nonempty, so that the reference is a probability law. -/
theorem halfL1_spanLaw_unifWindowLaw_le {k t : ℕ} {n ell q : ℕ}
    {Q W : Submodule F2 (PacketVec V k t)}
    (hQW : Q ≤ W) (hn : Module.finrank F2 ↥W = n) (hQ : Module.finrank F2 ↥Q = q)
    (hq : q ≤ ell) (hell : ell ≤ n) :
    halfL1 (fun L => unifProb (Fin (ell - q) → ↥W)
          (fun b => Q ⊔ Submodule.span F2 (Set.range fun i => (b i : PacketVec V k t)) = L))
        (unifWindowLaw ell Q W)
      ≤ (2 : ℝ) ^ ((ell : ℤ) - n) := by
  classical
  set m : ℕ := ell - q with hmdef
  have hqm : q + m = ell := by omega
  set Win : Finset (Submodule F2 (PacketVec V k t)) :=
    Finset.univ.filter (fun M => Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W) with hWindef
  have hmemWin : ∀ M, M ∈ Win ↔ (Module.finrank F2 ↥M = ell ∧ Q ≤ M ∧ M ≤ W) := by
    intro M
    rw [hWindef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hWne : Win.Nonempty := by
    obtain ⟨L₀, hL₀⟩ := Grassmann.zoom_nonempty (ell := ell) hQW (by rw [hQ]; exact hq)
      (by rw [hn]; exact hell)
    exact ⟨(L₀ : Submodule F2 (PacketVec V k t)),
      (hmemWin _).2 ⟨L₀.2, (Grassmann.mem_zoom.1 hL₀).1, (Grassmann.mem_zoom.1 hL₀).2⟩⟩
  haveI : Nonempty ↥W := ⟨0⟩
  have hcardW : Fintype.card ↥W = 2 ^ n := card_eq_two_pow_of_finrank (X := ↥W) hn
  have hcardT : Fintype.card (Fin m → ↥W) = 2 ^ (n * m) := by
    rw [Fintype.card_fun, hcardW, Fintype.card_fin, ← pow_mul]
  set f : (Fin m → ↥W) → Submodule F2 (PacketVec V k t) :=
    fun b => Q ⊔ Submodule.span F2 (Set.range fun i => (b i : PacketVec V k t)) with hfdef
  have hfW : ∀ b, f b ≤ W := by
    intro b
    refine sup_le hQW (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact (b i).2
  have hfWin : ∀ b, f b ∈ Win ↔ Module.finrank F2 ↥(f b) = ell := by
    intro b
    rw [hmemWin]
    exact ⟨fun h => h.1, fun h => ⟨h, le_sup_left, hfW b⟩⟩
  -- the fresh-vector law is a probability density, constant on the window
  have hSnn : ∀ L, 0 ≤ unifProb (Fin m → ↥W) (fun b => f b = L) := fun L => unifProb_nonneg _ _
  have hS1 : ∑ L, unifProb (Fin m → ↥W) (fun b => f b = L) = 1 := sum_unifProb_fiberwise f
  have hSv : ∀ L ∈ Win, unifProb (Fin m → ↥W) (fun b => f b = L)
      = ((2 ^ (q * m) * Grassmann.orderedBasisCount m : ℕ) : ℝ)
        / ((2 : ℝ) ^ (n * m)) := by
    intro L hL
    obtain ⟨hLdim, hQL, hLW⟩ := (hmemWin L).1 hL
    rw [unifProb_eq_card_div, hcardT, card_filter_eq_natCard]
    simp only [hfdef]
    rw [card_sup_span_lift hLW, card_sup_span_eq hQL hQ hLdim hqm]
    push_cast
    ring
  -- the mass off the window is the error probability of Lemma 6.41
  have hSWin : ∑ L ∈ Win, unifProb (Fin m → ↥W) (fun b => f b = L)
      = 1 - unifProb (Fin m → ↥W) (fun b => ¬ (f b ∈ Win)) := by
    rw [sum_unifProb_fiberwise_filter f Win]
    have := unifProb_not (α := Fin m → ↥W) (fun b => f b ∈ Win)
    linarith
  set Q' : Submodule F2 ↥W := Submodule.comap W.subtype Q with hQ'def
  have hQ'rank : Module.finrank F2 ↥Q' = q := by
    rw [← hQ, hQ'def]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hQW)
  have hmap : ∀ b : Fin m → ↥W,
      Submodule.map W.subtype (Q' ⊔ Submodule.span F2 (Set.range b)) = f b := by
    intro b
    rw [Submodule.map_sup, hQ'def, Submodule.map_comap_subtype, inf_of_le_right hQW,
      Submodule.map_span, ← Set.range_comp, hfdef]
    rfl
  have hrank : ∀ b : Fin m → ↥W, Module.finrank F2 ↥(f b)
      = Module.finrank F2 ↥(Q' ⊔ Submodule.span F2 (Set.range b)) := by
    intro b
    rw [← hmap b]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype
      (Submodule.injective_subtype W) _)).symm
  have herr := prob_not_linearIndependent_le (X := ↥W) n ell q hn hq Q' hQ'rank
  rw [← hmdef] at herr
  have hε : unifProb (Fin m → ↥W) (fun b => ¬ (f b ∈ Win)) ≤ (2 : ℝ) ^ ((ell : ℤ) - n) := by
    refine le_trans (le_of_eq (unifProb_congr fun b => ?_)) herr
    rw [hfWin b, hrank b]
  refine le_trans (le_of_eq (halfL1_eq_of_uniform_const _ _ Win hWne
    (fun L => unifWindowLaw_eq_ite ell Q W L) hSnn hS1 _ _ hSv hSWin)) hε

/-- `dinProb` of the empty event. -/
theorem dinProb_false {Ω : Type*} [Fintype Ω] (μ : FDist Ω) :
    dinProb μ (fun _ => False) = 0 := by
  classical
  rw [dinProb_eq_sum]
  exact Finset.sum_eq_zero fun a _ => if_neg not_false

/-- **At prefix length `0` the sub-advice span is trivial.**  `σ(𝒜_{[0]})` is the span of the
empty family, so it is `⊥` for every advice. In Proposition 6.45 this collapses the `Q`-sum to its
`Q = ⊥` term. -/
theorem sigmaSub_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} (c : Fin t) (ℓ₁ s : ℕ)
    (h : 0 ≤ 2 * ℓ₁) (A : MixedAdvice ι t (2 * ℓ₁) (advLength (2 * ℓ₁) s)) :
    sigmaSub c ℓ₁ s 0 h A = ⊥ := by
  rw [sigmaSub, sigmaAdv_eq_span_rho,
    Set.range_eq_empty (rhoAdv (critOne c) (2 ^ (2 * ℓ₁ - 0) * s)
      (subAdvice h (advLength_sub_le h) A)),
    Submodule.span_empty]

/-- The value type of `𝒥_in` (Definition 6.8): `(c, 𝒰, ℰ', 𝒰')`. -/
abbrev InnerJointSample (V : Type*) [Fintype V] [LinearOrder V] (k t : ℕ) : Type _ :=
  Fin t × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k))) ×
    (Fin t → Finset (VertexIndex V k)) × (Fin t → Submodule (ZMod 2) (F2Vec (VertexIndex V k)))

/-- **The advice law of Definition 6.29 at a fixed Alice packet, un-normalised.**

`∑_{w : 𝒰 = pa.2} 𝒥_in(w) · P_{𝒜_{w.1}(w.2.2.1, 2ℓ₁, s)}[E(w, 𝒜)]`. The critical index `w.1` and
the thinning `w.2.2.1` are not fixed: the sum runs over the whole `𝒥_in`-fibre of the packet, so
Proposition 6.9's uniform critical index is available. Dividing by
`packetAdviceProb P pa (fun _ _ => True)` would give the conditional law of the advice given the
packet; no division is performed, so a null packet gives `0`. -/
def packetAdviceProb {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    (E : InnerJointSample V P.k P.t →
      MixedAdvice (VertexIndex V P.k) P.t (2 * P.ell₁) (advLength (2 * P.ell₁) P.s) → Prop) :
    ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : InnerJointSample V P.k P.t => w.2.1 = pa.2),
    ((innerJoint (fun j => tripledOf (pa.1 j)) (betaNN P) (betaNN_le_one P) P.ell₂).p w : ℝ)
      * dinProb (uniformAdvice (ι := VertexIndex V P.k) (t := P.t) (ℓ := 2 * P.ell₁)
          (q := advLength (2 * P.ell₁) P.s) (critOne w.1) w.2.2.1) (E w)

theorem packetAdviceProb_congr {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    {E F : InnerJointSample V P.k P.t →
      MixedAdvice (VertexIndex V P.k) P.t (2 * P.ell₁) (advLength (2 * P.ell₁) P.s) → Prop}
    (h : ∀ w A, E w A ↔ F w A) : packetAdviceProb P pa E = packetAdviceProb P pa F := by
  unfold packetAdviceProb
  exact Finset.sum_congr rfl fun w _ => by rw [dinProb_congr _ (h w)]

theorem packetAdviceProb_of_false {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    (E : InnerJointSample V P.k P.t →
      MixedAdvice (VertexIndex V P.k) P.t (2 * P.ell₁) (advLength (2 * P.ell₁) P.s) → Prop)
    (h : ∀ w A, ¬ E w A) : packetAdviceProb P pa E = 0 := by
  unfold packetAdviceProb
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [dinProb_congr _ (fun A => iff_false_intro (h w A)), dinProb_false, mul_zero]

/-- **Step 1, for `packetAdviceProb`**: conditioning `D_in^+` on the Alice packet leaves a
constant (the mass of the edge sequence) times the packet's advice probability. -/
theorem dinProb_dInPlus_eq_packetAdviceProb {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (pa : AlicePacket3 H P.k P.t) (E : DinSample H P.k P.t → Prop) :
    dinProb (dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P)
        (betaNN_le_one P)) (fun z => alicePacket3 z.1 = pa ∧ E z)
      = ((FDist.pi fun _ : Fin P.t => FDist.uniform (EdgeChoice H P.k)).p pa.1 : ℝ)
          * packetAdviceProb P pa (fun w A =>
              E ⟨(pa.1, w.2.1, sigmaSub w.1 P.ell₁ P.s P.ell₁ (by omega) A),
                (sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A,
                  (w.2.2.1, w.2.2.2,
                    sigmaSub w.1 P.ell₁ P.s (P.ell₁ + 1) (by have := P.ell₁_pos; omega) A)), w.1⟩) :=
  dinProb_dInPlus_alicePacket_fibre P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P)
    (betaNN_le_one P) pa E

/-! ### §6  Steps 3–5: the advice law of a fixed Alice packet is a critical mixture

The proof of `sum_halfL1_packetAdviceProb_le` has six steps; steps 1 and 2 are
`dinProb_dInPlus_eq_packetAdviceProb` and `dinProb_uniformAdvice_effTensor`. This section proves
steps 3, 4 and 5 (average out the thinning, average out the critical index, identify the
observable as a `prefixMap`). Its result `sum_densMass_mul_halfL1_packetTuple_le` is
`sum_densMass_mul_halfL1_criticalMixture_le` at the advice sampler of Definition 6.29, with
`K = 2^{18k²ℓ₁}`, the size of one block's tensor alphabet (`card_tensorTuple_tripled`).

Four definitions are used throughout:

* `packetRefSets pa`: the un-thinned tripled sets `E_j = T(e_j)`. These, not `ℰ'`, are the
  reference alphabet: `map_effTensor_uniformAdvice` allows any `S` agreeing with `ℰ'` off the
  critical index, and `support_innerJoint` says `ℰ` is such an `S`.
* `packetRefLaw`: Lemma 6.38's `P_j`, the uniform law on tensor tuples supported in `E_j ×ˢ E_j`.
* `packetPhi`: Lemma 6.38's `φ_i`, the critical block's likelihood ratio averaged over the
  thinning; the average is why `densityAgainstRef` takes an arbitrary replacement law.
* `packetMixDensity`: `piDensity P · (∑_i φ_i)/t`, the integrand of the abstract lemma. -/

section PacketMixture

/-- The un-thinned tripled sets `E_j = T(e_j)` of an Alice packet, on which Lemma 6.38's reference
law lives. Definition 6.8 does not thin off the critical index, so on the support of `𝒥_in` these
agree with `ℰ'` at every non-critical block (`support_innerJoint`). -/
def packetRefSets {H : Hypergraph3 V} {k t : ℕ} (pa : AlicePacket3 H k t) :
    Fin t → Finset (VertexIndex V k) :=
  fun j => (tripledOf (pa.1 j)).carrier

/-- Lemma 6.38's per-block reference law `P_j`, as a density: `ℓ` iid uniform tensors supported in
`E_j ×ˢ E_j`. -/
def packetRefLaw {H : Hypergraph3 V} {k t : ℕ} (ℓ : ℕ) (pa : AlicePacket3 H k t) :
    Fin t → (Fin ℓ → F2Vec (VertexIndex V k × VertexIndex V k)) → ℝ :=
  fun j T => ((refTensorLaw (packetRefSets pa j) ℓ).p T : ℝ)

theorem packetRefLaw_nonneg {H : Hypergraph3 V} {k t : ℕ} (ℓ : ℕ) (pa : AlicePacket3 H k t)
    (j : Fin t) (T : Fin ℓ → F2Vec (VertexIndex V k × VertexIndex V k)) :
    0 ≤ packetRefLaw ℓ pa j T := NNReal.coe_nonneg _

theorem sum_packetRefLaw {H : Hypergraph3 V} {k t : ℕ} (ℓ : ℕ) (pa : AlicePacket3 H k t)
    (j : Fin t) : ∑ T, packetRefLaw ℓ pa j T = 1 := by
  classical
  simp only [packetRefLaw]
  rw [← NNReal.coe_sum, (refTensorLaw (packetRefSets pa j) ℓ).mass_one, NNReal.coe_one]

/-- **Absolute continuity for step 3.**  On the support of `𝒥_in`, the thinned set at the critical
index is contained in the un-thinned one, `ℰ'_c ⊆ E_c`. `support_innerJoint`
(`Hardness.FourToOne.Inner.Game3`) gives `ℰ'_j = E_j` off the critical index; at the critical index
this is the inclusion `E' ⊆ E` of Definition 5.1, the first clause of
`sub_le_coordSubspace_of_midJoint`. It makes the critical block's law absolutely continuous with
respect to the reference, so `hφ1` holds. -/
theorem subset_carrier_of_innerJoint {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} [NeZero t]
    (Es : Fin t → Tripled ι) {β : NNReal} (hβ : β ≤ 1) (ℓ : ℕ)
    {w : Fin t × (Fin t → Submodule (ZMod 2) (F2Vec ι)) × (Fin t → Finset ι) ×
      (Fin t → Submodule (ZMod 2) (F2Vec ι))}
    (hw : (innerJoint Es β hβ ℓ).p w ≠ 0) (j : Fin t) : w.2.2.1 j ⊆ (Es j).carrier := by
  classical
  rw [innerJoint] at hw
  obtain ⟨cm, hcm, hx⟩ := exists_of_bind_p_ne_zero hw
  obtain ⟨x, -, hxeq⟩ := exists_of_map_p_ne_zero hx
  rw [FDist.prod_apply] at hcm
  have hm := (mul_ne_zero_iff.1 hcm).2
  have h2 : w.2.2.1 = fun j => if j = cm.1 then (cm.2 j).1 else (Es j).carrier := by rw [← hxeq]
  simp only [h2]
  by_cases hj : j = cm.1
  · rw [if_pos hj]
    exact (sub_le_coordSubspace_of_midJoint (Es j) hβ (ne_zero_of_pi_p_ne_zero hm j)).1
  · rw [if_neg hj]

/-- `𝒥_in` at the Alice-packet's edge sequence. -/
def packetJoint {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) : FDist (InnerJointSample V P.k P.t) :=
  innerJoint (fun j => tripledOf (pa.1 j)) (betaNN P) (betaNN_le_one P) P.ell₂

/-- The `𝒥_in`-fibre `{𝒰 = pa.2}` of the Alice packet. The critical index and the thinning are not
fixed on it, as in the statement of Lemma 6.38. -/
def packetFibre {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) : Finset (InnerJointSample V P.k P.t) :=
  Finset.univ.filter (fun w : InnerJointSample V P.k P.t => w.2.1 = pa.2)

/-- The `𝒥_in`-mass of that fibre; it is `packetAdviceProb P pa True`. -/
def packetMass {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) : ℝ :=
  ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ)

theorem packetMass_nonneg {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) : 0 ≤ packetMass P pa :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

/-- `packetAdviceProb` as a sum over `packetFibre` against `packetJoint`; true by `rfl`. -/
theorem packetAdviceProb_eq_sum {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    (E : InnerJointSample V P.k P.t →
      MixedAdvice (VertexIndex V P.k) P.t (2 * P.ell₁) (advLength (2 * P.ell₁) P.s) → Prop) :
    packetAdviceProb P pa E
      = ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ)
          * dinProb (uniformAdvice (ι := VertexIndex V P.k) (t := P.t) (ℓ := 2 * P.ell₁)
              (q := advLength (2 * P.ell₁) P.s) (critOne w.1) w.2.2.1) (E w) := rfl

/-- `dinProb` of the sure event.  Not `FDist.prob_true`: `dinProb` carries its own classical
`DecidablePred` instance, so the two do not unify. -/
theorem dinProb_true_eq_one {Ω : Type*} [Fintype Ω] (μ : FDist Ω) :
    dinProb μ (fun _ => True) = 1 := by
  classical
  have h1 : dinProb μ (fun _ => True) = ∑ a, ((μ.p a : ℝ)) := by
    rw [dinProb_eq_sum]
    exact Finset.sum_congr rfl fun a _ => if_pos trivial
  rw [h1, ← NNReal.coe_sum, μ.mass_one, NNReal.coe_one]

theorem packetAdviceProb_true {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t) :
    packetAdviceProb P pa (fun _ _ => True) = packetMass P pa := by
  classical
  rw [packetAdviceProb_eq_sum, packetMass]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dinProb_true_eq_one, mul_one]

/-- **Lemma 6.38's `φ_i` for the advice sampler.**  The average, over the Alice packet's
`𝒥_in`-fibre at critical index `i`, of the critical block's likelihood ratio against the reference;
it is `1` when that fibre has mass `0`.

The average is over the thinning, which Definition 6.8 leaves random; by `densityAgainstRef_bind`
a mixture of replacements has the mixture of densities. -/
def packetPhi {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) (i : Fin P.t)
    (T : Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) : ℝ :=
  if packetMass P pa = 0 then 1 else
    ((P.t : ℝ) / packetMass P pa) *
      ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
        ((packetJoint P pa).p w : ℝ)
          * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
              (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) T

/-- The integrand `piDensity P x · (∑_i φ_i (x i)) / t` of `criticalMixture_conditionalTV_le` for
the advice sampler, with `P = packetRefLaw` and `φ_i = packetPhi`. -/
def packetMixDensity {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t)
    (x : Fin P.t → Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) : ℝ :=
  piDensity (packetRefLaw (2 * P.ell₁) pa) x
    * ((∑ i, packetPhi P pa i (x i)) / (Fintype.card (Fin P.t) : ℝ))

/-- The law of the effective tensor tuple under the advice law of the Alice-packet's whole
`𝒥_in`-fibre, un-normalised by the fibre's own mass. -/
def packetTupleDens {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t)
    (x : Fin P.t → Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) : ℝ :=
  ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ)
    * (((FDist.pi fun j => refTensorLaw (packetRefSets pa j) (2 * P.ell₁)).bind fun tn =>
          (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)).map
            (Function.update tn w.1)).p x : ℝ)

/-- **Step 2, on the whole fibre.**  An event that reads the advice only through its effective
tensor tuple (by `sigmaAdv_eq_sigmaOfTuple` and `sigmaSub_eq_sigmaOfTuple` every event of §6.4
does) may be computed against `packetTupleDens`.

The fibre sum runs over the whole filter rather than over the support, so the samples of
`𝒥_in`-mass zero are treated separately: the hypothesis `∀ j ≠ c, S j = ℰ'_j` of
`dinProb_uniformAdvice_effTensor` holds only on the support. -/
theorem packetAdviceProb_eq_sum_tupleDens {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    (Ev : (Fin P.t → Fin (2 * P.ell₁) →
      F2Vec (VertexIndex V P.k × VertexIndex V P.k)) → Prop) :
    packetAdviceProb P pa (fun w A => Ev (effTensor w.1 P.s A))
      = ∑ x ∈ Finset.univ.filter Ev, packetTupleDens P pa x := by
  classical
  have hswap : ∑ x ∈ Finset.univ.filter Ev, packetTupleDens P pa x
      = ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ)
          * ∑ x ∈ Finset.univ.filter Ev,
              (((FDist.pi fun j => refTensorLaw (packetRefSets pa j) (2 * P.ell₁)).bind fun tn =>
                (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)).map
                  (Function.update tn w.1)).p x : ℝ) := by
    simp only [packetTupleDens, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, packetAdviceProb_eq_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hJ : (packetJoint P pa).p w = 0
  · rw [hJ]
    push_cast
    ring
  refine congrArg (fun z : ℝ => ((packetJoint P pa).p w : ℝ) * z) ?_
  have hS : ∀ j, j ≠ w.1 → packetRefSets pa j = w.2.2.1 j := fun j hj =>
    ((support_innerJoint (fun j => tripledOf (pa.1 j)) (betaNN_le_one P) P.ell₂ hJ).1 j hj).symm
  have hlaw : ((FDist.pi fun j : Fin P.t =>
        FDist.iid (uniformCoord (packetRefSets pa j ×ˢ packetRefSets pa j)) (2 * P.ell₁)).bind
        fun tn => (FDist.iid (uniformCoord (w.2.2.1 w.1)) (advLength (2 * P.ell₁) P.s)).map
          fun a => Function.update tn w.1 (lvecRow (2 * P.ell₁) P.s a))
      = ((FDist.pi fun j => refTensorLaw (packetRefSets pa j) (2 * P.ell₁)).bind fun tn =>
          (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)).map
            (Function.update tn w.1)) := by
    refine congrArg _ (funext fun tn => ?_)
    rw [critTensorLaw, FDist.map_map]
  rw [dinProb_uniformAdvice_effTensor w.1 w.2.2.1 (packetRefSets pa) hS P.s Ev, hlaw,
    dinProb_eq_sum, Finset.sum_filter]

/-- **Step 4, the sampler side: Proposition 6.9.**  The `𝒥_in`-mass of the Alice packet's fibre at
a fixed critical index is exactly a `1/t` share of the whole fibre's mass.

This is the only use of Proposition 6.9 (`innerJoint_map_index_sub`): the `(c,𝒰)`-marginal of
`𝒥_in` is `uniform ⊗ pi`, so the fibre `{𝒰 = pa.2}` splits evenly over `c`. Definition 6.8
perturbs the critical subspace, but the perturbation lies in the fourth component of `𝒥_in` while
the Alice packet reads the second. -/
theorem sum_packetFibre_index {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) (i : Fin P.t) :
    ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i), ((packetJoint P pa).p w : ℝ)
      = packetMass P pa / (P.t : ℝ) := by
  classical
  haveI : Nonempty (Fin P.t) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne P.t)⟩⟩
  have htpos : (0 : ℝ) < (P.t : ℝ) := by
    have h := Nat.pos_of_ne_zero (NeZero.ne P.t)
    exact_mod_cast h
  have htne : ((P.t : ℝ)) ≠ 0 := ne_of_gt htpos
  obtain ⟨cN, hcN⟩ : ∃ cN : NNReal, (FDist.pi fun j : Fin P.t =>
      (midJoint (tripledOf (pa.1 j)) 0 0 (betaNN P) (betaNN_le_one P) P.ell₂).map
        fun T => T.2.2.2).p pa.2 = cN := ⟨_, rfl⟩
  have hmarg : ∀ j : Fin P.t,
      ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = j), ((packetJoint P pa).p w : ℝ)
        = ((P.t : ℝ))⁻¹ * (cN : ℝ) := by
    intro j
    have hsum : ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = j), (packetJoint P pa).p w
        = ((packetJoint P pa).map (fun ω => (ω.1, ω.2.1))).p (j, pa.2) := by
      rw [FDist.map_apply, FDist.probNNReal_eq_sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp [packetFibre, Prod.ext_iff, and_comm]
    have hval : ((packetJoint P pa).map (fun ω => (ω.1, ω.2.1))).p (j, pa.2)
        = ((P.t : NNReal))⁻¹ * cN := by
      rw [packetJoint,
        innerJoint_map_index_sub (fun j => tripledOf (pa.1 j)) (betaNN P) (betaNN_le_one P)
          P.ell₂,
        FDist.prod_apply, FDist.uniform_apply, Fintype.card_fin, hcN]
    rw [← NNReal.coe_sum, hsum, hval]
    push_cast
    ring
  have hsplit : packetMass P pa = ∑ j : Fin P.t,
      ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = j), ((packetJoint P pa).p w : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun w _ => Finset.mem_univ w.1)
      (fun w => ((packetJoint P pa).p w : ℝ))).symm
  have hM : packetMass P pa = (cN : ℝ) := by
    rw [hsplit, Finset.sum_congr rfl fun j _ => hmarg j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hmarg i, hM, div_eq_inv_mul]

/-- **Steps 3 and 4.**  The advice law of the Alice packet's fibre, pushed to the effective tensor
tuple, is the fibre's own `𝒥_in`-mass times `packetMixDensity`, the integrand of
`criticalMixture_conditionalTV_le`.

Step 3 (average out the thinning) uses that `densityAgainstRef` is affine, pointwise through
`bind_pi_map_update_eq_piDensity_mul`; step 4 (average out the critical index) splits the fibre sum
by critical index, evenly by `sum_packetFibre_index`. -/
theorem packetTupleDens_eq {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t)
    (x : Fin P.t → Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) :
    packetTupleDens P pa x = packetMass P pa * packetMixDensity P pa x := by
  classical
  have htne : ((P.t : ℝ)) ≠ 0 := by
    have h := Nat.pos_of_ne_zero (NeZero.ne P.t)
    have : (0 : ℝ) < (P.t : ℝ) := by exact_mod_cast h
    exact ne_of_gt this
  by_cases hM : packetMass P pa = 0
  · have hM' : ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ) = 0 := hM
    have hzero : ∀ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun w _ => NNReal.coe_nonneg ((packetJoint P pa).p w)).1 hM'
    rw [hM, zero_mul, packetTupleDens]
    exact Finset.sum_eq_zero fun w hw => by rw [hzero w hw, zero_mul]
  have hpt : ∀ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ)
      * (((FDist.pi fun j => refTensorLaw (packetRefSets pa j) (2 * P.ell₁)).bind fun tn =>
          (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)).map
            (Function.update tn w.1)).p x : ℝ)
      = ((packetJoint P pa).p w : ℝ) * (piDensity (packetRefLaw (2 * P.ell₁) pa) x
          * densityAgainstRef (packetRefSets pa w.1) (2 * P.ell₁)
              (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s))
              (x w.1)) := by
    intro w _
    by_cases hJ : (packetJoint P pa).p w = 0
    · rw [hJ]
      push_cast
      ring
    have hac : ∀ T, (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s
        (advLength (2 * P.ell₁) P.s)).p T ≠ 0 →
        (refTensorLaw (packetRefSets pa w.1) (2 * P.ell₁)).p T ≠ 0 := fun T h =>
      critTensorLaw_absolutelyContinuous
        (subset_carrier_of_innerJoint (fun j => tripledOf (pa.1 j)) (betaNN_le_one P) P.ell₂
          hJ w.1) h
    refine congrArg (fun z : ℝ => ((packetJoint P pa).p w : ℝ) * z) ?_
    exact bind_pi_map_update_eq_piDensity_mul (packetRefSets pa) (2 * P.ell₁) w.1 hac x
  have hsplit : ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ)
        * (piDensity (packetRefLaw (2 * P.ell₁) pa) x
          * densityAgainstRef (packetRefSets pa w.1) (2 * P.ell₁)
              (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s))
              (x w.1))
      = piDensity (packetRefLaw (2 * P.ell₁) pa) x * ∑ i : Fin P.t,
          ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i), ((packetJoint P pa).p w : ℝ)
            * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
                (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s))
                (x i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun w (_ : w ∈ packetFibre P pa) =>
        Finset.mem_univ w.1) (fun w => ((packetJoint P pa).p w : ℝ)
          * (piDensity (packetRefLaw (2 * P.ell₁) pa) x
            * densityAgainstRef (packetRefSets pa w.1) (2 * P.ell₁)
                (critTensorLaw (w.2.2.1 w.1) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s))
                (x w.1))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwi : w.1 = i := (Finset.mem_filter.1 hw).2
    rw [hwi]
    ring
  have hphi : ∀ i : Fin P.t, packetPhi P pa i (x i)
      = ((P.t : ℝ) / packetMass P pa) *
        ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i), ((packetJoint P pa).p w : ℝ)
          * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
              (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) (x i) := by
    intro i
    simp only [packetPhi, if_neg hM]
  rw [packetTupleDens, Finset.sum_congr rfl hpt, hsplit, packetMixDensity, Fintype.card_fin,
    Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin P.t))) => hphi i,
    ← Finset.mul_sum]
  field_simp

/-- **Steps 2–5 together.**  An advice event that reads the advice only through its effective
tensor tuple has probability `(the packet's 𝒥_in-mass) · (the mass of the event under
packetMixDensity)`.

The tuple event `Ev` is a parameter: written inline as `fun w A => Ev (effTensor w.1 s A)`,
elaboration times out in `isDefEq`, since `Ev` must then be found by higher-order unification. -/
theorem packetAdviceProb_eq_densMass {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    (Ev : (Fin P.t → Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) → Prop)
    (E : InnerJointSample V P.k P.t →
      MixedAdvice (VertexIndex V P.k) P.t (2 * P.ell₁) (advLength (2 * P.ell₁) P.s) → Prop)
    (hE : ∀ w A, E w A ↔ Ev (effTensor w.1 P.s A)) :
    packetAdviceProb P pa E = packetMass P pa * densMass (packetMixDensity P pa) Ev := by
  classical
  rw [packetAdviceProb_congr P pa hE, packetAdviceProb_eq_sum_tupleDens, densMass,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => packetTupleDens_eq P pa x

theorem packetPhi_nonneg {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) (i : Fin P.t)
    (T : Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) :
    0 ≤ packetPhi P pa i T := by
  classical
  rw [packetPhi]
  split
  · exact zero_le_one
  · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (packetMass_nonneg P pa)) ?_
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (NNReal.coe_nonneg _) (densityAgainstRef_nonneg _ _ _ _)

/-- **`hφK`: the likelihood ratio is at most the size of one block's alphabet**,
`K = 2^{18k²ℓ₁}` at `|E_j| = 3k` (`card_tensorTuple_tripled`). -/
theorem packetPhi_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    (pa : AlicePacket3 H P.k P.t) (i : Fin P.t)
    (T : Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) :
    packetPhi P pa i T ≤ (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) := by
  classical
  have hcard : (packetRefSets pa i).card ^ 2 * (2 * P.ell₁) = 18 * P.k ^ 2 * P.ell₁ := by
    rw [packetRefSets, Tripled.card_carrier, tripledOf_numTriples]
    ring
  have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) := one_le_pow₀ (by norm_num)
  rw [packetPhi]
  split
  · exact hK1
  · rename_i hM
    have htpos : (0 : ℝ) < (P.t : ℝ) := by
      have h := Nat.pos_of_ne_zero (NeZero.ne P.t)
      exact_mod_cast h
    have hMpos : 0 < packetMass P pa := lt_of_le_of_ne (packetMass_nonneg P pa) (Ne.symm hM)
    have hbound : ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
        ((packetJoint P pa).p w : ℝ)
          * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
              (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) T
        ≤ (packetMass P pa / (P.t : ℝ)) * (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) := by
      rw [← sum_packetFibre_index P pa i, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
      rw [← hcard]
      exact densityAgainstRef_le _ _ _ _
    calc ((P.t : ℝ) / packetMass P pa) * ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
          ((packetJoint P pa).p w : ℝ)
            * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
                (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) T
        ≤ ((P.t : ℝ) / packetMass P pa)
            * ((packetMass P pa / (P.t : ℝ)) * (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁)) :=
          mul_le_mul_of_nonneg_left hbound
            (div_nonneg (Nat.cast_nonneg _) (packetMass_nonneg P pa))
      _ = (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) := by field_simp

/-- **`hφ1`: the likelihood ratio has mean one under the reference.**  The proof uses absolute
continuity (`critTensorLaw_absolutelyContinuous`, through `subset_carrier_of_innerJoint`) and the
evenness of the critical index (Proposition 6.9, through `sum_packetFibre_index`). -/
theorem sum_packetRefLaw_mul_packetPhi {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] (pa : AlicePacket3 H P.k P.t) (i : Fin P.t) :
    ∑ T, packetRefLaw (2 * P.ell₁) pa i T * packetPhi P pa i T = 1 := by
  classical
  by_cases hM : packetMass P pa = 0
  · simp only [packetPhi, if_pos hM]
    simpa using sum_packetRefLaw (2 * P.ell₁) pa i
  · simp only [packetPhi, if_neg hM]
    have htne : ((P.t : ℝ)) ≠ 0 := by
      have h := Nat.pos_of_ne_zero (NeZero.ne P.t)
      have h' : (0 : ℝ) < (P.t : ℝ) := by exact_mod_cast h
      exact ne_of_gt h'
    have hpull : ∀ T : Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k),
        packetRefLaw (2 * P.ell₁) pa i T *
            (((P.t : ℝ) / packetMass P pa) *
              ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
                ((packetJoint P pa).p w : ℝ)
                  * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
                      (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) T)
          = ((P.t : ℝ) / packetMass P pa) *
              ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
                ((packetJoint P pa).p w : ℝ)
                  * (packetRefLaw (2 * P.ell₁) pa i T
                      * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
                          (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s
                            (advLength (2 * P.ell₁) P.s)) T) := by
      intro T
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [Finset.sum_congr rfl fun T _ => hpull T, ← Finset.mul_sum, Finset.sum_comm]
    have hone : ∀ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
        ∑ T, ((packetJoint P pa).p w : ℝ)
          * (packetRefLaw (2 * P.ell₁) pa i T
              * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
                  (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) T)
        = ((packetJoint P pa).p w : ℝ) := by
      intro w hw
      rw [← Finset.mul_sum]
      by_cases hJ : (packetJoint P pa).p w = 0
      · rw [hJ]
        push_cast
        ring
      have hwi : w.1 = i := (Finset.mem_filter.1 hw).2
      have hac : ∀ T, (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s
          (advLength (2 * P.ell₁) P.s)).p T ≠ 0 →
          (refTensorLaw (packetRefSets pa i) (2 * P.ell₁)).p T ≠ 0 := fun T h =>
        critTensorLaw_absolutelyContinuous
          (hwi ▸ subset_carrier_of_innerJoint (fun j => tripledOf (pa.1 j)) (betaNN_le_one P)
            P.ell₂ hJ i) h
      rw [show ∑ T, packetRefLaw (2 * P.ell₁) pa i T
            * densityAgainstRef (packetRefSets pa i) (2 * P.ell₁)
                (critTensorLaw (w.2.2.1 i) (2 * P.ell₁) P.s (advLength (2 * P.ell₁) P.s)) T
          = 1 from sum_refTensorLaw_mul_densityAgainstRef hac, mul_one]
    rw [Finset.sum_congr rfl hone, sum_packetFibre_index P pa i]
    field_simp

/-- **Steps 3, 4 and 5: Lemma 6.38 for the advice sampler.**

`sum_densMass_mul_halfL1_criticalMixture_le` (§1b) at `P_j` the per-block uniform tensor law,
`φ_i = packetPhi`, `K = 2^{18k²ℓ₁}` and `bl` the coordinatewise `p`-truncation `truncTuple hp`
(step 5, the content of `sigmaSub_eq_sigmaOfTuple`). -/
theorem sum_densMass_mul_halfL1_packetTuple_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] (pa : AlicePacket3 H P.k P.t) {p : ℕ} (hp : p ≤ 2 * P.ell₁) :
    ∑ β₀ : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k),
        densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β₀)
          * halfL1 (condDensity (packetMixDensity P pa) (fun x => truncTuple hp x = β₀))
              (condDensity (piDensity (packetRefLaw (2 * P.ell₁) pa))
                (fun x => truncTuple hp x = β₀))
      ≤ (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) - 1)
          / (Fintype.card (Fin P.t) : ℝ)) := by
  classical
  haveI : Nonempty (Fin P.t) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne P.t)⟩⟩
  exact sum_densMass_mul_halfL1_criticalMixture_le
    (packetRefLaw (2 * P.ell₁) pa) (packetRefLaw_nonneg (2 * P.ell₁) pa)
    (sum_packetRefLaw (2 * P.ell₁) pa)
    (fun (_ : Fin P.t) (T : Fin (2 * P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k))
      (b : Fin p) => T (Fin.castLE hp b))
    (packetPhi P pa) ((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁))
    (packetPhi_nonneg P pa) (packetPhi_le P pa) (sum_packetRefLaw_mul_packetPhi P pa)

/-- If a set `S x` of critical indices, depending on the effective tensor tuple, has at most `m`
elements, then the advice-law mass of `{w.1 ∈ S}` is at most `packetMass · m K / t`, with
`K = 2^{18k²ℓ₁}`. -/
theorem packetAdviceProb_critical_section_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (pa : AlicePacket3 H P.k P.t)
    (S : (Fin P.t → Fin (2*P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) →
      Finset (Fin P.t)) (m : ℝ) (hS : ∀ x, ((S x).card : ℝ) ≤ m) :
    packetAdviceProb P pa (fun w A => w.1 ∈ S (effTensor w.1 P.s A)) ≤
      packetMass P pa * (m*(2 : ℝ)^(18*P.k^2*P.ell₁)/(P.t : ℝ)) := by
  classical
  let X := Fin P.t → Fin (2*P.ell₁) → F2Vec (VertexIndex V P.k × VertexIndex V P.k)
  let R : X → ℝ := piDensity (packetRefLaw (2*P.ell₁) pa)
  let K : ℝ := (2 : ℝ)^(18*P.k^2*P.ell₁)
  have hR0 (x : X) : 0 ≤ R x :=
    piDensity_nonneg _ (packetRefLaw_nonneg _ pa) x
  have hR1 : ∑ x, R x = 1 := sum_piDensity_eq_one _ (sum_packetRefLaw _ pa)
  have hK0 : 0 ≤ K := by positivity
  have hindex (x : X) :
      (∑ w ∈ packetFibre P pa, if w.1 ∈ S x then ((packetJoint P pa).p w : ℝ) else 0) =
        ((S x).card : ℝ)*(packetMass P pa/(P.t : ℝ)) := by
    calc _ = ∑ i : Fin P.t, ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
          if w.1 ∈ S x then ((packetJoint P pa).p w : ℝ) else 0 :=
        (Finset.sum_fiberwise_of_maps_to (fun w (_ : w ∈ packetFibre P pa) =>
          Finset.mem_univ w.1) _).symm
         _ = ∑ i ∈ S x, ∑ w ∈ (packetFibre P pa).filter (fun w => w.1 = i),
             ((packetJoint P pa).p w : ℝ) := by
           conv_rhs => rw [← Finset.sum_ite_mem_eq]
           refine Finset.sum_congr rfl fun i _ => ?_
           by_cases hi : i ∈ S x
           · rw [ite_eq_left hi]
             exact Finset.sum_congr rfl fun w hw => by
               exact ite_eq_left (by simpa only [(Finset.mem_filter.mp hw).2] using hi)
           · rw [ite_eq_right hi]
             exact Finset.sum_eq_zero fun w hw => by
               exact ite_eq_right (by simpa only [(Finset.mem_filter.mp hw).2] using hi)
         _ = _ := by simp_rw [sum_packetFibre_index P pa]; rw [Finset.sum_const,nsmul_eq_mul]
  have hprob (w : InnerJointSample V P.k P.t) :
      ((packetJoint P pa).p w : ℝ) *
          dinProb (uniformAdvice (ι := VertexIndex V P.k) (t := P.t) (ℓ := 2*P.ell₁)
            (q := advLength (2*P.ell₁) P.s) (critOne w.1) w.2.2.1)
            (fun A => w.1 ∈ S (effTensor w.1 P.s A)) ≤
        ((packetJoint P pa).p w : ℝ) * ∑ x : X, if w.1 ∈ S x then R x*K else 0 := by
    by_cases hJ : (packetJoint P pa).p w = 0
    · simp only [hJ,NNReal.coe_zero,zero_mul,le_refl]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    have hfull : ∀ j, j ≠ w.1 → packetRefSets pa j = w.2.2.1 j := fun j hj =>
      ((support_innerJoint (fun j => tripledOf (pa.1 j)) (betaNN_le_one P) P.ell₂ hJ).1 j hj).symm
    have hlaw : ((FDist.pi fun j : Fin P.t =>
          FDist.iid (uniformCoord (packetRefSets pa j ×ˢ packetRefSets pa j)) (2*P.ell₁)).bind
          fun tn => (FDist.iid (uniformCoord (w.2.2.1 w.1)) (advLength (2*P.ell₁) P.s)).map
            fun a => Function.update tn w.1 (lvecRow (2*P.ell₁) P.s a)) =
        ((FDist.pi fun j => refTensorLaw (packetRefSets pa j) (2*P.ell₁)).bind fun tn =>
          (critTensorLaw (w.2.2.1 w.1) (2*P.ell₁) P.s (advLength (2*P.ell₁) P.s)).map
            (Function.update tn w.1)) := by
      refine congrArg _ (funext fun tn => ?_)
      rw [critTensorLaw,FDist.map_map]
    rw [dinProb_uniformAdvice_effTensor w.1 w.2.2.1 (packetRefSets pa) hfull P.s
      (fun x => w.1 ∈ S x),hlaw,dinProb_eq_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : w.1 ∈ S x
    · rw [ite_eq_left hx,ite_eq_left hx]
      have hac : ∀ T, (critTensorLaw (w.2.2.1 w.1) (2*P.ell₁) P.s
          (advLength (2*P.ell₁) P.s)).p T ≠ 0 →
          (refTensorLaw (packetRefSets pa w.1) (2*P.ell₁)).p T ≠ 0 := fun T h =>
        critTensorLaw_absolutelyContinuous
          (subset_carrier_of_innerJoint (fun j => tripledOf (pa.1 j)) (betaNN_le_one P)
            P.ell₂ hJ w.1) h
      rw [bind_pi_map_update_eq_piDensity_mul (packetRefSets pa) (2*P.ell₁) w.1 hac x]
      apply mul_le_mul_of_nonneg_left _ (hR0 x)
      have hd := densityAgainstRef_le (packetRefSets pa w.1) (2*P.ell₁)
        (critTensorLaw (w.2.2.1 w.1) (2*P.ell₁) P.s (advLength (2*P.ell₁) P.s)) (x w.1)
      have hc : (packetRefSets pa w.1).card^2*(2*P.ell₁) = 18*P.k^2*P.ell₁ := by
        rw [packetRefSets,Tripled.card_carrier,tripledOf_numTriples]; ring
      simpa only [hc] using hd
    · rw [ite_eq_right hx,ite_eq_right hx]
  calc packetAdviceProb P pa (fun w A => w.1 ∈ S (effTensor w.1 P.s A)) ≤
        ∑ w ∈ packetFibre P pa, ((packetJoint P pa).p w : ℝ) *
          ∑ x : X, if w.1 ∈ S x then R x*K else 0 := by
        rw [packetAdviceProb_eq_sum]
        exact Finset.sum_le_sum fun w _ => hprob w
       _ = ∑ x : X, (R x*K) *
           ∑ w ∈ packetFibre P pa, if w.1 ∈ S x then ((packetJoint P pa).p w : ℝ) else 0 := by
         simp_rw [Finset.mul_sum]
         rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun x _ => ?_
         exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
       _ ≤ ∑ x : X, (R x*K)*(m*(packetMass P pa/(P.t : ℝ))) := by
         refine Finset.sum_le_sum fun x _ => ?_
         rw [hindex]
         exact mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_right (hS x) (div_nonneg (packetMass_nonneg P pa) (Nat.cast_nonneg _))) (mul_nonneg (hR0 x) hK0)
       _ = packetMass P pa * (m*K/(P.t : ℝ)) := by
         simp_rw [mul_assoc]
         rw [← Finset.sum_mul,hR1,one_mul]
         ring

end PacketMixture

/-! ### §7  Step 6: applying the mixture bound

Push the comparison forward along `σ` (`halfL1_pushforward_le`), replace the reference conditional
by `unifWindowLaw` (Lemma 6.41, `halfL1_spanLaw_unifWindowLaw_le`), coarsen from the prefix tuple
to `Q` (`sum_halfL1_coarsen_le`), and bound the constants with `rpow_two_thirtySix_le_t`. -/

section PacketSpend

/-- Conditioning a nonnegative density and multiplying back by the fibre's mass recovers the
density on that fibre, also on a null fibre, where both sides are `0`. -/
theorem densMass_mul_condDensity {β : Type*} [Fintype β] {q : β → ℝ} (hq : ∀ b, 0 ≤ q b)
    (Cev : β → Prop) (b : β) :
    densMass q Cev * condDensity q Cev b = if Cev b then q b else 0 := by
  classical
  rw [condDensity]
  by_cases hb : Cev b
  · rw [if_pos hb, if_pos hb]
    by_cases hm : densMass q Cev = 0
    · rw [hm, zero_mul]
      refine ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => hq y).1 hm b ?_).symm
      exact Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
    · field_simp
  · rw [if_neg hb, if_neg hb, mul_zero]

/-- **The numerical part of step 6**: `√((K−1)/t) ≤ t^{−1/4}` at `K = 2^{18k²ℓ₁}`, because
`K² ≤ t` (`rpow_two_thirtySix_le_t`). -/
theorem sqrt_pow_sub_one_div_le {C : ℝ} (P : Condition39 C) :
    Real.sqrt (((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) - 1) / (P.t : ℝ))
      ≤ (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  have htpos : (0 : ℝ) < (P.t : ℝ) := by
    have h := P.t_pos
    exact_mod_cast h
  have hK0 : (0 : ℝ) < (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) := by positivity
  have hKt : ((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁)) ^ 2 ≤ (P.t : ℝ) := by
    refine le_trans (le_of_eq ?_) (rpow_two_thirtySix_le_t P)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁)) 2,
      ← Real.rpow_natCast (2 : ℝ) (18 * P.k ^ 2 * P.ell₁), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hKsqrt : (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) ≤ Real.sqrt (P.t : ℝ) := by
    calc (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁)
        = Real.sqrt (((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁)) ^ 2) := (Real.sqrt_sq hK0.le).symm
      _ ≤ Real.sqrt (P.t : ℝ) := Real.sqrt_le_sqrt hKt
  have hu : (0 : ℝ) < (P.t : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos htpos _
  have hsq : ((P.t : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (P.t : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((P.t : ℝ) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul htpos.le]
    norm_num
  have hmul : (P.t : ℝ) ^ (-(1 : ℝ) / 2) * (P.t : ℝ) = Real.sqrt (P.t : ℝ) := by
    have h1 : (P.t : ℝ) ^ (-(1 : ℝ) / 2) * (P.t : ℝ) ^ (1 : ℝ)
        = (P.t : ℝ) ^ (-(1 : ℝ) / 2 + 1) := (Real.rpow_add htpos _ _).symm
    rw [Real.rpow_one] at h1
    rw [h1, Real.sqrt_eq_rpow]
    norm_num
  calc Real.sqrt (((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) - 1) / (P.t : ℝ))
      ≤ Real.sqrt (((P.t : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hsq, div_le_iff₀ htpos, hmul]
        linarith
    _ = (P.t : ℝ) ^ (-(1 : ℝ) / 4) := Real.sqrt_sq hu.le

/-- The triangle inequality for `halfL1`, on unnormalised densities. -/
theorem halfL1_triangle {β : Type*} [Fintype β] (a b c : β → ℝ) :
    halfL1 a c ≤ halfL1 a b + halfL1 b c := by
  unfold halfL1
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  rw [show a x - c x = (a x - b x) + (b x - c x) from by ring]
  exact abs_add_le _ _

/-- **Step 6(a), first grouping.**  The mass of a coarse fibre is the sum of the masses of the
fine fibres above it.  With `f = truncTuple hp` and `σ = sigmaOfTuple` this turns
`sum_halfL1_coarsen_le`'s weight sum into `densMass D (σ(𝒜_{[p]}) = Q)`. -/
theorem sum_filter_densMass {β Φ Γ : Type*} [Fintype β] [Fintype Φ] [Fintype Γ]
    (q : β → ℝ) (f : β → Φ) (σ : Φ → Γ) (Q : Γ) :
    ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = Q), densMass q (fun b => f b = φ)
      = densMass q (fun b => σ (f b) = Q) := by
  classical
  have hmaps : ∀ b ∈ Finset.univ.filter (fun b => σ (f b) = Q),
      f b ∈ Finset.univ.filter (fun φ => σ φ = Q) := by
    intro b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2⟩
  rw [densMass, ← Finset.sum_fiberwise_of_maps_to hmaps q]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  have hφQ : σ φ = Q := (Finset.mem_filter.1 hφ).2
  rw [densMass]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun b _ => ?_
  constructor
  · intro h
    exact ⟨by rw [h]; exact hφQ, h⟩
  · rintro ⟨-, h⟩
    exact h

/-- **Step 6(a), second grouping.**  Re-assembling the fine fibres above `Q` after conditioning
recovers the joint mass of `(Q, L)`, also on null fibres (`densMass_mul_condDensity`). -/
theorem sum_filter_densMass_mul_condDensity {β Φ Γ Δ : Type*} [Fintype β] [Fintype Φ]
    [Fintype Γ] [Fintype Δ] (q : β → ℝ) (hq : ∀ b, 0 ≤ q b) (f : β → Φ) (σ : Φ → Γ)
    (g : β → Δ) (Q : Γ) (L : Δ) :
    ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = Q), densMass q (fun b => f b = φ)
        * ∑ b ∈ Finset.univ.filter (fun b => g b = L), condDensity q (fun b => f b = φ) b
      = densMass q (fun b => σ (f b) = Q ∧ g b = L) := by
  classical
  have hstep : ∀ φ : Φ, densMass q (fun b => f b = φ)
      * ∑ b ∈ Finset.univ.filter (fun b => g b = L), condDensity q (fun b => f b = φ) b
      = ∑ b ∈ Finset.univ.filter (fun b => g b = L), (if f b = φ then q b else 0) := by
    intro φ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => densMass_mul_condDensity hq _ b
  have hinner : ∀ b : β,
      ∑ φ ∈ Finset.univ.filter (fun φ => σ φ = Q), (if f b = φ then q b else 0)
      = if σ (f b) = Q then q b else 0 := by
    intro b
    rw [Finset.sum_ite_eq (Finset.univ.filter (fun φ => σ φ = Q)) (f b) (fun _ => q b)]
    by_cases h : σ (f b) = Q
    · rw [if_pos (show f b ∈ Finset.univ.filter (fun φ => σ φ = Q) from
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), if_pos h]
    · rw [if_neg (show f b ∉ Finset.univ.filter (fun φ => σ φ = Q) from
        fun hm => h (Finset.mem_filter.1 hm).2), if_neg h]
  rw [Finset.sum_congr rfl fun φ _ => hstep φ, Finset.sum_comm,
    Finset.sum_congr rfl fun b _ => hinner b, ← Finset.sum_filter, densMass]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- `uniformCoord S` is the uniform law on the coordinate subspace `coordSubspace S`. -/
theorem uniformCoord_eq_map_uniform_subspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) :
    uniformCoord S = (FDist.uniform ↥(coordSubspace S)).map Subtype.val := by
  classical
  apply FDist.ext
  intro x
  rw [uniformCoord_apply, FDist.map_apply, FDist.probNNReal]
  by_cases hx : x ∈ coordSubspace S
  · rw [ite_eq_left (supportedIn_iff.2 hx), Finset.sum_eq_single (⟨x, hx⟩ : ↥(coordSubspace S))]
    · simp only [ite_true, FDist.uniform_apply, card_coordSubspace, Nat.cast_pow,
        Nat.cast_ofNat]
    · intro y _ hy
      exact ite_eq_right (fun h => hy (Subtype.ext h))
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right (fun h => hx (supportedIn_iff.1 h))]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    have hyx : (y : F2Vec ι) ≠ x := fun h => hx (h ▸ y.2)
    exact ite_eq_right_iff.mpr (fun h => (hyx h).elim)

/-- The product of the reference laws over all blocks is the law of `m` iid uniform rows of the
packet space `packetSpace Es`, for every event `E` on the tuple. -/
theorem densMass_refTensor_eq_unifProb_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t m : ℕ} (Es : Fin t → Finset ι)
    (E : (Fin t → Fin m → F2Vec (ι × ι)) → Prop) :
    densMass (piDensity (fun j T => ((refTensorLaw (Es j) m).p T : ℝ))) E =
      unifProb (Fin m → ↥(packetSpace Es))
        (fun b => E (fun j i a => (b i : F2Vec (Fin t × ι × ι)) (j,a))) := by
  classical
  have hval : ∀ (x : Fin t → Fin m → F2Vec (ι × ι)) b (j : Fin t) a,
      rowOfTuple x b (j,a) = x j b a := by
    intro x b j a
    simp [rowOfTuple, block_apply, Finset.sum_apply]
  let e : (∀ j : Fin t, Fin m → ↥(coordSubspace (Es j ×ˢ Es j))) ≃
      (Fin m → ↥(packetSpace Es)) :=
    { toFun := fun x b => ⟨rowOfTuple (fun j b => x j b) b,
        Submodule.sum_mem _ (fun j _ => block_mem_packetSpace Es j (x j b).2)⟩
      invFun := fun b j i => ⟨(fun a => (b i : F2Vec (Fin t × ι × ι)) (j,a)), by
        rw [mem_coordSubspace_iff]
        intro a ha
        exact (mem_coordSubspace_iff.1 (b i).2) (j,a)
          (fun h => ha (Finset.mem_product.2 (mem_packetIndex.1 h)))⟩
      left_inv := by
        intro x
        funext j b
        apply Subtype.ext
        funext a
        change rowOfTuple (fun j b => (x j b : F2Vec (ι × ι))) b (j,a) = _
        exact hval _ b j a
      right_inv := by
        intro b
        funext i
        apply Subtype.ext
        funext a
        rcases a with ⟨j,a⟩
        change rowOfTuple (fun j i a => (b i : F2Vec (Fin t × ι × ι)) (j,a)) i (j,a) = _
        exact hval _ i j a }
  have hprod : FDist.pi (fun j => refTensorLaw (Es j) m) =
      (FDist.uniform (∀ j : Fin t, Fin m → ↥(coordSubspace (Es j ×ˢ Es j)))).map
        (fun x j b => (x j b : F2Vec (ι × ι))) := by
    simp only [refTensorLaw, uniformCoord_eq_map_uniform_subspace]
    simp_rw [FDist.iid_map]
    simp_rw [FDist.iid_eq_pi, FDist.pi_uniform]
    rw [← FDist.pi_map_pi, FDist.pi_uniform]

  have hrows : (FDist.pi (fun j => refTensorLaw (Es j) m)).map rowOfTuple =
      (FDist.uniform (Fin m → ↥(packetSpace Es))).map
        (fun b i => (b i : F2Vec (Fin t × ι × ι))) := by
    rw [hprod, FDist.map_map]
    have hmap := FDist.uniform_map_equiv e
    rw [← hmap, FDist.map_map]
    rfl
  let F := fun b : Fin m → F2Vec (Fin t × ι × ι) =>
    E (fun j i a => b i (j,a))
  have hE : ∀ x : Fin t → Fin m → F2Vec (ι × ι), F (rowOfTuple x) ↔ E x := by
    intro x
    have hinv : (fun j i a => rowOfTuple x i (j,a)) = x := by
      funext j i a
      exact hval x i j a
    change E (fun j i a => rowOfTuple x i (j,a)) ↔ E x
    rw [hinv]
  calc
    _ = dinProb (FDist.pi (fun j => refTensorLaw (Es j) m)) E := by
      rw [dinProb_eq_sum, densMass, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [FDist.pi_apply, NNReal.coe_prod, piDensity]
    _ = dinProb ((FDist.pi (fun j => refTensorLaw (Es j) m)).map rowOfTuple) F := by
      rw [dinProb_map]
      exact dinProb_congr _ (fun x => (hE x).symm)
    _ = dinProb (FDist.uniform (Fin m → ↥(packetSpace Es)))
        (fun b => E (fun j i a => (b i : F2Vec (Fin t × ι × ι)) (j,a))) := by
      rw [hrows, dinProb_map]
    _ = _ := by
      rw [unifProb_eq_prob]
      rfl

/-- Splitting every reference block after its first `p` rows: the mass of
`{prefix = β} ∩ E` under the `(p + r)`-row reference product is the `p`-row reference density of
`β` times the mass, under the `r`-row reference product, of the tails `y` with `β ++ y ∈ E`. -/
theorem densMass_refTensor_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t p r : ℕ} (Es : Fin t → Finset ι)
    (β : Fin t → Fin p → F2Vec (ι × ι))
    (E : (Fin t → Fin (p+r) → F2Vec (ι × ι)) → Prop) :
    densMass (piDensity (fun j T => ((refTensorLaw (Es j) (p+r)).p T : ℝ)))
        (fun x => truncTuple (Nat.le_add_right p r) x = β ∧ E x)
      = piDensity (fun j T => ((refTensorLaw (Es j) p).p T : ℝ)) β *
          densMass (piDensity (fun j T => ((refTensorLaw (Es j) r).p T : ℝ)))
            (fun y => E (fun j => Fin.append (β j) (y j))) := by
  classical
  have hsplit : ∀ x : Fin t → Fin (p+r) → F2Vec (ι × ι),
      piDensity (fun j T => ((refTensorLaw (Es j) (p+r)).p T : ℝ)) x
        = piDensity (fun j T => ((refTensorLaw (Es j) p).p T : ℝ))
            (fun j b => x j (Fin.castAdd r b)) *
          piDensity (fun j T => ((refTensorLaw (Es j) r).p T : ℝ))
            (fun j b => x j (Fin.natAdd p b)) := by
    intro x
    unfold piDensity
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [refTensorLaw, FDist.iid_apply_pointwise, NNReal.coe_prod]
    exact Fin.prod_univ_add _
  unfold densMass
  rw [Finset.mul_sum]
  refine Finset.sum_bij
    (fun x _ j b => x j (Fin.natAdd p b)) ?_ ?_ ?_ ?_
  · intro x hx
    have hxE : truncTuple (Nat.le_add_right p r) x = β ∧ E x := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    have hxβ : (fun j b => x j (Fin.castAdd r b)) = β := hxE.1
    have happ : (fun j => Fin.append (β j) (fun b => x j (Fin.natAdd p b))) = x := by
      rw [← hxβ]
      funext j
      exact Fin.append_castAdd_natAdd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [happ]
    exact hxE.2
  · intro x hx x' hx' heq
    have hxE : truncTuple (Nat.le_add_right p r) x = β ∧ E x := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    have hβ : (fun j b => x j (Fin.castAdd r b)) = β := hxE.1
    have hxE' : truncTuple (Nat.le_add_right p r) x' = β ∧ E x' := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx'
    have hβ' : (fun j b => x' j (Fin.castAdd r b)) = β := hxE'.1
    funext j b
    refine Fin.addCases (fun b => ?_) (fun b => ?_) b
    · exact congrFun (congrFun (hβ.trans hβ'.symm) j) b
    · exact congrFun (congrFun heq j) b
  · intro y hy
    refine ⟨(fun j => Fin.append (β j) (y j)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy⟩
      funext j b
      exact Fin.append_left _ _ b
    · funext j b
      exact Fin.append_right _ _ b
  · intro x hx
    rw [hsplit]
    have hxE : truncTuple (Nat.le_add_right p r) x = β ∧ E x := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    have hxβ : (fun j b => x j (Fin.castAdd r b)) = β := hxE.1
    rw [hxβ]

/-- Conditioning the reference product on a `p`-row prefix `β` of positive density leaves fresh
independent reference rows: the conditional mass of `E` is the mass, under the `(n - p)`-row
reference product, of the tails `y` with `β ++ y ∈ E`. -/
theorem sum_condDensity_refTensor_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t n p : ℕ} (hp : p ≤ n)
    (Es : Fin t → Finset ι) (β : Fin t → Fin p → F2Vec (ι × ι))
    (hβ : piDensity (fun j T => ((refTensorLaw (Es j) p).p T : ℝ)) β ≠ 0)
    (E : (Fin t → Fin n → F2Vec (ι × ι)) → Prop) :
    ∑ x ∈ Finset.univ.filter E,
        condDensity (piDensity (fun j T => ((refTensorLaw (Es j) n).p T : ℝ)))
          (fun x => truncTuple hp x = β) x
      = densMass (piDensity (fun j T => ((refTensorLaw (Es j) (n-p)).p T : ℝ)))
          (fun y => E (fun j b => Fin.append (β j) (y j)
            (Fin.cast (Nat.add_sub_of_le hp).symm b))) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hmass : densMass (piDensity (fun j T => ((refTensorLaw (Es j) (p+r)).p T : ℝ)))
        (fun x => truncTuple hp x = β)
      = piDensity (fun j T => ((refTensorLaw (Es j) p).p T : ℝ)) β := by
    have h := densMass_refTensor_prefix (r := r) Es β (fun _ => True)
    simp only [and_true] at h
    have hsum : densMass (piDensity (fun j T => ((refTensorLaw (Es j) r).p T : ℝ)))
        (fun _ => True) = 1 := by
      simp only [densMass, Finset.filter_true]
      exact sum_piDensity_eq_one _ (fun j => by
        rw [← NNReal.coe_sum, (refTensorLaw (Es j) r).mass_one, NNReal.coe_one])
    rw [hsum, mul_one] at h
    exact h
  have hnum : ∑ x ∈ Finset.univ.filter E,
        condDensity (piDensity (fun j T => ((refTensorLaw (Es j) (p+r)).p T : ℝ)))
          (fun x => truncTuple hp x = β) x
      = densMass (piDensity (fun j T => ((refTensorLaw (Es j) (p+r)).p T : ℝ)))
          (fun x => truncTuple hp x = β ∧ E x) /
        densMass (piDensity (fun j T => ((refTensorLaw (Es j) (p+r)).p T : ℝ)))
          (fun x => truncTuple hp x = β) := by
    rw [densMass, Finset.sum_div]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hE : E x <;> by_cases hx : truncTuple hp x = β <;>
      simp [condDensity, hE, hx]

  rw [hnum, densMass_refTensor_prefix, hmass, mul_div_cancel_left₀ _ hβ]
  have hcast : ∀ (r' : ℕ) (hr' : r' = r) (ha : p + r' = p + r),
      densMass (piDensity (fun j T => ((refTensorLaw (Es j) r').p T : ℝ)))
          (fun y => E (fun j b => Fin.append (β j) (y j) (Fin.cast ha.symm b)))
        = densMass (piDensity (fun j T => ((refTensorLaw (Es j) r).p T : ℝ)))
          (fun y => E (fun j => Fin.append (β j) (y j))) := by
    intro r' hr' ha
    subst r'
    rfl
  exact (hcast _ (Nat.add_sub_cancel_left p r) (Nat.add_sub_of_le hp)).symm

/-- Under the reference product, the `p`-row prefixes whose span has dimension `≠ p` have mass at
most `2^{p - dim (packetSpace Es)}`, by Lemma 6.41's general-position bound. -/
theorem densMass_refTensor_rank_defect_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t p : ℕ} (Es : Fin t → Finset ι) :
    densMass (piDensity (fun j T => ((refTensorLaw (Es j) p).p T : ℝ)))
      (fun β => Module.finrank F2 ↥(sigmaOfTuple β) ≠ p)
      ≤ (2 : ℝ) ^ ((p : ℤ) - Module.finrank F2 ↥(packetSpace Es)) := by
  classical
  rw [densMass_refTensor_eq_unifProb_rows]
  have herr := prob_not_linearIndependent_le (X := ↥(packetSpace Es))
    (Module.finrank F2 ↥(packetSpace Es)) p 0 rfl (Nat.zero_le p) ⊥ (by simp)
  simp only [Nat.sub_zero] at herr
  refine le_trans (le_of_eq (unifProb_congr (fun b => ?_))) herr
  have hrow : rowOfTuple (fun j i a => (b i : F2Vec (Fin t × ι × ι)) (j,a))
      = fun i => (b i : F2Vec (Fin t × ι × ι)) := by
    funext i a
    simp [rowOfTuple, Finset.sum_apply, block_apply]
  have hmap : Submodule.map (packetSpace Es).subtype (Submodule.span F2 (Set.range b)) =
      Submodule.span F2 (Set.range (fun i => (b i : F2Vec (Fin t × ι × ι)))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hrank := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
    (packetSpace Es).subtype (Submodule.injective_subtype _) (Submodule.span F2 (Set.range b)))
  rw [hmap] at hrank
  change (Module.finrank F2 (Submodule.span F2 (Set.range
    (rowOfTuple (fun j i a => (b i : F2Vec (Fin t × ι × ι)) (j,a))))) ≠ p) ↔ _
  rw [hrow]
  have hb : (⊥ : Submodule F2 ↥(packetSpace Es)) ⊔ Submodule.span F2 (Set.range b) =
      Submodule.span F2 (Set.range b) := bot_sup_eq _
  rw [hb]
  exact (congrArg (fun n => n ≠ p) hrank.symm).to_iff


/-- Under `packetMixDensity`, the `p`-row prefixes whose span has dimension `≠ p` have mass at most
`K · 2^{p - dim 𝒱(ℰ)}`, with `K = 2^{18k²ℓ₁}`: the reference bound times the bound `K` on the
mixture density. -/
theorem sum_mass_rank_defect_packetMix_le {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] (pa : AlicePacket3 H P.k P.t)
    {p : ℕ} (hp : p ≤ 2 * P.ell₁) :
    ∑ β ∈ Finset.univ.filter
        (fun β : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k) =>
          Module.finrank F2 ↥(sigmaOfTuple β) ≠ p),
      densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β)
    ≤ (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) *
        (2 : ℝ) ^ ((p : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
  classical
  let K : ℝ := 2 ^ (18 * P.k ^ 2 * P.ell₁)
  have ht : (0 : ℝ) < P.t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P.t)
  have hdom : ∀ x, packetMixDensity P pa x ≤
      K * piDensity (packetRefLaw (2 * P.ell₁) pa) x := by
    intro x
    have hφ : (∑ j : Fin P.t, packetPhi P pa j (x j)) ≤ (P.t : ℝ) * K := by
      calc _ ≤ ∑ j : Fin P.t, K := Finset.sum_le_sum fun j _ => packetPhi_le P pa j (x j)
           _ = _ := by simp
    have havg : (∑ j : Fin P.t, packetPhi P pa j (x j)) / (Fintype.card (Fin P.t) : ℝ) ≤ K := by
      rw [Fintype.card_fin]
      exact (div_le_iff₀ ht).2 (by simpa only [mul_comm] using hφ)
    calc packetMixDensity P pa x
        ≤ piDensity (packetRefLaw (2 * P.ell₁) pa) x * K :=
          mul_le_mul_of_nonneg_left havg
            (piDensity_nonneg _ (packetRefLaw_nonneg _ pa) x)
      _ = _ := mul_comm _ _
  have hmass : ∀ n (hn : p ≤ n)
      (β : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k)),
      densMass (piDensity (packetRefLaw n pa)) (fun x => truncTuple hn x = β)
        = piDensity (packetRefLaw p pa) β := by
    intro n hn β
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := densMass_refTensor_prefix (r := r) (packetRefSets pa) β (fun _ => True)
    simp only [and_true] at h
    have htail : densMass (piDensity (packetRefLaw r pa)) (fun _ => True) = 1 := by
      simp only [densMass, Finset.filter_true]
      exact sum_piDensity_eq_one _ (sum_packetRefLaw r pa)
    rw [show densMass (piDensity (fun j T => ((refTensorLaw (packetRefSets pa j) r).p T : ℝ)))
        (fun _ => True) = 1 from htail, mul_one] at h
    exact h
  calc
    _ ≤ ∑ β ∈ Finset.univ.filter (fun β => Module.finrank F2 ↥(sigmaOfTuple β) ≠ p),
        K * piDensity (packetRefLaw p pa) β := by
      refine Finset.sum_le_sum fun β _ => ?_
      rw [← hmass (2 * P.ell₁) hp β]
      unfold densMass
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hdom x
    _ = K * densMass (piDensity (packetRefLaw p pa))
        (fun β => Module.finrank F2 ↥(sigmaOfTuple β) ≠ p) := by
      rw [densMass, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (densMass_refTensor_rank_defect_le (packetRefSets pa)) (by positivity)

/-- A prefix of an iid uniform tuple is iid uniform; the unused coordinates keep total mass one. -/
theorem unifProb_prefix {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (h : m ≤ n) (E : (Fin m → α) → Prop) :
    unifProb (Fin n → α) (fun x => E (fun i => x (Fin.castLE h i))) =
      unifProb (Fin m → α) E := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [unifProb_eq_ratio, unifProb_eq_ratio]
  have hsum : (∑ x : Fin (m+r) → α, if E (fun i => x (Fin.castLE h i)) then (1 : ℝ) else 0)
      = (∑ x : Fin m → α, if E x then (1 : ℝ) else 0) * Fintype.card (Fin r → α) := by
    rw [← (Fin.appendEquiv m r).sum_comp]
    rw [Fintype.sum_prod_type]
    have hc : Fin.castLE h = Fin.castAdd r := by funext i; exact Fin.ext rfl
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hc, Fin.append_left, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hsum, ← Fintype.card_congr (Fin.appendEquiv (α := α) m r), Fintype.card_prod]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero (α := Fin r → α))


/-- The span of the first `ell` rows of the tuple obtained by appending fresh rows `y` to a prefix
`β` is `σ(β) ⊔ span(y₀, …, y_{ell-p-1})`. -/
theorem sigmaOfTuple_completion_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t n ell p : ℕ} (hp : p ≤ n) (hpe : p ≤ ell) (he : ell ≤ n)
    (β : Fin t → Fin p → F2Vec (ι × ι))
    (y : Fin (n-p) → F2Vec (Fin t × ι × ι)) :
    sigmaOfTuple (truncTuple he (fun j b =>
      Fin.append (β j) (fun i a => y i (j,a)) (Fin.cast (Nat.add_sub_of_le hp).symm b)))
      = sigmaOfTuple β ⊔ Submodule.span F2
        (Set.range (fun i : Fin (ell-p) => y (Fin.castLE (by omega) i))) := by
  classical
  let Γ := truncTuple he (fun j b =>
    Fin.append (β j) (fun i a => y i (j,a)) (Fin.cast (Nat.add_sub_of_le hp).symm b))
  have hrow : ∀ b : Fin ell, rowOfTuple Γ b =
      if h : b.val < p then rowOfTuple β ⟨b.val,h⟩
      else y ⟨b.val-p, by omega⟩ := by
    intro b
    by_cases hb : b.val < p
    · rw [dite_eq_left hb]
      have hi : Fin.cast (Nat.add_sub_of_le hp).symm (Fin.castLE he b) =
          Fin.castAdd (n-p) (⟨b.val,hb⟩ : Fin p) := Fin.ext rfl
      unfold rowOfTuple Γ truncTuple
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change Fin.append (β j) (fun i a => y i (j,a))
        (Fin.cast (Nat.add_sub_of_le hp).symm (Fin.castLE he b)) = _
      rw [hi, Fin.append_left]
    · rw [dite_eq_right hb]
      have hi : Fin.cast (Nat.add_sub_of_le hp).symm (Fin.castLE he b) =
          Fin.natAdd p (⟨b.val-p, by omega⟩ : Fin (n-p)) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_castLE, Fin.val_natAdd]
        omega
      have hfun : (fun j => Γ j b) = fun j a => y ⟨b.val-p, by omega⟩ (j,a) := by
        funext j
        change Fin.append _ _ _ = _
        rw [hi, Fin.append_right]
      unfold rowOfTuple
      rw [show (fun j => block j (Γ j b)) =
          (fun j => block j (fun a => y ⟨b.val-p, by omega⟩ (j,a))) from
        congrArg (fun f => fun j => block j (f j)) hfun]
      funext a
      simp [Finset.sum_apply, block_apply]
  have hrange : Set.range (rowOfTuple Γ) =
      Set.range (rowOfTuple β) ∪
        Set.range (fun i : Fin (ell-p) => y (Fin.castLE (by omega) i)) := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      rw [hrow]
      split
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inr ⟨⟨b.val-p, by omega⟩,rfl⟩
    · rintro (⟨b,rfl⟩ | ⟨i,rfl⟩)
      · refine ⟨Fin.castLE hpe b, ?_⟩
        rw [hrow]
        split
        · rfl
        · rename_i h
          exact (h b.isLt).elim
      · refine ⟨⟨p+i.val, by omega⟩, ?_⟩
        rw [hrow, dite_eq_right (by simp)]
        congr 1
        apply Fin.ext
        simp
  change Submodule.span F2 (Set.range (rowOfTuple Γ)) = _
  rw [hrange, Submodule.span_union]
  rfl


/-- `dim 𝒱(ℰ) = 9k²t`: each of the `t` packet blocks has `(3k)²` coordinates. -/
theorem finrank_alicePacketSpace {H : Hypergraph3 V} {k t : ℕ} (pa : AlicePacket3 H k t) :
    Module.finrank F2 ↥(alicePacketSpace pa) = 9*k^2*t := by
  classical
  rw [alicePacketSpace, packetSpace, finrank_coordSubspace]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin t × VertexIndex V k × VertexIndex V k => p.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hf : ∀ j : Fin t,
      ((packetIndex (packetRefSets pa)).filter (fun p => p.1 = j)).card = (3*k)^2 := by
    intro j
    rw [show (3*k)^2 = (((packetRefSets pa j) ×ˢ (packetRefSets pa j))).card by
      rw [Finset.card_product, packetRefSets, Tripled.card_carrier, tripledOf_numTriples]; ring]
    refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
    · intro a ha
      have h := Finset.mem_filter.1 ha
      exact Finset.mem_product.2 (by simpa only [h.2] using mem_packetIndex.1 h.1)
    · intro a ha b hb heq
      exact Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) heq
    · intro b hb
      refine ⟨(j,b), Finset.mem_filter.2 ⟨mem_packetIndex.2 (Finset.mem_product.1 hb), rfl⟩,rfl⟩
  change (∑ j : Fin t, ((packetIndex (packetRefSets pa)).filter (fun p => p.1 = j)).card) = _
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring
/-- Under Condition 3.9, for `p ≤ ell ≤ 2ℓ₁` the two rank errors of the reference law satisfy
`2^{ell - 9k²t} + K · 2^{p - 9k²t} ≤ ½ t^{-1/4}`, with `K = 2^{18k²ℓ₁}`. -/
theorem covering_reference_errors_le {C : ℝ} (P : Condition39 C)
    {p ell : ℕ} (hℓ : ell ≤ 2 * P.ell₁) (hp : p ≤ ell) :
    (2 : ℝ) ^ ((ell : ℤ) - (9 * P.k^2 * P.t : ℕ)) +
      (2 : ℝ) ^ (18 * P.k^2 * P.ell₁) *
        (2 : ℝ) ^ ((p : ℤ) - (9 * P.k^2 * P.t : ℕ))
      ≤ (1/2 : ℝ) * (P.t : ℝ) ^ (-(1 : ℝ)/4) := by
  have hk2 : 2 ≤ P.k := by exact_mod_cast cond39_two_le_k P
  have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
  have ht4k : 4 * P.k ≤ P.t := by
    have hk : (1 : ℝ) ≤ P.k := P.one_le_k
    have hkpow : (P.k : ℝ) ≤ (P.k : ℝ)^4 := by
      nlinarith [sq_nonneg ((P.k : ℝ)^2 - 1), sq_nonneg ((P.k : ℝ)-1)]
    have hC := mul_le_mul_of_nonneg_right P.hC (pow_nonneg (Nat.cast_nonneg P.k : (0 : ℝ) ≤ P.k) 4)
    have h := Real.add_one_le_exp (C * (P.k : ℝ)^4)
    have ht := P.t_ge
    have hreal : 4 * (P.k : ℝ) ≤ P.t := by nlinarith
    exact_mod_cast hreal
  have hsmall : ell + 2 ≤ P.t := by omega
  have hAt := Nat.mul_le_mul_left (18 * P.k^2) (show 4*P.ell₁ ≤ P.t by omega)
  have htX : P.t ≤ P.k^2 * P.t := Nat.le_mul_of_pos_left _ (by positivity)
  have hsize : 18 * P.k^2 * P.ell₁ + ell + P.t + 2 ≤ 9 * P.k^2 * P.t := by
    nlinarith
  have hpowp : (2 : ℝ)^((p : ℤ) - (9 * P.k^2 * P.t : ℕ))
      ≤ (2 : ℝ)^((ell : ℤ) - (9 * P.k^2 * P.t : ℕ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK : (1 : ℝ) ≤ (2 : ℝ)^(18 * P.k^2 * P.ell₁) := one_le_pow₀ (by norm_num)
  have hprod : (2 : ℝ)^(18 * P.k^2 * P.ell₁) *
      (2 : ℝ)^((ell : ℤ) - (9 * P.k^2 * P.t : ℕ))
      ≤ (2 : ℝ)^(-(P.t : ℤ)-2) := by
    calc _ = (2 : ℝ)^((18 * P.k^2 * P.ell₁ : ℕ) +
          ((ell : ℤ) - (9 * P.k^2 * P.t : ℕ))) := by
            rw [zpow_add₀ (by norm_num), zpow_natCast]
         _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by
           have hs : ((18 * P.k^2 * P.ell₁ : ℕ) : ℤ) + ell + P.t + 2
               ≤ ((9 * P.k^2 * P.t : ℕ) : ℤ) := by exact_mod_cast hsize
           omega)
  have hpower : 2 * (2 : ℝ)^(-(P.t : ℤ)-2) = (1/2 : ℝ) * ((2 : ℝ)^P.t)⁻¹ := by
    rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
    norm_num
    ring
  have htpos : (0 : ℝ) < P.t := by
    have : 1 ≤ P.t := by omega
    exact_mod_cast this
  have ht1 : (1 : ℝ) ≤ P.t := by exact_mod_cast Nat.succ_le_of_lt (by omega : 0 < P.t)
  have htpow : (P.t : ℝ) ≤ (2 : ℝ)^P.t := by
    exact_mod_cast (Nat.lt_two_pow_self (n := P.t)).le
  have hinv : ((2 : ℝ)^P.t)⁻¹ ≤ (P.t : ℝ)^(-(1 : ℝ)/4) := by
    refine le_trans (inv_anti₀ htpos htpow) ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  calc _ ≤ 2 * ((2 : ℝ)^(18 * P.k^2 * P.ell₁) *
        (2 : ℝ)^((ell : ℤ) - (9 * P.k^2 * P.t : ℕ))) := by
          have h := mul_le_mul_of_nonneg_left hpowp
            (show 0 ≤ (2 : ℝ)^(18 * P.k^2 * P.ell₁) by positivity)
          have h' := mul_le_mul_of_nonneg_right hK
            (show 0 ≤ (2 : ℝ)^((ell : ℤ) - (9 * P.k^2 * P.t : ℕ)) by positivity)
          nlinarith
       _ ≤ 2 * (2 : ℝ)^(-(P.t : ℤ)-2) := mul_le_mul_of_nonneg_left hprod (by norm_num)
       _ = (1/2 : ℝ) * ((2 : ℝ)^P.t)⁻¹ := hpower
       _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by norm_num)

/-- **The reference-law contribution in step 6.** For `p ≤ ell ≤ 2ℓ₁`, under the reference
product law conditioned on the `p`-prefix tuple `β₀`, the law of the completed `ell`-span is
compared with `unifWindowLaw ell (σ β₀) 𝒱(ℰ)`; the `packetMixDensity`-weighted sum over `β₀` of
these half-`L¹` distances is at most `½ t^{-1/4}`.

The proof splits on the rank of `β₀`:

* If the first `p` rows are independent, `dim (σ β₀) = p` and the remaining `ell - p` rows are
  fresh uniform vectors of `𝒱(ℰ)`. Lemma 6.41 at `q = p`, `n = 9k²t` gives `2^{ell-n}`.
* If they are dependent, `dim (σ β₀) < p`, so the `ell - p` fresh rows cannot reach dimension
  `ell` and the pointwise distance is `1`. These `β₀` are bounded by their mass instead:
  `densMass D S ≤ K · densMass (piDensity P) S` (because `packetPhi ≤ K`), and the reference mass
  of a dependent prefix is at most `2^{p-n}` by `prob_not_linearIndependent_le`; then
  `K · 2^{p-n} = 2^{18k²ℓ₁+p-9k²t}` is far below `t^{-1/4}` (`covering_reference_errors_le`). -/
theorem sum_densMass_mul_halfL1_refCond_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] (pa : AlicePacket3 H P.k P.t) {p ell : ℕ} (hp : p ≤ 2 * P.ell₁)
    (hpℓ : p ≤ ell) (hℓ : ell ≤ 2 * P.ell₁) :
    ∑ β₀ : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k),
        densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β₀)
          * halfL1 (fun L => ∑ x ∈ Finset.univ.filter
                (fun x => sigmaOfTuple (truncTuple hℓ x) = L),
                condDensity (piDensity (packetRefLaw (2 * P.ell₁) pa))
                  (fun x => truncTuple hp x = β₀) x)
              (unifWindowLaw ell (sigmaOfTuple β₀) (alicePacketSpace pa))
      ≤ (1 / 2 : ℝ) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  let tailLaw := fun (β : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k))
      (L : Submodule F2 (PacketVec V P.k P.t)) =>
    unifProb (Fin (2 * P.ell₁ - p) → ↥(alicePacketSpace pa))
      (fun y => sigmaOfTuple (truncTuple hℓ (fun j b =>
        Fin.append (β j) (fun i a => (y i : PacketVec V P.k P.t) (j,a))
          (Fin.cast (Nat.add_sub_of_le hp).symm b))) = L)
  have hzero : ∀ β : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k),
      piDensity (packetRefLaw p pa) β = 0 →
      densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β) = 0 := by
    intro β hβ
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxβ : truncTuple hp x = β := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    have href : piDensity (packetRefLaw (2 * P.ell₁) pa) x = 0 := by
      by_contra hx
      have hprefix : piDensity (packetRefLaw p pa) (truncTuple hp x) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro j _
        have hj : packetRefLaw (2 * P.ell₁) pa j (x j) ≠ 0 :=
          Finset.prod_ne_zero_iff.1 hx j (Finset.mem_univ j)
        have hj' : (refTensorLaw (packetRefSets pa j) (2 * P.ell₁)).p (x j) ≠ 0 := by
          exact_mod_cast (show ((refTensorLaw (packetRefSets pa j) (2 * P.ell₁)).p (x j) : ℝ) ≠ 0 from hj)
        have hsupp := (refTensorLaw_p_ne_zero_iff (packetRefSets pa j) (x j)).1 hj'
        have hpre := (refTensorLaw_p_ne_zero_iff (packetRefSets pa j)
          ((truncTuple hp x) j)).2 (fun b => hsupp (Fin.castLE hp b))
        change ((refTensorLaw (packetRefSets pa j) p).p ((truncTuple hp x) j) : ℝ) ≠ 0
        exact_mod_cast hpre
      exact hprefix (by rw [hxβ, hβ])
    simp only [packetMixDensity, href, zero_mul]
  calc
    _ = ∑ β, densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β) *
        halfL1 (tailLaw β) (unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa)) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases hβ : piDensity (packetRefLaw p pa) β = 0
      · rw [hzero β hβ, zero_mul, zero_mul]
      · congr 1
        congr 1
        funext L
        exact (sum_condDensity_refTensor_prefix hp (packetRefSets pa) β hβ
          (fun x => sigmaOfTuple (truncTuple hℓ x) = L)).trans
            (densMass_refTensor_eq_unifProb_rows (packetRefSets pa) _)
    _ ≤ _ := by
      have hnn : ∀ x, 0 ≤ packetMixDensity P pa x := fun x =>
        mul_nonneg (piDensity_nonneg _ (packetRefLaw_nonneg _ pa) x)
          (div_nonneg (Finset.sum_nonneg fun j _ => packetPhi_nonneg P pa j (x j))
            (Nat.cast_nonneg _))
      have hunit : ∀ β, halfL1 (tailLaw β)
          (unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa)) ≤ 1 := by
        intro β
        have htail1 : ∑ L, tailLaw β L = 1 := sum_unifProb_fiberwise _
        have hU1 : ∑ L, unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa) L ≤ 1 := by
          simp only [unifWindowLaw_eq_ite]
          rw [Finset.sum_ite_mem]
          simp only [Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          by_cases hz : (Finset.univ.filter (fun M : Submodule F2 (PacketVec V P.k P.t) =>
              Module.finrank F2 M = ell ∧ sigmaOfTuple β ≤ M ∧ M ≤ alicePacketSpace pa)).card = 0
          · simp [hz]
          · rw [mul_inv_cancel₀ (by exact_mod_cast hz : ((Finset.univ.filter
                (fun M : Submodule F2 (PacketVec V P.k P.t) =>
                  Module.finrank F2 M = ell ∧ sigmaOfTuple β ≤ M ∧ M ≤ alicePacketSpace pa)).card : ℝ) ≠ 0)]
        have hTV : halfL1 (tailLaw β)
            (unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa))
            ≤ (1 / 2 : ℝ) * (∑ L, tailLaw β L +
                ∑ L, unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa) L) := by
          unfold halfL1
          rw [← Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => ?_) (by norm_num)
          have ht0 : 0 ≤ tailLaw β L := unifProb_nonneg _ _
          have hu0 := unifWindowLaw_nonneg ell (sigmaOfTuple β) (alicePacketSpace pa) L
          exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
        rw [htail1] at hTV
        linarith
      let f := fun β : Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k) =>
        densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β) *
          halfL1 (tailLaw β) (unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa))
      have hbad : ∑ β ∈ Finset.univ.filter
          (fun β => Module.finrank F2 ↥(sigmaOfTuple β) ≠ p), f β
          ≤ (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) *
            (2 : ℝ) ^ ((p : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
        refine le_trans (Finset.sum_le_sum fun β _ => ?_)
          (sum_mass_rank_defect_packetMix_le P pa hp)
        exact mul_le_of_le_one_right (Finset.sum_nonneg fun x _ => hnn x) (hunit β)
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun β => Module.finrank F2 ↥(sigmaOfTuple β) = p) f
      have hgood :
          (∑ β ∈ Finset.univ.filter (fun β => Module.finrank F2 ↥(sigmaOfTuple β) = p), f β) +
            (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) *
              (2 : ℝ) ^ ((p : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa))
          ≤ (1 / 2 : ℝ) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by

        have hell : ell ≤ Module.finrank F2 ↥(alicePacketSpace pa) := by
          rw [finrank_alicePacketSpace]
          have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
          have hk : 1 ≤ P.k := P.k_pos
          have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
          nlinarith [Nat.one_le_pow 2 P.k hk]
        have hpoint : ∀ β, piDensity (packetRefLaw p pa) β ≠ 0 →
            Module.finrank F2 ↥(sigmaOfTuple β) = p →
            halfL1 (tailLaw β) (unifWindowLaw ell (sigmaOfTuple β) (alicePacketSpace pa))
              ≤ (2 : ℝ) ^ ((ell : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
          intro β hβ hdim
          have hQW : sigmaOfTuple β ≤ alicePacketSpace pa := by
            apply Submodule.span_le.2
            rintro _ ⟨b,rfl⟩
            refine Submodule.sum_mem _ fun j _ => block_mem_packetSpace (packetRefSets pa) j ?_
            have hj : packetRefLaw p pa j (β j) ≠ 0 :=
              Finset.prod_ne_zero_iff.1 hβ j (Finset.mem_univ j)
            have hj' : (refTensorLaw (packetRefSets pa j) p).p (β j) ≠ 0 := by
              exact_mod_cast (show ((refTensorLaw (packetRefSets pa j) p).p (β j) : ℝ) ≠ 0 from hj)
            exact supportedIn_iff.1 ((refTensorLaw_p_ne_zero_iff _ _).1 hj' b)
          have htail : tailLaw β = fun L =>
              unifProb (Fin (ell-p) → ↥(alicePacketSpace pa))
                (fun y => sigmaOfTuple β ⊔ Submodule.span F2
                  (Set.range (fun i => (y i : PacketVec V P.k P.t))) = L) := by
            funext L
            change unifProb _ _ = _
            calc _ = unifProb (Fin (2*P.ell₁-p) → ↥(alicePacketSpace pa))
                  (fun y => sigmaOfTuple β ⊔ Submodule.span F2 (Set.range
                    (fun i : Fin (ell-p) =>
                      (y (Fin.castLE (by omega) i) : PacketVec V P.k P.t))) = L) := by
                    apply unifProb_congr
                    intro y
                    rw [sigmaOfTuple_completion_eq hp hpℓ hℓ β]
                 _ = _ := unifProb_prefix (α := ↥(alicePacketSpace pa))
                    (m := ell-p) (n := 2*P.ell₁-p) (by omega)
                    (fun y => sigmaOfTuple β ⊔ Submodule.span F2
                      (Set.range (fun i => (y i : PacketVec V P.k P.t))) = L)
          rw [htail]
          exact halfL1_spanLaw_unifWindowLaw_le hQW rfl hdim hpℓ hell
        have hM : ∑ x, packetMixDensity P pa x = 1 := by
          unfold packetMixDensity
          simp_rw [← mul_div_assoc, Finset.mul_sum]
          rw [← Finset.sum_div, Finset.sum_comm]
          simp_rw [sum_piDensity_mul_single (packetRefLaw (2*P.ell₁) pa)
            (sum_packetRefLaw (2*P.ell₁) pa),
            sum_packetRefLaw_mul_packetPhi P pa]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact div_self (by exact_mod_cast NeZero.ne P.t)
        have hweights : ∑ β, densMass (packetMixDensity P pa)
            (fun x => truncTuple hp x = β) = 1 := by
          have h := Finset.sum_fiberwise Finset.univ (truncTuple hp) (packetMixDensity P pa)
          refine Eq.trans ?_ (h.trans hM)
          refine Finset.sum_congr (by ext β; simp) ?_
          intro β _
          unfold densMass
          exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
        have hgoodBound : (∑ β ∈ Finset.univ.filter
            (fun β => Module.finrank F2 ↥(sigmaOfTuple β) = p), f β) ≤
            (2 : ℝ) ^ ((ell : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
          calc _ ≤ ∑ β ∈ Finset.univ.filter
                (fun β => Module.finrank F2 ↥(sigmaOfTuple β) = p),
                densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β) *
                  (2 : ℝ) ^ ((ell : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
                  refine Finset.sum_le_sum fun β hβ => ?_
                  have hdim : Module.finrank F2 ↥(sigmaOfTuple β) = p := by
                    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hβ
                  by_cases hz : piDensity (packetRefLaw p pa) β = 0
                  · simp only [f, hzero β hz, zero_mul, le_refl]
                  · exact mul_le_mul_of_nonneg_left (hpoint β hz hdim)
                      (Finset.sum_nonneg fun x _ => hnn x)
               _ = (∑ β ∈ Finset.univ.filter
                  (fun β => Module.finrank F2 ↥(sigmaOfTuple β) = p),
                  densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β)) *
                    (2 : ℝ) ^ ((ell : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
                      rw [Finset.sum_mul]
               _ ≤ 1 * (2 : ℝ) ^ ((ell : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    rw [← hweights]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun β _ _ => Finset.sum_nonneg fun x _ => hnn x)
               _ = _ := one_mul _
        have hnumeric : (2 : ℝ) ^ ((ell : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa)) +
              (2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) *
                (2 : ℝ) ^ ((p : ℤ) - Module.finrank F2 ↥(alicePacketSpace pa))
            ≤ (1 / 2 : ℝ) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [finrank_alicePacketSpace]
          exact covering_reference_errors_le P hℓ hpℓ
        linarith

      change ∑ β, f β ≤ _
      linarith

/-- **Step 6, normalised.**  The mixture bound of §6 read on the observable
`(Q, L) = (σ(𝒜_{[p]}), σ(𝒜_{[ell]}))` rather than on the tuple itself.

The hypothesis `p ≤ ell` is needed: `Q` is the span of the first `p` advice rows and `L` the span of
the first `ell`, so for `p > ell` the zoom window `{L : dim L = ell, Q ≤ L ≤ W}` is generically
empty, `unifWindowLaw ell Q W ≡ 0`, and the left-hand side is `½` rather than `t^{-1/4}`. Both
uses supply it (`q₀_le_ell₁` for Lemma 6.42, and `0 ≤ ℓ₁` for Proposition 6.45). -/
theorem sum_halfL1_packetMixDensity_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] (pa : AlicePacket3 H P.k P.t) {p ell : ℕ} (hp : p ≤ 2 * P.ell₁)
    (hpℓ : p ≤ ell) (hℓ : ell ≤ 2 * P.ell₁) :
    ∑ Q : Submodule (ZMod 2) (PacketVec V P.k P.t), (1 / 2 : ℝ) *
        ∑ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
          |densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q
                ∧ sigmaOfTuple (truncTuple hℓ x) = L)
            - densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q)
              * unifWindowLaw ell Q (alicePacketSpace pa) L|
      ≤ (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  -- (a) coarsen, (b) push forward, (c) replace the reference conditional, as in the header of
  -- §7. The reference replacement is `sum_densMass_mul_halfL1_refCond_le`.
  classical
  have hDnn : ∀ x, 0 ≤ packetMixDensity P pa x := by
    intro x
    rw [packetMixDensity]
    refine mul_nonneg (piDensity_nonneg _ (packetRefLaw_nonneg (2 * P.ell₁) pa) x) ?_
    exact div_nonneg (Finset.sum_nonneg fun i _ => packetPhi_nonneg P pa i (x i))
      (Nat.cast_nonneg _)
  set W : (Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) → ℝ :=
    fun β₀ => densMass (packetMixDensity P pa) (fun x => truncTuple hp x = β₀) with hWdef
  have hWnn : ∀ β₀, 0 ≤ W β₀ := fun β₀ => Finset.sum_nonneg fun x _ => hDnn x
  set N : (Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) →
      Submodule (ZMod 2) (PacketVec V P.k P.t) → ℝ :=
    fun β₀ L => ∑ x ∈ Finset.univ.filter (fun x => sigmaOfTuple (truncTuple hℓ x) = L),
      condDensity (packetMixDensity P pa) (fun x => truncTuple hp x = β₀) x with hNdef
  set Nr : (Fin P.t → Fin p → F2Vec (VertexIndex V P.k × VertexIndex V P.k)) →
      Submodule (ZMod 2) (PacketVec V P.k P.t) → ℝ :=
    fun β₀ L => ∑ x ∈ Finset.univ.filter (fun x => sigmaOfTuple (truncTuple hℓ x) = L),
      condDensity (piDensity (packetRefLaw (2 * P.ell₁) pa))
        (fun x => truncTuple hp x = β₀) x with hNrdef
  -- (a): the coarsening bound, with both groupings applied to its left-hand side
  have hcoarse := sum_halfL1_coarsen_le
    (β := Submodule (ZMod 2) (PacketVec V P.k P.t)) (sigmaOfTuple (t := P.t) (ℓ := p)) W hWnn N
    (fun Q L => unifWindowLaw ell Q (alicePacketSpace pa) L)
  have hgroup1 : ∀ Q L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      (∑ β₀ ∈ Finset.univ.filter (fun β₀ => sigmaOfTuple β₀ = Q), W β₀ * N β₀ L)
        = densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q
            ∧ sigmaOfTuple (truncTuple hℓ x) = L) := fun Q L =>
    sum_filter_densMass_mul_condDensity (packetMixDensity P pa) hDnn (truncTuple hp)
      sigmaOfTuple (fun x => sigmaOfTuple (truncTuple hℓ x)) Q L
  have hgroup2 : ∀ Q L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      (∑ β₀ ∈ Finset.univ.filter (fun β₀ => sigmaOfTuple β₀ = Q),
          W β₀ * unifWindowLaw ell Q (alicePacketSpace pa) L)
        = densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q)
            * unifWindowLaw ell Q (alicePacketSpace pa) L := by
    intro Q L
    rw [← Finset.sum_mul]
    congr 1
    exact sum_filter_densMass (packetMixDensity P pa) (truncTuple hp) sigmaOfTuple Q
  have hLHS : ∑ Q : Submodule (ZMod 2) (PacketVec V P.k P.t), (1 / 2 : ℝ) *
      ∑ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
        |densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q
              ∧ sigmaOfTuple (truncTuple hℓ x) = L)
          - densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q)
            * unifWindowLaw ell Q (alicePacketSpace pa) L|
      = ∑ Q : Submodule (ZMod 2) (PacketVec V P.k P.t), (1 / 2 : ℝ) *
          ∑ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
            |(∑ β₀ ∈ Finset.univ.filter (fun β₀ => sigmaOfTuple β₀ = Q), W β₀ * N β₀ L)
              - (∑ β₀ ∈ Finset.univ.filter (fun β₀ => sigmaOfTuple β₀ = Q),
                  W β₀ * unifWindowLaw ell Q (alicePacketSpace pa) L)| := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hgroup1 Q L, hgroup2 Q L]
  rw [hLHS]
  refine le_trans hcoarse ?_
  -- (b) + (c): the triangle inequality, then the two halves
  have hsplit : ∀ β₀, W β₀ * halfL1 (N β₀) (unifWindowLaw ell (sigmaOfTuple β₀)
        (alicePacketSpace pa))
      ≤ W β₀ * halfL1 (condDensity (packetMixDensity P pa) (fun x => truncTuple hp x = β₀))
            (condDensity (piDensity (packetRefLaw (2 * P.ell₁) pa))
              (fun x => truncTuple hp x = β₀))
        + W β₀ * halfL1 (Nr β₀) (unifWindowLaw ell (sigmaOfTuple β₀)
            (alicePacketSpace pa)) := by
    intro β₀
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hWnn β₀)
    refine le_trans (halfL1_triangle (N β₀) (Nr β₀) _) (add_le_add ?_ le_rfl)
    exact halfL1_pushforward_le (fun x => sigmaOfTuple (truncTuple hℓ x))
      (condDensity (packetMixDensity P pa) (fun x => truncTuple hp x = β₀))
      (condDensity (piDensity (packetRefLaw (2 * P.ell₁) pa))
        (fun x => truncTuple hp x = β₀))
  refine le_trans (Finset.sum_le_sum fun β₀ _ => hsplit β₀) ?_
  rw [Finset.sum_add_distrib]
  have hmix := sum_densMass_mul_halfL1_packetTuple_le P pa hp
  rw [Fintype.card_fin] at hmix
  have hnum : (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ (18 * P.k ^ 2 * P.ell₁) - 1) / (P.t : ℝ))
      ≤ (1 / 2 : ℝ) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_left (sqrt_pow_sub_one_div_le P) (by norm_num)
  have href := sum_densMass_mul_halfL1_refCond_le P pa hp hpℓ hℓ
  linarith


end PacketSpend

/-- **Lemma 6.38 of TR26-179 for the advice law, un-normalised.**  For `p ≤ ell ≤ 2ℓ₁`, the sum
over `Q` of the half-`L¹` distance between the advice-law joint mass of
`(σ(𝒜_{[p]}), σ(𝒜_{[ell]})) = (Q, ·)` and the mass of `Q` times `unifWindowLaw ell Q 𝒱(ℰ)` is at
most the packet's `𝒥_in`-mass times `t^{-1/4}`.

`p` is the prefix length of the zoom-in (`q₀` for Lemma 6.42, `0` for Proposition 6.45) and `pa`
the Alice packet. The sum over `w` runs over the whole `𝒥_in`-fibre `{𝒰 = pa.2}`, so the critical
index `w.1` and the thinning `w.2.2.1` are random; at a fixed critical index there is no factor
`1/t`. An empty fibre makes both sides `0`.

Both uses are derived below: `sum_dinProb_mul_halfL1_sigmaLaw_le` at `p = q₀`, and
`dinProb_mul_halfL1_sigmaLaw_top_le` at `p = 0`, where `sigmaSub_zero` collapses the `Q`-sum to
`Q = ⊥`.

The hypothesis `hpℓ : p ≤ ell` is needed: `Q` is the span of the first `p` advice rows and `L` the
span of the first `ell`; for `p > ell` the zoom window `{L : dim L = ell, Q ≤ L ≤ W}` is generically
empty, so `unifWindowLaw ell Q W ≡ 0`, the left-hand side is `½ ·` the packet's mass, and
`t^{-1/4} < ½`. `q₀_le_ell₁` (in `Hardness.FourToOne.Inner.Soundness`, from Table 1) supplies it at
`p = q₀`, and `Nat.zero_le` at `p = 0`. -/
theorem sum_halfL1_packetAdviceProb_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (p : ℕ) {ell : ℕ} (hp : p ≤ 2 * P.ell₁)
    (hpℓ : p ≤ ell) (hℓ : ell ≤ 2 * P.ell₁) (pa : AlicePacket3 H P.k P.t) :
    ∑ Q : Submodule (ZMod 2) (PacketVec V P.k P.t), (1 / 2 : ℝ) *
        ∑ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
          |packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q
                ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L)
            - packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q)
              * unifWindowLaw ell Q (alicePacketSpace pa) L|
      ≤ packetAdviceProb P pa (fun _ _ => True) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  -- Steps 1 and 2 are `dinProb_dInPlus_eq_packetAdviceProb` and
  -- `dinProb_uniformAdvice_effTensor`; steps 3, 4 and 5 are §6 above
  -- (`packetAdviceProb_eq_sum_tupleDens`, `packetTupleDens_eq`,
  -- `sum_densMass_mul_halfL1_packetTuple_le`). Step 6 is `sum_halfL1_packetMixDensity_le`;
  -- it remains to factor out the packet's `𝒥_in`-mass.
  classical
  have hNA : ∀ Q L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q
          ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L)
        = packetMass P pa * densMass (packetMixDensity P pa)
            (fun x => sigmaOfTuple (truncTuple hp x) = Q
              ∧ sigmaOfTuple (truncTuple hℓ x) = L) := by
    intro Q L
    exact packetAdviceProb_eq_densMass P pa _ _
      (fun w A => by rw [sigmaSub_eq_sigmaOfTuple, sigmaSub_eq_sigmaOfTuple])
  have hNB : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
      packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q)
        = packetMass P pa * densMass (packetMixDensity P pa)
            (fun x => sigmaOfTuple (truncTuple hp x) = Q) := by
    intro Q
    exact packetAdviceProb_eq_densMass P pa _ _
      (fun w A => by rw [sigmaSub_eq_sigmaOfTuple])
  have hterm : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
      (1 / 2 : ℝ) * ∑ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
          |packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q
                ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L)
            - packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q)
              * unifWindowLaw ell Q (alicePacketSpace pa) L|
        = packetMass P pa * ((1 / 2 : ℝ) *
            ∑ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
              |densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q
                    ∧ sigmaOfTuple (truncTuple hℓ x) = L)
                - densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q)
                  * unifWindowLaw ell Q (alicePacketSpace pa) L|) := by
    intro Q
    have hL : ∀ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
        |packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q
              ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L)
          - packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s p hp A = Q)
            * unifWindowLaw ell Q (alicePacketSpace pa) L|
        = packetMass P pa *
            |densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q
                  ∧ sigmaOfTuple (truncTuple hℓ x) = L)
              - densMass (packetMixDensity P pa) (fun x => sigmaOfTuple (truncTuple hp x) = Q)
                * unifWindowLaw ell Q (alicePacketSpace pa) L| := by
      intro L
      rw [hNA Q L, hNB Q, mul_assoc, ← mul_sub, abs_mul,
        abs_of_nonneg (packetMass_nonneg P pa)]
    rw [Finset.sum_congr rfl fun L _ => hL L, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun Q _ => hterm Q, ← Finset.mul_sum, packetAdviceProb_true]
  exact mul_le_mul_of_nonneg_left (sum_halfL1_packetMixDensity_le P pa hp hpℓ hℓ)
    (packetMass_nonneg P pa)

/-- **Lemma 6.42, un-normalised.**  Under `μ = D_in^+`, the sum over zoom-ins `Q` of
`dinProb μ (packet = pa ∧ Q)` times the half-`L¹` distance between `sigmaLaw` (conditioned on the
packet and `Q`) and `unifWindowLaw ℓ₁ Q 𝒱(ℰ)` is at most `dinProb μ (packet = pa) · t^{-1/4}`.

A zoom-in `Q` of zero mass contributes `0` to the left, and if the Alice packet itself is null
both sides are `0`, so no positivity hypothesis is needed. Dividing by
`dinProb μ (alicePacket3 · = pa) > 0` recovers `sum_dinCond_mul_tvdWindow_le`.

The proof is `dinProb_mul_halfL1_sigmaLaw_eq` (clear the conditioning), then
`dinProb_dInPlus_eq_packetAdviceProb` (condition on the Alice packet, which fixes `ℰ` and the
`𝒥_in`-fibre but leaves the critical index and the thinning random), then
`sum_halfL1_packetAdviceProb_le` at `p = q₀`. -/
theorem sum_dinProb_mul_halfL1_sigmaLaw_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (pa : AlicePacket3 H P.k P.t) :
    ∑ Q, dinProb μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q)
        * halfL1 (sigmaLaw μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q))
            (unifWindowLaw P.ell₁ Q (alicePacketSpace pa))
      ≤ dinProb μ (fun z => alicePacket3 z.1 = pa) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  have hℓ : P.ell₁ ≤ 2 * P.ell₁ := by omega
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ,
      ((FDist.pi fun _ : Fin P.t => FDist.uniform (EdgeChoice H P.k)).p pa.1 : ℝ) = c := ⟨_, rfl⟩
  have hc₀nn : (0 : ℝ) ≤ c₀ := by rw [← hc₀]; exact NNReal.coe_nonneg _
  -- the packet's own mass, cleared of `D_in^+`
  have hmass : dinProb μ (fun z => alicePacket3 z.1 = pa)
      = c₀ * packetAdviceProb P pa (fun _ _ => True) := by
    have h1 : dinProb μ (fun z => alicePacket3 z.1 = pa)
        = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ True) :=
      dinProb_congr _ fun z => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    rw [h1, hμ, dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun _ => True), hc₀]
  -- the two advice probabilities the covering estimate compares
  have hNQ : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
      dinProb μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q)
        = c₀ * packetAdviceProb P pa
            (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q) := by
    intro Q
    rw [hμ, dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun z => z.2.1 = Q), hc₀]
  have hNQL : ∀ Q L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      dinProb μ (fun z => (alicePacket3 z.1 = pa ∧ z.2.1 = Q) ∧ z.1.2.2 = L)
        = c₀ * packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q
            ∧ sigmaSub w.1 P.ell₁ P.s P.ell₁ hℓ A = L) := by
    intro Q L
    have h1 : dinProb μ (fun z => (alicePacket3 z.1 = pa ∧ z.2.1 = Q) ∧ z.1.2.2 = L)
        = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ (z.2.1 = Q ∧ z.1.2.2 = L)) :=
      dinProb_congr _ fun z => and_assoc
    rw [h1, hμ, dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa
      (fun z => z.2.1 = Q ∧ z.1.2.2 = L), hc₀]
  -- every term of the outer sum is `c₀` times the corresponding term for the advice law
  have hterm : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
      dinProb μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q)
          * halfL1 (sigmaLaw μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q))
              (unifWindowLaw P.ell₁ Q (alicePacketSpace pa))
        = c₀ * ((1 / 2 : ℝ) * ∑ L,
            |packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q
                ∧ sigmaSub w.1 P.ell₁ P.s P.ell₁ hℓ A = L)
              - packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q)
                * unifWindowLaw P.ell₁ Q (alicePacketSpace pa) L|) := by
    intro Q
    rw [dinProb_mul_halfL1_sigmaLaw_eq,
      Finset.sum_congr rfl fun L _ => by
        rw [hNQL Q L, hNQ Q, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hc₀nn],
      ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun Q _ => hterm Q, ← Finset.mul_sum, hmass, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sum_halfL1_packetAdviceProb_le P P.q₀ hq₀ (q₀_le_ell₁ P) hℓ pa) hc₀nn

/-- **Lemma 6.42 of TR26-179**, in the weighted-sum form used by Corollary 6.44: for an Alice
packet `pa` of positive mass under `μ = D_in^+`, the conditional expectation of
`TVD_{ℰ,𝒰}(σ(𝒜_{[q₀]}))` given the packet is at most `t^{-1/4}`.

It combines Lemma 6.41 (vectors to subspaces, error `2^{ℓ₁-9k²t}`) and Lemma 6.38 (the covering
estimate). The abstract part of Lemma 6.38 is `Hardness.FourToOne.criticalMixture_conditionalTV_le`;
its instance at the advice sampler, with Proposition 6.9's random critical coordinate, is
`sum_halfL1_packetAdviceProb_le`. The hypothesis `hpa` excludes a null conditioning, where
`dinCond` is `0`.

## The reduction chain

Definition 6.37's `TVD_{ℰ,𝒰}(B)` is indexed by the vector prefix `B` (the tuple of the per-block
advice prefixes) while the sum here is indexed by the subspace `Q = σ(B)`. Three steps connect
them:

1. **Lemma 6.38.**  `criticalMixture_conditionalTV_le` on the per-block tensor tuple alphabet of
   §3c, with `P_j` the uniform reference law, `b_j` the first-`q₀`-entries prefix (`truncTuple`)
   and `φ_j` the likelihood ratio `packetPhi`, gives
   `∑_B ν(B) · d_TV(ν(L | B), ρ(L | B)) ≤ ½√((K-1)/t)` with `K = 2^{18k²ℓ₁}` (one block's
   alphabet; `ERRATA.md` E121) and `ρ` the uniform-advice reference. The structural inputs are
   that the effective tensor tuple has a product law with one block replaced
   (`map_effTensor_uniformAdvice`), that the prefix is coordinatewise
   (`sigmaSub_eq_sigmaOfTuple`), and that the critical index is uniform and independent
   (Proposition 6.9, `Inner.innerJoint_map_index_sub`).
2. **Lemma 6.41.**  Under the uniform-advice reference, `L` given `B` is `Q = σ(B)` together with
   `ℓ₁ - q₀` fresh uniform vectors, so `ρ(L | B)` is within `2^{ℓ₁-n}` of
   `unifWindowLaw ℓ₁ Q 𝒱(ℰ)`, `n = dim 𝒱(ℰ) = 9k²t`. `prob_not_linearIndependent_le` is the
   error half, and `card_sup_span_eq` the symmetry half (conditioned on independence the span is
   exactly uniform on the window, because
   `#{b | Q ⊔ span(range b) = L} = 2^{q₀(ℓ₁-q₀)}·orderedBasisCount (ℓ₁-q₀)` for every `L` in it).
3. **Coarsening.**  `sum_halfL1_coarsen_le` turns the `B`-indexed sum into this `Q`-indexed one.
   It is not data processing: it works because the reference of step 2 depends on `B` only through
   `σ B`.

The numerical condition is `½√((K-1)/t) + 2^{ℓ₁-9k²t} ≤ t^{-1/4}` under Condition 3.9, with large
slack: Table 1 gives `k ≥ ε^{-C}exp(exp ℓ₂)` with `ℓ₂ ≥ Cq₂² ≥ C³ℓ₁⁴`, so `k` is doubly
exponential in `ℓ₁`, while `t ≥ exp(Ck⁴)`. The first term needs only
`K = 2^{18k²ℓ₁} ≤ √t`, i.e. `36 ℓ₁ ≤ C k²`, and the second needs `9k²t - ℓ₁ ≥ ¼ log₂ t + 1`.
Both hold at `C = 40`. -/
theorem sum_dinCond_mul_tvdWindow_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)) :
    ∑ Q, dinCond μ (fun z => alicePacket3 z.1 = pa) (fun z => z.2.1 = Q)
        * tvdWindow P.ell₁ μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q) Q
            (alicePacketSpace pa)
      ≤ (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  set Cpa : DinSample H P.k P.t → Prop := fun z => alicePacket3 z.1 = pa with hCpa
  -- the un-normalised bound, term by term
  have hterm : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t),
      dinCond μ Cpa (fun z => z.2.1 = Q)
          * tvdWindow P.ell₁ μ (fun z => Cpa z ∧ z.2.1 = Q) Q (alicePacketSpace pa)
        = (dinProb μ (fun z => Cpa z ∧ z.2.1 = Q)
            * halfL1 (sigmaLaw μ (fun z => Cpa z ∧ z.2.1 = Q))
                (unifWindowLaw P.ell₁ Q (alicePacketSpace pa))) / dinProb μ Cpa := by
    intro Q
    unfold dinCond tvdWindow
    by_cases hQ : dinProb μ (fun z => Cpa z ∧ z.2.1 = Q) = 0
    · rw [if_pos hQ, hQ]
      simp
    · rw [if_neg hQ]
      field_simp
  rw [Finset.sum_congr rfl fun Q _ => hterm Q, ← Finset.sum_div, div_le_iff₀ hpa]
  have hbridge := sum_dinProb_mul_halfL1_sigmaLaw_le P hq₀ μ hμ pa
  calc ∑ Q, dinProb μ (fun z => Cpa z ∧ z.2.1 = Q)
          * halfL1 (sigmaLaw μ (fun z => Cpa z ∧ z.2.1 = Q))
              (unifWindowLaw P.ell₁ Q (alicePacketSpace pa))
      ≤ dinProb μ Cpa * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := hbridge
    _ = (P.t : ℝ) ^ (-(1 : ℝ) / 4) * dinProb μ Cpa := by ring

/-- **Corollary 6.44 of TR26-179.**  For an Alice packet of positive mass under `D_in^+`,
conditioned on the packet, the zoom-in `Q` is smooth (`IsSmooth`) with probability at least
`1 - t^{-1/8}`.

This is Markov's inequality applied to Lemma 6.42 (`sum_dinCond_mul_tvdWindow_le`) at the
threshold `t^{-1/8} = (t^{-1/4})^{1/2}`. -/
theorem prob_isSmooth_ge {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa))
    (ht : 0 < P.t) :
    1 - (P.t : ℝ) ^ (-(1 : ℝ) / 8)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = pa)
          (fun z => IsSmooth P.ell₁ μ pa z.2.1) := by
  classical
  set w : Submodule (ZMod 2) (PacketVec V P.k P.t) → ℝ :=
    fun Q => dinCond μ (fun z => alicePacket3 z.1 = pa) (fun z => z.2.1 = Q) with hw_def
  set X : Submodule (ZMod 2) (PacketVec V P.k P.t) → ℝ :=
    fun Q => tvdWindow P.ell₁ μ (fun z => alicePacket3 z.1 = pa ∧ z.2.1 = Q) Q
      (alicePacketSpace pa) with hX_def
  have hwnn : ∀ Q, 0 ≤ w Q := fun Q => dinCond_nonneg _ _ _
  have hw1 : ∑ Q, w Q = 1 :=
    sum_dinCond_fiberwise μ (fun z => alicePacket3 z.1 = pa) (fun z => z.2.1) hpa
  have hXnn : ∀ Q, 0 ≤ X Q := fun Q => tvdWindow_nonneg _ _ _ _ _
  have hbpos : (0 : ℝ) < (P.t : ℝ) ^ (-(1 : ℝ) / 8) := by
    have : (0 : ℝ) < (P.t : ℝ) := by exact_mod_cast ht
    positivity
  have hav : ∑ Q, w Q * X Q ≤ (P.t : ℝ) ^ (-(1 : ℝ) / 4) :=
    sum_dinCond_mul_tvdWindow_le P hq₀ μ hμ pa hpa
  have hratio : (P.t : ℝ) ^ (-(1 : ℝ) / 4) / (P.t : ℝ) ^ (-(1 : ℝ) / 8)
      = (P.t : ℝ) ^ (-(1 : ℝ) / 8) := by
    have htpos : (0 : ℝ) < (P.t : ℝ) := by exact_mod_cast ht
    rw [← Real.rpow_sub htpos]
    norm_num
  have hmk := markov_compl w X hwnn hw1 hXnn hbpos hav
  rw [hratio] at hmk
  refine le_trans hmk ?_
  rw [sum_dinCond_fiberwise_filter μ (fun z => alicePacket3 z.1 = pa) (fun z => z.2.1)
    (fun Q => X Q < (P.t : ℝ) ^ (-(1 : ℝ) / 8))]
  -- Markov gives the strict inequality and `IsSmooth` is the non-strict one, so the Markov event is
  -- contained in the smooth event.
  exact dinCond_mono μ _ fun z h => le_of_lt h

/-- Proposition 6.45 for the advice law, un-normalised, at any observation length `ell ≤ 2ℓ₁`: the
half-`L¹` distance between the advice-law mass of `σ(𝒜_{[ell]})` and the packet's mass times the
uniform law on `Gr(𝒱(ℰ), ell)` is at most the packet's mass times `t^{-1/4}`. It is
`sum_halfL1_packetAdviceProb_le` at prefix length `0`. -/
theorem halfL1_packetPrefix_cleared_le {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (ell : ℕ) (hℓ : ell ≤ 2*P.ell₁) (pa : AlicePacket3 H P.k P.t) :
    (1/2 : ℝ) * ∑ L, |packetAdviceProb P pa
          (fun w A => sigmaSub w.1 P.ell₁ P.s ell hℓ A = L) -
        packetAdviceProb P pa (fun _ _ => True) * unifWindowLaw ell ⊥ (alicePacketSpace pa) L|
      ≤ packetAdviceProb P pa (fun _ _ => True) * (P.t : ℝ)^(-(1 : ℝ)/4) := by
  classical
  have hzero : ∀ (w : InnerJointSample V P.k P.t)
      (A : MixedAdvice (VertexIndex V P.k) P.t (2 * P.ell₁) (advLength (2 * P.ell₁) P.s)),
      sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = ⊥ :=
    fun w A => sigmaSub_zero w.1 P.ell₁ P.s (Nat.zero_le (2 * P.ell₁)) A
  have hbridge := sum_halfL1_packetAdviceProb_le P 0 (Nat.zero_le (2 * P.ell₁))
    (Nat.zero_le ell) hℓ pa
  have hQ0 : ∀ Q : Submodule (ZMod 2) (PacketVec V P.k P.t), Q ≠ ⊥ →
      (1 / 2 : ℝ) * ∑ L,
          |packetAdviceProb P pa (fun w A =>
                sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = Q
                  ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L)
            - packetAdviceProb P pa (fun w A =>
                sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = Q)
              * unifWindowLaw ell Q (alicePacketSpace pa) L| = 0 := by
    intro Q hQ
    have hB : packetAdviceProb P pa (fun w A =>
        sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = Q) = 0 :=
      packetAdviceProb_of_false P pa _ fun w A h => hQ (by rw [← h]; exact hzero w A)
    have hA : ∀ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
        packetAdviceProb P pa (fun w A =>
            sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = Q
              ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L) = 0 :=
      fun _ => packetAdviceProb_of_false P pa _ fun w A h => hQ (by rw [← h.1]; exact hzero w A)
    rw [Finset.sum_congr rfl fun L _ => by rw [hA L, hB, zero_mul, sub_zero, abs_zero],
      Finset.sum_const_zero, mul_zero]
  have hAbot : ∀ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      packetAdviceProb P pa (fun w A =>
          sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = ⊥
            ∧ sigmaSub w.1 P.ell₁ P.s ell hℓ A = L)
        = packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s ell hℓ A = L) :=
    fun _ => packetAdviceProb_congr P pa fun w A => ⟨fun h => h.2, fun h => ⟨hzero w A, h⟩⟩
  have hBbot : packetAdviceProb P pa (fun w A =>
      sigmaSub w.1 P.ell₁ P.s 0 (Nat.zero_le (2 * P.ell₁)) A = ⊥)
        = packetAdviceProb P pa (fun _ _ => True) :=
    packetAdviceProb_congr P pa fun w A => ⟨fun _ => trivial, fun _ => hzero w A⟩
  rw [Finset.sum_eq_single (⊥ : Submodule (ZMod 2) (PacketVec V P.k P.t))
      (fun Q _ hQ => hQ0 Q hQ) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_congr rfl fun L _ => by rw [hAbot L, hBbot]] at hbridge
  exact hbridge

/-- **Proposition 6.45, un-normalised**: the `Q = ⊥` analogue of
`sum_dinProb_mul_halfL1_sigmaLaw_le`. At a null Alice packet both sides are `0`; dividing by
`dinProb μ (alicePacket3 · = pa) > 0` gives `tvdWindow_top_le`.

It follows from `halfL1_packetPrefix_cleared_le`, that is, from `sum_halfL1_packetAdviceProb_le` at
the prefix `p = 0`, where `sigmaSub_zero` gives `σ(𝒜_{[0]}) = ⊥` and collapses the `Q`-sum to its
`Q = ⊥` term. The paper's "entirely analogous, hence omitted" is here a `Finset.sum_eq_single`. -/
theorem dinProb_mul_halfL1_sigmaLaw_top_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (pa : AlicePacket3 H P.k P.t) :
    dinProb μ (fun z => alicePacket3 z.1 = pa)
        * halfL1 (sigmaLaw μ (fun z => alicePacket3 z.1 = pa))
            (unifWindowLaw P.ell₁ ⊥ (alicePacketSpace pa))
      ≤ dinProb μ (fun z => alicePacket3 z.1 = pa) * (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  have hℓ : P.ell₁ ≤ 2 * P.ell₁ := by omega
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ,
      ((FDist.pi fun _ : Fin P.t => FDist.uniform (EdgeChoice H P.k)).p pa.1 : ℝ) = c := ⟨_, rfl⟩
  have hc₀nn : (0 : ℝ) ≤ c₀ := by rw [← hc₀]; exact NNReal.coe_nonneg _
  have hmass : dinProb μ (fun z => alicePacket3 z.1 = pa)
      = c₀ * packetAdviceProb P pa (fun _ _ => True) := by
    have h1 : dinProb μ (fun z => alicePacket3 z.1 = pa)
        = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ True) :=
      dinProb_congr _ fun z => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    rw [h1, hμ, dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun _ => True), hc₀]
  have hNL : ∀ L : Submodule (ZMod 2) (PacketVec V P.k P.t),
      dinProb μ (fun z => alicePacket3 z.1 = pa ∧ z.1.2.2 = L)
        = c₀ * packetAdviceProb P pa
            (fun w A => sigmaSub w.1 P.ell₁ P.s P.ell₁ hℓ A = L) := by
    intro L
    rw [hμ, dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun z => z.1.2.2 = L), hc₀]
  -- the estimate at the trivial prefix, and the collapse of its `Q`-sum
  have hbridge := halfL1_packetPrefix_cleared_le P P.ell₁ hℓ pa
  rw [dinProb_mul_halfL1_sigmaLaw_eq,
    Finset.sum_congr rfl fun L _ => by
      rw [hNL L, hmass, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hc₀nn],
    ← Finset.mul_sum, hmass, mul_assoc]
  calc (1 / 2 : ℝ) * (c₀ * ∑ L,
        |packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s P.ell₁ hℓ A = L)
          - packetAdviceProb P pa (fun _ _ => True)
            * unifWindowLaw P.ell₁ ⊥ (alicePacketSpace pa) L|)
      = c₀ * ((1 / 2 : ℝ) * ∑ L,
          |packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s P.ell₁ hℓ A = L)
            - packetAdviceProb P pa (fun _ _ => True)
              * unifWindowLaw P.ell₁ ⊥ (alicePacketSpace pa) L|) := by ring
    _ ≤ c₀ * (packetAdviceProb P pa (fun _ _ => True) * (P.t : ℝ) ^ (-(1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hbridge hc₀nn

/-- **Proposition 6.45 of TR26-179.**  For an Alice packet of positive mass under `D_in^+`,
conditioned on the packet, the law of `σ(𝒜_{[ℓ₁]})` is within `t^{-1/4}` of uniform on
`Gr(𝒱(ℰ),ℓ₁)` (`tvdWindow` at `Q = ⊥`).

The paper omits the proof ("entirely analogous, hence omitted"); it is used in Lemma 6.46 Step 2
and twice in Lemma 6.48. The difference from Lemma 6.38 is that Proposition C.1 is invoked with a
singleton `ℬ_j`, i.e. with no conditioning on a prefix; the same covering estimate applies with
the trivial prefix map `b_j = const`, for which `condExp` is the plain mean and the bound reads
`½√((K-1)/t)`.

At `Q = ⊥` the window is all of `Gr(𝒱(ℰ),ℓ₁)` and Lemma 6.41's symmetry half is the `q = 0`
case, `Grassmann.card_spanFiber_eq_orderedBasisCount`; `card_sup_span_eq` generalises it to the
`Q`-relative window that Lemma 6.42 needs. The estimate at a general observation length is
`halfL1_packetPrefix_cleared_le`; `prob_sourceQuery_ge` below applies it to the source query at
length `q₀`. -/
theorem tvdWindow_top_le {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V} [NeZero P.t]
    [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2 * P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P))
    (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)) :
    tvdWindow P.ell₁ μ (fun z => alicePacket3 z.1 = pa) ⊥ (alicePacketSpace pa)
      ≤ (P.t : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hbridge := dinProb_mul_halfL1_sigmaLaw_top_le P hq₀ μ hμ pa
  unfold tvdWindow
  rw [if_neg (ne_of_gt hpa)]
  exact le_of_mul_le_mul_left hbridge hpa

/-- At `Q = ⊥`, the mass of an event under `unifWindowLaw ell ⊥ W` is its uniform probability on
`grOf W ell`, the `ell`-dimensional subspaces of `W`. -/
theorem densMass_unifWindow_bot_eq {k t : ℕ} (ell : ℕ)
    (W : Submodule F2 (PacketVec V k t))
    (E : Submodule F2 (PacketVec V k t) → Prop) :
    densMass (unifWindowLaw ell ⊥ W) E = finsetProb (grOf W ell) E := by
  classical
  have hwin : (Finset.univ.filter (fun M : Submodule F2 (PacketVec V k t) =>
      Module.finrank F2 M = ell ∧ ⊥ ≤ M ∧ M ≤ W)) = grOf W ell := by
    ext L
    simp only [grOf, Finset.mem_filter, Finset.mem_univ, true_and, bot_le]
    tauto
  have hu : ∀ L, unifWindowLaw ell ⊥ W L =
      if L ∈ grOf W ell then ((grOf W ell).card : ℝ)⁻¹ else 0 := by
    intro L
    rw [unifWindowLaw_eq_ite, hwin]
  unfold densMass
  simp_rw [hu]
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter E).filter (fun L => L ∈ grOf W ell) = (grOf W ell).filter E := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hf, Finset.sum_const, nsmul_eq_mul, finsetProb_eq_card_div, div_eq_mul_inv]
/-- **Proposition 6.45 for the source query.**  For an Alice packet of positive mass under
`D_in^+`, conditioned on the packet, every event `E` of the source query `Q` has probability at
least its uniform probability on `Gr(𝒱(ℰ), q₀)` minus `t^{-1/4}`. -/
theorem prob_sourceQuery_ge {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa))
    (E : Submodule F2 (PacketVec V P.k P.t) → Prop) :
    finsetProb (grOf (alicePacketSpace pa) P.q₀) E - (P.t : ℝ)^(-(1 : ℝ)/4)
      ≤ dinCond μ (fun z => alicePacket3 z.1 = pa) (fun z => E z.2.1) := by
  classical
  let Cnd := fun z : DinSample H P.k P.t => alicePacket3 z.1 = pa
  let qLaw := fun Q : Submodule F2 (PacketVec V P.k P.t) =>
    dinCond μ Cnd (fun z => z.2.1 = Q)
  let u := unifWindowLaw P.q₀ ⊥ (alicePacketSpace pa)
  let c₀ : ℝ := ((FDist.pi fun _ : Fin P.t => FDist.uniform (EdgeChoice H P.k)).p pa.1 : ℝ)
  have hc₀ : 0 ≤ c₀ := NNReal.coe_nonneg _
  have hmass : dinProb μ Cnd = c₀ * packetAdviceProb P pa (fun _ _ => True) := by
    have h1 : dinProb μ Cnd = dinProb μ (fun z => alicePacket3 z.1 = pa ∧ True) :=
      dinProb_congr _ fun z => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
    rw [h1,hμ,dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun _ => True)]
  have hN : ∀ Q : Submodule F2 (PacketVec V P.k P.t),
      dinProb μ (fun z => Cnd z ∧ z.2.1 = Q) =
        c₀ * packetAdviceProb P pa (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q) := by
    intro Q
    rw [hμ,dinProb_dInPlus_eq_packetAdviceProb P hq₀ pa (fun z => z.2.1 = Q)]
  have hclear : dinProb μ Cnd * halfL1 qLaw u =
      c₀ * ((1/2 : ℝ) * ∑ Q, |packetAdviceProb P pa
          (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q) -
        packetAdviceProb P pa (fun _ _ => True) * u Q|) := by
    have hterm : ∀ Q : Submodule F2 (PacketVec V P.k P.t),
        dinProb μ Cnd * |qLaw Q - u Q| =
          c₀ * |packetAdviceProb P pa
              (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q) -
            packetAdviceProb P pa (fun _ _ => True) * u Q| := by
      intro Q
      rw [show dinProb μ Cnd * |qLaw Q - u Q| = |dinProb μ Cnd * (qLaw Q-u Q)| by
        rw [abs_mul,abs_of_pos hpa]]
      have hcancel : dinProb μ Cnd * qLaw Q =
          dinProb μ (fun z => Cnd z ∧ z.2.1 = Q) := by
        unfold qLaw dinCond
        rw [←mul_div_assoc]
        exact mul_div_cancel_left₀ _ (ne_of_gt hpa)
      rw [mul_sub,hcancel,hN Q,hmass,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg hc₀]
    unfold halfL1
    rw [←mul_assoc,mul_comm (dinProb μ Cnd) (1/2 : ℝ),mul_assoc,Finset.mul_sum,
      Finset.sum_congr rfl (fun Q _ => hterm Q),←Finset.mul_sum]
    ring
  have hTV : halfL1 qLaw u ≤ (P.t : ℝ)^(-(1 : ℝ)/4) := by
    apply le_of_mul_le_mul_left (a := dinProb μ Cnd) ?_ hpa
    calc _ = c₀ * ((1/2 : ℝ) * ∑ Q, |packetAdviceProb P pa
            (fun w A => sigmaSub w.1 P.ell₁ P.s P.q₀ hq₀ A = Q) -
          packetAdviceProb P pa (fun _ _ => True) * u Q|) := hclear
         _ ≤ c₀ * (packetAdviceProb P pa (fun _ _ => True) * (P.t : ℝ)^(-(1 : ℝ)/4)) :=
           mul_le_mul_of_nonneg_left (halfL1_packetPrefix_cleared_le P P.q₀ hq₀ pa) hc₀
         _ = _ := by rw [hmass]; ring
  have hsumQ : ∑ Q, qLaw Q = 1 := sum_dinCond_fiberwise μ Cnd (fun z => z.2.1) hpa
  have hell : P.q₀ ≤ Module.finrank F2 (alicePacketSpace pa) := by
    rw [finrank_alicePacketSpace]
    have hqℓ := q₀_le_ell₁ P
    have hkℓ : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hk : 1 ≤ P.k := P.k_pos
    have ht : 1 ≤ P.t := Nat.pos_of_ne_zero (NeZero.ne P.t)
    nlinarith [Nat.one_le_pow 2 P.k hk]
  obtain ⟨L,hL⟩ := Grassmann.zoom_nonempty (ell := P.q₀)
    (Q := (⊥ : Submodule F2 (PacketVec V P.k P.t))) (W := alicePacketSpace pa)
    bot_le (by simp) hell
  have : Nonempty (GrZoom (PacketVec V P.k P.t) P.q₀ ⊥ (alicePacketSpace pa)) := ⟨⟨L,hL⟩⟩
  have hsumU : ∑ Q, u Q = 1 :=
    sum_unifProb_fiberwise (fun L : GrZoom (PacketVec V P.k P.t) P.q₀ ⊥ (alicePacketSpace pa) =>
      (L.1 : Submodule F2 (PacketVec V P.k P.t)))
  have hqE : densMass qLaw E = dinCond μ Cnd (fun z => E z.2.1) :=
    sum_dinCond_fiberwise_filter μ Cnd (fun z => z.2.1) E
  have huE : densMass u E = finsetProb (grOf (alicePacketSpace pa) P.q₀) E :=
    densMass_unifWindow_bot_eq P.q₀ (alicePacketSpace pa) E
  have hdiff := (abs_densMass_sub_le_halfL1_of_sum_eq qLaw u E
    (hsumQ.trans hsumU.symm)).trans hTV
  rw [hqE,huE] at hdiff
  linarith [(abs_le.1 hdiff).1]

/-- The saturation failure bound at the empty prefix: under the unconditional uniform advice law,
the advice fails `IsSatAdvice d s J Es` with probability at most `deltaSat J Es ((2^d - 1) s)`,
provided every block `c ∈ J` has at least `(2^d - 1) s` coordinates. -/
theorem prob_uniformAdvice_not_sat_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t d s : ℕ} (hd : 0 < d)
    (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (hn : ∀ c ∈ J, (2^d-1)*s ≤ (Es c).card) :
    dinProb (uniformAdvice (ℓ := d) (q := advLength d s) J Es)
      (fun A => ¬ IsSatAdvice d s J Es A) ≤ deltaSat J Es ((2^d-1)*s) := by
  classical
  let R := 2^d*s
  have hs : satMult R d = s := satMult_of_eq rfl
  let A₀ : MixedAdvice ι t 0 (advLength 0 (2^(d-0)*satMult R d)) :=
    ⟨fun _ _ => 0,fun _ _ => 0⟩
  have hA₀ : IsSatAdvice 0 (2^(d-0)*satMult R d) J Es A₀ := by
    constructor
    · exact ⟨fun j _ => ⟨fun _ => Submodule.zero_mem _,fun _ => rfl⟩,
        fun c _ => ⟨fun _ => Submodule.zero_mem _,fun _ => rfl⟩⟩
    · intro c _
      simp [IsSaturated]
  have hsub : ∀ A : MixedAdvice ι t d (advLength d (satMult R d)),
      subAdvice hd.le (advLength_sub_le hd.le) A = A₀ := by
    intro A
    apply MixedAdvice.ext
    · funext j b
      exact Fin.elim0 b
    · funext j m
      exact Fin.elim0 m
  have h := prob_not_satAdvice_le hd (show 2^d ∣ R from ⟨s,rfl⟩)
    (by simpa only [satMass,hs] using hn) A₀ hA₀
  rw [condProb_eq_finsetProb] at h
  simp only [hsub,Finset.filter_true] at h
  rw [satMass,hs] at h
  simp only [dinProb,uniformAdvice,prob_uniformOnFinset,FourToOne.finsetProb_eq_card_div]
  rw [finsetProb_eq_card_div] at h
  exact h


/-- If the critical block has at least `k` coordinates, the `q₀`-prefix of the uniform advice fails
`MGr` with probability at most `exp(-7 ℓ₁²)`. -/
theorem prob_not_MGr_prefix_uniformAdvice_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ} (P : Condition39 C)
    {t : ℕ} (c : Fin t) (Es : Fin t → Finset ι) (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (hcard : P.k ≤ (Es c).card) :
    dinProb (uniformAdvice (ℓ := 2*P.ell₁) (q := advLength (2*P.ell₁) P.s) (critOne c) Es)
      (fun A => ¬ MGr (critOne c) Es P.q₀ (2^(2*P.ell₁-P.q₀)*P.s)
        (sigmaAdv (critOne c) (2^(2*P.ell₁-P.q₀)*P.s)
          (subAdvice hq₀ (advLength_sub_le hq₀) A))) ≤ Real.exp (-7*(P.ell₁ : ℝ)^2) := by
  classical
  let m := (2^(2*P.ell₁)-1)*P.s
  have hs : 1 ≤ P.s := by have := P.ell₁_pos; rw [P.s_eq]; omega
  have hsize : 2^(2*P.ell₁+2)*P.s ≤ (Es c).card :=
    (two_pow_mul_s_le_k P).trans hcard
  have hmass : m ≤ 2^(2*P.ell₁)*P.s := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hpos : 1 ≤ 2^(2*P.ell₁)*P.s := Nat.mul_pos (Nat.two_pow_pos _) hs
  have hsize' : 2*m+2 ≤ (Es c).card := by
    have h4 : 2^(2*P.ell₁+2)*P.s = 4*(2^(2*P.ell₁)*P.s) := by rw [pow_add]; ring
    omega
  have hraw := prob_uniformAdvice_not_sat_le (s := P.s) (show 0 < 2*P.ell₁ by have := P.ell₁_pos; omega)
    (critOne c) Es (by
      intro j hj
      have hjc : j = c := by simpa only [critOne,Finset.mem_singleton] using hj
      subst j
      change m ≤ (Es c).card
      omega)
  have hbad := dinProb_mono
    (uniformAdvice (ℓ := 2*P.ell₁) (q := advLength (2*P.ell₁) P.s) (critOne c) Es)
    (fun A (hbad : ¬ MGr (critOne c) Es P.q₀ (2^(2*P.ell₁-P.q₀)*P.s)
      (sigmaAdv (critOne c) (2^(2*P.ell₁-P.q₀)*P.s)
        (subAdvice hq₀ (advLength_sub_le hq₀) A))) hsat =>
          hbad ⟨_,isSatAdvice_subAdvice hq₀ (advLength_sub_le hq₀) le_rfl hsat,rfl⟩)
  have hdelta : deltaSat (critOne c) Es m ≤ (2 : ℝ)^(-((Es c).card : ℝ)/2) := by
    simpa only [critOne,Finset.sum_singleton] using deltaSat_le_sum_rpow (critOne c) Es
      (fun j hj => by
        have hjc : j = c := by simpa only [critOne,Finset.mem_singleton] using hj
        subst j
        exact hsize')
  have hkℓ : 36*P.ell₁^2 ≤ P.k := by
    have h3 := Nat.mul_le_mul_right (4*P.s) (three_mul_le_two_pow_two_mul P.ell₁)
    have hk := two_pow_mul_s_le_k P
    rw [pow_add] at hk
    rw [P.s_eq] at h3 hk
    norm_num at hk
    nlinarith
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hnum : (2 : ℝ)^(-((Es c).card : ℝ)/2) ≤ Real.exp (-7*(P.ell₁ : ℝ)^2) := by
    have hcardR : 36*(P.ell₁ : ℝ)^2 ≤ ((Es c).card : ℝ) := by exact_mod_cast hkℓ.trans hcard
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (Es c).card : (0 : ℝ) ≤ (Es c).card)
    nlinarith
  exact hbad.trans (hraw.trans (hdelta.trans hnum))


/-- The saturation bound used by Lemma 6.54: for an Alice packet of positive mass under
`D_in^+`, conditioned on the packet, `SatZoomIn` holds with probability at least `1 - exp(-7 ℓ₁²)`.
The proof bounds the failure probability on every (critical index, Bob packet) fibre. -/
theorem prob_satZoomIn_ge {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq₀ : P.q₀ ≤ 2*P.ell₁)
    (μ : FDist (DinSample H P.k P.t))
    (hμ : μ = dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ hq₀ P.ell₁_pos
      (betaNN P) (betaNN_le_one P)) (pa : AlicePacket3 H P.k P.t)
    (hpa : 0 < dinProb μ (fun z => alicePacket3 z.1 = pa)) :
    1 - Real.exp (-7*(P.ell₁ : ℝ)^2) ≤
      dinCond μ (fun z => alicePacket3 z.1 = pa) (fun z => SatZoomIn P.ell₁ P.s P.q₀ z) := by
  classical
  let Cnd := fun z : DinSample H P.k P.t => alicePacket3 z.1 = pa
  let f := fun z : DinSample H P.k P.t => (z.critical,bobPacket3 z.2.2)
  let δ := Real.exp (-7*(P.ell₁ : ℝ)^2)
  have hfib : ∀ (c : Fin P.t) (pb : BobPacket3 V P.k P.t),
      dinProb μ (fun z => Cnd z ∧ f z = (c,pb) ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)
        ≤ δ * dinProb μ (fun z => Cnd z ∧ f z = (c,pb)) := by
    intro c pb
    have hf := dinProb_dInPlus_packets_index H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
      hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P) pa pb c
        (fun z => ¬ SatZoomIn P.ell₁ P.s P.q₀ z)
    rw [←hμ] at hf
    change dinProb μ (fun z => Cnd z ∧ f z = (c,pb) ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z) =
      dinProb μ (fun z => Cnd z ∧ f z = (c,pb)) *
        dinProb (uniformAdvice (ℓ := 2*P.ell₁) (q := advLength (2*P.ell₁) P.s) (critOne c) pb.1)
          (fun A => ¬ MGr (critOne c) pb.1 P.q₀ (2^(2*P.ell₁-P.q₀)*P.s)
            (sigmaAdv (critOne c) (2^(2*P.ell₁-P.q₀)*P.s)
              (subAdvice hq₀ (advLength_sub_le hq₀) A))) at hf
    rw [hf]
    by_cases hpos : 0 < dinProb μ (fun z => Cnd z ∧ f z = (c,pb))
    · have hcard : P.k ≤ (pb.1 c).card := by
        have hpos' := hpos
        rw [dinProb_eq_sum] at hpos'
        obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg
          (fun z _ => by split_ifs <;> positivity)).1 hpos'
        by_cases hE : Cnd z ∧ f z = (c,pb)
        · simp only [ite_eq_left hE] at hz
          have hz' : μ.p z ≠ 0 := by exact_mod_cast (ne_of_gt hz)
          have hc := card_packet_ge_of_mem_support_dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀
            hq₀ P.ell₁_pos (betaNN P) (betaNN_le_one P) z (by rw [←hμ]; exact hz') c
          have hpb : bobPacket3 z.2.2 = pb := congrArg Prod.snd hE.2
          rw [hpb] at hc
          exact hc
        · simp only [ite_eq_right hE] at hz
          linarith
      have hb := prob_not_MGr_prefix_uniformAdvice_le P c pb.1 hq₀ hcard
      exact (mul_le_mul_of_nonneg_left hb (dinProb_nonneg _ _)).trans_eq (mul_comm _ _)
    · have hz : dinProb μ (fun z => Cnd z ∧ f z = (c,pb)) = 0 :=
        le_antisymm (not_lt.mp hpos) (dinProb_nonneg _ _)
      rw [hz,zero_mul,mul_zero]
  have hbad : dinProb μ (fun z => Cnd z ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z)
      ≤ δ * dinProb μ Cnd := by
    rw [←ProbAux.prob_fiberwise μ (fun z => Cnd z ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z) f,
      ←ProbAux.prob_fiberwise μ Cnd f,Finset.mul_sum]
    refine Finset.sum_le_sum fun cp _ => ?_
    have h := hfib cp.1 cp.2
    have hleft : dinProb μ (fun z => f z = cp ∧ Cnd z ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z) =
        dinProb μ (fun z => Cnd z ∧ f z = cp ∧ ¬ SatZoomIn P.ell₁ P.s P.q₀ z) :=
      dinProb_congr _ (fun z => by tauto)
    have hright : dinProb μ (fun z => f z = cp ∧ Cnd z) =
        dinProb μ (fun z => Cnd z ∧ f z = cp) :=
      dinProb_congr _ (fun z => and_comm)
    rw [hleft,hright]
    exact h
  have hsplit := ProbAux.prob_split_and μ Cnd (fun z => SatZoomIn P.ell₁ P.s P.q₀ z)
  unfold dinCond
  apply (le_div_iff₀ hpa).2
  change (1-δ) * dinProb μ Cnd ≤ _
  nlinarith

end BlockA

end

end Hardness.FourToOne.Inner
