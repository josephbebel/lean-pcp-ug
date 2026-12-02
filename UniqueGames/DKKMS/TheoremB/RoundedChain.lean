import UniqueGames.DKKMS.TheoremB.RoundedSquare
import UniqueGames.DKKMS.TheoremB.RoundedExplicit
import UniqueGames.DKKMS.TheoremB.SaturableChain
import UniqueGames.DKKMS.TheoremB.FoldedVertexCount
import UniqueGames.DKKMS.ThreeLinEncoding
import UniqueGames.DKKMS.Weighted.EncodingLength

/-!
# The rounding step in the Unique Games reduction

This file inserts a weight-rounding step into the polynomial-time form of the Unique Games
corollary of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games
Conjecture?", Section 1.5 (Theorem B in this library; see `UniqueGames.DKKMS.TheoremB.Interface`).
`UniqueGames.DKKMS.TheoremB.RoundedSquare` constructs the two-level rounding that removes the
`lcm` from the squared game's denominator, for an arbitrary `WeightedBundledGame`
(`exists_rounded_unique`). Here the rounding is placed between
`UniqueGames.DKKMS.weightedMainResult_rat` (the `2`-to-`1` reduction of the main theorem) and
`UniqueGames.DKKMS.WeightedUnique.uniqueReduction` (the squaring-and-padding conversion to a
Unique Game), which is where the per-right-vertex normalizer of `WeightedTwoToOneSquare.pairWeight`
enters.

## Main definitions and results

* `Rounder`: a choice of two-level rounding data at every game and rational error bound `η`;
  `Rounder.explicit` is the least-atom construction.
* `roundSource`: the rounded `2`-to-`1` game, with a chosen `RoundingData`, so that rounding is a
  function of the game rather than an existential and can be composed into a reduction.
* `roundedUniqueReduction`: round with error `η`, then apply `uniqueReduction` at padding `δ + η`.
  Since this is `uniqueReduction` itself, everything `UniqueGames.DKKMS.TheoremB.SaturableChain`
  proves about its output (full edge index, hence presentability) applies.
* `allWeightsRat_roundSource`: the rounded weights are rational with no hypothesis on the source,
  since they are `marg · cond / (M · K)` with all four natural numbers. This discharges the
  rationality hypothesis of `SaturableChain.exists_present_uniqueReduction`.
* `roundedUniqueReduction_hasScale`: the output has scale `scaleBound δ η G`, again with no
  hypothesis; when the source is not `2`-to-`1`, `uniqueReduction` emits
  `trivialWeightedBundledGame`, whose only weight is `1`.
* `exists_present_sum_mult_of_hasScale`: a scale is a total multiplicity: the presentation built
  from a common denominator `N` has `∑ mult = N`. So the bound is on the quantity
  `UniqueGames.DKKMS.TheoremB.sum_mult_le_of_gapReducesPoly` constrains, not only on the lcm.
* `weightedCorollaryUG_roundedPres`: the rounded analogue of
  `SaturableChain.weightedCorollaryUG_present`, with the same completeness `1/2`, soundness `ε` and
  `MultWeightedGame` presentation, and in addition `∑ mult ≤ scaleBound δ η (g I)`.
* `exists_presentsChain_scaled`: the same in `UniqueGames.DKKMS.PresentsChain` form, with the
  intermediate `2`-to-`1` reduction `g` exposed and constrained (otherwise the size clause would
  say nothing, since `g` could be anything).
* `roundDen_le_linear`, `scaleBound_le`: the bound in explicit polynomial form,
  `∑ mult ≤ C · (a · nE + 1)³` with `C`, `a` depending only on `δ`, `η`.
* `exists_pow_bound_of_foldedShape` (§3.5): the intermediate `2`-to-`1` game's `nE`, `nA` and `sA`
  are at most `(I.n + I.m + 2) ^ K` at fixed `k`, `ell`, from the `UniqueGames.DKKMS.FoldedShape`
  conjunct of `UniqueGames.DKKMS.weightedMainResult_ratShape`.
* `exists_presentsChain_encodeLength` (§4.5): the emitted `MultWeightedGame` has encoded length at
  most `C · |encode I| ^ (9K)`; `exists_presentsChain_encodeLength_named` (§4.5.1) states this for
  the explicit map `emittedGame R _ _ ∘ g`.

## Choice of parameters

`weightedMainResult_rat` holds for every `δ > 0`. To account for both the padding and the rounding
loss, `exists_rat_padding` gives `δ₀` with `6δ₀ ≤ ε`, and we take `δ = η = δ₀/2`. The conversion
keeps the YES conclusion `Yes (1/2)`, and the NO bound is `6(δ+η) = 6δ₀ ≤ ε`, transferred by
`WeightedBundledGame.no_mono`.

## Size in terms of the source instance (§3.5, §4.5)

`scaleBound` is cubic in `(g I).nE`, the edge count of the intermediate `2`-to-`1` game. Theorem B
needs a bound polynomial in the encoded length of the source instance, which also requires
`(g I).nE` to be polynomial in `I`. The existential in `weightedMainResult_rat` alone does not
identify the game to which `DenominatorSize.foldedBundled_nE_le` and
`FoldedVertexCount.card_foldedVertex_le_poly` apply.

`UniqueGames.DKKMS.FoldedShape` (in `UniqueGames.DKKMS.TheoremB.RationalWeights`) records which
game the reduction emits. §3.5 turns that identification into `nE, nA, sA ≤ (I.n + I.m + 2) ^ K`,
and §4.5 combines it with `scaleBound_le`, `MultWeightedGame.encode_length_le` and
`BundledThreeLin.encode_length` into

`|encode (P I)| ≤ C · |encode I| ^ (9K)`.

## Scope

§4.5 bounds the length of the output string, which is a lower bound on the running time; it does
not bound the running time itself. The running time is treated by the machine construction
(`exists_emitsPresentingOnPromise` in `UniqueGames.DKKMS.Machine.Top`).

The polynomial bounds hold at fixed `k`, `ell`, which are constants depending on `s` and `δ` and
are chosen before the instance (as in `weightedMainResultOn`). The exponent `K` and the constant
`C` depend on them, and `ell` is not small; the bounds are not uniform in the target parameters.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace RoundedChain

open RoundedSquare DenominatorSize WeightedUnique

/-! ## §0  A scale is a total multiplicity

`MultPresentation.present` builds a `MultWeightedGame` from a `CommonDen`, and its total
multiplicity is that common denominator (`sum_mult_present`). A `HasScale` certificate is a
common denominator, so a scale bounds `∑ mult`, the quantity Theorem B constrains, and not just
the lcm of the weights' denominators. -/

/-- **A scale makes the weights rational.**  Every weight is `a / N` with `a : ℤ`. -/
theorem allWeightsRat_of_hasScale {G : WeightedBundledGame} {N : ℕ} (h : HasScale G N) :
    AllWeightsRat G := by
  intro e
  obtain ⟨a, ha⟩ := h.2 e
  have hN : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  refine mem_ratReals.2 ⟨(a : ℚ) / (N : ℚ), ?_⟩
  push_cast
  rw [← ha]
  field_simp

/-- **A scale is a common denominator.** -/
def commonDenOfHasScale {G : WeightedBundledGame} {N : ℕ} (h : HasScale G N)
    (hnn : ∀ e, 0 ≤ G.game.weight e) : MultPresentation.CommonDen G :=
  MultPresentation.CommonDen.ofDvd G (allWeightsRat_of_hasScale h) hnn N h.1
    (fun e => den_dvd_of_isScaledInt h.1
      (MultPresentation.ratOf_cast (allWeightsRat_of_hasScale h e)) (h.2 e))

@[simp] theorem commonDenOfHasScale_den {G : WeightedBundledGame} {N : ℕ} (h : HasScale G N)
    (hnn : ∀ e, 0 ≤ G.game.weight e) : (commonDenOfHasScale h hnn).den = N := rfl

/-- With a full edge index, every edge weight is nonnegative. -/
theorem weight_nonneg_of_edges_univ {G : WeightedBundledGame}
    (hed : G.game.edges = Finset.univ) (e : Fin G.nE) : 0 ≤ G.game.weight e :=
  G.game.weight_nonneg e (by rw [hed]; exact Finset.mem_univ e)

/-- **The presentation a scale gives**: the `MultWeightedGame` that `MultPresentation.present`
builds from the common denominator `N`.

`exists_present_sum_mult_of_hasScale` below states its properties. A named term is needed because
`MultWeightedGame.toWeighted` is not injective (it determines `mult` only up to the common factor
`∑ mult`), so a `Q` obtained from `∃ Q, Q.toWeighted = G` has no determined multiplicities. -/
def presentOfHasScale {G : WeightedBundledGame} {N : ℕ}
    (hed : G.game.edges = Finset.univ) (h : HasScale G N) : MultWeightedGame :=
  MultPresentation.present G hed (commonDenOfHasScale h (weight_nonneg_of_edges_univ hed))

@[simp] theorem toWeighted_presentOfHasScale {G : WeightedBundledGame} {N : ℕ}
    (hed : G.game.edges = Finset.univ) (h : HasScale G N) :
    (presentOfHasScale hed h).toWeighted = G :=
  MultPresentation.toWeighted_present _ _ _

@[simp] theorem sum_mult_presentOfHasScale {G : WeightedBundledGame} {N : ℕ}
    (hed : G.game.edges = Finset.univ) (h : HasScale G N) :
    ∑ e, (presentOfHasScale hed h).mult e = N :=
  MultPresentation.sum_mult_present G hed _

/-- **The presentation a scale gives, with its total multiplicity.**  A full edge index and a
scale `N` yield a `MultWeightedGame` presenting the game exactly and with `∑ mult = N`; the
witness is `presentOfHasScale`. -/
theorem exists_present_sum_mult_of_hasScale {G : WeightedBundledGame} {N : ℕ}
    (hed : G.game.edges = Finset.univ) (h : HasScale G N) :
    ∃ Q : MultWeightedGame, Q.toWeighted = G ∧ ∑ e, Q.mult e = N :=
  ⟨presentOfHasScale hed h, toWeighted_presentOfHasScale hed h,
    sum_mult_presentOfHasScale hed h⟩

/-! ## §1  Rounding as a function of the game

`dataOf` uses `RoundedSquare.roundingDataOf` from `UniqueGames.DKKMS.TheoremB.RoundedExplicit`:
round down to the prescribed denominator and place the leftover units on the least atom of each
fibre. `dataOf_l1` gives its error bound.

The least atom depends on the numbering of the edges, so rounding data computed with a different
numbering need not give the same multiplicities up to relabelling. The `Rounder` parameter makes
the choice of rounding data (with its error bound) explicit, so that the emitted map can use any
such choice; `Rounder.explicit` is the least-atom construction. -/

section Round

variable (G : WeightedBundledGame)

/-- The common denominator of both rounding levels at error bound `η`: `⌈4·nE/η⌉₊ + 1`. -/
def roundDenOf (η : ℚ) : ℕ := roundDen (Fintype.card (Fin G.nE)) (η : ℝ)

theorem roundDenOf_eq (η : ℚ) : roundDenOf G η = roundDen G.nE (η : ℝ) := by
  rw [roundDenOf, Fintype.card_fin]

theorem roundDenOf_pos (η : ℚ) : 0 < roundDenOf G η := roundDen_pos _ _

/-- **A uniform choice of two-level rounding data**: one `RoundingData` at every bundled game and
every positive rational `η`, each with `ℓ¹` rounding error at most `η`.

`Rounder.explicit` is one such choice. Since the least-atom rule depends on the order of the edges
in each fibre, the parameter allows the emitted map to use a rounding rule adapted to a different
edge numbering. -/
structure Rounder where
  /-- The rounding data, at every game and every `η > 0`. -/
  data : ∀ (H : WeightedBundledGame) {η : ℚ}, 0 < η →
    RoundingData H.game (roundDenOf H η) (roundDenOf H η)
  /-- The `ℓ¹` distance between the rounded and the original weights is at most `η`. -/
  l1 : ∀ (H : WeightedBundledGame) {η : ℚ} (hη : 0 < η),
    ∑ e ∈ H.game.edges,
        |roundedWeight H.game (roundDenOf H η) (roundDenOf H η) (data H hη) e
          - H.game.weight e| ≤ (η : ℝ)

variable {G}

theorem ratCast_pos {η : ℚ} (hη : 0 < η) : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη

theorem padding_nonneg {δ η : ℚ} (hδ : 0 ≤ δ) (hη : 0 < η) : (0 : ℝ) ≤ ((δ + η : ℚ) : ℝ) := by
  have h : (0 : ℚ) ≤ δ + η := by linarith
  exact_mod_cast h

/-- **The two-level rounding data** with `ℓ¹` error at most `η`: `RoundedSquare.roundingDataOf` at
denominator `roundDenOf G η` on both levels. The argument `0 < η` is not used in the construction
(only in `dataOf_l1`); it matches the signature of `Rounder.data`. -/
def dataOf {η : ℚ} (_hη : 0 < η) :
    RoundingData G.game (roundDenOf G η) (roundDenOf G η) :=
  RoundedSquare.roundingDataOf (G := G) (roundDenOf G η) (roundDenOf G η)
    (roundDenOf_pos G η) (roundDenOf_pos G η)

theorem dataOf_l1 {η : ℚ} (hη : 0 < η) :
    ∑ e ∈ G.game.edges,
        |roundedWeight G.game (roundDenOf G η) (roundDenOf G η) (dataOf hη) e - G.game.weight e|
      ≤ (η : ℝ) :=
  RoundedSquare.roundingDataOf_l1 (G := G) (ratCast_pos hη)

/-- The rounder given by the least-atom construction `dataOf` and its error bound. -/
def Rounder.explicit : Rounder where
  data := fun H {η} hη => dataOf (G := H) (η := η) hη
  l1 := fun H {η} hη => dataOf_l1 (G := H) (η := η) hη

instance : Nonempty Rounder := ⟨Rounder.explicit⟩

variable (R : Rounder)

/-- **The rounded source game.**  Same vertices, edge index, alphabets and constraints; the
weights are replaced by `marg(right e)·cond(e)/(M·K)`. -/
def roundSource {η : ℚ} (hη : 0 < η) : WeightedBundledGame :=
  roundedBundled G (R.data G hη) (roundDenOf_pos G η) (roundDenOf_pos G η)

@[simp] theorem roundSource_sA {η : ℚ} (hη : 0 < η) : (roundSource (G := G) R hη).sA = G.sA := rfl

@[simp] theorem roundSource_nE {η : ℚ} (hη : 0 < η) : (roundSource (G := G) R hη).nE = G.nE := rfl

/-- Rounding does not change the constraints, so `d`-to-`1` is the same proposition for the
rounded game. -/
theorem roundSource_isDTo1 {η : ℚ} (hη : 0 < η) {d : ℕ} (h : G.IsDTo1 d) :
    (roundSource (G := G) R hη).IsDTo1 d := h

theorem roundSource_yes {δ η : ℚ} (hη : 0 < η) (h : G.Yes (1 - (δ : ℝ))) :
    (roundSource (G := G) R hη).Yes (1 - ((δ + η : ℚ) : ℝ)) := by
  have h' := roundedBundled_yes G (R.data G hη) (roundDenOf_pos G η) (roundDenOf_pos G η)
    (R.l1 G hη) h
  have hcast : (1 : ℝ) - (δ : ℝ) - (η : ℝ) = 1 - ((δ + η : ℚ) : ℝ) := by push_cast; ring
  rwa [hcast] at h'

theorem roundSource_no {δ η : ℚ} (hη : 0 < η) (h : G.No (δ : ℝ)) :
    (roundSource (G := G) R hη).No ((δ + η : ℚ) : ℝ) := by
  have h' := roundedBundled_no G (R.data G hη) (roundDenOf_pos G η) (roundDenOf_pos G η)
    (R.l1 G hη) h
  have hcast : (δ : ℝ) + (η : ℝ) = ((δ + η : ℚ) : ℝ) := by push_cast; ring
  rwa [hcast] at h'

/-- **The rounded weights are rational, whatever the source's were.** They are
`marg · cond / (M · K)` with all four natural numbers, so the rationality hypothesis of
`SaturableChain.exists_present_uniqueReduction` holds after rounding. -/
theorem allWeightsRat_roundSource {η : ℚ} (hη : 0 < η) :
    AllWeightsRat (roundSource (G := G) R hη) := by
  intro e
  simp only [roundSource, roundedBundled, roundedGame, roundedWeight]
  exact Subfield.div_mem _
    (Subfield.mul_mem _ (natCast_mem_ratReals _) (natCast_mem_ratReals _))
    (Subfield.mul_mem _ (natCast_mem_ratReals _) (natCast_mem_ratReals _))

end Round

/-! ## §2  The rounded reduction

Round with error `η`, then apply `WeightedUnique.uniqueReduction` at padding `δ + η`. Because this
is `uniqueReduction` itself, everything `SaturableChain` proves about the conversion's output
applies unchanged. -/

section Reduction

variable {δ η : ℚ}
variable (R : Rounder)

/-- **The rounded conversion to a Unique Game**: round `G` with error `η` using `R`, then apply
`uniqueReduction` at padding `δ + η`. -/
def roundedUniqueReduction (hδ : 0 ≤ δ) (hη : 0 < η) (G : WeightedBundledGame) :
    WeightedBundledGame :=
  uniqueReduction ((δ + η : ℚ) : ℝ) (padding_nonneg hδ hη) (roundSource (G := G) R hη)

/-- The scale the rounded conversion achieves: `den(4(δ+η)/(1+4(δ+η))) · 2 · (⌈4·nE/η⌉₊ + 1)³`. -/
def scaleBound (δ η : ℚ) (G : WeightedBundledGame) : ℕ :=
  (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den *
    (2 * (roundDenOf G η * roundDenOf G η * roundDenOf G η))

theorem scaleBound_pos (δ η : ℚ) (G : WeightedBundledGame) : 0 < scaleBound δ η G :=
  Nat.mul_pos (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).pos
    (Nat.mul_pos two_pos
      (Nat.mul_pos (Nat.mul_pos (roundDenOf_pos G η) (roundDenOf_pos G η))
        (roundDenOf_pos G η)))

variable (hδ : 0 ≤ δ) (hη : 0 < η) (G : WeightedBundledGame)

/-- When `G` is `2`-to-`1`, the rounded reduction is the conversion of the rounded game. -/
theorem roundedUniqueReduction_eq (hG : G.IsDTo1 2) :
    roundedUniqueReduction R hδ hη G
      = convertedBundled (roundSource (G := G) R hη) (roundSource_isDTo1 R hη hG)
          ((δ + η : ℚ) : ℝ) (padding_nonneg hδ hη) :=
  dite_eq_left (roundSource_isDTo1 R hη hG)

theorem roundedUniqueReduction_edges_eq_univ :
    (roundedUniqueReduction R hδ hη G).game.edges = Finset.univ :=
  SaturableChain.uniqueReduction_edges_eq_univ _ _

theorem allWeightsRat_roundedUniqueReduction :
    AllWeightsRat (roundedUniqueReduction R hδ hη G) :=
  WeightedUnique.uniqueReduction_allWeightsRat _ (ratCast_mem_ratReals (δ + η)) _
    (allWeightsRat_roundSource R hη)

/-- **The emitted game is presented by a `MultWeightedGame`**, with no rationality hypothesis on the
source (unlike `SaturableChain.exists_present_uniqueReduction`). -/
theorem exists_present_roundedUniqueReduction :
    ∃ Q : MultWeightedGame, Q.toWeighted = roundedUniqueReduction R hδ hη G :=
  SaturableChain.exists_present_uniqueReduction _ (ratCast_mem_ratReals (δ + η)) _
    (allWeightsRat_roundSource R hη)

theorem roundedUniqueReduction_sA (hG : G.IsDTo1 2) :
    (roundedUniqueReduction R hδ hη G).sA = G.sA := by
  rw [roundedUniqueReduction_eq R hδ hη G hG]; rfl

theorem roundedUniqueReduction_isUniqueGame (hG : G.IsDTo1 2) :
    (roundedUniqueReduction R hδ hη G).IsUniqueGame := by
  rw [roundedUniqueReduction_eq R hδ hη G hG]
  exact convertedBundled_isUniqueGame _ _ _ _

/-- **YES.** If `G` is `2`-to-`1` and `G.Yes (1 - δ)`, the output satisfies `Yes (1/2)`; the
rounding loses nothing on this side. -/
theorem roundedUniqueReduction_yes (hG : G.IsDTo1 2) (hy : G.Yes (1 - (δ : ℝ))) :
    (roundedUniqueReduction R hδ hη G).Yes (1 / 2) := by
  rw [roundedUniqueReduction_eq R hδ hη G hG]
  exact convertedBundled_yes _ _ _ _ (roundSource_yes R hη hy)

/-- **NO.** If `G` is `2`-to-`1` and `G.No δ`, the output satisfies `No (6(δ + η))`. -/
theorem roundedUniqueReduction_no (hG : G.IsDTo1 2) (hn : G.No (δ : ℝ)) :
    (roundedUniqueReduction R hδ hη G).No (6 * ((δ + η : ℚ) : ℝ)) := by
  rw [roundedUniqueReduction_eq R hδ hη G hG]
  exact convertedBundled_no _ _ _ _ (roundSource_no R hη hn)

/-- **The output has scale `scaleBound δ η G`**, with no `lcm` and no hypothesis on `G`. When `G` is
not `2`-to-`1`, `uniqueReduction` emits `trivialWeightedBundledGame`, whose only weight is `1`. -/
theorem roundedUniqueReduction_hasScale :
    HasScale (roundedUniqueReduction R hδ hη G) (scaleBound δ η G) := by
  by_cases hG : G.IsDTo1 2
  · rw [roundedUniqueReduction_eq R hδ hη G hG]
    exact hasScale_convertedBundled_rounded G (R.data G hη) (roundDenOf_pos G η)
      (roundDenOf_pos G η) (roundSource_isDTo1 R hη hG)
      (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).pos (padding_nonneg hδ hη)
      (isScaledInt_padding_ratCast (δ + η))
  · have hEq : roundedUniqueReduction R hδ hη G = trivialWeightedBundledGame :=
      dite_eq_right (fun h => hG h)
    rw [hEq]
    exact hasScale_trivialWeightedBundledGame.mono (one_dvd _) (scaleBound_pos δ η G)

/-- **The presentation, with its total multiplicity.** The emitted Unique Game is exactly
`Q.toWeighted` for a `MultWeightedGame` `Q` with total multiplicity `scaleBound δ η G`; this is the
quantity `UniqueGames.DKKMS.TheoremB.sum_mult_le_of_gapReducesPoly` constrains, written in unary by
`multWeightedGameEncoding`. -/
theorem exists_present_sum_mult_roundedUniqueReduction :
    ∃ Q : MultWeightedGame, Q.toWeighted = roundedUniqueReduction R hδ hη G ∧
      ∑ e, Q.mult e = scaleBound δ η G :=
  exists_present_sum_mult_of_hasScale (roundedUniqueReduction_edges_eq_univ R hδ hη G)
    (roundedUniqueReduction_hasScale R hδ hη G)

/-! ### The emitted game, named

`exists_present_sum_mult_roundedUniqueReduction` hides its witness. Since
`MultWeightedGame.toWeighted` is not injective (it determines `mult` only up to the common factor
`∑ mult`), a `Q` obtained from that existential has no determined multiplicities, while
`UniqueGames.DKKMS.Relabelled` compares multiplicities.

`emittedGame` is that witness as an explicit function of its four arguments. -/

/-- **The game the rounded reduction emits at `G`**: the rounded conversion
`roundedUniqueReduction R hδ hη G`, presented at the scale `scaleBound δ η G`. -/
def emittedGame : MultWeightedGame :=
  presentOfHasScale (roundedUniqueReduction_edges_eq_univ R hδ hη G)
    (roundedUniqueReduction_hasScale R hδ hη G)

@[simp] theorem toWeighted_emittedGame :
    (emittedGame R hδ hη G).toWeighted = roundedUniqueReduction R hδ hη G :=
  toWeighted_presentOfHasScale _ _

@[simp] theorem sum_mult_emittedGame :
    ∑ e, (emittedGame R hδ hη G).mult e = scaleBound δ η G :=
  sum_mult_presentOfHasScale _ _

end Reduction

/-! ## §3  The bound in explicit polynomial form

`roundDen n η = ⌈4n/η⌉₊ + 1 ≤ ⌈4/η⌉₊ · n + 1`, so `scaleBound` is a cubic polynomial in the
number of edges with coefficients depending only on `δ` and `η`. -/

theorem ceil_natMul_le (n : ℕ) (x : ℝ) : ⌈(n : ℝ) * x⌉₊ ≤ n * ⌈x⌉₊ := by
  have h1 : (n : ℝ) * x ≤ ((n * ⌈x⌉₊ : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg n)
  calc ⌈(n : ℝ) * x⌉₊ ≤ ⌈((n * ⌈x⌉₊ : ℕ) : ℝ)⌉₊ := Nat.ceil_le_ceil h1
    _ = n * ⌈x⌉₊ := Nat.ceil_natCast _

/-- **`roundDen` is linear in the number of atoms.** -/
theorem roundDen_le_linear (n : ℕ) (η : ℝ) :
    roundDen n η ≤ ⌈(4 : ℝ) / η⌉₊ * n + 1 := by
  have hrw : 4 * (n : ℝ) / η = (n : ℝ) * ((4 : ℝ) / η) := by ring
  have h : ⌈(n : ℝ) * ((4 : ℝ) / η)⌉₊ ≤ ⌈(4 : ℝ) / η⌉₊ * n := by
    rw [Nat.mul_comm]; exact ceil_natMul_le n ((4 : ℝ) / η)
  rw [roundDen, hrw]
  omega

theorem roundDenOf_le_linear (η : ℚ) (G : WeightedBundledGame) :
    roundDenOf G η ≤ ⌈(4 : ℝ) / (η : ℝ)⌉₊ * G.nE + 1 := by
  rw [roundDenOf_eq]
  exact roundDen_le_linear _ _

/-- **The scale bound is cubic in the edge count.** -/
theorem scaleBound_le (δ η : ℚ) (G : WeightedBundledGame) :
    scaleBound δ η G
      ≤ (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2
        * (⌈(4 : ℝ) / (η : ℝ)⌉₊ * G.nE + 1) ^ 3 := by
  have h := roundDenOf_le_linear η G
  have hcube : roundDenOf G η * roundDenOf G η * roundDenOf G η
      ≤ (⌈(4 : ℝ) / (η : ℝ)⌉₊ * G.nE + 1) ^ 3 := by
    rw [pow_succ, pow_succ, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul h h) h
  calc scaleBound δ η G
      = (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2
          * (roundDenOf G η * roundDenOf G η * roundDenOf G η) := by
        rw [scaleBound]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcube

/-! ## §3.5  From the shape of the `2`-to-`1` reduction to a bound on the emitted game

The size bounds proved for the reduction are about `ThreeLin.foldedBundled`, but the `2`-to-`1`
game is obtained from the existential in `weightedMainResult_rat`, which carries no size
information. `UniqueGames.DKKMS.FoldedShape` (in `UniqueGames.DKKMS.TheoremB.RationalWeights`) is
the extra conjunct recording that the emitted game is `foldedBundled` at parameters fixed before
the instance, and this section turns it into a polynomial bound.

Write `L I = I.n + I.m + 2` for the size of the source instance; `BundledThreeLin.encode_length`
gives `L I ≤ |encode I|`. Then, at fixed `k`, `ell` (constants depending on `s` and `δ`, chosen
before the instance):

* `DenominatorSize.foldedBundled_nE_le` gives `nE ≤ |E|^k (|ι|+1)^k 2^{6kℓ} ≤ L^{2k + 6kℓ}`;
* `FoldedVertexCount.card_foldedVertex_le_poly` gives `nA ≤ |E|^k 2^{3kℓ} ≤ L^{k + 3kℓ}`.

`nB` is not bounded, and cannot be: `DenominatorSize.two_pow_le_foldedBundled_nB` shows it is
`2^{Ω(n)}`. It does not affect the output, because `convertedBundled` reads both of its vertex
counts off the source's `nA` (`convertedBundled_nA_eq`, `convertedBundled_nB_eq`). -/

section Size

/-! ### Elementary `ℕ` arithmetic -/

theorem pow_mul_two_pow_le {L x : ℕ} (hx : x ≤ L) (h2 : 2 ≤ L) (a c : ℕ) :
    x ^ a * 2 ^ c ≤ L ^ (a + c) := by
  calc x ^ a * 2 ^ c ≤ L ^ a * L ^ c :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hx a) (Nat.pow_le_pow_left h2 c)
    _ = L ^ (a + c) := (pow_add L a c).symm

theorem pow_mul_pow_mul_two_pow_le {L x y : ℕ} (hx : x ≤ L) (hy : y ≤ L) (h2 : 2 ≤ L)
    (a b c : ℕ) : x ^ a * y ^ b * 2 ^ c ≤ L ^ (a + b + c) := by
  calc x ^ a * y ^ b * 2 ^ c ≤ L ^ a * L ^ b * L ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx a) (Nat.pow_le_pow_left hy b))
          (Nat.pow_le_pow_left h2 c)
    _ = L ^ (a + b + c) := by rw [← pow_add, ← pow_add]

/-- A constant is absorbed by raising the exponent: `D ≤ 2 ^ D ≤ L ^ K` for `2 ≤ L`, `D ≤ K`. -/
theorem const_le_pow {L D K : ℕ} (h2 : 2 ≤ L) (hDK : D ≤ K) : D ≤ L ^ K :=
  le_trans (Nat.lt_two_pow_self).le
    (le_trans (Nat.pow_le_pow_left h2 D) (Nat.pow_le_pow_right (by omega) hDK))

/-! ### The bound on the `2`-to-`1` game -/

/-- **`FoldedShape` gives a polynomial size bound.** The two size fields of the `2`-to-`1` game that
the conversion reads, `nE` and `nA`, and the alphabet size `sA` are at most `(n + m + 2) ^ K` for a
`K` depending only on `k`, `ell` and the constant `D` of the degenerate case. -/
theorem exists_pow_bound_of_foldedShape {k D : ℕ} {f : BundledThreeLin → WeightedBundledGame}
    (h : FoldedShape k D f) :
    ∃ K : ℕ, ∀ I : BundledThreeLin,
      (f I).nE ≤ (I.n + I.m + 2) ^ K ∧ (f I).nA ≤ (I.n + I.m + 2) ^ K ∧
        (f I).sA ≤ (I.n + I.m + 2) ^ K := by
  classical
  obtain ⟨ell, β, h0, h1, hell, hlk, -, hfold, hdeg⟩ := h
  refine ⟨max (k + k + 6 * k * ell) D, fun I => ?_⟩
  have h2 : 2 ≤ I.n + I.m + 2 := by omega
  have hKE : k + k + 6 * k * ell ≤ max (k + k + 6 * k * ell) D := le_max_left _ _
  have h36 : 3 * k * ell ≤ 6 * k * ell := Nat.mul_le_mul_right _ (by omega)
  have hKA : k + 3 * k * ell ≤ max (k + k + 6 * k * ell) D := le_trans (by omega) hKE
  have hKS : ell ≤ max (k + k + 6 * k * ell) D := le_trans (by omega) hKE
  by_cases hnd : NonDegenerate k I
  · rw [hfold I hnd]
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (DenominatorSize.foldedBundled_nE_le (β := β) _ h0 h1 hnd.1 hell hlk) ?_
      rw [Fintype.card_fin, Fintype.card_fin]
      exact le_trans
        (pow_mul_pow_mul_two_pow_le (x := I.m) (y := I.n + 1) (by omega) (by omega) h2 k k
          (6 * k * ell))
        (Nat.pow_le_pow_right (by omega) hKE)
    · refine le_trans
        (FoldedVertexCount.card_foldedVertex_le_poly (inst := I.inst) I.regular.thin ell k) ?_
      rw [Fintype.card_fin]
      exact le_trans
        (pow_mul_two_pow_le (x := I.m) (by omega) h2 k (3 * k * ell))
        (Nat.pow_le_pow_right (by omega) hKA)
    · have hsA : (ThreeLin.foldedBundled I.regular.thin h0 h1 hnd.1 hell hlk).sA = 2 ^ ell := rfl
      rw [hsA]
      exact le_trans (Nat.pow_le_pow_left h2 ell) (Nat.pow_le_pow_right (by omega) hKS)
  · exact ⟨const_le_pow h2 (le_trans (hdeg I hnd).1 (le_max_right _ _)),
      const_le_pow h2 (le_trans (hdeg I hnd).2.1 (le_max_right _ _)),
      const_le_pow h2 (le_trans (hdeg I hnd).2.2 (le_max_right _ _))⟩

/-! ### The fields of the emitted Unique Game

`roundedUniqueReduction` is `convertedBundled` of the rounded source when the source is `2`-to-`1`
and `trivialWeightedBundledGame` otherwise, and rounding changes no size field
(`RoundedSquare.roundedBundled`). So all five fields are bounded with no hypothesis on `G`. -/

section Fields

variable {δ η : ℚ} (R : Rounder) (hδ : 0 ≤ δ) (hη : 0 < η) (G : WeightedBundledGame)

theorem roundedUniqueReduction_eq_trivial (hG : ¬ G.IsDTo1 2) :
    roundedUniqueReduction R hδ hη G = trivialWeightedBundledGame :=
  dite_eq_right (fun h => hG h)

theorem roundedUniqueReduction_nA_le : (roundedUniqueReduction R hδ hη G).nA ≤ G.nA + 1 := by
  by_cases hG : G.IsDTo1 2
  · rw [roundedUniqueReduction_eq R hδ hη G hG, convertedBundled_nA_eq]
    exact le_rfl
  · rw [roundedUniqueReduction_eq_trivial R hδ hη G hG]
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem roundedUniqueReduction_nB_le : (roundedUniqueReduction R hδ hη G).nB ≤ G.nA + 1 := by
  by_cases hG : G.IsDTo1 2
  · rw [roundedUniqueReduction_eq R hδ hη G hG, convertedBundled_nB_eq]
    exact le_rfl
  · rw [roundedUniqueReduction_eq_trivial R hδ hη G hG]
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem roundedUniqueReduction_sA_le : (roundedUniqueReduction R hδ hη G).sA ≤ G.sA + 1 := by
  by_cases hG : G.IsDTo1 2
  · rw [roundedUniqueReduction_sA R hδ hη G hG]
    exact Nat.le_succ _
  · rw [roundedUniqueReduction_eq_trivial R hδ hη G hG]
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem roundedUniqueReduction_sB_le : (roundedUniqueReduction R hδ hη G).sB ≤ G.sA + 1 := by
  by_cases hG : G.IsDTo1 2
  · rw [roundedUniqueReduction_eq R hδ hη G hG]
    show (roundSource (G := G) R hη).sA ≤ G.sA + 1
    exact Nat.le_succ _
  · rw [roundedUniqueReduction_eq_trivial R hδ hη G hG]
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem roundedUniqueReduction_nE_le :
    (roundedUniqueReduction R hδ hη G).nE ≤ 2 * (G.nE * G.nE) + 1 := by
  by_cases hG : G.IsDTo1 2
  · rw [roundedUniqueReduction_eq R hδ hη G hG]
    exact convertedBundled_nE_le _ _ _ _
  · rw [roundedUniqueReduction_eq_trivial R hδ hη G hG]
    exact Nat.succ_le_succ (Nat.zero_le _)

end Fields

/-! ### The output length

`MultWeightedGame.encode_length_le` (in `UniqueGames.DKKMS.TheoremB.MachineObligation`) bounds the
encoded length in terms of `nA`, `nB`, `sA`, `sB`, `nE` and `∑ mult`, every numeral written in
unary. So one common bound `B` on those six quantities gives an output length of at most
`35 B³ + 16`. -/

theorem encode_length_le_of_fields {Q : MultWeightedGame} {B : ℕ}
    (hnA : Q.nA ≤ B) (hnB : Q.nB ≤ B) (hsA : Q.sA ≤ B) (hsB : Q.sB ≤ B) (hnE : Q.nE ≤ B)
    (hmult : ∑ e, Q.mult e ≤ B) :
    Q.encode.length ≤ 35 * B ^ 3 + 16 := by
  have hB : 1 ≤ B := le_trans Q.total_pos hmult
  have h2 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB
  have h1 : B ≤ B * B * B := le_trans (Nat.le_mul_of_pos_right _ hB) h2
  have hbase := Q.encode_length_le
  have e1 : Q.nE * Q.nA ≤ B * B := Nat.mul_le_mul hnE hnA
  have e2 : Q.nE * Q.nB ≤ B * B := Nat.mul_le_mul hnE hnB
  have e3 : Q.nE * (Q.sA * Q.sB) ≤ B * B * B := by
    calc Q.nE * (Q.sA * Q.sB) ≤ B * (B * B) := Nat.mul_le_mul hnE (Nat.mul_le_mul hsA hsB)
      _ = B * B * B := (Nat.mul_assoc B B B).symm
  rw [show B ^ 3 = B * B * B from by ring]
  omega

end Size

/-! ## §4  The reduction with bounded multiplicities

`GapReducesPresScaled` is `SaturableChain.GapReducesPres` with the presentation's total
multiplicity bounded by a function of the source instance. The function used here is
`I ↦ scaleBound δ η (g I)`, cubic in the intermediate game's edge count; §3.5's
`exists_pow_bound_of_foldedShape` turns that into a bound in the source's encoded length, and
§4.5's `exists_presentsChain_encodeLength` combines the two. -/

/-- `SaturableChain.GapReducesPres` with a multiplicity bound: there is a map `f` such that each
`f s` is presented by a `MultWeightedGame` of total multiplicity at most `bound s`, YES instances
go to games satisfying `ty`, and NO instances to games satisfying `tn`. -/
def GapReducesPresScaled {S : Type*} (sy sn : S → Prop)
    (ty tn : WeightedBundledGame → Prop) (bound : S → ℕ) : Prop :=
  ∃ f : S → WeightedBundledGame,
    (∀ s, ∃ Q : MultWeightedGame, Q.toWeighted = f s ∧ ∑ e, Q.mult e ≤ bound s) ∧
      (∀ s, sy s → ty (f s)) ∧ (∀ s, sn s → tn (f s))

theorem GapReducesPresScaled.gapReducesPres {S : Type*} {sy sn : S → Prop}
    {ty tn : WeightedBundledGame → Prop} {bound : S → ℕ}
    (h : GapReducesPresScaled sy sn ty tn bound) :
    SaturableChain.GapReducesPres sy sn ty tn := by
  obtain ⟨f, hpres, hy, hn⟩ := h
  exact ⟨f, fun s => ⟨(hpres s).choose, (hpres s).choose_spec.1⟩, hy, hn⟩

theorem GapReducesPresScaled.mono {S : Type*} {sy sn : S → Prop}
    {ty tn : WeightedBundledGame → Prop} {bound bound' : S → ℕ}
    (h : GapReducesPresScaled sy sn ty tn bound) (hb : ∀ s, bound s ≤ bound' s) :
    GapReducesPresScaled sy sn ty tn bound' := by
  obtain ⟨f, hpres, hy, hn⟩ := h
  refine ⟨f, fun s => ?_, hy, hn⟩
  obtain ⟨Q, hQ, hsum⟩ := hpres s
  exact ⟨Q, hQ, hsum.trans (hb s)⟩

/-- Splitting the soundness loss: rationals `δ, η > 0` with `6(δ + η) ≤ ε`, namely
`δ = η = δ₀/2`. -/
theorem exists_rat_split_padding {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η : ℚ, 0 < δ ∧ 0 < η ∧ 6 * ((δ + η : ℚ) : ℝ) ≤ ε := by
  obtain ⟨δ₀, hδ₀, hδε⟩ := exists_rat_padding hε
  refine ⟨δ₀ / 2, δ₀ / 2, by linarith, by linarith, ?_⟩
  have h : ((δ₀ / 2 + δ₀ / 2 : ℚ) : ℝ) = (δ₀ : ℝ) := by push_cast; ring
  rw [h]
  exact hδε

/-- **The rounded analogue of `SaturableChain.weightedCorollaryUG_present`, with size bounds.**

There are rationals `δ, η > 0` with `6(δ + η) ≤ ε`, and `ε₀ > 0`, `sA`, `K` and a `2`-to-`1`
reduction `g` (YES instances to `Yes (1 - δ)`, NO instances to `No δ`, alphabet size `sA`) whose
games have `nE`, `nA`, `sA` at most `(I.n + I.m + 2) ^ K`, such that `GapReducesPresScaled` holds
with completeness `1/2`, soundness `ε`, unique-game targets, and total multiplicity at most
`scaleBound δ η (g I)`, a cubic polynomial in the number of edges of `g I`.

Because `g` is exposed and constrained, the size clause is meaningful: `g` is the `2`-to-`1`
reduction of the DKKMS main theorem at soundness `δ`, and the bound on its size, supplied by
`UniqueGames.DKKMS.FoldedShape` via `weightedMainResult_ratShape`, makes the cubic bound on
`∑ mult` a bound in the size of the source instance. `weightedCorollaryUG_roundedPres` below is
this statement without the size clause on `g`. -/
theorem weightedCorollaryUG_roundedPres_size (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ η : ℚ, 0 < δ ∧ 0 < η ∧ 6 * ((δ + η : ℚ) : ℝ) ≤ ε ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA K : ℕ,
      ∃ g : BundledThreeLin → WeightedBundledGame,
        (∀ I, (g I).nE ≤ (I.n + I.m + 2) ^ K ∧ (g I).nA ≤ (I.n + I.m + 2) ^ K ∧
            (g I).sA ≤ (I.n + I.m + 2) ^ K) ∧
        (∀ I, Gap3LinYes ε₀ I →
            (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).Yes (1 - (δ : ℝ))) ∧
        (∀ I, Gap3LinNo s I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).No (δ : ℝ)) ∧
        GapReducesPresScaled (Gap3LinYes ε₀) (Gap3LinNo s)
          (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
          (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε)
          (fun I => scaleBound δ η (g I)) := by
  classical
  obtain ⟨δ, η, hδ0, hη0, hδη⟩ := exists_rat_split_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, k, D, g, hshape, -, hgy, hgn⟩ :=
    weightedMainResult_ratShape s hs1 (δ : ℝ) hδR
  obtain ⟨K, hK⟩ := exists_pow_bound_of_foldedShape hshape
  refine ⟨δ, η, hδ0, hη0, hδη, ε₀, hε₀, sA, K, g, hK, ?_, ?_, ?_⟩
  · exact fun I hI => ⟨(hgy I hI).1, (hgy I hI).2.1, (hgy I hI).2.2.2⟩
  · exact hgn
  · refine ⟨fun I => roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I), fun I => ?_, ?_, ?_⟩
    · obtain ⟨Q, hQ, hsum⟩ :=
        exists_present_sum_mult_roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)
      exact ⟨Q, hQ, le_of_eq hsum⟩
    · rintro I hI
      obtain ⟨hsA, hG, -, hy⟩ := hgy I hI
      exact ⟨(roundedUniqueReduction_sA Rounder.explicit hδ0.le hη0 (g I) hG).trans hsA,
        roundedUniqueReduction_isUniqueGame Rounder.explicit hδ0.le hη0 (g I) hG,
        roundedUniqueReduction_yes Rounder.explicit hδ0.le hη0 (g I) hG hy⟩
    · rintro I hI
      obtain ⟨hsA, hG, hn⟩ := hgn I hI
      exact ⟨(roundedUniqueReduction_sA Rounder.explicit hδ0.le hη0 (g I) hG).trans hsA,
        roundedUniqueReduction_isUniqueGame Rounder.explicit hδ0.le hη0 (g I) hG,
        WeightedBundledGame.no_mono hδη
          (roundedUniqueReduction_no Rounder.explicit hδ0.le hη0 (g I) hG hn)⟩

/-- **The rounded analogue of `SaturableChain.weightedCorollaryUG_present`**:
`weightedCorollaryUG_roundedPres_size` without the size clause on the intermediate game. -/
theorem weightedCorollaryUG_roundedPres (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ η : ℚ, 0 < δ ∧ 0 < η ∧ 6 * ((δ + η : ℚ) : ℝ) ≤ ε ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
      ∃ g : BundledThreeLin → WeightedBundledGame,
        (∀ I, Gap3LinYes ε₀ I →
            (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).Yes (1 - (δ : ℝ))) ∧
        (∀ I, Gap3LinNo s I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).No (δ : ℝ)) ∧
        GapReducesPresScaled (Gap3LinYes ε₀) (Gap3LinNo s)
          (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
          (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε)
          (fun I => scaleBound δ η (g I)) := by
  obtain ⟨δ, η, hδ0, hη0, hδη, ε₀, hε₀, sA, K, g, -, hgy, hgn, hpres⟩ :=
    weightedCorollaryUG_roundedPres_size s hs1 ε hε
  exact ⟨δ, η, hδ0, hη0, hδη, ε₀, hε₀, sA, g, hgy, hgn, hpres⟩

/-- **The same, in `UniqueGames.DKKMS.PresentsChain` form** (as used in
`UniqueGames.DKKMS.TheoremB.FP`): there is a presentation map `P` satisfying `PresentsChain` whose
total multiplicities are at most `scaleBound δ η (g I)`, cubic in the intermediate game's edge
count.

Compare `UniqueGames.DKKMS.exists_presentsChain`, which is this without the size clause. -/
theorem exists_presentsChain_scaled (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ η : ℚ) (ε₀ : ℝ) (sA : ℕ) (g : BundledThreeLin → WeightedBundledGame)
      (P : BundledThreeLin → MultWeightedGame),
      0 < δ ∧ 0 < η ∧ 0 < ε₀ ∧
      (∀ I, Gap3LinYes ε₀ I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).Yes (1 - (δ : ℝ))) ∧
      (∀ I, Gap3LinNo s I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).No (δ : ℝ)) ∧
      PresentsChain s ε ε₀ sA P ∧
      (∀ I, ∑ e, (P I).mult e ≤ scaleBound δ η (g I)) := by
  classical
  obtain ⟨δ, η, hδ0, hη0, -, ε₀, hε₀, sA, g, hgy, hgn, f, hpres, hfy, hfn⟩ :=
    weightedCorollaryUG_roundedPres s hs1 ε hε
  refine ⟨δ, η, ε₀, sA, g, fun I => (hpres I).choose, hδ0, hη0, hε₀, hgy, hgn,
    ⟨fun I hI => ?_, fun I hI => ?_⟩, fun I => (hpres I).choose_spec.2⟩
  · rw [(hpres I).choose_spec.1]; exact hfy I hI
  · rw [(hpres I).choose_spec.1]; exact hfn I hI

/-! ### §4.1  The reduction with its emitted map named

If `R` does not occur in the property of `P`, then `∀ R, ∃ P, …` is equivalent to `∃ P, …`, because
`Rounder` is inhabited. To specify which map is emitted, `exists_presentsChain_named` instead makes
a statement about `emittedGame R hδ0.le hη0 (g I)`, which depends on the given rounder.

`FoldedShape` identifies `g I` with `ThreeLin.foldedBundled …` in the non-degenerate case, so the
named emitted map records both the source game and the rounding choice. Existentially quantifying
the map gives `exists_presentsChain_scaled_of_named`. -/

/-- **The reduction, with its emitted map named.** The conclusion of `exists_presentsChain_scaled`,
with `P` given as `emittedGame R _ _ ∘ g` instead of existentially quantified, and with equality
`∑ mult = scaleBound δ η (g I)`. -/
theorem exists_presentsChain_named (R : Rounder) (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ η : ℚ) (ε₀ : ℝ) (sA : ℕ) (g : BundledThreeLin → WeightedBundledGame)
      (hδ0 : 0 < δ) (hη0 : 0 < η), 0 < ε₀ ∧
      (∀ I, Gap3LinYes ε₀ I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).Yes (1 - (δ : ℝ))) ∧
      (∀ I, Gap3LinNo s I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).No (δ : ℝ)) ∧
      PresentsChain s ε ε₀ sA (fun I => emittedGame R hδ0.le hη0 (g I)) ∧
      (∀ I, ∑ e, (emittedGame R hδ0.le hη0 (g I)).mult e = scaleBound δ η (g I)) := by
  classical
  obtain ⟨δ, η, hδ0, hη0, hδη⟩ := exists_rat_split_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, k, D, g, hshape, -, hgy, hgn⟩ :=
    weightedMainResult_ratShape s hs1 (δ : ℝ) hδR
  refine ⟨δ, η, ε₀, sA, g, hδ0, hη0, hε₀,
    fun I hI => ⟨(hgy I hI).1, (hgy I hI).2.1, (hgy I hI).2.2.2⟩, hgn,
    ⟨fun I hI => ?_, fun I hI => ?_⟩, fun I => sum_mult_emittedGame R hδ0.le hη0 (g I)⟩
  · obtain ⟨hsA, hG, -, hy⟩ := hgy I hI
    rw [toWeighted_emittedGame]
    exact ⟨(roundedUniqueReduction_sA R hδ0.le hη0 (g I) hG).trans hsA,
      roundedUniqueReduction_isUniqueGame R hδ0.le hη0 (g I) hG,
      roundedUniqueReduction_yes R hδ0.le hη0 (g I) hG hy⟩
  · obtain ⟨hsA, hG, hn⟩ := hgn I hI
    rw [toWeighted_emittedGame]
    exact ⟨(roundedUniqueReduction_sA R hδ0.le hη0 (g I) hG).trans hsA,
      roundedUniqueReduction_isUniqueGame R hδ0.le hη0 (g I) hG,
      WeightedBundledGame.no_mono hδη
        (roundedUniqueReduction_no R hδ0.le hη0 (g I) hG hn)⟩

/-- For every rounder `R`, existentially quantifying the map in
`exists_presentsChain_named` gives the conclusion of `exists_presentsChain_scaled`. -/
theorem exists_presentsChain_scaled_of_named (R : Rounder) (s : ℝ) (hs1 : s < 1) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (δ η : ℚ) (ε₀ : ℝ) (sA : ℕ) (g : BundledThreeLin → WeightedBundledGame)
      (P : BundledThreeLin → MultWeightedGame),
      0 < δ ∧ 0 < η ∧ 0 < ε₀ ∧
      (∀ I, Gap3LinYes ε₀ I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).Yes (1 - (δ : ℝ))) ∧
      (∀ I, Gap3LinNo s I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).No (δ : ℝ)) ∧
      PresentsChain s ε ε₀ sA P ∧
      (∀ I, ∑ e, (P I).mult e ≤ scaleBound δ η (g I)) := by
  obtain ⟨δ, η, ε₀, sA, g, hδ0, hη0, hε₀, hgy, hgn, hP, hsum⟩ :=
    exists_presentsChain_named R s hs1 ε hε
  exact ⟨δ, η, ε₀, sA, g, fun I => emittedGame R hδ0.le hη0 (g I), hδ0, hη0, hε₀, hgy, hgn, hP,
    fun I => le_of_eq (hsum I)⟩

/-- **The size clause in explicit polynomial form.** `∑ mult ≤ C · (a·nE + 1)³` with `C` and `a`
depending only on the target parameters, a degree-`3` polynomial in the number of edges of the
intermediate `2`-to-`1` game.

The bound on `(g I).nE` in terms of the encoded length of `I` is §3.5's
`exists_pow_bound_of_foldedShape`, and §4.5's `exists_presentsChain_encodeLength` combines the two
into a bound on the length of the output string. -/
theorem exists_presentsChain_poly (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C a : ℕ) (ε₀ : ℝ) (sA : ℕ) (g : BundledThreeLin → WeightedBundledGame)
      (P : BundledThreeLin → MultWeightedGame) (δ : ℚ),
      0 < δ ∧ 0 < ε₀ ∧
      (∀ I, Gap3LinYes ε₀ I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).Yes (1 - (δ : ℝ))) ∧
      (∀ I, Gap3LinNo s I → (g I).sA = sA ∧ (g I).IsDTo1 2 ∧ (g I).No (δ : ℝ)) ∧
      PresentsChain s ε ε₀ sA P ∧
      (∀ I, ∑ e, (P I).mult e ≤ C * (a * (g I).nE + 1) ^ 3) := by
  obtain ⟨δ, η, ε₀, sA, g, P, hδ0, hη0, hε₀, hgy, hgn, hP, hsum⟩ :=
    exists_presentsChain_scaled s hs1 ε hε
  refine ⟨(2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2,
    ⌈(4 : ℝ) / (η : ℝ)⌉₊, ε₀, sA, g, P, δ, hδ0, hε₀, hgy, hgn, hP, fun I => ?_⟩
  exact (hsum I).trans (scaleBound_le δ η (g I))

/-! ## §4.5  The output length, in terms of the source instance's encoded length

`MultWeightedGame.encode_length_le` bounds the encoded length by six quantities, all in unary:
`nA`, `nB`, `sA`, `sB`, `nE` and `∑ mult`. §3.5 bounds the first five through the conversion, §3
bounds the sixth, and §3.5's `exists_pow_bound_of_foldedShape` expresses both in the size of the
source instance. Together they give

`|encode (P I)| ≤ C · |encode I| ^ (9K)`

with `C` and `K` depending only on `s` and `ε`, fixed before the instance. This bounds the output
the machine must write, not its running time. -/

section EncodeLength

/-- The common bound on all six quantities `MultWeightedGame.encode_length_le` charges. -/
def sizeBound (C a K : ℕ) (I : BundledThreeLin) : ℕ :=
  (C * (a + 1) ^ 3 + 3) * (I.n + I.m + 2) ^ (3 * K)

variable {C a K : ℕ} {I : BundledThreeLin}

theorem pow_K_le_pow_3K : (I.n + I.m + 2) ^ K ≤ (I.n + I.m + 2) ^ (3 * K) :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem one_le_pow_3K : 1 ≤ (I.n + I.m + 2) ^ (3 * K) := Nat.one_le_pow _ _ (by omega)

theorem sq_pow_K_le_pow_3K :
    (I.n + I.m + 2) ^ K * (I.n + I.m + 2) ^ K ≤ (I.n + I.m + 2) ^ (3 * K) := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem cube_pow_K : ((I.n + I.m + 2) ^ K) ^ 3 = (I.n + I.m + 2) ^ (3 * K) := by
  rw [← pow_mul, Nat.mul_comm]

theorem three_mul_pow_le_sizeBound :
    3 * (I.n + I.m + 2) ^ (3 * K) ≤ sizeBound C a K I :=
  Nat.mul_le_mul_right _ (by omega)

/-- A vertex or alphabet count: one more than a `K`-th power. -/
theorem succ_le_sizeBound {x : ℕ} (hx : x ≤ (I.n + I.m + 2) ^ K) :
    x + 1 ≤ sizeBound C a K I := by
  have h1 : (1 : ℕ) ≤ (I.n + I.m + 2) ^ (3 * K) := one_le_pow_3K
  have h2 : (I.n + I.m + 2) ^ K ≤ (I.n + I.m + 2) ^ (3 * K) := pow_K_le_pow_3K
  have h3 : 3 * (I.n + I.m + 2) ^ (3 * K) ≤ sizeBound C a K I :=
    three_mul_pow_le_sizeBound (C := C) (a := a)
  omega

/-- The emitted edge count: twice a square, plus the padding edge. -/
theorem sq_succ_le_sizeBound {x : ℕ} (hx : x ≤ (I.n + I.m + 2) ^ K) :
    2 * (x * x) + 1 ≤ sizeBound C a K I := by
  have hxx : x * x ≤ (I.n + I.m + 2) ^ (3 * K) :=
    le_trans (Nat.mul_le_mul hx hx) sq_pow_K_le_pow_3K
  have h1 : (1 : ℕ) ≤ (I.n + I.m + 2) ^ (3 * K) := one_le_pow_3K
  have h3 : 3 * (I.n + I.m + 2) ^ (3 * K) ≤ sizeBound C a K I :=
    three_mul_pow_le_sizeBound (C := C) (a := a)
  omega

/-- The total multiplicity: `scaleBound`'s cubic, by `scaleBound_le`. -/
theorem cube_le_sizeBound {x : ℕ} (hx : x ≤ (I.n + I.m + 2) ^ K) :
    C * (a * x + 1) ^ 3 ≤ sizeBound C a K I := by
  have h1 : (1 : ℕ) ≤ (I.n + I.m + 2) ^ K := Nat.one_le_pow _ _ (by omega)
  have hax : a * x ≤ a * (I.n + I.m + 2) ^ K := Nat.mul_le_mul_left _ hx
  have hdist : (a + 1) * (I.n + I.m + 2) ^ K
      = a * (I.n + I.m + 2) ^ K + (I.n + I.m + 2) ^ K := by ring
  have hle : a * x + 1 ≤ (a + 1) * (I.n + I.m + 2) ^ K := by omega
  calc C * (a * x + 1) ^ 3 ≤ C * ((a + 1) * (I.n + I.m + 2) ^ K) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = C * (a + 1) ^ 3 * (I.n + I.m + 2) ^ (3 * K) := by
        rw [mul_pow, cube_pow_K, ← mul_assoc]
    _ ≤ sizeBound C a K I := Nat.mul_le_mul_right _ (by omega)

/-- **`sizeBound` bounds the output length**: `encode_length_le_of_fields` at
`B = sizeBound C a K I`. -/
theorem encode_length_le_of_sizeBound {Q : MultWeightedGame}
    (hnA : Q.nA ≤ sizeBound C a K I) (hnB : Q.nB ≤ sizeBound C a K I)
    (hsA : Q.sA ≤ sizeBound C a K I) (hsB : Q.sB ≤ sizeBound C a K I)
    (hnE : Q.nE ≤ sizeBound C a K I) (hmult : ∑ e, Q.mult e ≤ sizeBound C a K I) :
    Q.encode.length
      ≤ (35 * (C * (a + 1) ^ 3 + 3) ^ 3 + 16) * (I.n + I.m + 2) ^ (9 * K) := by
  have hbase := encode_length_le_of_fields hnA hnB hsA hsB hnE hmult
  have hcube : (sizeBound C a K I) ^ 3
      = (C * (a + 1) ^ 3 + 3) ^ 3 * (I.n + I.m + 2) ^ (9 * K) := by
    rw [sizeBound, mul_pow, ← pow_mul, show 3 * K * 3 = 9 * K from by ring]
  rw [hcube] at hbase
  have h1 : 1 ≤ (I.n + I.m + 2) ^ (9 * K) := Nat.one_le_pow _ _ (by omega)
  calc Q.encode.length
      ≤ 35 * ((C * (a + 1) ^ 3 + 3) ^ 3 * (I.n + I.m + 2) ^ (9 * K)) + 16 := hbase
    _ ≤ 35 * ((C * (a + 1) ^ 3 + 3) ^ 3 * (I.n + I.m + 2) ^ (9 * K))
          + 16 * (I.n + I.m + 2) ^ (9 * K) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right 16 h1) _
    _ = (35 * (C * (a + 1) ^ 3 + 3) ^ 3 + 16) * (I.n + I.m + 2) ^ (9 * K) := by ring

/-- `n + m + 2` is at most the encoded length, by `BundledThreeLin.encode_length`. -/
theorem srcSize_le_encode_length (I : BundledThreeLin) :
    I.n + I.m + 2 ≤ I.encode.length := by
  rw [BundledThreeLin.encode_length]
  omega

/-- **The reduction, with the output length bounded polynomially in the source instance's
encoded length.**

`UniqueGames.DKKMS.exists_presentsChain` with one conjunct added: a bound `C · |encode I| ^ Kout`
on the length of the encoded output, with `C` and `Kout` depending only on the target parameters
`s` and `ε`. The running time is treated separately, in `UniqueGames.DKKMS.Machine.Top`. -/
theorem exists_presentsChain_encodeLength (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (ε₀ : ℝ) (sA Cout Kout : ℕ) (P : BundledThreeLin → MultWeightedGame),
      0 < ε₀ ∧ PresentsChain s ε ε₀ sA P ∧
      ∀ I : BundledThreeLin, (P I).encode.length ≤ Cout * I.encode.length ^ Kout := by
  classical
  obtain ⟨δ, η, hδ0, hη0, hδη⟩ := exists_rat_split_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, k, D, g, hshape, -, hgy, hgn⟩ :=
    weightedMainResult_ratShape s hs1 (δ : ℝ) hδR
  obtain ⟨K, hK⟩ := exists_pow_bound_of_foldedShape hshape
  have hQ : ∀ I : BundledThreeLin, ∃ Q : MultWeightedGame,
      Q.toWeighted = roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I) ∧
        ∑ e, Q.mult e = scaleBound δ η (g I) := fun I =>
    exists_present_sum_mult_roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)
  refine ⟨ε₀, sA,
    35 * ((2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2
        * (⌈(4 : ℝ) / (η : ℝ)⌉₊ + 1) ^ 3 + 3) ^ 3 + 16,
    9 * K, fun I => (hQ I).choose, hε₀, ⟨fun I hI => ?_, fun I hI => ?_⟩, fun I => ?_⟩
  · rw [(hQ I).choose_spec.1]
    obtain ⟨hsA, hG, -, hy⟩ := hgy I hI
    exact ⟨(roundedUniqueReduction_sA Rounder.explicit hδ0.le hη0 (g I) hG).trans hsA,
      roundedUniqueReduction_isUniqueGame Rounder.explicit hδ0.le hη0 (g I) hG,
      roundedUniqueReduction_yes Rounder.explicit hδ0.le hη0 (g I) hG hy⟩
  · rw [(hQ I).choose_spec.1]
    obtain ⟨hsA, hG, hn⟩ := hgn I hI
    exact ⟨(roundedUniqueReduction_sA Rounder.explicit hδ0.le hη0 (g I) hG).trans hsA,
      roundedUniqueReduction_isUniqueGame Rounder.explicit hδ0.le hη0 (g I) hG,
      WeightedBundledGame.no_mono hδη (roundedUniqueReduction_no Rounder.explicit hδ0.le hη0 (g I) hG hn)⟩
  · obtain ⟨hQeq, hQsum⟩ := (hQ I).choose_spec
    obtain ⟨hgE, hgA, hgS⟩ := hK I
    have hnA : (hQ I).choose.nA = (roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)).nA :=
      congrArg WeightedBundledGame.nA hQeq
    have hnB : (hQ I).choose.nB = (roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)).nB :=
      congrArg WeightedBundledGame.nB hQeq
    have hsAq : (hQ I).choose.sA = (roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)).sA :=
      congrArg WeightedBundledGame.sA hQeq
    have hsBq : (hQ I).choose.sB = (roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)).sB :=
      congrArg WeightedBundledGame.sB hQeq
    have hnE : (hQ I).choose.nE = (roundedUniqueReduction Rounder.explicit hδ0.le hη0 (g I)).nE :=
      congrArg WeightedBundledGame.nE hQeq
    refine le_trans (encode_length_le_of_sizeBound (I := I)
      (C := (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2)
      (a := ⌈(4 : ℝ) / (η : ℝ)⌉₊) (K := K) ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · exact hnA ▸ le_trans (roundedUniqueReduction_nA_le _ _ _ _) (succ_le_sizeBound hgA)
    · exact hnB ▸ le_trans (roundedUniqueReduction_nB_le _ _ _ _) (succ_le_sizeBound hgA)
    · exact hsAq ▸ le_trans (roundedUniqueReduction_sA_le _ _ _ _) (succ_le_sizeBound hgS)
    · exact hsBq ▸ le_trans (roundedUniqueReduction_sB_le _ _ _ _) (succ_le_sizeBound hgS)
    · exact hnE ▸ le_trans (roundedUniqueReduction_nE_le _ _ _ _) (sq_succ_le_sizeBound hgE)
    · rw [hQsum]
      exact le_trans (scaleBound_le δ η (g I)) (cube_le_sizeBound hgE)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (srcSize_le_encode_length I) _)

/-! ### §4.5.1  The output-length bound, with the emitted map named

Compared with `exists_presentsChain_encodeLength`, this statement says in addition:

* the emitted map is `emittedGame R _ _ ∘ g`, an explicit function, not a `Classical.choose`;
* the rounder `R` is a parameter occurring in the conclusion;
* `FoldedShape k D g` holds, so in the non-degenerate case `g I` is `ThreeLin.foldedBundled …`
  (see `FoldedShape` in `UniqueGames.DKKMS.TheoremB.RationalWeights`).

So on a non-degenerate instance the emitted game is a named function of the instance and of the
rounding choice, which is what `UniqueGames.DKKMS.Relabelled` can compare.
`exists_presentsChain_encodeLength_of_named` recovers `exists_presentsChain_encodeLength` by
forgetting the shape conjunct and quantifying the map existentially. -/
theorem exists_presentsChain_encodeLength_named (R : Rounder) (s : ℝ) (hs1 : s < 1) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (δ η : ℚ) (ε₀ : ℝ) (sA Cout Kout k D : ℕ) (g : BundledThreeLin → WeightedBundledGame)
      (hδ0 : 0 < δ) (hη0 : 0 < η),
      0 < ε₀ ∧ FoldedShape k D g ∧
      PresentsChain s ε ε₀ sA (fun I => emittedGame R hδ0.le hη0 (g I)) ∧
      ∀ I : BundledThreeLin,
        (emittedGame R hδ0.le hη0 (g I)).encode.length ≤ Cout * I.encode.length ^ Kout := by
  classical
  obtain ⟨δ, η, hδ0, hη0, hδη⟩ := exists_rat_split_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, k, D, g, hshape, -, hgy, hgn⟩ :=
    weightedMainResult_ratShape s hs1 (δ : ℝ) hδR
  obtain ⟨K, hK⟩ := exists_pow_bound_of_foldedShape hshape
  refine ⟨δ, η, ε₀, sA,
    35 * ((2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2
        * (⌈(4 : ℝ) / (η : ℝ)⌉₊ + 1) ^ 3 + 3) ^ 3 + 16,
    9 * K, k, D, g, hδ0, hη0, hε₀, hshape, ⟨fun I hI => ?_, fun I hI => ?_⟩, fun I => ?_⟩
  · obtain ⟨hsA, hG, -, hy⟩ := hgy I hI
    rw [toWeighted_emittedGame]
    exact ⟨(roundedUniqueReduction_sA R hδ0.le hη0 (g I) hG).trans hsA,
      roundedUniqueReduction_isUniqueGame R hδ0.le hη0 (g I) hG,
      roundedUniqueReduction_yes R hδ0.le hη0 (g I) hG hy⟩
  · obtain ⟨hsA, hG, hn⟩ := hgn I hI
    rw [toWeighted_emittedGame]
    exact ⟨(roundedUniqueReduction_sA R hδ0.le hη0 (g I) hG).trans hsA,
      roundedUniqueReduction_isUniqueGame R hδ0.le hη0 (g I) hG,
      WeightedBundledGame.no_mono hδη
        (roundedUniqueReduction_no R hδ0.le hη0 (g I) hG hn)⟩
  · obtain ⟨hgE, hgA, hgS⟩ := hK I
    have hnA : (emittedGame R hδ0.le hη0 (g I)).nA
        = (roundedUniqueReduction R hδ0.le hη0 (g I)).nA := by
      rw [← toWeighted_emittedGame R hδ0.le hη0 (g I)]
      rfl
    have hnB : (emittedGame R hδ0.le hη0 (g I)).nB
        = (roundedUniqueReduction R hδ0.le hη0 (g I)).nB := by
      rw [← toWeighted_emittedGame R hδ0.le hη0 (g I)]
      rfl
    have hsAq : (emittedGame R hδ0.le hη0 (g I)).sA
        = (roundedUniqueReduction R hδ0.le hη0 (g I)).sA := by
      rw [← toWeighted_emittedGame R hδ0.le hη0 (g I)]
      rfl
    have hsBq : (emittedGame R hδ0.le hη0 (g I)).sB
        = (roundedUniqueReduction R hδ0.le hη0 (g I)).sB := by
      rw [← toWeighted_emittedGame R hδ0.le hη0 (g I)]
      rfl
    have hnE : (emittedGame R hδ0.le hη0 (g I)).nE
        = (roundedUniqueReduction R hδ0.le hη0 (g I)).nE := by
      rw [← toWeighted_emittedGame R hδ0.le hη0 (g I)]
      rfl
    refine le_trans (encode_length_le_of_sizeBound (I := I)
      (C := (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den * 2)
      (a := ⌈(4 : ℝ) / (η : ℝ)⌉₊) (K := K) ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · exact hnA ▸ le_trans (roundedUniqueReduction_nA_le _ _ _ _) (succ_le_sizeBound hgA)
    · exact hnB ▸ le_trans (roundedUniqueReduction_nB_le _ _ _ _) (succ_le_sizeBound hgA)
    · exact hsAq ▸ le_trans (roundedUniqueReduction_sA_le _ _ _ _) (succ_le_sizeBound hgS)
    · exact hsBq ▸ le_trans (roundedUniqueReduction_sB_le _ _ _ _) (succ_le_sizeBound hgS)
    · exact hnE ▸ le_trans (roundedUniqueReduction_nE_le _ _ _ _) (sq_succ_le_sizeBound hgE)
    · rw [sum_mult_emittedGame]
      exact le_trans (scaleBound_le δ η (g I)) (cube_le_sizeBound hgE)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (srcSize_le_encode_length I) _)

/-- For every rounder `R`, `exists_presentsChain_encodeLength_named` gives the
conclusion of `exists_presentsChain_encodeLength` by forgetting the shape conjunct
and existentially quantifying the emitted map. -/
theorem exists_presentsChain_encodeLength_of_named (R : Rounder) (s : ℝ) (hs1 : s < 1) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (ε₀ : ℝ) (sA Cout Kout : ℕ) (P : BundledThreeLin → MultWeightedGame),
      0 < ε₀ ∧ PresentsChain s ε ε₀ sA P ∧
      ∀ I : BundledThreeLin, (P I).encode.length ≤ Cout * I.encode.length ^ Kout := by
  obtain ⟨δ, η, ε₀, sA, Cout, Kout, k, D, g, hδ0, hη0, hε₀, -, hP, hlen⟩ :=
    exists_presentsChain_encodeLength_named R s hs1 ε hε
  exact ⟨ε₀, sA, Cout, Kout, fun I => emittedGame R hδ0.le hη0 (g I), hε₀, hP, hlen⟩

end EncodeLength

/-! ## §5  A worked example: the scale is a concrete number and the conclusion is not vacuous

`RoundedSquare.rounded_unique_perfectProjection` checks the conversion on a one-edge `2`-to-`1`
game; these check the reduction `roundedUniqueReduction`, as a function, on the same game. -/

theorem scaleBound_perfectProjection : scaleBound 0 1 (perfectProjectionBundledGame 1) = 1250 := by
  norm_num [scaleBound, roundDenOf, roundDen, perfectProjectionBundledGame]

/-- **A worked instance of the rounded reduction.**  The emitted game is a Unique Game with
completeness `1/2`, it is presented exactly by a `MultWeightedGame`, and that presentation's total
multiplicity is `1250`. -/
theorem rounded_perfectProjection :
    (roundedUniqueReduction (δ := 0) (η := 1) Rounder.explicit le_rfl one_pos
        (perfectProjectionBundledGame 1)).IsUniqueGame ∧
      (roundedUniqueReduction (δ := 0) (η := 1) Rounder.explicit le_rfl one_pos
        (perfectProjectionBundledGame 1)).Yes (1 / 2) ∧
      ∃ Q : MultWeightedGame,
        Q.toWeighted = roundedUniqueReduction (δ := 0) (η := 1) Rounder.explicit le_rfl one_pos
          (perfectProjectionBundledGame 1) ∧ ∑ e, Q.mult e = 1250 := by
  have hG := perfectProjectionBundledGame_isDTo1 1
  have hy : (perfectProjectionBundledGame 1).Yes (1 - ((0 : ℚ) : ℝ)) := by
    obtain ⟨c, hc⟩ := perfectProjectionBundledGame_yes 1
    exact ⟨c, by push_cast; linarith⟩
  obtain ⟨Q, hQ, hsum⟩ :=
    exists_present_sum_mult_roundedUniqueReduction (δ := 0) (η := 1) Rounder.explicit le_rfl one_pos
      (perfectProjectionBundledGame 1)
  exact ⟨roundedUniqueReduction_isUniqueGame _ _ _ _ hG,
    roundedUniqueReduction_yes _ _ _ _ hG hy,
    Q, hQ, hsum.trans scaleBound_perfectProjection⟩

end RoundedChain

end UniqueGames.DKKMS

end
