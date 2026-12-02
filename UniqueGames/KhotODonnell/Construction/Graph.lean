import UniqueGames.KhotODonnell.Construction.Blowup
import UniqueGames.KhotODonnell.Construction.Size

/-!
# The Khot–O'Donnell graph with value and size bounds

`koGraph` maps weighted bundled unique games to unweighted bundled graphs, with explicit
parameters for the gadget, the diagonal-removal loss and the unweighting loss. The value and size
theorems below are about this function.

## Noncomputable specification

The function is noncomputable. Its first stage, `koNegProbOp`, selects a witness of
`exists_bundledNegProbOp_weighted_diagFree_approx_size`; the witness covers the degenerate cases,
rounding to multiplicities, regularization, and the choice of duplication count. The blow-up stage
in `UniqueGames.KhotODonnell.Construction.Blowup` is an explicit definition, but its finite field
`koField` and pattern sets `koPatterns` also use `Exists.choose`.

The computable construction is `koGraphComputable` in
`UniqueGames.KhotODonnell.Computable.Graph`. The bounded-alphabet graph writer uses
`RamMiddle.encodedGapReducesPoly_koGraphBounded` in
`UniqueGames.KhotODonnell.Computable.OuterTableReader`.

## Size specification

The existence theorem behind `koNegProbOp` includes a bound on the vertex count of the weighted
instance; without that clause the size of the chosen witness would be unconstrained.
`koGraph_size_explicit` combines this count with the blow-up bound. Its long code factor is
exponential in the source alphabet size, so a polynomial bound requires a fixed alphabet size.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

/-! ## The zero-diagonal weighted Max-Cut-Gain instance -/

/-- The Khot–O'Donnell weighted Max-Cut-Gain instance attached to a weighted unique game.

This selects the witness of `exists_bundledNegProbOp_weighted_diagFree_approx_size`, so it is
noncomputable. The selected construction includes the degenerate cases, rounding the edge
distribution to multiplicities, regularization, and the duplication count used before diagonal
removal. Its specification (`koNegProbOp_spec`) includes both value bounds and the vertex count.
-/
def koNegProbOp (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) : BundledNegProbOp :=
  (exists_bundledNegProbOp_weighted_diagFree_approx_size heps heps' hδ Gm).choose

variable {eps δ : ℝ} {heps : 0 < eps} {heps' : eps ≤ 1 / 100} {hδ : 0 < δ}
  {Gm : DKKMS.WeightedBundledGame}

/-- The full specification of `koNegProbOp`: zero diagonal, the completeness and soundness
bounds, and the vertex count. -/
lemma koNegProbOp_spec (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) :
    (∀ a, (koNegProbOp eps δ heps heps' hδ Gm).op.A a a = 0) ∧
      (koNegProbOp eps δ heps heps' hδ Gm).n
        ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA ∧
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin (koNegProbOp eps δ heps heps' hδ Gm).n → Bool,
          1 / 2 + eps / 9 - δ ≤ (koNegProbOp eps δ heps heps' hδ Gm).op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) →
        ∀ t : Fin (koNegProbOp eps δ heps heps' hδ Gm).n → Bool,
          (koNegProbOp eps δ heps heps' hδ Gm).op.cutFraction t
            ≤ 1 / 2 + koGoodThreshold eps + δ) :=
  (exists_bundledNegProbOp_weighted_diagFree_approx_size heps heps' hδ Gm).choose_spec

/-- `koNegProbOp` has a zero diagonal — the hypothesis the blow-up needs. -/
lemma koNegProbOp_diagFree (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) (a : Fin (koNegProbOp eps δ heps heps' hδ Gm).n) :
    (koNegProbOp eps δ heps heps' hδ Gm).op.A a a = 0 :=
  (koNegProbOp_spec eps δ heps heps' hδ Gm).1 a

/-- The vertex count of `koNegProbOp`.  The three factors are the outer game's right vertices,
the number of duplicate copies made before the diagonal is deleted, and the long code.  The last
one is exponential in the label alphabet size `Gm.sA`, which is inherent to the Khot–O'Donnell
reduction: it is polynomial only for a constant alphabet. -/
lemma koNegProbOp_size (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) :
    (koNegProbOp eps δ heps heps' hδ Gm).n ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA :=
  (koNegProbOp_spec eps δ heps heps' hδ Gm).2.1

/-- Completeness for `koNegProbOp`: if `Gm` is a unique game with `Yes (1/2)`, some cut has
fraction at least `1/2 + eps/9 - δ`. -/
lemma koNegProbOp_yes (h : Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) :
    ∃ t : Fin (koNegProbOp eps δ heps heps' hδ Gm).n → Bool,
      1 / 2 + eps / 9 - δ ≤ (koNegProbOp eps δ heps heps' hδ Gm).op.cutFraction t :=
  (koNegProbOp_spec eps δ heps heps' hδ Gm).2.2.1 h

/-- Soundness for `koNegProbOp`: if `Gm` is a unique game with `No (koGamma eps / 2)`, every
cut has fraction at most `1/2 + koGoodThreshold eps + δ`. -/
lemma koNegProbOp_no (h : Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2))
    (t : Fin (koNegProbOp eps δ heps heps' hδ Gm).n → Bool) :
    (koNegProbOp eps δ heps heps' hδ Gm).op.cutFraction t
      ≤ 1 / 2 + koGoodThreshold eps + δ :=
  (koNegProbOp_spec eps δ heps heps' hδ Gm).2.2.2 h t

/-! ## The unweighted graph -/

/-- The Khot–O'Donnell graph attached to a weighted unique game.

This is the composite

    Gm  ──koNegProbOp──▸  BundledNegProbOp  ──Blowup.blowupGraph──▸  UniqueGames.DKKMS.BundledGraph

with `eta` the unweighting loss. The second half is an explicit definition
(`UniqueGames.KhotODonnell.Construction.Blowup`); the first half is `Exists.choose`. See the
module docstring for the choices involved. -/
def koGraph (eps δ eta : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (heta : 0 < eta) (Gm : DKKMS.WeightedBundledGame) : DKKMS.BundledGraph :=
  Blowup.blowupGraph (koNegProbOp eps δ heps heps' hδ Gm) eta
    (koNegProbOp_diagFree eps δ heps heps' hδ Gm) heta

variable {eta : ℝ} {heta : 0 < eta}

/-- Completeness of `koGraph`: if `Gm` is a unique game with `Yes (1/2)`, some cut has fraction
at least `1/2 + eps/9 - δ - eta`. -/
theorem koGraph_yes (h : Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) :
    ∃ t : Fin (koGraph eps δ eta heps heps' hδ heta Gm).n → Bool,
      1 / 2 + eps / 9 - δ - eta ≤ (koGraph eps δ eta heps heps' hδ heta Gm).cutFraction t := by
  obtain ⟨s, hs⟩ := koNegProbOp_yes (heps := heps) (heps' := heps') (hδ := hδ) h
  obtain ⟨t, ht⟩ := Blowup.blowupGraph_yes (koNegProbOp eps δ heps heps' hδ Gm) eta
    (koNegProbOp_diagFree eps δ heps heps' hδ Gm) heta s
  refine ⟨t, ?_⟩
  show 1 / 2 + eps / 9 - δ - eta
      ≤ (Blowup.blowupGraph (koNegProbOp eps δ heps heps' hδ Gm) eta
          (koNegProbOp_diagFree eps δ heps heps' hδ Gm) heta).cutFraction t
  linarith

/-- Soundness of `koGraph`: if `Gm` is a unique game with `No (koGamma eps / 2)`, every cut has
fraction at most `1/2 + koGoodThreshold eps + δ + eta`. -/
theorem koGraph_no (h : Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2))
    (t : Fin (koGraph eps δ eta heps heps' hδ heta Gm).n → Bool) :
    (koGraph eps δ eta heps heps' hδ heta Gm).cutFraction t
      ≤ 1 / 2 + koGoodThreshold eps + δ + eta := by
  obtain ⟨s, hs⟩ := Blowup.blowupGraph_no (koNegProbOp eps δ heps heps' hδ Gm) eta
    (koNegProbOp_diagFree eps δ heps heps' hδ Gm) heta t
  have := koNegProbOp_no (heps := heps) (heps' := heps') (hδ := hδ) h s
  show (Blowup.blowupGraph (koNegProbOp eps δ heps heps' hδ Gm) eta
      (koNegProbOp_diagFree eps δ heps heps' hδ Gm) heta).cutFraction t
    ≤ 1 / 2 + koGoodThreshold eps + δ + eta
  linarith

/-- The size of `koGraph`, relative to the size of the weighted instance it blows up.

This specializes `Blowup.exists_bundledGraph_poly`'s bound to `koGraph`.  See
`koGraph_size_of_le` for the form that composes with a bound on the weighted instance. -/
theorem koGraph_size :
    (koGraph eps δ eta heps heps' hδ heta Gm).n
      ≤ (((koNegProbOp eps δ heps heps' hδ Gm).n + 1) * (⌈1 / eta⌉₊ + 1)) ^ 64 :=
  Blowup.blowupGraph_size (koNegProbOp eps δ heps heps' hδ Gm) eta
    (koNegProbOp_diagFree eps δ heps heps' hδ Gm) heta

/-- `koGraph_size`, composed with any bound on the weighted instance.  Monotone in `N`, so a
polynomial bound on `(koNegProbOp …).n` gives a polynomial bound on `(koGraph …).n`. -/
theorem koGraph_size_of_le {N : ℕ} (hN : (koNegProbOp eps δ heps heps' hδ Gm).n ≤ N) :
    (koGraph eps δ eta heps heps' hδ heta Gm).n ≤ ((N + 1) * (⌈1 / eta⌉₊ + 1)) ^ 64 :=
  le_trans koGraph_size
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) 64)

/-- The end-to-end size bound: an explicit polynomial in the source game's data, `⌈1/δ⌉₊`,
`⌈1/eta⌉₊` and `2 ^ Gm.sA`.

`Gm.nB` is the number of right vertices of the weighted unique game, `⌈1/δ⌉₊` the diagonal-removal
budget and `⌈1/eta⌉₊` the unweighting budget.  Only `2 ^ Gm.sA` is not polynomial in the input
size, and that factor is the long code: the Khot–O'Donnell reduction is polynomial exactly when the
label alphabet is constant, which is the regime it is used in. -/
theorem koGraph_size_explicit :
    (koGraph eps δ eta heps heps' hδ heta Gm).n
      ≤ (((Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA + 1) * (⌈1 / eta⌉₊ + 1)) ^ 64 :=
  koGraph_size_of_le (koNegProbOp_size eps δ heps heps' hδ Gm)

end

end UniqueGames.KhotODonnell
