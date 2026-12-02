import Hardness.Feige.BaseGame.LabelCoverSeam
import Games.LabelCover.Transport

/-!
# Feige's §2.2 game in the orientation of Theorem A.2

Theorem A.2 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect Completeness") takes as
input a projection label cover whose left side carries the larger alphabet. The clause–variable
label cover `Hardness.Feige.feigeLabelCover` of Feige's §2.2 (U. Feige, *A threshold of ln n for
approximating set cover*) is stated in the orientation that `Games.ProjectionGame` imposes:
variables first (alphabet `Bool`, degree `5`), clauses second (alphabet `Fin 7`, degree `3`),
with the projection running from the second alphabet to the first. Theorem A.2, together with
`Hardness.FourToOne.TheoremA2Slice.IsBaseGameShape` and `Hardness.FourToOne.IsProjectionConstraint`,
puts the clauses first.

`Games.LabelCover.transpose` swaps the two sides, and `Games.LabelCover.congr` relabels vertices
and alphabets by `Fin`s so the result is a `UniqueGames.DKKMS.BundledGame` (a label cover over
`Fin nA`, `Fin nB` with alphabets `Fin sA`, `Fin sB`). Both operations preserve the value
exactly, so the constant of Proposition 2.2.1 is unchanged.

## Main definitions and results

* `feigeTransposed`: the transposed base instance, `LabelCover (Fin numClauses) Var (Fin 7) Bool`,
  `(3, 5)`-biregular, with projection constraints from the clause alphabet to the variable
  alphabet, and value `1 - ε/3` where `ε = unsatFrac φ`;
* `feige_repeated_profile_transposed`: the `u`-fold repetition in the same orientation,
  `(3^u, 5^u)`-biregular over alphabets of sizes `7^u` and `2^u`;
* `feigeBundled`: the `Fin`-indexed `UniqueGames.DKKMS.BundledGame`, with
  `feigeBundled_isBaseGameShape`, `feigeBundled_yes` and `feigeBundled_no`.

The last group gives, for a single 3CNF-5 formula, the base-game shape and the two sides of the
gap required by `Hardness.FourToOne.TheoremA2Slice.gapMax3Sat5_npHard`. The polynomial-time map
from 3SAT instances, with the game written out as bits, is
`Hardness.FourToOne.AppendixA.gapBaseGame_npHard`, which composes
`Hardness.Feige.gapLabelCover_hard` with the base-game encoder.
-/

namespace Hardness.Feige

open Games HastadKhot

noncomputable section

/-! ## Biregularity under relabelling

The two relabelling lemmas used below,
`Hardness.FourToOne.TheoremA2Slice.isBiregularOn_image_swap` (swapping the sides swaps the
degrees) and `Hardness.FourToOne.TheoremA2Slice.isBiregularOn_image_equivProd` (relabelling each
side by a bijection keeps them), are stated next to `IsBiregularOn`. -/

variable {Var : Type*} [Fintype Var] [DecidableEq Var]

/-! ## The transposed base instance -/

/-- Feige's §2.2 label cover in Theorem A.2's orientation: clauses first (alphabet `Fin 7`,
degree `3`), variables second (alphabet `Bool`, degree `5`), projections running `Fin 7 → Bool`. -/
def feigeTransposed (φ : CNF3 Var) [NeZero φ.numClauses] :
    LabelCover (Fin φ.numClauses) Var (Fin 7) Bool :=
  (feigeLabelCover φ).transpose

theorem feigeTransposed_edges (φ : CNF3 Var) [NeZero φ.numClauses] :
    (feigeTransposed φ).edges = (incidence φ).image Prod.swap := rfl

/-- For a 3CNF-5 formula the transposed edge set is `(3, 5)`-biregular: every clause has `3`
variables and every variable occurs in `5` clauses. -/
theorem feigeTransposed_biregular (φ : CNF3 Var) [NeZero φ.numClauses] (h5 : IsThreeCNF5 φ) :
    FourToOne.TheoremA2Slice.IsBiregularOn (feigeTransposed φ).edges 3 5 :=
  FourToOne.TheoremA2Slice.isBiregularOn_image_swap (isBiregularOn_incidence φ h5)

/-- Every constraint of `feigeTransposed φ` is a projection constraint in the direction of
Definition 1.1 of TR26-179, `Σ_L → Σ_R`: the seven-letter clause label determines the one-bit
variable label. `feigeLabelCover` has the projection in the other direction. -/
theorem feigeTransposed_isProjection (φ : CNF3 Var) [NeZero φ.numClauses] :
    ∀ e ∈ (feigeTransposed φ).edges,
      FourToOne.IsProjectionConstraint ((feigeTransposed φ).constraint e) := by
  intro e he
  obtain ⟨f, hf⟩ := feigeLabelCover_isProjection φ e.swap
    (by rwa [← LabelCover.mem_edges_transpose])
  refine ⟨f, fun a b => ?_⟩
  have h := LabelCover.isProjection_transpose (G := feigeLabelCover φ) (f := f) (e := e.swap) hf a b
  rwa [Prod.swap_swap] at h

/-- Proposition 2.2.1 for the transposed instance: its value is `1 - unsatFrac φ / 3`. -/
theorem val_feigeTransposed (φ : CNF3 Var) [NeZero φ.numClauses] :
    FourToOne.val (feigeTransposed φ) = 1 - unsatFrac φ / 3 := by
  show (feigeLabelCover φ).transpose.optValue = _
  rw [LabelCover.optValue_transpose]
  exact val_feigeLabelCover φ

/-! ## The repeated profile, in Theorem A.2's spelling -/

/-- The label cover of the `u`-fold parallel repetition of `sevenGame φ`, on the edge set
`repeatEdges (incidence φ) u`, transposed so that clause tuples come first. -/
def feigeRepeatedTransposed (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ) :
    LabelCover (Fin u → Fin φ.numClauses) (Fin u → Var) (Fin u → Fin 7) (Fin u → Bool) :=
  (FourToOne.toLabelCoverInstance ((sevenGame φ).parallelRepeat u)
    (FourToOne.TheoremA2Slice.repeatEdges (incidence φ) u)
    (FourToOne.TheoremA2Slice.repeatEdges_nonempty (incidence_nonempty φ) u)).transpose

/-- Theorem A.2's input profile, in Theorem A.2's orientation, for Feige's game. For a 3CNF-5
formula `φ` and every `u` there is `α > 0` such that the transposed `u`-fold repetition is a
`(3^u, 5^u)`-biregular projection label cover over alphabets of sizes `7^u` and `2^u`, its value
is `1` when `φ` is satisfiable, and when `ε = unsatFrac φ > 0` its value is at most
`(1 - ε/6) ^ ⌊α · (ε/3) · u⌋`.

`feige_repeated_profile` is the same statement in the orientation of `ProjectionGame`
(`(5^u, 3^u)`, alphabets `2^u` and `7^u`). -/
theorem feige_repeated_profile_transposed (φ : CNF3 Var) [NeZero φ.numClauses]
    (h5 : IsThreeCNF5 φ) (u : ℕ) :
    ∃ α : ℝ, 0 < α ∧
      FourToOne.TheoremA2Slice.IsBiregularOn (feigeRepeatedTransposed φ u).edges (3 ^ u) (5 ^ u) ∧
      Fintype.card (Fin u → Fin 7) = 7 ^ u ∧
      Fintype.card (Fin u → Bool) = 2 ^ u ∧
      (∀ e ∈ (feigeRepeatedTransposed φ u).edges,
        FourToOne.IsProjectionConstraint ((feigeRepeatedTransposed φ u).constraint e)) ∧
      ((∃ τ, φ.SatBy τ) → FourToOne.val (feigeRepeatedTransposed φ u) = 1) ∧
      (0 < unsatFrac φ →
        FourToOne.val (feigeRepeatedTransposed φ u)
          ≤ (1 - unsatFrac φ / 6) ^ ⌊α * (unsatFrac φ / 3) * (u : ℝ)⌋₊) := by
  obtain ⟨α, hα, h1, h2, h3, h4, h5', h6, h7⟩ := feige_repeated_profile φ h5 u
  have hval : FourToOne.val (feigeRepeatedTransposed φ u)
      = ((sevenGame φ).parallelRepeat u).value := by
    rw [feigeRepeatedTransposed]
    show (FourToOne.toLabelCoverInstance _ _ _).transpose.optValue = _
    rw [LabelCover.optValue_transpose]
    exact (FourToOne.projectionGame_value_eq_val _ _ _ h2).symm
  refine ⟨α, hα, FourToOne.TheoremA2Slice.isBiregularOn_image_swap h3, h5', h4, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf⟩ := FourToOne.toLabelCoverInstance_isProjectionGame
      ((sevenGame φ).parallelRepeat u) (FourToOne.TheoremA2Slice.repeatEdges (incidence φ) u)
      (FourToOne.TheoremA2Slice.repeatEdges_nonempty (incidence_nonempty φ) u) e.swap
      (by rwa [← LabelCover.mem_edges_transpose])
    refine ⟨f, fun a b => ?_⟩
    have hm := LabelCover.isProjection_transpose
      (G := FourToOne.toLabelCoverInstance ((sevenGame φ).parallelRepeat u)
        (FourToOne.TheoremA2Slice.repeatEdges (incidence φ) u)
        (FourToOne.TheoremA2Slice.repeatEdges_nonempty (incidence_nonempty φ) u))
      (f := f) (e := e.swap) hf a b
    rwa [Prod.swap_swap] at hm
  · intro hsat; rw [hval]; exact h6 hsat
  · intro hpos; rw [hval]; exact h7 hpos

/-! ## The `Fin`-indexed bundled game -/

/-- `Bool` as a two-letter alphabet. -/
def boolEquivFin2 : Bool ≃ Fin 2 := finTwoEquiv.symm

/-- Feige's base game as a `UniqueGames.DKKMS.BundledGame`: `numClauses` clause vertices and
`|Var|` variable vertices (numbered by `numbering`), alphabets `Fin 7` and `Fin 2`. -/
def feigeBundled (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses] : UniqueGames.DKKMS.BundledGame where
  nA := φ.numClauses
  nB := Fintype.card Var
  sA := 7
  sB := 2
  game := (feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses)) numbering
    (Equiv.refl (Fin 7)) boolEquivFin2

theorem feigeBundled_game (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses] :
    (feigeBundled φ numbering).game = (feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses))
      numbering (Equiv.refl (Fin 7)) boolEquivFin2 := rfl

/-- Edge `(k, v)` of the bundled game is present exactly when variable `numbering.symm v` occurs
in clause `k`. -/
theorem feigeBundled_edge_cell (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var))
    [NeZero φ.numClauses] (k : Fin φ.numClauses) (v : Fin (Fintype.card Var)) :
    (k, v) ∈ (feigeBundled φ numbering).game.edges ↔
      ∃ i : Fin 3, (φ.clause k).var i = numbering.symm v := by
  change (k, v) ∈ ((feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses)) numbering
    (Equiv.refl (Fin 7)) boolEquivFin2).edges ↔ _
  rw [LabelCover.mem_edges_congr]
  change (k, numbering.symm v) ∈ (incidence φ).image Prod.swap ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, j⟩, hinc, heq⟩
    have hx : x = numbering.symm v := congrArg Prod.snd heq
    have hj : j = k := congrArg Prod.fst heq
    subst x; subst j
    exact mem_incidence.mp hinc
  · intro h
    exact ⟨(numbering.symm v, k), mem_incidence.mpr h, rfl⟩

omit [Fintype Var] in
/-- `C.posOf x` as an explicit three-way test on the positions of `C`; it is `0` when `x` does
not occur in `C`. -/
theorem posOf_eq_positionTest (C : Clause3 Var) (x : Var) :
    C.posOf x = if C.var 0 = x then 0 else if C.var 1 = x then 1 else
      if C.var 2 = x then 2 else 0 := by
  by_cases h0 : C.var 0 = x
  · rw [← h0, Clause3.posOf_var]
    simp
  by_cases h1 : C.var 1 = x
  · rw [← h1, Clause3.posOf_var]
    simp [h0, h1]
  by_cases h2 : C.var 2 = x
  · rw [← h2, Clause3.posOf_var]
    simp [h0, h1, h2]
  have hnone : ¬ ∃ i, C.var i = x := by
    rintro ⟨i, hi⟩
    fin_cases i <;> contradiction
  simp [Clause3.posOf, hnone, h0, h1, h2]

/-- The constraint of the bundled game at any pair `(k, v)`, edge or not: `(alpha, beta)` is
accepted exactly when `beta` is the bit that `sevenAnswer` assigns to the position of
`numbering.symm v` in clause `k`, found by the three-position test (`0` if the variable does not
occur). -/
theorem feigeBundled_constraint_cell (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var))
    [NeZero φ.numClauses] (k : Fin φ.numClauses) (v : Fin (Fintype.card Var))
    (alpha : Fin 7) (beta : Fin 2) :
    (alpha, beta) ∈ (feigeBundled φ numbering).game.constraint (k, v) ↔
      beta = boolEquivFin2 (sevenAnswer (φ.clause k) alpha
        (if (φ.clause k).var 0 = numbering.symm v then 0 else
          if (φ.clause k).var 1 = numbering.symm v then 1 else
            if (φ.clause k).var 2 = numbering.symm v then 2 else 0)) := by
  have hcell := LabelCover.mem_constraint_congr (feigeTransposed φ)
    (Equiv.refl (Fin φ.numClauses)) numbering (Equiv.refl (Fin 7)) boolEquivFin2
    (k, numbering.symm v) alpha beta
  simp only [Equiv.refl_apply, Equiv.apply_symm_apply] at hcell
  change (alpha, beta) ∈ ((feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses)) numbering
    (Equiv.refl (Fin 7)) boolEquivFin2).constraint (k, v) ↔ _
  rw [hcell]
  change (alpha, boolEquivFin2.symm beta) ∈
    (feigeLabelCover φ).transpose.constraint (numbering.symm v, k).swap ↔ _
  rw [LabelCover.mem_constraint_transpose]
  change (boolEquivFin2.symm beta, alpha) ∈
    (Finset.univ.filter fun p : Bool × Fin 7 =>
      p.1 = sevenAnswer (φ.clause k) p.2 ((φ.clause k).posOf (numbering.symm v))) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [posOf_eq_positionTest]
  constructor
  · intro h
    rw [← h, Equiv.apply_symm_apply]
  · intro h
    rw [h, Equiv.symm_apply_apply]

/-- The bit of the encoded edge table at index `(k, v)` records whether variable
`numbering.symm v` occurs in clause `k`. -/
theorem feigeBundled_edgeBits_getD (φ : CNF3 Var)
    (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses]
    (k : Fin φ.numClauses) (v : Fin (Fintype.card Var)) :
    (feigeBundled φ numbering).edgeBits.getD (finProdFinEquiv (k, v)) false =
      decide (∃ i : Fin 3, (φ.clause k).var i = numbering.symm v) := by
  let game := (feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses)) numbering
    (Equiv.refl (Fin 7)) boolEquivFin2
  change UniqueGames.DKKMS.bitAt (List.ofFn fun i : Fin (φ.numClauses * Fintype.card Var) =>
    decide (finProdFinEquiv.symm i ∈ game.edges)) (finProdFinEquiv (k, v)) = _
  rw [UniqueGames.DKKMS.bitAt_ofFn]
  simp only [Equiv.symm_apply_apply]
  have hcell : (k, v) ∈ game.edges ↔ ∃ i : Fin 3, (φ.clause k).var i = numbering.symm v :=
    feigeBundled_edge_cell φ numbering k v
  simp only [hcell]

/-- The bit of the encoded constraint table at index `((k, v), (alpha, beta))`, for every pair
`(k, v)` whether or not it is an edge, is the acceptance test of `feigeBundled_constraint_cell`. -/
theorem feigeBundled_constraintBits_getD (φ : CNF3 Var)
    (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses]
    (k : Fin φ.numClauses) (v : Fin (Fintype.card Var)) (alpha : Fin 7) (beta : Fin 2) :
    (feigeBundled φ numbering).constraintBits.getD
      (finProdFinEquiv (finProdFinEquiv (k, v), finProdFinEquiv (alpha, beta))) false =
      decide (beta = boolEquivFin2 (sevenAnswer (φ.clause k) alpha
        (if (φ.clause k).var 0 = numbering.symm v then 0 else
          if (φ.clause k).var 1 = numbering.symm v then 1 else
            if (φ.clause k).var 2 = numbering.symm v then 2 else 0))) := by
  let game := (feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses)) numbering
    (Equiv.refl (Fin 7)) boolEquivFin2
  change UniqueGames.DKKMS.bitAt (List.ofFn fun i : Fin (φ.numClauses * Fintype.card Var * (7 * 2)) =>
    decide (finProdFinEquiv.symm (finProdFinEquiv.symm i).2 ∈
      game.constraint (finProdFinEquiv.symm (finProdFinEquiv.symm i).1)))
    (finProdFinEquiv (finProdFinEquiv (k, v), finProdFinEquiv (alpha, beta))) = _
  rw [UniqueGames.DKKMS.bitAt_ofFn]
  simp only [Equiv.symm_apply_apply]
  have hcell : (alpha, beta) ∈ game.constraint (k, v) ↔
      beta = boolEquivFin2 (sevenAnswer (φ.clause k) alpha
        (if (φ.clause k).var 0 = numbering.symm v then 0 else
          if (φ.clause k).var 1 = numbering.symm v then 1 else
            if (φ.clause k).var 2 = numbering.symm v then 2 else 0)) :=
    feigeBundled_constraint_cell φ numbering k v alpha beta
  simp only [hcell]

/-- Proposition 2.2.1 for the bundled game: its value is `1 - unsatFrac φ / 3`. -/
theorem val_feigeBundled (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses] :
    (feigeBundled φ numbering).game.optValue = 1 - unsatFrac φ / 3 := by
  show ((feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses)) numbering
      (Equiv.refl (Fin 7)) boolEquivFin2).optValue = _
  rw [LabelCover.optValue_congr]
  exact val_feigeTransposed φ

/-- For a 3CNF-5 formula the bundled game has Theorem A.2's base shape (`IsBaseGameShape`):
alphabets of sizes `7` and `2`, projection constraints `Fin 7 → Fin 2`, and a `(3, 5)`-biregular
edge set. -/
theorem feigeBundled_isBaseGameShape (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses] (h5 : IsThreeCNF5 φ) :
    FourToOne.TheoremA2Slice.IsBaseGameShape (feigeBundled φ numbering) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro e he
    have he' : e ∈ ((feigeTransposed φ).congr (Equiv.refl (Fin φ.numClauses))
        numbering (Equiv.refl (Fin 7)) boolEquivFin2).edges := he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he'
    obtain ⟨f, hf⟩ := feigeTransposed_isProjection φ e₀ he₀
    refine ⟨fun a => boolEquivFin2 (f a), fun a b => ?_⟩
    exact LabelCover.isProjection_congr (G := feigeTransposed φ)
      (Equiv.refl (Fin φ.numClauses)) numbering (Equiv.refl (Fin 7)) boolEquivFin2
      hf a b
  · show FourToOne.TheoremA2Slice.IsBiregularOn
      ((feigeTransposed φ).edges.image fun e => ((Equiv.refl (Fin φ.numClauses)) e.1,
        numbering e.2)) 3 5
    exact FourToOne.TheoremA2Slice.isBiregularOn_image_equivProd _ _
      (feigeTransposed_biregular φ h5)

/-- Completeness: if `φ` is satisfiable, the bundled game has value `1`. -/
theorem feigeBundled_yes (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses] {τ : Var → Bool}
    (hτ : φ.SatBy τ) : UniqueGames.DKKMS.BundledGame.Yes (feigeBundled φ numbering) 1 := by
  obtain ⟨c, hc⟩ := feigeLabelCover_yes φ hτ
  refine ⟨LabelCover.Assignment.congr _ _ _ _ (LabelCover.Assignment.transpose c), ?_⟩
  refine le_of_le_of_eq hc ?_
  exact ((LabelCover.value_congr ((feigeLabelCover φ).transpose)
    (Equiv.refl (Fin φ.numClauses)) numbering (Equiv.refl (Fin 7)) boolEquivFin2
    (LabelCover.Assignment.transpose c)).trans
    (LabelCover.value_transpose (feigeLabelCover φ) c)).symm

/-- Soundness: no labelling of the bundled game satisfies more than a `1 - unsatFrac φ / 3`
fraction of the constraints. -/
theorem feigeBundled_no (φ : CNF3 Var) (numbering : Var ≃ Fin (Fintype.card Var)) [NeZero φ.numClauses] :
    UniqueGames.DKKMS.BundledGame.No (feigeBundled φ numbering) (1 - unsatFrac φ / 3) := by
  intro c
  rw [← val_feigeBundled φ numbering]
  exact LabelCover.value_le_optValue _ c

/-! ### Examples: the transpose on explicit formulas -/

theorem threeCNF5Example_val_transposed :
    FourToOne.val (feigeTransposed threeCNF5Example) = 1 := by
  rw [val_feigeTransposed,
    unsatFrac_eq_zero_of_satisfiable threeCNF5Example threeCNF5Example_satBy]
  norm_num

/-- The transposed instance of `gapExample` has value `23/24`, the same as before the swap. -/
theorem gapExample_val_transposed :
    FourToOne.val (feigeTransposed gapExample) = 23 / 24 := by
  rw [val_feigeTransposed, gapExample_unsatFrac]
  norm_num

/-- The bundled, `Fin`-indexed instance of `gapExample` also has value `23/24`. -/
theorem gapExample_val_bundled : (feigeBundled gapExample (finCongr (Fintype.card_fin 3).symm)).game.optValue = 23 / 24 := by
  rw [val_feigeBundled, gapExample_unsatFrac]
  norm_num

/-- The transposed edge set of the 3CNF-5 example is `(3, 5)`-biregular, checked by `decide`;
this is an independent check of `feigeTransposed_biregular` on this formula. -/
theorem threeCNF5Example_biregular_transposed_decide :
    FourToOne.TheoremA2Slice.IsBiregularOn (feigeTransposed threeCNF5Example).edges 3 5 := by
  constructor <;> decide

theorem threeCNF5Example_biregular_transposed :
    FourToOne.TheoremA2Slice.IsBiregularOn (feigeTransposed threeCNF5Example).edges 3 5 :=
  feigeTransposed_biregular threeCNF5Example threeCNF5Example_isThreeCNF5

/-- The bundled game of the 3CNF-5 example satisfies `IsBaseGameShape`. -/
theorem threeCNF5Example_isBaseGameShape :
    FourToOne.TheoremA2Slice.IsBaseGameShape (feigeBundled threeCNF5Example (finCongr (Fintype.card_fin 3).symm)) :=
  feigeBundled_isBaseGameShape threeCNF5Example (finCongr (Fintype.card_fin 3).symm) threeCNF5Example_isThreeCNF5

/-- The bundled game of the 3CNF-5 example is a YES instance at value `1`. -/
theorem threeCNF5Example_yes : UniqueGames.DKKMS.BundledGame.Yes (feigeBundled threeCNF5Example (finCongr (Fintype.card_fin 3).symm)) 1 :=
  feigeBundled_yes threeCNF5Example (finCongr (Fintype.card_fin 3).symm) threeCNF5Example_satBy

/-- The gap example's bundled game is a NO instance at `1 - 1/24`. -/
theorem gapExample_no : UniqueGames.DKKMS.BundledGame.No (feigeBundled gapExample (finCongr (Fintype.card_fin 3).symm)) (23 / 24) := by
  have h := feigeBundled_no gapExample (finCongr (Fintype.card_fin 3).symm)
  rwa [gapExample_unsatFrac, show (1 : ℝ) - (1 / 8) / 3 = 23 / 24 by norm_num] at h

end

end Hardness.Feige
