import UniqueGames.RichGames.Completeness
import UniqueGames.RichGames.Double
import UniqueGames.RichGames.LowValueUniqueGame
import UniqueGames.RichGames.Soundness
import UniqueGames.DKKMS.Statements

/-!
# Richification of Unique Games and conjecture implications
-/

namespace UniqueGames.RichGames
open Games

open DKKMS
open scoped BigOperators

noncomputable section

/-- **Richness** (TR19-141 Definition 1.5), on a bundled finite game.

At every left vertex, the constraint map induced by a random incident edge is uniform over all
2-to-1 maps `Σ_L → Σ_R` — equivalently, over all partitions of `Σ_L` into pairs.  Uniformity is
recorded as "any two 2-to-1 maps are realized by equally many incident edges". -/
def IsRichGame (G : BundledGame) : Prop := IsRich G.game

theorem isRichGame_iff (G : BundledGame) :
    IsRichGame G ↔ ∀ u : Fin G.nA, ∀ π₁ π₂ : Fin G.sA → Fin G.sB,
      IsDToOne 2 π₁ → IsDToOne 2 π₂ →
        (G.game.edges.filter fun e => e.1 = u ∧ G.game.constraint e = graphOf π₁).card =
          (G.game.edges.filter fun e => e.1 = u ∧ G.game.constraint e = graphOf π₂).card :=
  Iff.rfl

/-- **TR19-141 Conjecture 1.6, the Rich 2-to-1 Games Conjecture.**

Same shape as `UniqueGames.DKKMS.UniqueGamesConjecture`, with 2-to-1 constraints plus richness.

Recorded as a `Prop`: the implications below use it as a hypothesis, without proving the
conjecture itself. -/
def RichTwoToOneConjecture {S : Type*} (srcYes srcNo : S → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
    GapReduces srcYes srcNo
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ IsRichGame G ∧ G.Yes (1 - δ))
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ IsRichGame G ∧ G.No δ)

/-- **TR19-141 Conjecture 1.7**: the Rich 2-to-1 Games Conjecture *with perfect
completeness*.  This is the variant that could yield hardness results requiring perfect
completeness, which UGC cannot give. -/
def RichTwoToOneConjecturePerfect {S : Type*} (srcYes srcNo : S → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
    GapReduces srcYes srcNo
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ IsRichGame G ∧ G.Yes 1)
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ IsRichGame G ∧ G.No δ)

/-- Perfect completeness is the stronger conjecture: a perfectly satisfiable instance is in
particular `(1 − δ)`-satisfiable. -/
theorem richPerfect_imp_rich {S : Type*} {srcYes srcNo : S → Prop}
    (h : RichTwoToOneConjecturePerfect srcYes srcNo) {δ : ℝ} (hδ : 0 < δ)
    :
    ∃ sA : ℕ,
      GapReduces srcYes srcNo
        (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ IsRichGame G ∧ G.Yes (1 - δ))
        (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ IsRichGame G ∧ G.No δ) := by
  obtain ⟨sA, f, hfy, hfn⟩ := h δ hδ
  refine ⟨sA, f, ?_, hfn⟩
  intro s hs
  obtain ⟨hcard, hd, hrich, hyes⟩ := hfy s hs
  refine ⟨hcard, hd, hrich, ?_⟩
  obtain ⟨c, hc⟩ := hyes
  exact ⟨c, le_trans (by linarith) hc⟩

/-- Reindexing the right-vertex type `R × S_{2k,k}` of the reduced game as a `Fin`. -/
def bRichEquiv (G : BundledGame) :
    Fin G.nB × TwoToOne (Fin (2 * G.sB)) (Fin G.sB)
      ≃ Fin (G.nB * Fintype.card (TwoToOne (Fin (2 * G.sB)) (Fin G.sB))) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv

/-- **Appendix B footnote 3, applied.**  The unique game with both alphabets doubled, so that the
right alphabet has even size and `richify` applies. -/
def bundledEven (G : BundledGame) :
    LabelCover (Fin G.nA) (Fin G.nB) (Fin (2 * G.sA)) (Fin (2 * G.sB)) :=
  reindex (Equiv.refl _) (Equiv.refl _) (finTwoMulEquiv G.sA).symm (finTwoMulEquiv G.sB).symm
    (double G.game)

theorem bundledEven_isUniqueGame {G : BundledGame} (h : G.IsUniqueGame) :
    (bundledEven G).IsUniqueGame :=
  reindex_isDTo1 (double_isUniqueGame h)

/-- The Appendix B reduction applied to the evened-out game. -/
def bundledRich (G : BundledGame) :
    LabelCover (Fin G.nA) (Fin G.nB × TwoToOne (Fin (2 * G.sB)) (Fin G.sB))
      (Fin (2 * G.sA)) (Fin G.sB) :=
  richify (LC := Fin G.sB) (bundledEven G)

/-- **The Appendix B reduction, as a `BundledGame`**: `bundledRich G` with its right vertex set
reindexed by `bRichEquiv`. -/
def bundledRichify (G : BundledGame) : BundledGame where
  nA := G.nA
  nB := G.nB * Fintype.card (TwoToOne (Fin (2 * G.sB)) (Fin G.sB))
  sA := 2 * G.sA
  sB := G.sB
  game := reindex (Equiv.refl _) (bRichEquiv G) (Equiv.refl _) (Equiv.refl _) (bundledRich G)

@[simp]
theorem bundledRichify_game (G : BundledGame) :
    (bundledRichify G).game
      = reindex (Equiv.refl _) (bRichEquiv G) (Equiv.refl _) (Equiv.refl _) (bundledRich G) :=
  rfl

@[simp]
theorem bundledRichify_sA (G : BundledGame) : (bundledRichify G).sA = 2 * G.sA := rfl

/-- The reduced game is a 2-to-1 game. -/
theorem bundledRichify_isDTo1 {G : BundledGame} (h : G.IsUniqueGame) :
    (bundledRichify G).IsDTo1 2 :=
  reindex_isDTo1 (richify_isDTo1 (bundledEven G) (bundledEven_isUniqueGame h))

/-- The reduced game is rich (TR19-141 Definition 1.5). -/
theorem bundledRichify_isRich {G : BundledGame} (h : G.IsUniqueGame) :
    IsRichGame (bundledRichify G) :=
  reindex_isRich (richify_isRich (bundledEven G) (bundledEven_isUniqueGame h))

/-- **Completeness of the reduction**: every assignment lifts without losing value. -/
theorem bundledRichify_completeness (G : BundledGame) (c : LabelCover.Assignment G.game) :
    ∃ c' : LabelCover.Assignment (bundledRichify G).game,
      G.game.value c ≤ (bundledRichify G).game.value c' := by
  classical
  refine ⟨reindexAssignment
    (richAssignment (bundledEven G) (reindexAssignment (doubleAssignment c))), ?_⟩
  have h1 : (bundledRichify G).game.value
        (reindexAssignment (richAssignment (bundledEven G)
          (reindexAssignment (doubleAssignment c))))
      = (richify (LC := Fin G.sB) (bundledEven G)).value
          (richAssignment (bundledEven G) (reindexAssignment (doubleAssignment c))) :=
    reindex_value _
  have h2 : (bundledEven G).value (reindexAssignment (doubleAssignment c))
      ≤ (richify (LC := Fin G.sB) (bundledEven G)).value
          (richAssignment (bundledEven G) (reindexAssignment (doubleAssignment c))) :=
    richify_completeness (bundledEven G) (reindexAssignment (doubleAssignment c))
  have h3 : (bundledEven G).value (reindexAssignment (doubleAssignment c))
      = (double G.game).value (doubleAssignment c) := reindex_value _
  have h4 : (double G.game).value (doubleAssignment c) = G.game.value c := double_value c
  rw [h1]
  linarith

/-- **Soundness of the reduction**: every assignment of the reduced game decodes to an assignment
of `G` with at most a factor 2 loss. -/
theorem bundledRichify_soundness {G : BundledGame} (h : G.IsUniqueGame)
    (c' : LabelCover.Assignment (bundledRichify G).game) :
    ∃ c : LabelCover.Assignment G.game,
      (bundledRichify G).game.value c' ≤ 2 * G.game.value c := by
  classical
  have h1 : (bundledRichify G).game.value c'
      = (richify (LC := Fin G.sB) (bundledEven G)).value (reindexAssignmentSymm c') :=
    reindex_value_symm _
  obtain ⟨cE, hcE⟩ :=
    richify_soundness (bundledEven_isUniqueGame h) (reindexAssignmentSymm c')
  have h3 : (bundledEven G).value cE
      = (double G.game).value (reindexAssignmentSymm cE) := reindex_value_symm _
  have h4 := double_value_symm (G := G.game) (reindexAssignmentSymm cE)
  refine ⟨doubleAssignmentSymm (reindexAssignmentSymm cE), ?_⟩
  rw [h1]
  linarith

/-- **The Appendix B reduction, as a `BundledGame`.**

Given a Unique Game, there is a Rich 2-to-1 Game on the left alphabet of twice the size, whose
optimum lies between the optimum of the unique game and twice it.

The statement is pointwise (assignments to assignments), which pins the optimum of the produced
game to `[opt G, 2 · opt G]`. -/
theorem exists_bundledRichify (G : BundledGame) (h : G.IsUniqueGame) :
    ∃ G' : BundledGame, G'.sA = 2 * G.sA ∧ G'.IsDTo1 2 ∧ IsRichGame G' ∧
      (∀ c : LabelCover.Assignment G.game, ∃ c' : LabelCover.Assignment G'.game,
        G.game.value c ≤ G'.game.value c') ∧
      (∀ c' : LabelCover.Assignment G'.game, ∃ c : LabelCover.Assignment G.game,
        G'.game.value c' ≤ 2 * G.game.value c) :=
  ⟨bundledRichify G, rfl, bundledRichify_isDTo1 h, bundledRichify_isRich h,
    bundledRichify_completeness G, fun c' => bundledRichify_soundness h c'⟩

/-- Completeness, in `Yes` form. -/
theorem bundledRichify_yes {G : BundledGame} (_h : G.IsUniqueGame) {t : ℝ} (ht : G.Yes t) :
    (bundledRichify G).Yes t := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨c', hc'⟩ := bundledRichify_completeness G c
  exact ⟨c', le_trans hc hc'⟩

/-- Soundness, in `No` form. -/
theorem bundledRichify_no {G : BundledGame} (h : G.IsUniqueGame) {t : ℝ} (ht : G.No t) :
    (bundledRichify G).No (2 * t) := by
  intro c'
  obtain ⟨c, hc⟩ := bundledRichify_soundness h c'
  exact le_trans hc (by linarith [ht c])

/-- **TR19-141 Theorem 1.8, converse direction** (the easy one).

The Unique Games Conjecture implies the Rich 2-to-1 Games Conjecture, via the Appendix B
construction.  Applying UGC at `δ/2` costs the factor 2 that Appendix B's soundness analysis
loses. -/
theorem richTwoToOne_of_ugc {S : Type*} {srcYes srcNo : S → Prop}
    (h : UniqueGamesConjecture srcYes srcNo) : RichTwoToOneConjecture srcYes srcNo := by
  intro δ hδ
  obtain ⟨sA, f, hy, hn⟩ := h (δ / 2) (by linarith)
  refine ⟨2 * sA, fun s => bundledRichify (f s), ?_, ?_⟩
  · intro s hs
    obtain ⟨hcard, huniq, hyes⟩ := hy s hs
    refine ⟨by rw [bundledRichify_sA, hcard], bundledRichify_isDTo1 huniq,
      bundledRichify_isRich huniq, ?_⟩
    obtain ⟨c, hc⟩ := bundledRichify_yes huniq hyes
    exact ⟨c, by linarith⟩
  · intro s hs
    obtain ⟨hcard, huniq, hno⟩ := hn s hs
    refine ⟨by rw [bundledRichify_sA, hcard], bundledRichify_isDTo1 huniq,
      bundledRichify_isRich huniq, ?_⟩
    intro c
    have := bundledRichify_no huniq hno c
    linarith

/-- One vertex on each side, one edge, alphabet of size one: every assignment satisfies it. -/
def trivialYesLC : LabelCover (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  edges := {(0, 0)}
  constraint := fun _ => {(0, 0)}
  edges_nonempty := ⟨(0, 0), by simp⟩

/-- `trivialYesLC` as a `BundledGame`. -/
def trivialYesGame : BundledGame := ⟨1, 1, 1, 1, trivialYesLC⟩

theorem trivialYesLC_isUniqueGame : trivialYesLC.IsUniqueGame := by
  intro e _he
  refine ⟨id, ?_, ?_⟩
  · intro a b
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha
    subst hb
    simp [trivialYesLC]
  · intro b
    have hfil : (Finset.univ.filter fun a : Fin 1 => id a = b) = Finset.univ :=
      Finset.filter_true_of_mem fun a _ => Subsingleton.elim _ _
    rw [hfil]
    simp

theorem trivialYesGame_isUniqueGame : trivialYesGame.IsUniqueGame := trivialYesLC_isUniqueGame

theorem trivialYesLC_value (c : LabelCover.Assignment trivialYesLC) :
    trivialYesLC.value c = 1 := by
  have hsat : ∀ e ∈ trivialYesLC.edges, trivialYesLC.satisfies c e := by
    intro e _he
    have h1 : c.labelA e.1 = 0 := Subsingleton.elim _ _
    have h2 : c.labelB e.2 = 0 := Subsingleton.elim _ _
    show (c.labelA e.1, c.labelB e.2) ∈ ({((0 : Fin 1), (0 : Fin 1))} : Finset (Fin 1 × Fin 1))
    rw [h1, h2]
    simp
  rw [LabelCover.value, LabelCover.numSatisfied, Finset.filter_true_of_mem hsat]
  show (({((0 : Fin 1), (0 : Fin 1))} : Finset (Fin 1 × Fin 1)).card : ℝ)
      / (({((0 : Fin 1), (0 : Fin 1))} : Finset (Fin 1 × Fin 1)).card : ℝ) = 1
  simp

end

end UniqueGames.RichGames
