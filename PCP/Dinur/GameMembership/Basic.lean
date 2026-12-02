import PCP.Dinur.GameMembership.EdgeSemantics
import PCP.Dinur.GameMembership.WitnessScan
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.Promise.Basic

/-!
# Polynomial-time verification of encoded games of value one

The language `gameEncodedYesLanguage` of encodings of bundled label-cover games
(`UniqueGames.DKKMS.BundledGame`) of value one is in NP (`gameEncodedYesLanguage_mem_frontierNP`). A
certificate is a one-hot encoding of a labeling, checked in polynomial time against the
encoding and every edge constraint.
-/

namespace PCP.Dinur
section

open UniqueGames.DKKMS
/-- The verifier language: pairs `wirePair w y` where `w` is a canonical bundled-game encoding
(`gameCanonicalLanguage`), `y` is well-formed as a one-hot labeling
(`gameWitnessOneHotLanguage`), and the labeling satisfies every edge constraint
(`gameFlatEdgeScanLanguage`). `gameSatisfyingWitnessLanguage_pair_iff` characterizes it. -/
noncomputable def gameSatisfyingWitnessLanguage : Set (List Bool) :=
  ((wirePairPrefix ⁻¹' gameCanonicalLanguage) ∩ gameWitnessOneHotLanguage) ∩
    gameFlatEdgeScanLanguage

theorem bundledGame_label_sizes_pos (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) : 0 < G.sA ∧ 0 < G.sB := by
  obtain ⟨e, _⟩ := G.game.edges_nonempty
  have hA := (c.labelA e.1).isLt
  have hB := (c.labelB e.2).isLt
  omega

theorem gameSatisfyingWitnessLanguage_pair_iff (w y : List Bool) :
    wirePair w y ∈ gameSatisfyingWitnessLanguage ↔
      ∃ G : UniqueGames.DKKMS.BundledGame,
        G.encode = w ∧ ∃ c : Games.LabelCover.Assignment G.game,
          bundledGameWitness G c = y ∧
            ∀ e ∈ G.game.edges, G.game.satisfies c e := by
  simp only [gameSatisfyingWitnessLanguage, Set.mem_inter_iff,
    Set.mem_preimage, wirePairPrefix_wirePair]
  constructor
  · rintro ⟨⟨hcanon, hhot⟩, hedge⟩
    obtain ⟨G, rfl⟩ := (gameCanonicalLanguage_iff_image w).mp hcanon
    obtain ⟨c, hc⟩ := (validBundledGameWitness_iff G y).mp
      ((gameWitnessOneHotLanguage_pair_iff G y).mp hhot)
    have hpos := bundledGame_label_sizes_pos G c
    have hedges := (gameFlatEdgeScanLanguage_pair_iff G y hpos.1 hpos.2).mp hedge
    rw [← hc] at hedges
    have hsat := (gameEdgeWitnessAccepted_iff_satisfies G c).mp hedges
    exact ⟨G, rfl, c, hc, hsat⟩
  · rintro ⟨G, rfl, c, hc, hsat⟩
    subst y
    have hpos := bundledGame_label_sizes_pos G c
    refine ⟨⟨(gameCanonicalLanguage_iff_image G.encode).mpr ⟨G, rfl⟩, ?_⟩, ?_⟩
    · apply (gameWitnessOneHotLanguage_pair_iff G _).mpr
      exact (validBundledGameWitness_iff G _).mpr ⟨c, rfl⟩
    · apply (gameFlatEdgeScanLanguage_pair_iff G _ hpos.1 hpos.2).mpr
      exact (gameEdgeWitnessAccepted_iff_satisfies G c).mpr hsat

theorem gameSatisfyingWitness_length_le (w y : List Bool)
    (h : wirePair w y ∈ gameSatisfyingWitnessLanguage) :
    y.length ≤ 2 * w.length ^ 2 := by
  obtain ⟨G, hG, c, hc, _⟩ :=
    (gameSatisfyingWitnessLanguage_pair_iff w y).mp h
  rw [← hc, ← hG]
  exact bundledGameWitness_length_le G c

open UniqueGames.DKKMS in
/-- Verify a bundled-game encoding and its one-hot labeling certificate. -/
def gameSatisfyingWitnessCheck (z : List Bool) : Bool :=
  gameCanonicalCheck (wirePairPrefix z) && gameWitnessOneHotCheck z && gameFlatEdgeCheck z

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameSatisfyingWitnessCheck_computableInPolyTime :
    ComputableInPolyTime gameSatisfyingWitnessCheck encBits encBool :=
  bool_and' (bool_and' (gameCanonicalCheck_computableInPolyTime.comp
    wirePairPrefix_computableInPolyTime) gameWitnessOneHotCheck_computableInPolyTime)
    gameFlatEdgeCheck_computableInPolyTime

open UniqueGames.DKKMS in
theorem gameSatisfyingWitnessCheck_pair_eq_true (w y : List Bool) :
    gameSatisfyingWitnessCheck (wirePair w y) = true ↔ wirePair w y ∈ gameSatisfyingWitnessLanguage := by
  simp only [gameSatisfyingWitnessCheck, Bool.and_eq_true, wirePairPrefix_wirePair]
  simp only [gameCanonicalCheck_eq_true, gameWitnessOneHotCheck_eq_true,
    gameSatisfyingWitnessLanguage, Set.mem_inter_iff, Set.mem_preimage, wirePairPrefix_wirePair]
  apply and_congr_right
  rintro ⟨hcanon, hhot⟩
  obtain ⟨G, rfl⟩ := (gameCanonicalLanguage_iff_image w).mp hcanon
  obtain ⟨c, _⟩ := (validBundledGameWitness_iff G y).mp
    ((gameWitnessOneHotLanguage_pair_iff G y).mp hhot)
  obtain ⟨ha, hb⟩ := bundledGame_label_sizes_pos G c
  obtain ⟨e, _⟩ := G.game.edges_nonempty
  have hnB : 0 < G.nB := Nat.zero_lt_of_lt e.2.isLt
  have hdim : 0 < (gameFieldSA G.encode).length * (gameFieldSB G.encode).length ∧
      0 < (gameFieldB G.encode).length ∧ 0 < (gameFieldSB G.encode).length := by
    simpa [gameFieldSA, gameFieldSB, gameFieldB, BundledGame.encode, unary]
      using And.intro (Nat.mul_pos ha hb) (And.intro hnB hb)
  exact
    gameFlatEdgeCheck_pair_eq_true G.encode y hdim.1 hdim.2.1 hdim.2.2

/-- The encodings of bundled games that have an assignment of value `1`. -/
noncomputable def gameEncodedYesLanguage : Set (List Bool) :=
  {w | ∃ G : UniqueGames.DKKMS.BundledGame, G.encode = w ∧ G.Yes 1}

def gameWitnessSize (w : List Bool) : ℕ :=
  (gameFieldA w).length * (gameFieldSA w).length +
    (gameFieldB w).length * (gameFieldSB w).length

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameWitnessSize_computableInPolyTime :
    ComputableInPolyTime gameWitnessSize encBits encUnary := by
  have htail := wirePairSuffix_computableInPolyTime
  have hhead := wirePairPrefix_computableInPolyTime
  have h1 := htail
  have h2 := htail.comp h1
  have h3 := htail.comp h2
  unfold gameWitnessSize
  exact unary_add' (unary_mul' (length_bits.comp hhead) (length_bits.comp (hhead.comp h2)))
    (unary_mul' (length_bits.comp (hhead.comp h1)) (length_bits.comp (hhead.comp h3)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
/-- The bundled-game YES language belongs to Frontier's NP. -/
theorem gameEncodedYesLanguage_mem_frontierNP : gameEncodedYesLanguage ∈ Cslib.Complexity.NP encBits := by
  let verify : List Bool × List Bool → Bool := fun (w, y) =>
    gameSatisfyingWitnessCheck (wirePair w (y.take (gameWitnessSize w)))
  have hv : ComputableInPolyTime verify (encPair encBits encBits) encBool := by
    have hw := fst encBits encBits
    have hy := bitsTakeWithInput (snd encBits encBits) (gameWitnessSize_computableInPolyTime.comp hw)
    exact gameSatisfyingWitnessCheck_computableInPolyTime.comp
      (wirePair_computableInPolyTime.comp (hw.prod hy))
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2, verify, hv,
    Cslib.Complexity.IsVerifier.of_padding ?_ ?_⟩
  · intro w y _ hy
    have hs := (gameSatisfyingWitnessCheck_pair_eq_true w (y.take (gameWitnessSize w))).mp hy
    obtain ⟨G, hG, c, _, hc⟩ := (gameSatisfyingWitnessLanguage_pair_iff w _).mp hs
    exact ⟨G, hG, (bundledGame_yes_one_iff_satisfiable G).mpr ⟨c, hc⟩⟩
  · rintro w ⟨G, rfl, hyes⟩
    obtain ⟨c, hc⟩ := (bundledGame_yes_one_iff_satisfiable G).mp hyes
    let y := bundledGameWitness G c
    have hy := (gameSatisfyingWitnessLanguage_pair_iff G.encode y).mpr ⟨G, rfl, c, rfl, hc⟩
    have hsize : gameWitnessSize G.encode = y.length := by
      have hhot := (gameWitnessOneHotLanguage_pair_iff G y).mpr
        ((validBundledGameWitness_iff G y).mpr ⟨c, rfl⟩)
      have hlen := hhot.1.1
      simpa [gameWitnessLengthLanguage, gameWitnessLeftRuler, gameWitnessRightRuler,
        gameWitnessSize] using hlen.symm
    refine ⟨y, by simpa using bundledGameWitness_length_le G c, fun k => ?_⟩
    change gameSatisfyingWitnessCheck
      (wirePair G.encode ((y ++ List.replicate k false).take (gameWitnessSize G.encode))) = true
    rw [hsize, List.take_left]
    exact (gameSatisfyingWitnessCheck_pair_eq_true G.encode y).mpr hy

/-- Distinguish encoded games of value one from games of value at most `soundness`. -/
noncomputable def bundledGameGapPromise (soundness : ℝ) (hs : soundness < 1) :
    Cslib.Complexity.PromiseProblem (List Bool) where
  yes := gameEncodedYesLanguage
  no := {w | ∃ G : UniqueGames.DKKMS.BundledGame, G.encode = w ∧ G.No soundness}
  disjoint := by
    apply Set.disjoint_left.mpr
    intro w ⟨G, hG, c, hc⟩ ⟨H, hH, hno⟩
    have hdecode := congrArg UniqueGames.DKKMS.BundledGame.decode? (hG.trans hH.symm)
    rw [UniqueGames.DKKMS.BundledGame.decode?_encode,
      UniqueGames.DKKMS.BundledGame.decode?_encode] at hdecode
    have hgame : G = H := Option.some.inj hdecode
    subst H
    exact (not_le_of_gt hs) (hc.trans (hno c))

theorem bundledGameGapPromise_mem_PromiseNP (soundness : ℝ) (hs : soundness < 1) :
    bundledGameGapPromise soundness hs ∈
      Cslib.Complexity.PromiseNP Turing.MultiTapeTM.encBits :=
  ⟨gameEncodedYesLanguage, gameEncodedYesLanguage_mem_frontierNP, Set.Subset.rfl,
    (bundledGameGapPromise soundness hs).disjoint⟩

end
end PCP.Dinur
