import PCP.Dinur.GameMembership.Verifier
import Mathlib.Data.List.GetD

/-!
# Canonical bundled-game encodings

Decoding and re-encoding full-length edge and constraint tables preserves every bit, so the strings
recognized by `gameCanonicalLanguage` are exactly the encodings `BundledGame.encode G`
(`gameCanonicalLanguage_iff_image`).
-/

namespace PCP.Dinur
section

/-- Reading and rewriting a full-length edge table preserves every bit. -/
theorem edgeBits_decodeEdges (nA nB : ℕ) (eb : List Bool)
    (hlen : eb.length = nA * nB) :
    (List.ofFn fun i : Fin (nA * nB) =>
      decide (finProdFinEquiv.symm i ∈ UniqueGames.DKKMS.BundledGame.decodeEdges nA nB eb)) = eb := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp [UniqueGames.DKKMS.BundledGame.decodeEdges, UniqueGames.DKKMS.bitAt, Nat.mod_add_div]
    simp [List.getElem?_eq_getElem hj]

/-- Reading and rewriting a full-length constraint table preserves every bit. -/
theorem constraintBits_decodeConstraint (nA nB sA sB : ℕ) (cb : List Bool)
    (hlen : cb.length = nA * nB * (sA * sB)) :
    (List.ofFn fun i : Fin (nA * nB * (sA * sB)) =>
      decide (finProdFinEquiv.symm (finProdFinEquiv.symm i).2 ∈
        UniqueGames.DKKMS.BundledGame.decodeConstraint nA nB sA sB cb
          (finProdFinEquiv.symm (finProdFinEquiv.symm i).1))) = cb := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp [UniqueGames.DKKMS.BundledGame.decodeConstraint, UniqueGames.DKKMS.bitAt, Nat.mod_add_div]
    have hmod : (i % (sA * sB)) % sB = i % sB :=
      Nat.mod_mod_of_dvd i ⟨sA, by ring⟩
    have hidx : i % sB + sB * (i % (sA * sB) / sB) +
        sA * sB * (i / (sA * sB)) = i := by
      have hinner := Nat.mod_add_div (i % (sA * sB)) sB
      have houter := Nat.mod_add_div i (sA * sB)
      omega
    rw [hidx]
    simp [List.getElem?_eq_getElem hj]

/-- A true bit in a full-length edge table gives a nonempty decoded edge set. -/
theorem decodeEdges_nonempty_of_true (nA nB : ℕ) (eb : List Bool)
    (hlen : eb.length = nA * nB)
    (i : ℕ) (hi : i < eb.length) (hbit : UniqueGames.DKKMS.bitAt eb i = true) :
    (UniqueGames.DKKMS.BundledGame.decodeEdges nA nB eb).Nonempty := by
  have hi' : i < nA * nB := by omega
  refine ⟨finProdFinEquiv.symm (⟨i, hi'⟩ : Fin (nA * nB)), ?_⟩
  simp only [UniqueGames.DKKMS.BundledGame.decodeEdges, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.apply_symm_apply]
  exact hbit

/-- Exact-size tables with a nonempty decoded edge set re-encode unchanged. -/
theorem bundledGame_build_encode (nA nB sA sB : ℕ) (eb cb : List Bool)
    (hE : eb.length = nA * nB)
    (hC : cb.length = nA * nB * (sA * sB))
    (hne : (UniqueGames.DKKMS.BundledGame.decodeEdges nA nB eb).Nonempty) :
    ∃ G : UniqueGames.DKKMS.BundledGame,
      UniqueGames.DKKMS.BundledGame.build nA nB sA sB eb cb = some G ∧
      UniqueGames.DKKMS.BundledGame.encode G =
        UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary nA) (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary nB)
          (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary sA) (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary sB)
            (UniqueGames.DKKMS.wirePair eb cb)))) := by
  let G : UniqueGames.DKKMS.BundledGame :=
    { nA := nA, nB := nB, sA := sA, sB := sB,
      game := { edges := UniqueGames.DKKMS.BundledGame.decodeEdges nA nB eb,
                constraint := UniqueGames.DKKMS.BundledGame.decodeConstraint nA nB sA sB cb,
                edges_nonempty := hne } }
  refine ⟨G, ?_, ?_⟩
  · simp [UniqueGames.DKKMS.BundledGame.build, hne, G]
  · have heb : G.edgeBits = eb := edgeBits_decodeEdges nA nB eb hE
    have hcb : G.constraintBits = cb :=
      constraintBits_decodeConstraint nA nB sA sB cb hC
    change UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary nA) (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary nB)
      (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary sA) (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary sB)
        (UniqueGames.DKKMS.wirePair G.edgeBits G.constraintBits)))) = _
    rw [heb, hcb]

/-- The strings in `gameCanonicalLanguage` are exactly the bundled-game encodings. -/
theorem gameCanonicalLanguage_iff_image (w : List Bool) :
    w ∈ gameCanonicalLanguage ↔
      ∃ G : UniqueGames.DKKMS.BundledGame, G.encode = w := by
  constructor
  · intro hw
    simp only [gameCanonicalLanguage, Set.mem_inter_iff] at hw
    obtain ⟨⟨⟨hshape, hunary⟩, htable⟩, hnon⟩ := hw
    change w = gameReassembled w at hshape
    simp only [gameUnaryFieldsLanguage, Set.mem_inter_iff, Set.mem_preimage] at hunary
    obtain ⟨⟨⟨ha, hb⟩, hsa⟩, hsb⟩ := hunary
    change gameFieldA w = List.replicate (gameFieldA w).length true at ha
    change gameFieldB w = List.replicate (gameFieldB w).length true at hb
    change gameFieldSA w = List.replicate (gameFieldSA w).length true at hsa
    change gameFieldSB w = List.replicate (gameFieldSB w).length true at hsb
    simp only [gameTableLengthsLanguage, Set.mem_inter_iff,
      Set.mem_ofPred_eq] at htable
    have hA : gameFieldA w = UniqueGames.DKKMS.unary (gameFieldA w).length := by
      exact ha
    have hB : gameFieldB w = UniqueGames.DKKMS.unary (gameFieldB w).length := by
      exact hb
    have hSA : gameFieldSA w = UniqueGames.DKKMS.unary (gameFieldSA w).length := by
      exact hsa
    have hSB : gameFieldSB w = UniqueGames.DKKMS.unary (gameFieldSB w).length := by
      exact hsb
    have hE : (gameFieldEdges w).length =
        (gameFieldA w).length * (gameFieldB w).length := by
      have heq := htable.1
      simp only [gameEdgeLengthRuler] at heq
      have := congrArg List.length heq
      simpa using this
    have hC : (gameFieldConstraints w).length =
        (gameFieldA w).length * (gameFieldB w).length *
          ((gameFieldSA w).length * (gameFieldSB w).length) := by
      have heq := htable.2
      simp only [gameConstraintLengthRuler] at heq
      have := congrArg List.length heq
      rw [List.length_replicate, List.length_replicate, hE] at this
      exact this
    obtain ⟨i, hi, hbit⟩ := (gameNonemptyEdgeLanguage_iff w).mp hnon
    have hne := decodeEdges_nonempty_of_true
      (gameFieldA w).length (gameFieldB w).length (gameFieldEdges w)
      hE i hi hbit
    obtain ⟨G, _, hencode⟩ := bundledGame_build_encode
      (gameFieldA w).length (gameFieldB w).length
      (gameFieldSA w).length (gameFieldSB w).length
      (gameFieldEdges w) (gameFieldConstraints w) hE hC hne
    refine ⟨G, ?_⟩
    rw [hencode, ← hA, ← hB, ← hSA, ← hSB]
    exact hshape.symm
  · rintro ⟨G, rfl⟩
    simp only [gameCanonicalLanguage, Set.mem_inter_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change G.encode = gameReassembled G.encode
      simp [gameReassembled, gameFieldA, gameFieldB, gameFieldSA,
        gameFieldSB, gameFieldTables, gameFieldEdges,
        gameFieldConstraints, UniqueGames.DKKMS.BundledGame.encode]
    · simp [gameUnaryFieldsLanguage, unaryFieldLanguage, gameFieldA,
        gameFieldB, gameFieldSA, gameFieldSB,
        UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]
    · simp [gameTableLengthsLanguage, gameFieldA, gameFieldB,
        gameFieldSA, gameFieldSB, gameFieldTables, gameFieldEdges,
        gameFieldConstraints, gameEdgeLengthRuler,
        gameConstraintLengthRuler,
        UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.BundledGame.edgeBits,
        UniqueGames.DKKMS.BundledGame.constraintBits]
    · apply (gameNonemptyEdgeLanguage_iff G.encode).2
      have hfield : gameFieldEdges G.encode = G.edgeBits := by
        simp [gameFieldEdges, gameFieldTables, UniqueGames.DKKMS.BundledGame.encode]
      rw [hfield]
      obtain ⟨e, he⟩ := G.game.edges_nonempty
      refine ⟨(finProdFinEquiv e).val, ?_, ?_⟩
      · have hlen : G.edgeBits.length = G.nA * G.nB := by
          simp [UniqueGames.DKKMS.BundledGame.edgeBits]
        rw [hlen]
        exact (finProdFinEquiv e).isLt
      · simp only [UniqueGames.DKKMS.BundledGame.edgeBits, UniqueGames.DKKMS.bitAt_ofFn,
          Equiv.symm_apply_apply, decide_eq_true_eq]
        exact he

end
end PCP.Dinur
