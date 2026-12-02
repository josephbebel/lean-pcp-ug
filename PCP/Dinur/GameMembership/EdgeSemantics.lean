import PCP.Dinur.GameMembership.EdgeScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Reindexing the flat constraint scan

The flat scan `gameFlatEdgeScanLanguage` (`PCP.Dinur.GameMembership.EdgeScan`) is reindexed by
edge and label coordinates: for a bundled game `G`, `wirePair G.encode y` passes the scan exactly when
`GameEdgeWitnessAccepted` holds, i.e. for every edge `e` and label wirePair `q`, if `e` is an edge
and `y` selects both labels of `q` at the endpoints of `e`, then `q` is allowed at `e`
(`gameFlatEdgeScanLanguage_pair_iff`).
-/

namespace PCP.Dinur
section

open UniqueGames.DKKMS
theorem gameFlatProd_div_mod {n m : ℕ} (p : Fin n × Fin m) (hm : 0 < m) :
    (finProdFinEquiv p).val / m = p.1.val ∧
      (finProdFinEquiv p).val % m = p.2.val := by
  have hval : (finProdFinEquiv p).val = p.2.val + m * p.1.val := rfl
  have hlt := p.2.isLt
  rw [hval]
  constructor
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt]
    simp
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem gameFlatProd_indices {nA nB sA sB : ℕ}
    (e : Fin nA × Fin nB) (q : Fin sA × Fin sB)
    (hwidth : 0 < sA * sB) (hB : 0 < nB) (hSB : 0 < sB) :
    let k := (finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q)).val
    k / (sA * sB) = (finProdFinEquiv e).val ∧
      k % (sA * sB) = (finProdFinEquiv q).val ∧
      (k / (sA * sB)) / nB = e.1.val ∧
      (k / (sA * sB)) % nB = e.2.val ∧
      (k % (sA * sB)) / sB = q.1.val ∧
      (k % (sA * sB)) % sB = q.2.val := by
  dsimp only
  have houter := gameFlatProd_div_mod
    (finProdFinEquiv e, finProdFinEquiv q) hwidth
  have he := gameFlatProd_div_mod e hB
  have hq := gameFlatProd_div_mod q hSB
  simp only [houter.1, houter.2, he.1, he.2, hq.1, hq.2, and_self]

theorem gameFlatForall_iff {nA nB sA sB : ℕ} (P : ℕ → Prop) :
    (∀ k < nA * nB * (sA * sB), P k) ↔
      ∀ e : Fin nA × Fin nB, ∀ q : Fin sA × Fin sB,
        P (finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q)).val := by
  constructor
  · intro h e q
    exact h _ (finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q)).isLt
  · intro h k hk
    let z : Fin (nA * nB * (sA * sB)) := ⟨k, hk⟩
    let p := finProdFinEquiv.symm z
    let e := finProdFinEquiv.symm p.1
    let q := finProdFinEquiv.symm p.2
    have haddr :
        (finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q)).val = k := by
      have hp : finProdFinEquiv (finProdFinEquiv e, finProdFinEquiv q) = z := by
        dsimp only [e, q]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Equiv.apply_symm_apply _ _
      exact congrArg Fin.val hp
    rw [← haddr]
    exact h e q

theorem gameFlatBitScan_iff (nA nB sA sB : ℕ) (eb cb y : List Bool)
    (hC : cb.length = nA * nB * (sA * sB))
    (hwidth : 0 < sA * sB) (hB : 0 < nB) (hSB : 0 < sB) :
    (∀ k < cb.length,
      UniqueGames.DKKMS.bitAt eb (k / (sA * sB)) = true →
      UniqueGames.DKKMS.bitAt (y.take (nA * sA))
        ((k / (sA * sB) / nB) * sA + (k % (sA * sB) / sB)) = true →
      UniqueGames.DKKMS.bitAt (y.drop (nA * sA))
        ((k / (sA * sB) % nB) * sB + (k % (sA * sB) % sB)) = true →
      UniqueGames.DKKMS.bitAt cb k = true) ↔
      GameEdgeWitnessAccepted nA nB sA sB eb cb y := by
  rw [hC, gameFlatForall_iff]
  constructor
  · intro h e q
    have hidx := gameFlatProd_indices e q hwidth hB hSB
    dsimp only at hidx
    obtain ⟨hdiv, hmod, hediv, hemod, hqdiv, hqmod⟩ := hidx
    have hstep := h e q
    rw [hediv, hemod, hqdiv, hqmod, hdiv] at hstep
    have hleft : e.1.val * sA + q.1.val =
        (finProdFinEquiv (e.1, q.1)).val := by
      change e.1.val * sA + q.1.val = q.1.val + sA * e.1.val
      simp [Nat.mul_comm, Nat.add_comm]
    have hright : e.2.val * sB + q.2.val =
        (finProdFinEquiv (e.2, q.2)).val := by
      change e.2.val * sB + q.2.val = q.2.val + sB * e.2.val
      simp [Nat.mul_comm, Nat.add_comm]
    rw [hleft, hright] at hstep
    exact hstep
  · intro h e q
    have hidx := gameFlatProd_indices e q hwidth hB hSB
    dsimp only at hidx
    obtain ⟨hdiv, hmod, hediv, hemod, hqdiv, hqmod⟩ := hidx
    have hleft : e.1.val * sA + q.1.val =
        (finProdFinEquiv (e.1, q.1)).val := by
      change e.1.val * sA + q.1.val = q.1.val + sA * e.1.val
      simp [Nat.mul_comm, Nat.add_comm]
    have hright : e.2.val * sB + q.2.val =
        (finProdFinEquiv (e.2, q.2)).val := by
      change e.2.val * sB + q.2.val = q.2.val + sB * e.2.val
      simp [Nat.mul_comm, Nat.add_comm]
    rw [hediv, hemod, hqdiv, hqmod, hdiv, hleft, hright]
    exact h e q

/-- For a string `w` whose constraint field has the length of a dense constraint table, the flat
scan accepts `wirePair w y` exactly when `GameEdgeWitnessAccepted` holds for the fields of `w`. -/
theorem gameFlatEdgeScanLanguage_pair_iff_raw (w y : List Bool)
    (hC : (gameFieldConstraints w).length =
      (gameFieldA w).length * (gameFieldB w).length *
        ((gameFieldSA w).length * (gameFieldSB w).length))
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length)
    (hB : 0 < (gameFieldB w).length)
    (hSB : 0 < (gameFieldSB w).length) :
    wirePair w y ∈ gameFlatEdgeScanLanguage ↔
      GameEdgeWitnessAccepted
        (gameFieldA w).length (gameFieldB w).length
        (gameFieldSA w).length (gameFieldSB w).length
        (gameFieldEdges w) (gameFieldConstraints w) y := by
  have hleft : gameWitnessLeft (wirePair w y) =
      y.take ((gameFieldA w).length * (gameFieldSA w).length) := by
    simp [gameWitnessLeft, gameWitnessLeftRuler]
  have hright : gameWitnessRight (wirePair w y) =
      y.drop ((gameFieldA w).length * (gameFieldSA w).length) := by
    simp [gameWitnessRight, gameWitnessLeftRuler]
  simp only [gameFlatEdgeScanLanguage, Set.mem_ofPred_eq, wirePairPrefix_wirePair]
  rw [← gameFlatBitScan_iff
    (gameFieldA w).length (gameFieldB w).length
    (gameFieldSA w).length (gameFieldSB w).length
    (gameFieldEdges w) (gameFieldConstraints w) y hC hwidth hB hSB]
  constructor
  · intro h k hk
    have hloc := (gameFlatLocalLanguage_pair_iff w y k hwidth hB hSB).mp (h k hk)
    rw [hleft, hright] at hloc
    exact hloc
  · intro h k hk
    apply (gameFlatLocalLanguage_pair_iff w y k hwidth hB hSB).mpr
    rw [hleft, hright]
    exact h k hk

open UniqueGames.DKKMS in
/-- Check one entry of the dense constraint table against the selected labels. -/
def gameFlatCellCheck (z : List Bool) (k : ℕ) : Bool :=
  let w := wirePairPrefix z
  let y := wirePairSuffix z
  let b := (gameFieldB w).length
  let sa := (gameFieldSA w).length
  let sb := (gameFieldSB w).length
  let leftSize := (gameFieldA w).length * sa
  let edge := k / (sa * sb)
  let labels := k % (sa * sb)
  !(UniqueGames.DKKMS.bitAt (gameFieldEdges w) edge &&
    UniqueGames.DKKMS.bitAt (y.take leftSize) (edge / b * sa + labels / sb) &&
    UniqueGames.DKKMS.bitAt (y.drop leftSize) (edge % b * sb + labels % sb)) ||
    UniqueGames.DKKMS.bitAt (gameFieldConstraints w) k

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatCellCheck_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => gameFlatCellCheck p.1 p.2)
      (encPair encBits encUnary) encBool := by
  have hz := fst encBits encUnary
  have hk := snd encBits encUnary
  have hw := wirePairPrefix_computableInPolyTime.comp hz
  have hy := wirePairSuffix_computableInPolyTime.comp hz
  have hsuffix := wirePairSuffix_computableInPolyTime
  have hprefix := wirePairPrefix_computableInPolyTime
  have h1 := hsuffix.comp hw
  have h2 := hsuffix.comp h1
  have h3 := hsuffix.comp h2
  have h4 := hsuffix.comp h3
  have ha := length_bits.comp (hprefix.comp hw)
  have hb := length_bits.comp (hprefix.comp h1)
  have hsa := length_bits.comp (hprefix.comp h2)
  have hsb := length_bits.comp (hprefix.comp h3)
  have hsize := unary_mul' ha hsa
  have hwidth := unary_mul' hsa hsb
  have hedge := unary_div.comp (hk.prod hwidth)
  have hlabels := unary_mod.comp (hk.prod hwidth)
  have hleft := unary_add' (unary_mul' (unary_div.comp (hedge.prod hb)) hsa)
    (unary_div.comp (hlabels.prod hsb))
  have hright := unary_add' (unary_mul' (unary_mod.comp (hedge.prod hb)) hsb)
    (unary_mod.comp (hlabels.prod hsb))
  have he := bitsGetDWithInput (hprefix.comp h4) hedge false
  have hl := bitsGetDWithInput (bitsTakeWithInput hy hsize) hleft false
  have hr := bitsGetDWithInput (bitsDropWithInput hy hsize) hright false
  have hc := bitsGetDWithInput (hsuffix.comp h4) hk false
  apply (bool_or.comp ((bool_not.comp (bool_and' (bool_and' he hl) hr)).prod hc)).of_enc_eq
  intro p
  rfl

open UniqueGames.DKKMS in
def gameFlatEdgeCheck (z : List Bool) : Bool :=
  (List.range (gameFieldConstraints (wirePairPrefix z)).length).all (gameFlatCellCheck z)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameFlatEdgeCheck_computableInPolyTime :
    ComputableInPolyTime gameFlatEdgeCheck encBits encBool := by
  let hs := wirePairSuffix_computableInPolyTime
  have htable := hs.comp (hs.comp (hs.comp (hs.comp wirePairPrefix_computableInPolyTime)))
  have hcount := length_bits.comp (hs.comp htable)
  exact allWithInput (unary_range' hcount) gameFlatCellCheck_computableInPolyTime

open UniqueGames.DKKMS in
theorem gameFlatEdgeCheck_pair_eq_true (w y : List Bool)
    (hwidth : 0 < (gameFieldSA w).length * (gameFieldSB w).length)
    (hB : 0 < (gameFieldB w).length)
    (hSB : 0 < (gameFieldSB w).length) :
    gameFlatEdgeCheck (wirePair w y) = true ↔ wirePair w y ∈ gameFlatEdgeScanLanguage := by
  simp only [gameFlatEdgeCheck, gameFlatEdgeScanLanguage, Set.mem_ofPred_eq,
    wirePairPrefix_wirePair, wirePairPrefix_wirePair, List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  rw [gameFlatLocalLanguage_pair_iff w y k hwidth hB hSB]
  simp only [gameFlatCellCheck, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    gameWitnessLeft, gameWitnessRight, gameWitnessLeftRuler, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  cases UniqueGames.DKKMS.bitAt (gameFieldEdges w)
    (k / ((gameFieldSA w).length * (gameFieldSB w).length)) <;> simp
  simp only [Bool.eq_false_iff]
  tauto

/-- For a bundled game with nonempty label sets, the flat scan accepts `wirePair G.encode y` exactly
when `GameEdgeWitnessAccepted` holds for the edge and constraint tables of `G`. -/
theorem gameFlatEdgeScanLanguage_pair_iff (G : UniqueGames.DKKMS.BundledGame)
    (y : List Bool) (hSA : 0 < G.sA) (hSB : 0 < G.sB) :
    wirePair G.encode y ∈ gameFlatEdgeScanLanguage ↔
      GameEdgeWitnessAccepted G.nA G.nB G.sA G.sB
        G.edgeBits G.constraintBits y := by
  have hB : 0 < G.nB := by
    obtain ⟨e, _⟩ := G.game.edges_nonempty
    have he := e.2.isLt
    omega
  have hC : (gameFieldConstraints G.encode).length =
      (gameFieldA G.encode).length * (gameFieldB G.encode).length *
        ((gameFieldSA G.encode).length * (gameFieldSB G.encode).length) := by
    simp [gameFieldConstraints, gameFieldTables, gameFieldA, gameFieldB,
      gameFieldSA, gameFieldSB, UniqueGames.DKKMS.BundledGame.encode,
      UniqueGames.DKKMS.BundledGame.constraintBits, UniqueGames.DKKMS.unary]
  have hwidth : 0 < (gameFieldSA G.encode).length * (gameFieldSB G.encode).length := by
    simpa [gameFieldSA, gameFieldSB, UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]
      using Nat.mul_pos hSA hSB
  have hB' : 0 < (gameFieldB G.encode).length := by
    simpa [gameFieldB, UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary] using hB
  have hSB' : 0 < (gameFieldSB G.encode).length := by
    simpa [gameFieldSB, UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary] using hSB
  rw [gameFlatEdgeScanLanguage_pair_iff_raw G.encode y hC hwidth hB' hSB']
  simp [gameFieldA, gameFieldB, gameFieldSA, gameFieldSB,
    gameFieldEdges, gameFieldTables, gameFieldConstraints,
    UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]


end
end PCP.Dinur
