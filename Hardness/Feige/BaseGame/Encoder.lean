import Hardness.Feige.BaseGame.Cells

/-!
# A polynomial-time encoder for Feige's base game

`encodeGame` writes `baseGameOf (decodeB w)` in the bundled-game encoding, including its entire
constraint table (`encodeGame_eq`), and is in `FP` (`encodeGame_mem_FP`). Polynomial time
follows from the polynomial-time readers of `Hardness.Feige.BaseGame.Clauses` and the cell tests
of `Hardness.Feige.BaseGame.Cells`.
-/

noncomputable section

namespace Hardness.Feige.BaseEncoder

open UniqueGames.DKKMS

/-- The edge table of the base game as a bit list, one bit per cell `(k, v)` (clause-major),
computed by `edgeAccept`. -/
def nativeEdges (w : List Bool) : List Bool :=
  List.ofFn fun q : Fin ((reduce (decodeB w)).numClauses * Fintype.card (Var5 (decodeB w))) =>
    decide (edgeAccept w (q.val / Fintype.card (Var5 (decodeB w)))
      (q.val % Fintype.card (Var5 (decodeB w))))

/-- The constraint table of the base game as a bit list, one bit per triple of edge cell `(k, v)`
(clause-major) and label pair `(a, b) ∈ Fin 7 × Fin 2`, computed by `constraintAccept`. -/
def nativeConstraints (w : List Bool) : List Bool :=
  List.ofFn fun q : Fin ((reduce (decodeB w)).numClauses * Fintype.card (Var5 (decodeB w)) * 14) =>
    decide (constraintAccept w ((q.val / 14) / Fintype.card (Var5 (decodeB w)))
      ((q.val / 14) % Fintype.card (Var5 (decodeB w)))
      ((q.val % 14) / 2) ((q.val % 14) % 2))

theorem ofFn_eq_range (n : ℕ) (f : ℕ → Bool) :
    (List.ofFn fun q : Fin n => f q.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

/-- The edge table written by `nativeEdges` is that of the bundled base game. -/
theorem nativeEdges_eq (w : List Bool) [NeZero (decodeB w).numClauses] :
    nativeEdges w = (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).edgeBits := by
  unfold nativeEdges UniqueGames.DKKMS.BundledGame.edgeBits
  apply congrArg List.ofFn
  funext q
  let p := finProdFinEquiv.symm q
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change edgeAccept w p.1 p.2 ↔
    p ∈ (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).game.edges
  exact (edgeAccept_iff w p.1 p.2).trans
    (feigeBundled_edge_cell (reduce (decodeB w)) (var5Numbering (decodeB w)) p.1 p.2).symm

/-- The constraint table written by `nativeConstraints` is that of the bundled base game. -/
theorem nativeConstraints_eq (w : List Bool) [NeZero (decodeB w).numClauses] :
    nativeConstraints w =
      (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).constraintBits := by
  unfold nativeConstraints UniqueGames.DKKMS.BundledGame.constraintBits
  apply congrArg List.ofFn
  funext q
  let p := finProdFinEquiv.symm q
  let e := finProdFinEquiv.symm p.1
  let a := (finProdFinEquiv : Fin 7 × Fin 2 ≃ Fin 14).symm p.2
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change constraintAccept w e.1 e.2 a.1 a.2 ↔
    a ∈ (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).game.constraint e
  exact constraintAccept_iff w e.1 e.2 a.1 a.2

/-- The bundled-game encoding of `baseGameOf (decodeB w)`, written directly: unary headers for the
numbers of clause vertices (`70m`) and variable vertices (`42m`), the alphabet sizes `7` and `2`,
then the edge and constraint tables. Here `m` is the number of clauses of the decoded formula;
when `m = 0` it writes the encoding of `UniqueGames.DKKMS.trivialGame`, as `baseGameOf` does. -/
def encodeGame (w : List Bool) : List Bool :=
  if (decodeB w).numClauses = 0 then UniqueGames.DKKMS.trivialGame.encode
  else
    wirePair (List.replicate (70 * (decodeB w).numClauses) true)
      (wirePair (List.replicate (42 * (decodeB w).numClauses) true)
        (wirePair (List.replicate 7 true) (wirePair (List.replicate 2 true)
          (wirePair (nativeEdges w) (nativeConstraints w)))))

/-- `encodeGame w` is the bundled-game encoding of `baseGameOf (decodeB w)`. -/
theorem encodeGame_eq (w : List Bool) : encodeGame w =
    UniqueGames.DKKMS.bundledGameEncoding.encode (baseGameOf (decodeB w)) := by
  by_cases h : (decodeB w).numClauses = 0
  · simp [encodeGame, h, baseGameOf, UniqueGames.DKKMS.bundledGameEncoding]
  · have : NeZero (decodeB w).numClauses := ⟨h⟩
    rw [encodeGame, ite_eq_right h, baseGameOf_eq, nativeEdges_eq, nativeConstraints_eq]
    change _ = wirePair (List.replicate (reduce (decodeB w)).numClauses true)
      (wirePair (List.replicate (Fintype.card (Var5 (decodeB w))) true)
        (wirePair (List.replicate 7 true) (wirePair (List.replicate 2 true)
          (wirePair (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).edgeBits
            (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).constraintBits))))
    rw [numClauses_reduce, card_Var5]

section Frontier

open Turing.MultiTapeTM ComputableInPolyTime UniqueGames.DKKMS

theorem nativeEdges_computableInPolyTime :
    ComputableInPolyTime nativeEdges encBits encBits := by
  have hclauses := unary_mul' (const 70) sourceClauses_computableInPolyTime
  have hvars := unary_mul' (const 42) sourceClauses_computableInPolyTime
  have hw := fst encBits encUnary
  have hq := snd encBits encUnary
  have hv := hvars.comp hw
  have hbit := edgeAccept_computableInPolyTime hw (unary_div' hq hv) (unary_mod' hq hv)
  have h := mapToBitsWithInput (f := fun w q =>
    decide (edgeAccept w (q / (42 * (decodeB w).numClauses))
      (q % (42 * (decodeB w).numClauses))))
    (range.comp (unary_mul' hclauses hvars)) hbit
  exact h.of_enc_eq fun w => by
    simp only [nativeEdges, numClauses_reduce, card_Var5, Fin.val_cast, Function.comp_apply]
    apply congrArg encBits
    exact ofFn_eq_range _ (fun q => decide (edgeAccept w (q / (42 * (decodeB w).numClauses))
      (q % (42 * (decodeB w).numClauses))))

theorem nativeConstraints_computableInPolyTime :
    ComputableInPolyTime nativeConstraints encBits encBits := by
  have hclauses := unary_mul' (const 70) sourceClauses_computableInPolyTime
  have hvars := unary_mul' (const 42) sourceClauses_computableInPolyTime
  have hw := fst encBits encUnary
  have hq := snd encBits encUnary
  have hv := hvars.comp hw
  have he := unary_div' hq (const 14)
  have hl := unary_mod' hq (const 14)
  have hbit := constraintAccept_computableInPolyTime hw
    (unary_div' he hv) (unary_mod' he hv)
    (unary_div' hl (const 2)) (unary_mod' hl (const 2))
  have h := mapToBitsWithInput (f := fun w q =>
    decide (constraintAccept w ((q / 14) / (42 * (decodeB w).numClauses))
      ((q / 14) % (42 * (decodeB w).numClauses)) ((q % 14) / 2) ((q % 14) % 2)))
    (range.comp (unary_mul' (unary_mul' hclauses hvars) (const 14))) hbit
  exact h.of_enc_eq fun w => by
    simp only [nativeConstraints, numClauses_reduce, card_Var5, Fin.val_cast, Function.comp_apply]
    apply congrArg encBits
    exact ofFn_eq_range _ (fun q =>
      decide (constraintAccept w ((q / 14) / (42 * (decodeB w).numClauses))
        ((q / 14) % (42 * (decodeB w).numClauses)) ((q % 14) / 2) ((q % 14) % 2)))

/-- Frontier computes the original base-game wire word on every input. -/
theorem encodeGame_computableInPolyTime : ComputableInPolyTime encodeGame encBits encBits := by
  have hp {f g : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (f w) (g w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  have hsize (c : ℕ) := (bitsReplicate true).comp
    (unary_mul' (const c) sourceClauses_computableInPolyTime)
  exact ite_decide (unary_eq' sourceClauses_computableInPolyTime (const 0))
    (const trivialGame.encode)
    (hp (hsize 70) (hp (hsize 42) (hp (const (List.replicate 7 true))
      (hp (const (List.replicate 2 true))
        (hp nativeEdges_computableInPolyTime nativeConstraints_computableInPolyTime)))))

theorem baseGameOf_decodeB_computableInPolyTime :
    ComputableInPolyTime (fun w => baseGameOf (decodeB w))
      encBits bundledGameEncoding.embedding :=
  encodeGame_computableInPolyTime.of_enc_eq fun w => (encodeGame_eq w).symm

theorem baseGameOf_computableInPolyTime :
    ComputableInPolyTime baseGameOf cnfBEncoding bundledGameEncoding.embedding := by
  have hword : ComputableInPolyTime encodeB cnfBEncoding encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (baseGameOf_decodeB_computableInPolyTime.comp hword).of_enc_eq fun ψ => by
    simp only [Function.comp_apply, decodeB_encodeB]

end Frontier

end Hardness.Feige.BaseEncoder
