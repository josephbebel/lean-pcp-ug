import PCP.HarshaSudan.Encoded.Verifier.CoefficientBoxEval
import PCP.HarshaSudan.Encoded.Verifier.FrontierNodeBatch
import PCP.HarshaSudan.Encoded.MIP.GridDigit
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Evaluating a polynomial at every node

`hsNodePointProgram` computes the canonical Harsha–Sudan nodes, and `hsNodeBatchProgram` evaluates
a coefficient-box polynomial at each of them, one block per node.  Both are in `FP`, and
`hsNodeBatchProgram_reflect` identifies the output.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS BinaryPolynomial

theorem hsCoeffBoxEvalProgram_length_le (r : ℕ) (z : List Bool) :
    (hsCoeffBoxEvalProgram r z).length ≤ (wirePairPrefix z).length := by
  simpa only [hsCoeffBoxEvalProgram, List.length_replicate] using
    hsCoeffBoxIter_length r z
      (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix
        (UniqueGames.DKKMS.wirePairSuffix z)))
      (((UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)).length + 1) ^ r)

/-- The canonical grid point with index `rank.length`: the concatenation of the field words of its
`r` base-`N.length` digits (`gridDigitProgram`), each of width `lower.length`. -/
def hsNodePointProgram : (r : ℕ) → List Bool → List Bool → List Bool → List Bool
  | 0, _, _, _ => []
  | r + 1, lower, N, rank =>
      hsNodePointProgram r lower N rank ++
        gridDigitProgram r (wirePair lower (wirePair N rank))

theorem frontierHSNodeDigit_eq_legacy (lower size rank : List Bool) (i : ℕ) :
    frontierHSNodeDigit lower.length size.length rank.length i =
      gridDigitProgram i (wirePair lower (wirePair size rank)) := by
  simp only [frontierHSNodeDigit, gridDigitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem frontierHSNodePoint_eq_legacy (r : ℕ) (lower size rank : List Bool) :
    frontierHSNodePoint r lower.length size.length rank.length = hsNodePointProgram r lower size rank := by
  induction r with
  | zero => simp only [frontierHSNodePoint, hsNodePointProgram]
  | succ r ih =>
    simp only [frontierHSNodePoint, hsNodePointProgram, ih,
      frontierHSNodeDigit_eq_legacy lower size rank r]

theorem frontierHSNodeValue_eq_legacy (r : ℕ) (lower degree size rank coefficients : List Bool) :
    frontierHSNodeValue r lower coefficients degree.length size.length rank.length =
      padCoefficientWord lower.length (hsCoeffBoxEvalProgram r
        (wirePair lower (wirePair degree (wirePair (hsNodePointProgram r lower size rank) coefficients)))) := by
  let point := hsNodePointProgram r lower size rank
  let a := frontierHSCoeffBoxEval r lower point coefficients degree.length
  let b := hsCoeffBoxEvalProgram r (wirePair lower (wirePair degree (wirePair point coefficients)))
  have ha : a.length ≤ lower.length := frontierHSCoeffBoxEval_length_le r lower point coefficients _
  have hb : b.length ≤ lower.length := by
    simpa only [b, wirePairPrefix_wirePair] using
      hsCoeffBoxEvalProgram_length_le r (wirePair lower (wirePair degree (wirePair point coefficients)))
  have h := frontierHSCoeffBoxEval_eq_legacy r lower degree point coefficients
  unfold frontierHSNodeValue
  dsimp only
  rw [frontierHSNodePoint_eq_legacy r lower size rank]
  change a ++ List.replicate (lower.length - a.length) false = padCoefficientWord lower.length b
  rw [← padCoefficientWord_eq_append lower.length a ha]
  have heval : AdjoinRoot.mk (modulus lower) (decode (padCoefficientWord lower.length a)) =
      AdjoinRoot.mk (modulus lower) (decode (padCoefficientWord lower.length b)) := by
    rw [decode_padCoefficientWord lower.length a ha, decode_padCoefficientWord lower.length b hb]
    exact h
  let coeff := quotientCoeffEquiv (modulus lower) lower.length (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  have hw (w : List Bool) : ∃ bits : Fin lower.length → Bool, List.ofFn bits = padCoefficientWord lower.length w := by
    have hl : (padCoefficientWord lower.length w).length = lower.length := by simp
    refine ⟨fun i => (padCoefficientWord lower.length w).get (Fin.cast hl.symm i), ?_⟩
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hl.symm
    · intro i hi hj
      simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]
  obtain ⟨aa, haa⟩ := hw a
  obtain ⟨bb, hbb⟩ := hw b
  rw [← haa, ← hbb] at heval ⊢
  exact congrArg List.ofFn (coeff.injective heval)

theorem hsNodePointProgram_eq_flatten (r : ℕ)
    (lower N rank : List Bool) :
    hsNodePointProgram r lower N rank =
      (List.ofFn (fun i : Fin r =>
        gridDigitProgram i.val (wirePair lower (wirePair N rank)))).flatten := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [hsNodePointProgram, List.ofFn_succ', List.concat_eq_append,
        List.flatten_append, ih]
      simp only [List.flatten_singleton, Fin.val_castSucc, Fin.val_last]

theorem hsNodePointProgram_length (r : ℕ)
    (lower N rank : List Bool) :
    (hsNodePointProgram r lower N rank).length = r * lower.length := by
  induction r with
  | zero => simp [hsNodePointProgram]
  | succ r ih =>
      simp only [hsNodePointProgram, List.length_append, ih]
      have hdigit :
          (gridDigitProgram r (wirePair lower (wirePair N rank))).length = lower.length := by
        simp [gridDigitProgram, frontierHSNodeDigit]
      rw [hdigit]
      simp [Nat.succ_mul]

open UniqueGames.DKKMS in
/-- Evaluate a coefficient box at the first `q` canonical nodes. The wire packet is
`wirePair lower (wirePair D (wirePair N (wirePair q coeffs)))`. -/
def hsNodeBatchProgram (r : ℕ) (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let degree := wirePairSuffix z
  let grid := wirePairSuffix degree
  let batch := wirePairSuffix grid
  frontierHSNodeBatch r lower (wirePairSuffix batch) (wirePairPrefix degree).length
    (wirePairPrefix grid).length (wirePairPrefix batch).length

open UniqueGames.DKKMS in
theorem frontierHSNodeBatch_eq_legacy (r : ℕ) (lower degree size count coefficients : List Bool) :
    frontierHSNodeBatch r lower coefficients degree.length size.length count.length =
      hsNodeBatchProgram r (wirePair lower (wirePair degree (wirePair size (wirePair count coefficients)))) := by
  change _ = hsNodeBatchProgram r
    (wirePair lower (wirePair degree (wirePair size (wirePair count coefficients))))
  simp only [hsNodeBatchProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem hsNodeBatchProgram_output (r : ℕ) (lower D N q coeffs : List Bool) :
    hsNodeBatchProgram r (wirePair lower (wirePair D (wirePair N (wirePair q coeffs)))) =
      (List.ofFn (fun j : Fin q.length =>
        padCoefficientWord lower.length (hsCoeffBoxEvalProgram r
          (wirePair lower (wirePair D (wirePair
            (hsNodePointProgram r lower N (List.replicate j.val true)) coeffs)))))).flatten := by
  rw [← frontierHSNodeBatch_eq_legacy, frontierHSNodeBatch, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simpa only [List.length_replicate] using
      frontierHSNodeValue_eq_legacy r lower D N (List.replicate i true) coeffs

theorem hsNodeBatchProgram_length (r : ℕ) (lower D N q coeffs : List Bool) :
    (hsNodeBatchProgram r (wirePair lower (wirePair D (wirePair N (wirePair q coeffs))))).length =
      q.length * lower.length := by
  rw [hsNodeBatchProgram_output]
  simp [List.length_flatten, List.map_ofFn, Function.comp_def]

theorem hsNodeBatchProgram_block (r : ℕ)
    (lower D N q coeffs : List Bool) (j : Fin q.length) :
    frontierFieldSlot lower.length (hsNodeBatchProgram r
      (wirePair lower (wirePair D (wirePair N (wirePair q coeffs))))) j.val =
      padCoefficientWord lower.length (hsCoeffBoxEvalProgram r
        (wirePair lower (wirePair D
          (wirePair (hsNodePointProgram r lower N
            (List.replicate j.val true)) coeffs)))) := by
  rw [hsNodeBatchProgram_output]
  let bs := List.ofFn (fun a : Fin q.length =>
    padCoefficientWord lower.length (hsCoeffBoxEvalProgram r
      (wirePair lower (wirePair D
        (wirePair (hsNodePointProgram r lower N
          (List.replicate a.val true)) coeffs)))))
  have hw : ∀ b ∈ bs, b.length = lower.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨a, rfl⟩
    exact padCoefficientWord_length _ _
  have hj : j.val < bs.length := by simp [bs]
  have hblock := take_drop_flatten_of_length lower.length bs hw j.val hj
  simp only [bs, List.getElem_ofFn] at hblock
  simpa only [frontierFieldSlot, Nat.mul_comm lower.length j.val] using hblock

/-- Correctness of `hsNodeBatchProgram`: block `j` of the output decodes to the value of the
decoded coefficient-box polynomial at the `j`-th node of the canonical grid embedding, provided
`0 < N ≤ 2 ^ lower.length` and `k ≤ N ^ r`. -/
theorem hsNodeBatchProgram_reflect (r : ℕ)
    (lower D : List Bool) {N k : ℕ}
    (coeffs : HSCoefficientBox r D.length → List Bool)
    (hcoeffs : ∀ a, (coeffs a).length = lower.length)
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    (hk : k ≤ N ^ r) (j : Fin k) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let coeffWords := List.ofFn (fun a : Fin ((D.length + 1) ^ r) =>
      coeffs ((hsCoefficientBoxFinEquiv r D.length).symm a))
    AdjoinRoot.mk (modulus lower)
      (decode (frontierFieldSlot lower.length
        (hsNodeBatchProgram r
          (wirePair lower (wirePair D (wirePair (List.replicate N true)
            (wirePair (List.replicate k true) coeffWords.flatten))))) j.val)) =
      MvPolynomial.eval
        (node (canonicalGridTupleEmbedding bits hcap hk) j)
        (decodeHSCoefficientBox
          (fun a => AdjoinRoot.mk (modulus lower) (decode (coeffs a)))) := by
  let bits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  let coeffWords := List.ofFn (fun a : Fin ((D.length + 1) ^ r) =>
    coeffs ((hsCoefficientBoxFinEquiv r D.length).symm a))
  let points : Fin r → List Bool := fun i =>
    gridDigitProgram i.val (wirePair lower
      (wirePair (List.replicate N true) (List.replicate j.val true)))
  have hpwidth : ∀ i, (points i).length = lower.length := by
    intro i
    simp [points, gridDigitProgram, frontierHSNodeDigit]
  have hvlen : (hsCoeffBoxEvalProgram r
      (wirePair lower (wirePair D (wirePair
        (hsNodePointProgram r lower (List.replicate N true)
          (List.replicate j.val true)) coeffWords.flatten)))).length ≤
      lower.length := by
    simpa only [wirePairPrefix_wirePair] using hsCoeffBoxEvalProgram_length_le r
      (wirePair lower (wirePair D (wirePair
        (hsNodePointProgram r lower (List.replicate N true)
          (List.replicate j.val true)) coeffWords.flatten)))
  have hbatchBlock := hsNodeBatchProgram_block r lower D
    (List.replicate N true) (List.replicate k true)
    coeffWords.flatten (⟨j.val, by simp⟩)
  change AdjoinRoot.mk (modulus lower)
    (decode (frontierFieldSlot lower.length
      (hsNodeBatchProgram r
        (wirePair lower (wirePair D (wirePair (List.replicate N true)
          (wirePair (List.replicate k true) coeffWords.flatten))))) j.val)) = _
  rw [hbatchBlock]
  rw [decode_padCoefficientWord lower.length _ hvlen]
  rw [hsNodePointProgram_eq_flatten]
  change AdjoinRoot.mk (modulus lower)
    (decode (hsCoeffBoxEvalProgram r
      (wirePair lower (wirePair D (wirePair (List.ofFn points).flatten
        coeffWords.flatten))))) = _
  have hvalue := hsCoeffBoxEvalProgram_reflect r lower D points coeffs hpwidth hcoeffs
  rw [hvalue]
  have hpointsEq :
      (fun i : Fin r => AdjoinRoot.mk (modulus lower) (decode (points i))) =
        node (canonicalGridTupleEmbedding bits hcap hk) j := by
    funext i
    change AdjoinRoot.mk (modulus lower)
      (decode (gridDigitProgram i.val (wirePair lower
        (wirePair (List.replicate N true) (List.replicate j.val true))))) = _
    erw [gridDigitProgram_canonicalGridTupleEmbedding lower bits hN hcap hk j i]
    change bits (bits.symm
      (node (canonicalGridTupleEmbedding bits hcap hk) j i)) = _
    rw [Equiv.apply_symm_apply]
  rw [hpointsEq]

end
end PCP.HarshaSudan
