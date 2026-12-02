import ForMathlib.Combinatorics.FirstMatchScan
import PCP.HarshaSudan.Encoded.Graph.CandidateAdvance
import PCP.HarshaSudan.Encoded.Graph.FrontierSearch
import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.Encoded.BinaryField.PrimitiveOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import UniqueGames.DKKMS.WirePairReader

/-!
# Searching the Galois graph

The reduction of Harsha–Sudan, *Small PCPs with low query complexity* (Proposition 23), needs to
invert the embedding of the extended de Bruijn graph into `𝔽^(m+1)` in polynomial time.
`graphSearchProgram` scans the candidate vertices `(w, j)` (word, then layer below `5n`) in the
order of `activeVertexCandidates` and returns the first one whose embedded image equals a target
vector, together with a found flag. It is in `FP`; `graphSearchProgram_reflect` identifies its
output with the first hit of `List.find?` over `activeVertexCandidates`, and
`graphSearchProgram_field_reflect` with `activeVertexSearch` for the field embedding.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial


open UniqueGames.DKKMS


/-- The test whether a candidate vertex maps to the target: on `wirePair control (wirePair word layer)`,
with `control = wirePair (wirePair outer (wirePair beta (wirePair inner m))) (wirePair target limit)`, it returns
`[true]` exactly when the embedded image of the vertex `(word, layer)` equals `target`
(`embeddedVectorTestProgram`). -/
def graphCandidatePassProgram (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let candidate := wirePairSuffix z
  let geometry := wirePairPrefix control
  let outer := wirePairPrefix geometry
  let beta := wirePairPrefix (wirePairSuffix geometry)
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
  let m := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  embeddedVectorTestProgram
    (wirePair (wirePair outer (wirePair beta (wirePair inner (wirePair m
      (wirePair (wirePairSuffix candidate) (wirePairPrefix candidate))))))
      (wirePairPrefix (wirePairSuffix control)))

theorem frontierGraphCandidatePass_eq_legacy (outer beta inner : List Bool)
    (m layer limit : ℕ) (word target : List Bool) :
    [frontierGraphCandidatePass outer beta inner m layer word target] =
      graphCandidatePassProgram
        (wirePair (wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
          (wirePair target (List.replicate limit false))) (wirePair word (List.replicate layer false))) := by
  simp only [graphCandidatePassProgram, embeddedVectorTestProgram, embeddedVectorProgram_eq, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate, frontierGraphCandidatePass,
    frontierEmbeddedVector, frontierEmbeddedVector_prefix_eq]

/-- One step of the first-hit scan. The state is `wirePair (wirePair found done) candidate`. Once
`found` or `done` is set the state is kept; otherwise the step stops with `found` when the
candidate passes `graphCandidatePassProgram`, stops without it when the layer limit is empty or the
candidate is the last one, and otherwise advances to the next candidate
(`graphScanStep_eq`). The fold's remaining input, the second component of the input, is not
read. -/
def graphScanStep (z : List Bool) : List Bool :=
  let control := wirePairPrefix (wirePairPrefix z)
  let state := wirePairSuffix (wirePairPrefix z)
  let flags := wirePairPrefix state
  let candidate := wirePairSuffix state
  let word := wirePairPrefix candidate
  let layer := wirePairSuffix candidate
  let limit := wirePairSuffix (wirePairSuffix control)
  if (wirePairPrefix flags).headD false || (wirePairSuffix flags).headD false then state
  else if limit.isEmpty then wirePair (wirePair [false] [true]) candidate
  else if (graphCandidatePassProgram (wirePair control candidate)).headD false then
    wirePair (wirePair [true] [true]) candidate
  else if frontierCandidateNextWord word = List.replicate word.length false ∧
      limit.length ≤ layer.length + 1 then
    wirePair (wirePair [false] [true]) candidate
  else wirePair (wirePair [false] [false])
    (graphCandidateAdvanceProgram (wirePair word (wirePair layer limit)))


theorem graphScanStep_eq (control word layer tail : List Bool) (found done : Bool) :
    let limit := wirePairSuffix (wirePairSuffix control)
    let passes := (graphCandidatePassProgram (wirePair control (wirePair word layer))).headD false
    let empty := limit.length = 0
    let terminal := frontierCandidateNextWord word = List.replicate word.length false ∧
      limit.length ≤ layer.length + 1
    graphScanStep (wirePair (wirePair control (wirePair (wirePair [found] [done]) (wirePair word layer))) tail) =
      if found || done then wirePair (wirePair [found] [done]) (wirePair word layer)
      else if empty then wirePair (wirePair [false] [true]) (wirePair word layer)
      else if passes then wirePair (wirePair [true] [true]) (wirePair word layer)
      else if terminal then wirePair (wirePair [false] [true]) (wirePair word layer)
      else wirePair (wirePair [false] [false])
        (graphCandidateAdvanceProgram (wirePair word (wirePair layer limit))) := by
  dsimp only
  simp only [graphScanStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.headD_cons]
  generalize wirePairSuffix (wirePairSuffix control) = limit
  cases limit <;> rfl


/-- The initial scan state: the all-zero word of length `n = |inner| · m`, layer zero, and neither
flag set. -/
def graphScanInit (z : List Bool) : List Bool :=
  let geometry := wirePairPrefix (wirePairPrefix z)
  let graph := wirePairSuffix (wirePairSuffix geometry)
  let width := List.replicate ((wirePairPrefix graph).length * (wirePairSuffix graph).length) false
  wirePair (wirePair [false] [false]) (wirePair width [])

/-- Run the Frontier graph scan for the number of steps carried by the fuel word. -/
def graphSearchProgram (z : List Bool) : List Bool :=
  frontierGraphSearchProgram z

/-- Iterate the packed scan step once per fuel bit. -/
def graphScanFold (initial control : List Bool) : List Bool → List Bool
  | [] => initial
  | _ :: rest => graphScanStep (wirePair (wirePair control (graphScanFold initial control rest)) rest)


theorem frontierGraphScanStep_eq_legacy (outer beta inner target : List Bool)
    (m limit : ℕ) (state : FrontierGraphScanState) (tail : List Bool) :
    let control := wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
      (wirePair target (List.replicate limit false))
    frontierGraphScanPacket (frontierGraphScanStep ((outer, beta), inner, m, target, limit) state) =
      graphScanStep (wirePair (wirePair control (frontierGraphScanPacket state)) tail) := by
  rcases state with ⟨found, done, word, layer⟩
  have hzero (w : List Bool) :
      w.foldl Bool.or false = false ↔ w = List.replicate w.length false := by
    have ht (w : List Bool) : w.foldl Bool.or true = true := by
      induction w with
      | nil => rfl
      | cons b w ih => simpa using ih
    induction w with
    | nil => simp
    | cons b w ih =>
      cases b
      · simp [List.replicate_succ, ih]
      · simp [List.replicate_succ, ht]
  have hterminal :
      ((frontierCandidateNextWord word = List.replicate word.length false) ∧
        limit ≤ layer + 1) ↔
      (decide (limit ≤ layer + 1) && !(frontierCandidateNextWord word).foldl Bool.or false) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hzero,
      frontierCandidateNextWord_length]
    exact and_comm
  dsimp only
  change _ = graphScanStep (wirePair (wirePair _ (wirePair (wirePair [found] [done])
    (wirePair word (List.replicate layer false)))) tail)
  rw [graphScanStep_eq]
  simp only [wirePairSuffix_wirePair, List.length_replicate,
    ← frontierGraphCandidatePass_eq_legacy, List.headD_cons, hterminal]
  simp only [frontierGraphScanStep, decide_eq_true_eq]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact congrArg (fun p => wirePair (wirePair [false] [false]) p)
            (frontierGraphCandidateAdvance_eq_legacy word layer limit)

theorem frontierGraphScanStep_preserves (control : FrontierGraphScanControl)
    (state : FrontierGraphScanState) (hl : state.2.2.2 ≤ control.2.2.2.2) :
    (frontierGraphScanStep control state).2.2.1.length = state.2.2.1.length ∧
      (frontierGraphScanStep control state).2.2.2 ≤ control.2.2.2.2 := by
  rcases control with ⟨⟨outer, beta⟩, inner, m, target, limit⟩
  rcases state with ⟨found, done, word, layer⟩
  simp only [frontierGraphScanStep]
  split <;> try exact ⟨rfl, hl⟩
  split <;> try exact ⟨rfl, hl⟩
  split <;> try exact ⟨rfl, hl⟩
  split <;> try exact ⟨rfl, hl⟩
  unfold frontierGraphCandidateAdvance
  split
  · simp
  · exact ⟨rfl, by change layer + 1 ≤ limit; omega⟩

theorem frontierGraphSearch_eq_scanFold (outer beta inner target fuel : List Bool) (m limit : ℕ) :
    let control := wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
      (wirePair target (List.replicate limit false))
    let initial : FrontierGraphScanState :=
      (false, false, List.replicate (inner.length * m) false, 0)
    frontierGraphScanPacket (frontierGraphSearch ((outer, beta), inner, m, target, limit) fuel.length) =
      graphScanFold (frontierGraphScanPacket initial) control fuel := by
  induction fuel with
  | nil => rfl
  | cons b fuel ih =>
    simp only [List.length_cons, frontierGraphSearch, Function.iterate_succ_apply', graphScanFold]
    rw [← ih]
    exact frontierGraphScanStep_eq_legacy outer beta inner target m limit _ fuel


theorem frontierGraphSearch_eq_legacy (outer beta inner target fuel : List Bool) (m limit : ℕ) :
    let control := wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
      (wirePair target (List.replicate limit false))
    frontierGraphScanPacket (frontierGraphSearch ((outer, beta), inner, m, target, limit) fuel.length) =
      graphSearchProgram (wirePair control fuel) := by
  simp only [graphSearchProgram, frontierGraphSearchProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate]


theorem graphCandidateAdvanceProgram_length (word layer limit : List Bool)
    (hl : layer.length ≤ limit.length) :
    (graphCandidateAdvanceProgram (wirePair word (wirePair layer limit))).length ≤
      2 * word.length + limit.length + 2 := by
  simp only [graphCandidateAdvanceProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  split
  · simp only [wirePair_length, frontierCandidateNextWord_eq_legacy,
      PCP.HarshaSudan.primitiveModulusCounterNextWord_length, List.length_nil]
    omega
  · simp only [wirePair_length, List.length_cons] at *
    omega


theorem graphScanStep_length (control word layer tail : List Bool) (found done : Bool)
    (hl : layer.length ≤ (wirePairSuffix (wirePairSuffix control)).length) :
    (graphScanStep (wirePair (wirePair control (wirePair (wirePair [found] [done])
      (wirePair word layer))) tail)).length ≤
      2 * word.length + (wirePairSuffix (wirePairSuffix control)).length + 14 := by
  rw [graphScanStep_eq]
  split_ifs <;> simp only [wirePair_length, List.length_cons, List.length_nil]
  all_goals try omega
  have ha := graphCandidateAdvanceProgram_length word layer
    (wirePairSuffix (wirePairSuffix control)) hl
  omega

theorem graphCandidateWord_terminal (n w : ℕ) (hw : w < 2 ^ n) :
    PCP.HarshaSudan.primitiveModulusCounterNextWord (List.ofFn (PCP.BenSassonSudan.wordOfNat n w)) =
      List.replicate n false ↔ w + 1 = 2 ^ n := by
  simp only [primitiveModulusCounterNextWord, frontierCandidateNextWord, List.length_ofFn,
    binaryValue_wordOfNat n w hw]
  have hz : Cslib.BitString.lowBits n 0 = List.replicate n false := by
    simpa using Cslib.BitString.lowBits_lsbValue (List.replicate n false)
  constructor
  · intro h
    have hbits := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_replicate] at hbits
    by_contra hne
    have hv := Cslib.BitString.lsbValue_lowBits (n := n) (x := w + 1) (by omega)
    rw [hbits, Cslib.BitString.lsbValue_replicate_false] at hv
    omega
  · intro h
    rw [h, ← Cslib.BitString.lowBits_mod_two_pow, Nat.mod_self, hz, List.reverse_replicate]

theorem graphCandidates_eq_ofFn (n : ℕ) (hn : 0 < n) :
    PCP.HarshaSudan.activeVertexCandidates n =
      List.ofFn (fun r : Fin (2 ^ n * (5 * n)) =>
        (PCP.BenSassonSudan.wordOfNat n (r.val / (5 * n)),
          (⟨r.val % (5 * n), by
            have h := Nat.mod_lt r.val (show 0 < 5 * n by omega)
            omega⟩ : Fin (5 * n + 1)))) := by
  have hrange : List.ofFn (fun i : Fin (2 ^ n) => i.val) = List.range (2 ^ n) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp
  rw [PCP.HarshaSudan.activeVertexCandidates, ← hrange, List.ofFn_mul]
  simp only [List.ofFn_eq_map, List.flatMap_map]
  congr 1
  funext i
  apply congrArg (List.map · (List.finRange (5 * n)))
  funext j
  simp [Nat.add_div, Nat.div_eq_of_lt j.isLt, Nat.add_mod, Nat.mod_eq_of_lt j.isLt,
    Nat.not_le_of_lt j.isLt, show 0 < 5 * n by omega]

theorem graphCandidates_find_take_succ (n i : ℕ) (hn : 0 < n)
    (hi : i < 2 ^ n * (5 * n)) (p : ExtendedDeBruijnVertex n → Bool) :
    let v : ExtendedDeBruijnVertex n :=
      (PCP.BenSassonSudan.wordOfNat n (i / (5 * n)), ⟨i % (5 * n), by
        have h := Nat.mod_lt i (show 0 < 5 * n by omega)
        omega⟩)
    ((PCP.HarshaSudan.activeVertexCandidates n).take (i + 1)).find? p =
      (((PCP.HarshaSudan.activeVertexCandidates n).take i).find? p).orElse
        (fun _ => if p v then some v else none) := by
  have hlen : i < (PCP.HarshaSudan.activeVertexCandidates n).length := by
    rw [PCP.HarshaSudan.activeVertexCandidates_length]
    exact hi
  simpa only [graphCandidates_eq_ofFn n hn, List.getElem_ofFn] using
    ForMathlib.find?_take_succ (PCP.HarshaSudan.activeVertexCandidates n) p i hlen

theorem graphCandidateAdvanceProgram_index (n i : ℕ) (hn : 0 < n)
    (hi : i + 1 < 2 ^ n * (5 * n)) :
    graphCandidateAdvanceProgram
      (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n (i / (5 * n))))
        (wirePair (List.replicate (i % (5 * n)) false) (List.replicate (5 * n) false))) =
      wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n ((i + 1) / (5 * n))))
        (List.replicate ((i + 1) % (5 * n)) false) := by
  have hp : 0 < 5 * n := by omega
  have hone : 1 < 5 * n := by omega
  have hdiv : (i + 1) / (5 * n) = i / (5 * n) +
      if 5 * n ≤ i % (5 * n) + 1 then 1 else 0 := by
    rw [Nat.add_div hp]
    simp [Nat.div_eq_of_lt hone, Nat.mod_eq_of_lt hone]
  have hmod : (i + 1) % (5 * n) = (i % (5 * n) + 1) % (5 * n) := by
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt hone]
  have hnext : 5 * n ≤ i % (5 * n) + 1 → i / (5 * n) + 1 < 2 ^ n := by
    intro hc
    have hd := (Nat.div_lt_iff_lt_mul hp).mpr hi
    rw [hdiv, ite_eq_left hc] at hd
    exact hd
  rw [graphCandidateAdvanceProgram_reflect n (i / (5 * n)) (i % (5 * n)) hnext,
    hdiv, hmod]
  by_cases hc : i % (5 * n) + 1 < 5 * n
  · simp [hc, Nat.not_le_of_lt hc, Nat.mod_eq_of_lt hc]
  · have heq : i % (5 * n) + 1 = 5 * n := by
      have hm := Nat.mod_lt i hp
      omega
    simp [heq]

theorem graphScanTerminal_index (n i : ℕ) (hn : 0 < n)
    (hi : i < 2 ^ n * (5 * n)) :
    (frontierCandidateNextWord
      (List.ofFn (PCP.BenSassonSudan.wordOfNat n (i / (5 * n)))) = List.replicate n false ∧
      5 * n ≤ i % (5 * n) + 1) ↔
      i + 1 = 2 ^ n * (5 * n) := by
  have hp : 0 < 5 * n := by omega
  have hone : 1 < 5 * n := by omega
  have hq : i / (5 * n) < 2 ^ n := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have hr := Nat.mod_lt i hp
  rw [frontierCandidateNextWord_eq_legacy, graphCandidateWord_terminal n (i / (5 * n)) hq]
  constructor
  · rintro ⟨hqend, hrend⟩
    have hre : i % (5 * n) + 1 = 5 * n := by omega
    have hsum := Nat.mod_add_div i (5 * n)
    rw [← hqend, Nat.add_mul, Nat.one_mul] 
    rw [Nat.mul_comm (5 * n) (i / (5 * n))] at hsum
    omega
  · intro hend
    have hdiv : (i + 1) / (5 * n) = i / (5 * n) +
        if 5 * n ≤ i % (5 * n) + 1 then 1 else 0 := by
      rw [Nat.add_div hp]
      simp [Nat.div_eq_of_lt hone, Nat.mod_eq_of_lt hone]
    rw [hend] at hdiv
    simp only [Nat.mul_div_cancel _ hp] at hdiv
    split_ifs at hdiv with hc
    · exact ⟨hdiv.symm, hc⟩
    · omega

attribute [local irreducible] graphCandidatePassProgram graphScanStep graphCandidateAdvanceProgram

theorem graphScanFold_invariant (n : ℕ) (control : List Bool) (hn : 0 < n)
    (hlimit : wirePairSuffix (wirePairSuffix control) = List.replicate (5 * n) false)
    (i : ℕ) (hi : i ≤ 2 ^ n * (5 * n)) :
    let p : ExtendedDeBruijnVertex n → Bool := fun v =>
      (graphCandidatePassProgram
        (wirePair control (wirePair (List.ofFn v.1) (List.replicate v.2.val false)))).headD false
    graphScanFold
      (wirePair (wirePair [false] [false]) (wirePair (List.replicate n false) []))
      control (List.replicate i false) =
      match ((PCP.HarshaSudan.activeVertexCandidates n).take i).find? p with
      | some v => wirePair (wirePair [true] [true])
          (wirePair (List.ofFn v.1) (List.replicate v.2.val false))
      | none => wirePair (wirePair [false] [decide (i = 2 ^ n * (5 * n))])
          (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n
            (min i (2 ^ n * (5 * n) - 1) / (5 * n))))
            (List.replicate (min i (2 ^ n * (5 * n) - 1) % (5 * n)) false)) := by
  let total := 2 ^ n * (5 * n)
  let candidates := PCP.HarshaSudan.activeVertexCandidates n
  let p (v : ExtendedDeBruijnVertex n) :=
    (graphCandidatePassProgram
      (wirePair control (wirePair (List.ofFn v.1) (List.replicate v.2.val false)))).headD false
  let scan (j : ℕ) := graphScanFold
    (wirePair (wirePair [false] [false]) (wirePair (List.replicate n false) []))
    control (List.replicate j false)
  let pending (j : ℕ) := wirePair (wirePair [false] [decide (j = total)])
    (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n (min j (total - 1) / (5 * n))))
      (List.replicate (min j (total - 1) % (5 * n)) false))
  let found (v : ExtendedDeBruijnVertex n) := wirePair (wirePair [true] [true])
    (wirePair (List.ofFn v.1) (List.replicate v.2.val false))
  have hlength : candidates.length = total := PCP.HarshaSudan.activeVertexCandidates_length n
  have htotal : 0 < total := Nat.mul_pos (by positivity) (by omega)
  have hi' : i ≤ candidates.length := by rwa [hlength]
  have scan_succ (j : ℕ) : scan (j + 1) = graphScanStep (wirePair (wirePair control (scan j))
      (List.replicate j false)) := by
    simp only [scan, List.replicate_succ, graphScanFold]
  change scan i = _
  refine (ForMathlib.firstMatchScan_eq_find?_take candidates p scan pending found ?_ ?_ ?_ i hi').trans ?_
  · have hzero : ¬ 0 = total := htotal.ne
    simp only [scan, pending, List.replicate_zero, graphScanFold,
      Nat.min_eq_left (Nat.zero_le _), Nat.zero_div, Nat.zero_mod, hzero, decide_false,
      wordOfNat_lowBits]
    have hbits : (0 : ℕ).testBit = fun _ => false := funext Nat.zero_testBit
    simp only [Cslib.BitString.lowBits, hbits, List.map_const', List.length_range,
      List.reverse_replicate]
  · intro j _ v hprev
    rw [scan_succ, hprev]
    simp only [found, graphScanStep_eq, Bool.true_or, ite_true]
  · intro j hj hprev
    have hj' : j < total := by rwa [← hlength]
    have hcandidate :
        candidates[j] =
          (PCP.BenSassonSudan.wordOfNat n (j / (5 * n)), ⟨j % (5 * n), by
            have h := Nat.mod_lt j (show 0 < 5 * n by omega)
            omega⟩) := by
      simp [candidates, graphCandidates_eq_ofFn n hn]
    have hjmin : min j (total - 1) = j := by omega
    have hjne := hj'.ne
    rw [scan_succ, hprev, hcandidate]
    simp only [pending, hjmin, hjne, decide_false, graphScanStep_eq, Bool.false_or,
      Bool.false_eq_true, ite_false, hlimit, List.length_replicate,
      (show ¬ 5 * n = 0 by omega)]
    dsimp only [p, found]
    by_cases hpass : (graphCandidatePassProgram (wirePair control
        (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n (j / (5 * n))))
          (List.replicate (j % (5 * n)) false)))).headD false = true
    · simp only [hpass, ite_true]
    · simp only [hpass, List.length_ofFn, graphScanTerminal_index n j hn hj']
      by_cases hend : j + 1 = total
      · have hminnext : min (j + 1) (total - 1) = j := by omega
        rw [hminnext]
        simp only [total] at hend
        simp only [total, hend, ite_true, decide_true]
      · have hnext : j + 1 < total := by omega
        have hminnext : min (j + 1) (total - 1) = j + 1 := by omega
        rw [hminnext]
        simp only [total] at hend
        simp only [total, hend, ite_false, decide_false]
        rw [graphCandidateAdvanceProgram_index n j hn hnext]
  · change ((candidates.take i).find? p).elim (pending i) found =
      (match (candidates.take i).find? p with
      | some v => found v
      | none => pending i)
    cases (candidates.take i).find? p <;> rfl

theorem graphScanFold_saturated (n : ℕ) (control : List Bool) (hn : 0 < n)
    (hlimit : wirePairSuffix (wirePairSuffix control) = List.replicate (5 * n) false)
    (k : ℕ) :
    graphScanFold
      (wirePair (wirePair [false] [false]) (wirePair (List.replicate n false) []))
      control (List.replicate (2 ^ n * (5 * n) + k) false) =
    graphScanFold
      (wirePair (wirePair [false] [false]) (wirePair (List.replicate n false) []))
      control (List.replicate (2 ^ n * (5 * n)) false) := by
  have hfull := graphScanFold_invariant n control hn hlimit
    (2 ^ n * (5 * n)) (by omega)
  dsimp only at hfull
  have htake : (PCP.HarshaSudan.activeVertexCandidates n).take (2 ^ n * (5 * n)) =
      PCP.HarshaSudan.activeVertexCandidates n := by
    apply List.take_of_length_le
    rw [PCP.HarshaSudan.activeVertexCandidates_length]
  rw [htake] at hfull
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ n * (5 * n) + (k + 1) = (2 ^ n * (5 * n) + k) + 1 by omega,
      List.replicate_succ, graphScanFold, ih]
    rw [hfull]
    cases hfind : (PCP.HarshaSudan.activeVertexCandidates n).find? (fun v =>
      (graphCandidatePassProgram
        (wirePair control (wirePair (List.ofFn v.1) (List.replicate v.2.val false)))).headD false) with
    | some v =>
      rw [graphScanStep_eq]
      simp only [Bool.true_or, ite_true]
    | none =>
      simp only [decide_true]
      rw [graphScanStep_eq]
      simp only [Bool.false_or, ite_true]

/-- With at least `2^n · 5n` steps of fuel (`n = m · |inner|`), `graphSearchProgram` returns the
first candidate in `activeVertexCandidates n` that passes `graphCandidatePassProgram`, with both
flags set, or the last candidate with only `done` set if there is none. -/
theorem graphSearchProgram_reflect (outer beta inner target : List Bool) (m fuel : ℕ)
    (hn : 0 < m * inner.length) (hcap : 2 ^ (m * inner.length) * (5 * (m * inner.length)) ≤ fuel) :
    let n := m * inner.length
    let control := wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
      (wirePair target (List.replicate (5 * n) false))
    let p : ExtendedDeBruijnVertex n → Bool := fun v =>
      (graphCandidatePassProgram
        (wirePair control (wirePair (List.ofFn v.1) (List.replicate v.2.val false)))).headD false
    graphSearchProgram (wirePair control (List.replicate fuel false)) =
      match (PCP.HarshaSudan.activeVertexCandidates n).find? p with
      | some v => wirePair (wirePair [true] [true])
          (wirePair (List.ofFn v.1) (List.replicate v.2.val false))
      | none => wirePair (wirePair [false] [true])
          (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n
            ((2 ^ n * (5 * n) - 1) / (5 * n))))
            (List.replicate ((2 ^ n * (5 * n) - 1) % (5 * n)) false)) := by
  let n := m * inner.length
  let control := wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
    (wirePair target (List.replicate (5 * n) false))
  have hlimit : wirePairSuffix (wirePairSuffix control) = List.replicate (5 * n) false := by
    simp only [control, wirePairSuffix_wirePair]
  dsimp only
  rw [← frontierGraphSearch_eq_legacy, frontierGraphSearch_eq_scanFold]
  simp only [frontierGraphScanPacket, Nat.mul_comm inner.length m, List.length_replicate,
    List.replicate_zero]
  have hfuel : fuel = 2 ^ n * (5 * n) + (fuel - 2 ^ n * (5 * n)) := by
    change 2 ^ n * (5 * n) ≤ fuel at hcap
    omega
  change graphScanFold
    (wirePair (wirePair [false] [false]) (wirePair (List.replicate n false) []))
    control (List.replicate fuel false) = _
  rw [hfuel, graphScanFold_saturated n control hn hlimit]
  rw [graphScanFold_invariant n control hn hlimit (2 ^ n * (5 * n)) (by omega)]
  have htake : (PCP.HarshaSudan.activeVertexCandidates n).take (2 ^ n * (5 * n)) =
      PCP.HarshaSudan.activeVertexCandidates n := by
    apply List.take_of_length_le
    rw [PCP.HarshaSudan.activeVertexCandidates_length]
  rw [htake]
  simp only [decide_true, Nat.min_eq_right (Nat.sub_le _ _)]
  rfl

open Polynomial in
/-- `graphSearchProgram_reflect` for a target vector `y` in `𝔽^(m+1)`, where `𝔽` is the field with
modulus `outer`: the program returns the vertex found by `activeVertexSearch` for the embedding
`homogeneousExtendedEncode`, mapped into `𝔽` through the root `beta` of `inner`. -/
theorem graphSearchProgram_field_reflect (outer beta inner : List Bool)
    [DecidableEq (AdjoinRoot (modulus outer))]
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (m fuel : ℕ) (hn : 0 < m * inner.length)
    (hcap : 2 ^ (m * inner.length) * (5 * (m * inner.length)) ≤ fuel)
    (y : Fin (m + 1) → Fin outer.length → Bool) :
    let n := m * inner.length
    let control := wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
      (wirePair (List.ofFn (fun i => List.ofFn (y i))).flatten (List.replicate (5 * n) false))
    let e : ExtendedDeBruijnVertex n → Fin (m + 1) → AdjoinRoot (modulus outer) :=
      fun v i => AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
        (homogeneousExtendedEncode (modulus inner) m inner.length v i)
    graphSearchProgram (wirePair control (List.replicate fuel false)) =
      match PCP.HarshaSudan.activeVertexSearch n e
          (fun i => AdjoinRoot.mk (modulus outer) (decode (List.ofFn (y i)))) with
      | some v => wirePair (wirePair [true] [true])
          (wirePair (List.ofFn v.1) (List.replicate v.2.val false))
      | none => wirePair (wirePair [false] [true])
          (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n
            ((2 ^ n * (5 * n) - 1) / (5 * n))))
            (List.replicate ((2 ^ n * (5 * n) - 1) % (5 * n)) false)) := by
  classical
  dsimp only
  rw [graphSearchProgram_reflect outer beta inner
    (List.ofFn (fun i => List.ofFn (y i))).flatten m fuel hn hcap]
  unfold PCP.HarshaSudan.activeVertexSearch
  have hpred : (fun v : ExtendedDeBruijnVertex (m * inner.length) =>
      (graphCandidatePassProgram (wirePair
        (wirePair (wirePair outer (wirePair beta (wirePair inner (List.replicate m false))))
          (wirePair (List.ofFn (fun i => List.ofFn (y i))).flatten
            (List.replicate (5 * (m * inner.length)) false)))
        (wirePair (List.ofFn v.1) (List.replicate v.2.val false)))).headD false) =
      (fun v => decide ((fun i => AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
        (homogeneousExtendedEncode (modulus inner) m inner.length v i)) =
        (fun i => AdjoinRoot.mk (modulus outer) (decode (List.ofFn (y i)))))) := by
    funext v
    simp only [graphCandidatePassProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    have hflag : ∀ flag : List Bool, flag = [true] ∨ flag = [false] →
        (flag.headD false = true ↔ flag = [true]) := by
      intro flag h
      rcases h with h | h <;> simp [h]
    apply Bool.eq_iff_iff.mpr
    rw [hflag _ (embeddedVectorTestProgram_flag _)]
    have href := embeddedVectorTestProgram_reflect outer beta inner hroot m v y
    dsimp only at href
    refine href.trans ?_
    simp only [decide_eq_true_eq, funext_iff]
  rw [hpred]

end BinaryPolynomial
end
end PCP.HarshaSudan
