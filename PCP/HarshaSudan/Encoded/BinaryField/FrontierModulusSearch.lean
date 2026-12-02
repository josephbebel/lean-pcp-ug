import ForMathlib.Combinatorics.FirstMatchScan
import PCP.HarshaSudan.Encoded.BinaryField.FrontierIrreducibility
import PCP.HarshaSudan.Encoded.BinaryField.FrontierPrimitiveOrder
import PCP.HarshaSudan.BinaryField.FrontierCounter
import PCP.HarshaSudan.BinaryField.ModulusSearch

/-! Bounded Frontier search for the first primitive binary modulus. -/

namespace PCP.HarshaSudan

/-- Extending the scanned prefix by one candidate tests exactly the candidate of index `i`. -/
theorem primitiveModulusWords_find_take_succ (e i : ℕ) (hi : i < 2 ^ e) :
    ((primitiveModulusWords e).take (i + 1)).find? (primitiveModulusPass e) =
      (((primitiveModulusWords e).take i).find? (primitiveModulusPass e)).orElse
        (fun _ => if primitiveModulusPass e ((boolFunIndex e).symm ⟨i, hi⟩)
          then some ((boolFunIndex e).symm ⟨i, hi⟩) else none) := by
  have hlen : i < (primitiveModulusWords e).length := by
    rw [primitiveModulusWords_length]
    exact hi
  simpa only [primitiveModulusWords, List.getElem_map, List.getElem_finRange, Fin.cast_mk] using
    ForMathlib.find?_take_succ (primitiveModulusWords e) (primitiveModulusPass e) i hlen

/-- Retain the first primitive modulus or increment the candidate after a failed test. -/
def frontierPrimitiveModulusStep (cap : ℕ) (state : Bool × List Bool) : Bool × List Bool :=
  let passed := BinaryPolynomial.frontierIrreducible state.2 cap &&
    BinaryPolynomial.frontierPrimitiveOrder state.2 cap
  let found := state.1 || passed
  (found, if found then state.2 else frontierCandidateNextWord state.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimitiveModulusStep_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × Bool × List Bool => frontierPrimitiveModulusStep p.1 p.2)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encBool encBits))
      (Turing.MultiTapeTM.encPair encBool encBits) := by
  let state := Turing.MultiTapeTM.encPair encBool encBits
  have hs := snd encUnary state
  have hw := hs.snd'
  have harg := hw.prod (fst encUnary state)
  have hp := bool_and' (BinaryPolynomial.frontierIrreducible_computableInPolyTime.comp harg)
    (BinaryPolynomial.frontierPrimitiveOrder_computableInPolyTime.comp harg)
  have hf := bool_or.comp (hs.fst'.prod hp)
  exact hf.prod (ComputableInPolyTime.ite hf hw (frontierCandidateNextWord_computableInPolyTime.comp hw))

/-- Search one bounded cycle for a primitive monic modulus, returning its lower coefficients. -/
def frontierPrimitiveModulusSearch (degree cap : ℕ) : List Bool :=
  ((frontierPrimitiveModulusStep cap)^[min cap (2 ^ degree)]
    (false, List.replicate degree false)).2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimitiveModulusSearch_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => frontierPrimitiveModulusSearch p.1 p.2)
      (Turing.MultiTapeTM.encPair encUnary encUnary) encBits := by
  have hd := fst encUnary encUnary
  have hc := snd encUnary encUnary
  have hn := binary_min_unary' hc (binary_pow' (const 2) hd)
  have hi := (const (encOut := encBool) false).prod ((bitsReplicate false).comp hd)
  have h := iterateWith_of_bounded_growth hc hn hi frontierPrimitiveModulusStep_computableInPolyTime
    (.const 0) (fun p ⟨found, word⟩ => by
      simp only [frontierPrimitiveModulusStep, Turing.MultiTapeTM.length_encPair, encBits_apply,
        encBool_apply, List.length_singleton, Nat.add_zero]
      split <;> simp)
  exact h.snd'

theorem frontierPrimitiveModulusSearch_length (degree cap : ℕ) :
    (frontierPrimitiveModulusSearch degree cap).length = degree := by
  have width (s : Bool × List Bool) :
      (frontierPrimitiveModulusStep cap s).2.length = s.2.length := by
    simp only [frontierPrimitiveModulusStep]
    split <;> simp
  have go (n : ℕ) :
      (((frontierPrimitiveModulusStep cap)^[n]) (false, List.replicate degree false)).2.length =
        degree := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', width, ih]
  exact go _

theorem frontierPrimitiveModulusSearch_reflect (degree cap : ℕ)
    (he : 0 < degree) (hc : 2 ^ degree ≤ cap) :
    frontierPrimitiveModulusSearch degree cap ++ [true] =
      (primitiveModulusSearch degree).getD [] := by
  let test (word : List Bool) :=
    BinaryPolynomial.frontierIrreducible word cap &&
      BinaryPolynomial.frontierPrimitiveOrder word cap
  have test_eq : (fun bits : Fin degree → Bool => test (List.ofFn bits)) =
      primitiveModulusPass degree := by
    funext bits
    have hc' : 2 ^ (List.ofFn bits).length ≤ cap := by simpa only [List.length_ofFn] using hc
    have he' : 0 < (List.ofFn bits).length := by simpa only [List.length_ofFn] using he
    dsimp only [test]
    rw [BinaryPolynomial.frontierIrreducible_reflect _ _ hc',
      Bool.eq_iff_iff.mpr (BinaryPolynomial.frontierPrimitiveOrder_reflect _ _ he' hc')]
    simp [primitiveModulusPass, irreducibleWord, hasProperMonicDivisor,
      primitiveModulusWord, List.length_ofFn]
  obtain ⟨bits, hsearch, _⟩ := primitiveModulusSearch_spec degree he
  have hex : ∃ selected, (primitiveModulusWords degree).find? (primitiveModulusPass degree) =
      some selected := by
    cases hh : (primitiveModulusWords degree).find? (primitiveModulusPass degree) with
    | none => simp [primitiveModulusSearch, hh] at hsearch
    | some selected => exact ⟨selected, rfl⟩
  obtain ⟨selected, hfind⟩ := hex
  have hfull : ((primitiveModulusWords degree).take (2 ^ degree)).find?
      (primitiveModulusPass degree) = some selected := by
    rw [← primitiveModulusWords_length degree, List.take_length]
    exact hfind
  have hstate := frontierCandidateScan_eq_find?_take degree test (2 ^ degree) le_rfl
  rw [test_eq, hfull] at hstate
  change (frontierPrimitiveModulusStep cap)^[2 ^ degree]
    (false, List.replicate degree false) = (true, List.ofFn selected) at hstate
  unfold frontierPrimitiveModulusSearch
  rw [Nat.min_eq_right hc, hstate]
  simp [primitiveModulusSearch, hfind, primitiveModulusWord]

theorem frontierPrimitiveModulusSearch_irreducible (degree cap : ℕ)
    (hp : 0 < degree) (hcap : 2 ^ degree ≤ cap) :
    Irreducible (BinaryPolynomial.modulus (frontierPrimitiveModulusSearch degree cap)) := by
  obtain ⟨bits, hsearch, _, hirr, _, _, _⟩ := primitiveModulusSearch_spec degree hp
  have hword := frontierPrimitiveModulusSearch_reflect degree cap hp hcap
  rw [hsearch] at hword
  have hTake := congrArg (fun w : List Bool => w.take degree) hword
  have hlen := frontierPrimitiveModulusSearch_length degree cap
  simp only [Option.getD_some, primitiveModulusWord] at hTake
  simp [hlen] at hTake
  rw [hTake, modulus_ofFn_eq_candidate]
  exact hirr

end PCP.HarshaSudan
