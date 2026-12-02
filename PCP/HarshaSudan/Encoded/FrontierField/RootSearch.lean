import ForMathlib.Combinatorics.FirstMatchScan
import PCP.HarshaSudan.Encoded.FrontierField.RootTest
import PCP.HarshaSudan.BinaryField.FrontierCounter
import PCP.HarshaSudan.Encoded.BinaryField.QuotientRoot
import PCP.HarshaSudan.Encoded.BinaryField.QuotientWord

/-! Bounded root search for binary field extensions. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Keep the first root found, or advance the coefficient word once. -/
def frontierRootScanStep (fields : List Bool × List Bool) (state : Bool × List Bool) :
    Bool × List Bool :=
  let found := state.1 || frontierRootTest fields.1 fields.2 state.2
  (found, if found then state.2 else frontierCandidateNextWord state.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRootScanStep_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × Bool × List Bool =>
      frontierRootScanStep p.1 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
        (Turing.MultiTapeTM.encPair encBool encBits)) (Turing.MultiTapeTM.encPair encBool encBits) := by
  let fields := Turing.MultiTapeTM.encPair encBits encBits
  let state := Turing.MultiTapeTM.encPair encBool encBits
  have hf := fst fields state
  have hs := snd fields state
  have hw := hs.snd'
  have ht := frontierRootTest_computableInPolyTime.comp (hf.fst'.prod (hf.snd'.prod hw))
  have hfound := bool_or.comp (hs.fst'.prod ht)
  exact hfound.prod (ComputableInPolyTime.ite hfound hw (frontierCandidateNextWord_computableInPolyTime.comp hw))

/-- Scan at most the supplied cap and at most one full cycle of coefficient words. -/
def frontierRootSearch (outer inner : List Bool) (cap : ℕ) : List Bool :=
  ((frontierRootScanStep (outer, inner))^[min cap (2 ^ outer.length)]
    (false, List.replicate outer.length false)).2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRootSearch_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => frontierRootSearch p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encUnary) encBits := by
  let fields := Turing.MultiTapeTM.encPair encBits encBits
  have hf := fst fields encUnary
  have hl := length_bits.comp hf.fst'
  have hn := binary_min_unary' (snd fields encUnary) (binary_pow' (const 2) hl)
  have hinit := (const (encOut := encBool) false).prod ((bitsReplicate false).comp hl)
  have h := iterateWith_of_bounded_growth hf hn hinit frontierRootScanStep_computableInPolyTime
    (.const 0) (fun p ⟨found, word⟩ => by
      simp only [frontierRootScanStep, Turing.MultiTapeTM.length_encPair,
        encBits_apply, encBool_apply, List.length_singleton, Nat.add_zero]
      split <;> simp)
  exact h.snd'

@[simp] theorem frontierRootSearch_length (outer inner : List Bool) (cap : ℕ) :
    (frontierRootSearch outer inner cap).length = outer.length := by
  have length_iterate (fuel : ℕ) :
      ((frontierRootScanStep (outer, inner))^[fuel]
        (false, List.replicate outer.length false)).2.length = outer.length := by
    induction fuel with
    | zero => simp
    | succ fuel ih =>
      rw [Function.iterate_succ_apply']
      simp only [frontierRootScanStep]
      split <;> simpa only [frontierCandidateNextWord_length] using ih
  exact length_iterate _

/-- A successful scan state retains its word for every remaining step. -/
theorem frontierRootScanStep_iterate_found (outer inner word : List Bool) (fuel : ℕ) :
    (frontierRootScanStep (outer, inner))^[fuel] (true, word) = (true, word) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [frontierRootScanStep]

/-- The scan retains the first passing word, or holds the counter value at the next index. -/
theorem frontierRootScanStep_iterate_eq_find?_take (outer inner : List Bool)
    (i : ℕ) (hi : i ≤ 2 ^ outer.length) :
    (frontierRootScanStep (outer, inner))^[i] (false, List.replicate outer.length false) =
      (((primitiveModulusWords outer.length).take i).find?
        (fun bits => frontierRootTest outer inner (List.ofFn bits))).elim
        (false, (Cslib.BitString.lowBits outer.length i).reverse)
        (fun bits => (true, List.ofFn bits)) :=
  frontierCandidateScan_eq_find?_take outer.length (frontierRootTest outer inner) i hi

/-- If every earlier candidate fails, the scan reaches the indexed candidate without
setting the found flag. -/
theorem frontierRootScanStep_iterate_before (outer inner : List Bool)
    (i : Fin (2 ^ outer.length))
    (hfail : ∀ j : Fin (2 ^ outer.length), j.val < i.val →
      frontierRootTest outer inner (List.ofFn ((boolFunIndex outer.length).symm j)) = false) :
    (frontierRootScanStep (outer, inner))^[i.val]
        (false, List.replicate outer.length false) =
      (false, List.ofFn ((boolFunIndex outer.length).symm i)) := by
  have hnone : ((primitiveModulusWords outer.length).take i.val).find?
      (fun bits => frontierRootTest outer inner (List.ofFn bits)) = none := by
    apply ForMathlib.find?_take_eq_none_of_getElem
    intro j hj hji
    have hj' : j < 2 ^ outer.length := by rwa [primitiveModulusWords_length] at hj
    simpa only [primitiveModulusWords, List.getElem_map, List.getElem_finRange, Fin.cast_mk] using
      hfail ⟨j, hj'⟩ hji
  rw [frontierRootScanStep_iterate_eq_find?_take outer inner i.val i.isLt.le, hnone]
  change (false, (Cslib.BitString.lowBits outer.length i.val).reverse) = _
  exact congrArg (Prod.mk false) (primitiveModulusCandidate_lowBits _ i)

/-- A cap that includes the first passing candidate suffices to return its word. -/
theorem frontierRootSearch_reflect (outer inner : List Bool) (cap : ℕ)
    (i : Fin (2 ^ outer.length)) (hcap : i.val < cap)
    (hpass : frontierRootTest outer inner (List.ofFn ((boolFunIndex outer.length).symm i)) = true)
    (hfail : ∀ j : Fin (2 ^ outer.length), j.val < i.val →
      frontierRootTest outer inner (List.ofFn ((boolFunIndex outer.length).symm j)) = false) :
    frontierRootSearch outer inner cap = List.ofFn ((boolFunIndex outer.length).symm i) := by
  have hn : i.val + 1 ≤ min cap (2 ^ outer.length) := le_min hcap i.isLt
  have hsplit : min cap (2 ^ outer.length) =
      (min cap (2 ^ outer.length) - (i.val + 1)) + (i.val + 1) := by omega
  unfold frontierRootSearch
  rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply',
    frontierRootScanStep_iterate_before outer inner i hfail]
  simp only [frontierRootScanStep, Bool.false_or, hpass, ite_true,
    frontierRootScanStep_iterate_found]

/-- With a full scan budget, the search returns a root whenever the inner field embeds
in the outer field by divisibility of degrees. -/
theorem frontierRootSearch_isRoot (outer inner : List Bool) (cap : ℕ)
    (hinner : Irreducible (modulus inner)) (houter : Irreducible (modulus outer))
    (hdegree : inner.length ∣ outer.length) (hcap : 2 ^ outer.length ≤ cap) :
    Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode (frontierRootSearch outer inner cap)))
      (modulus inner) = 0 := by
  classical
  have hdi := Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree inner)
  have hdo := Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)
  obtain ⟨root, hroot⟩ := exists_root_of_natDegree_dvd (modulus inner) (modulus outer)
    hinner houter (by rwa [hdi, hdo])
  obtain ⟨word, hlen, hword⟩ := exists_word_representation (modulus outer) outer.length
    (modulus_monic outer) hdo root
  let bits : Fin outer.length → Bool := fun i => word.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
  have hbits : List.ofFn bits = word := by
    apply List.ext_get
    · simp [hlen]
    · intro i hi hj
      simp [bits]
  let passes (i : ℕ) := ∃ hi : i < 2 ^ outer.length,
    frontierRootTest outer inner (List.ofFn ((boolFunIndex outer.length).symm ⟨i, hi⟩)) = true
  have hex : ∃ i, passes i := by
    refine ⟨(boolFunIndex outer.length bits).val, (boolFunIndex outer.length bits).isLt, ?_⟩
    rw [Fin.eta, Equiv.symm_apply_apply, frontierRootTest_reflect, hbits, hword]
    exact hroot
  obtain ⟨hi, hp⟩ := Nat.find_spec hex
  let i : Fin (2 ^ outer.length) := ⟨Nat.find hex, hi⟩
  have hf (j : Fin (2 ^ outer.length)) (hj : j.val < i.val) :
      frontierRootTest outer inner (List.ofFn ((boolFunIndex outer.length).symm j)) = false := by
    cases htest : frontierRootTest outer inner (List.ofFn ((boolFunIndex outer.length).symm j))
    · rfl
    · exact (Nat.find_min hex hj ⟨j.isLt, htest⟩).elim
  rw [frontierRootSearch_reflect outer inner cap i (hi.trans_le hcap) hp hf]
  exact (frontierRootTest_reflect _ _ _).mp hp

end PCP.HarshaSudan.BinaryPolynomial
