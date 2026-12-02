import PCP.EncodedLabelCover.Succinct.Gap

/-!
# Succinct projection-game promises with size-dependent error

`frontierSizeGapPromise ε` is the variant of `PCP.Succinct.frontierGapPromise` whose soundness threshold
`ε n` depends on the length `n` of the encoded instance. `frontierSizeGapPromise_mem_PromiseNP` shows it
is in promise-NP with the same NP language `yesLanguage`.
-/

namespace PCP.Succinct


/-- The gap promise problem for succinct projection games with soundness `ε n` at encoding
length `n`. YES: canonical encodings of satisfiable projection games. NO: canonical encodings
`bits` of valid projection games of value at most `ε bits.length`. -/
def frontierSizeGapPromise (ε : ℕ → ℝ) (hε : ∀ n, ε n<1) : Cslib.Complexity.PromiseProblem (List Bool) where
  yes := {bits | canonicalize bits=bits ∧ (decode bits).IsProjection ∧ (decode bits).Satisfiable}
  no := {bits | canonicalize bits=bits ∧ (decode bits).Valid ∧
    (decode bits).IsProjection ∧ (decode bits).ValueAtMost (ε bits.length)}
  disjoint := by
    apply Set.disjoint_left.mpr
    intro bits hyes hno
    exact (decode bits).not_satisfiable_of_valueAtMost (hε bits.length) hno.2.2.2 hyes.2.2

/-- `frontierSizeGapPromise ε` is in promise-NP, witnessed by the language `yesLanguage`. -/
theorem frontierSizeGapPromise_mem_PromiseNP (ε : ℕ → ℝ) (hε : ∀ n, ε n<1) :
    frontierSizeGapPromise ε hε ∈ Cslib.Complexity.PromiseNP Turing.MultiTapeTM.encBits := by
  refine ⟨yesLanguage,yesLanguage_mem_frontierNP,?_,Set.disjoint_left.mpr ?_⟩
  · intro bits hyes
    exact ⟨hyes.1,hyes.2.2⟩
  · intro bits hyes hno
    exact (decode bits).not_satisfiable_of_valueAtMost (hε bits.length) hno.2.2.2 hyes.2

end PCP.Succinct
