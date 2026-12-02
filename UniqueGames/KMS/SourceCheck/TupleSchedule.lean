import ForMathlib.Complexity.UnaryPowerWord

/-!
# KMS tuple marker schedule

For a decoded source list of length `n`, the schedule emits one zero marker for each ordered
`k`-tuple of source positions, with repetition allowed.
-/

namespace UniqueGames.KMS

open Turing Turing.MultiTapeTM

/-- Marker word for a fixed arity and a decoded source list. -/
def tupleSchedule (k : ℕ) (x : List Bool) : List Bool :=
  List.replicate (x.length ^ k) false

@[simp]
theorem length_tupleSchedule (k : ℕ) (x : List Bool) :
    (tupleSchedule k x).length = x.length ^ k := by
  simp [tupleSchedule]

/-- The schedule has a multitape certificate with time and charged space linear in the
combined lengths of its input and output. -/
theorem computableInO_tupleSchedule (k : ℕ) :
    ComputableInO (tupleSchedule k) encBits encBits
      (fun x => x.length + x.length ^ k) (fun x => x.length + x.length ^ k) :=
  ForMathlib.computableInO_replicateLengthPow false k

/-- The schedule also has a logarithmic work-space certificate. -/
theorem computableInLogSpace_tupleSchedule (k : ℕ) :
    ComputableInLogSpace (tupleSchedule k) encBits encBits :=
  ForMathlib.computableInLogSpace_replicateLengthPow false k

end UniqueGames.KMS
