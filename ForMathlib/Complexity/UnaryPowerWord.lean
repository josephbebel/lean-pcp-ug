import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers

/-!
# Uniform bit words with power lengths

The explicit time bound uses binary exponentiation followed by unary emission. A separate
counter-program certificate bounds work space logarithmically in the length of the input word.
-/

namespace ForMathlib

open Turing Turing.MultiTapeTM

/-- Relabel a unary natural by a chosen bit in linear time with zero workspace. -/
theorem computableInTimeAndSpace_replicateBit (b : Bool) :
    ComputableInTimeAndSpace (fun n : ℕ => List.replicate n b) encUnary encBits
      (fun n => 4 * n + 8) (fun _ => 0) := by
  obtain ⟨k, State, hState, tm, htm⟩ := ComputableInTimeAndSpace.map_bits fun _ => b
  refine ⟨k, State, hState, tm, fun n => ?_⟩
  simpa only [encBits_apply, encUnary_apply, List.map_replicate, List.length_replicate]
    using htm (List.replicate n true)

/-- Emit `n ^ k` copies of a bit from an input bit word of length `n`, for fixed `k`.
Time and workspace including the output charge are both `O(n + n ^ k + 1)`. -/
theorem computableInO_replicateLengthPow (b : Bool) (k : ℕ) :
    ComputableInO (fun x : List Bool => List.replicate (x.length ^ k) b) encBits encBits
      (fun x => x.length + x.length ^ k) (fun x => x.length + x.length ^ k) := by
  have hpow : ComputableInPolyTime (fun n : ℕ => n ^ k) encNat encNat :=
    ComputableInPolyTime.binary_pow' (by fun_prop) (.const k)
  have hemit : ComputableInO (fun n : ℕ => List.replicate n b) encUnary encBits
      id id :=
    .of_bounds (computableInTimeAndSpace_replicateBit b) 8
      (fun n => by dsimp only [id_eq]; omega) (fun _ => Nat.zero_le _)
      (fun n => by simp only [id_eq, encBits_apply, List.length_replicate]; omega)
  refine (hemit.comp (ComputableInO.natToUnary.comp
    (hpow.nat_inO.comp ComputableInO.lengthNat))).mono 2 ?_ ?_
  all_goals intro x; dsimp only [Function.comp_apply, id_eq]; omega

/-- The same output can be generated in logarithmic work space, with a separate machine. -/
theorem computableInLogSpace_replicateLengthPow (b : Bool) (k : ℕ) :
    ComputableInLogSpace (fun x : List Bool => List.replicate (x.length ^ k) b)
      encBits encBits := by
  have hemit : ComputableInLogSpace (fun n : ℕ => List.replicate n b) encUnary encBits :=
    ⟨_, 0, (computableInTimeAndSpace_replicateBit b).mono
      (fun _ => le_rfl) (fun _ => Nat.zero_le _)⟩
  exact hemit.comp' (ComputableInLogSpace.unaryPowConst k ComputableInLogSpace.bitsLength)

end ForMathlib
