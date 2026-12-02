import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Foundations.Data.List.FixedWidth

/-!
# Streaming substitutions on fixed-width codes

A finite alphabet with an injective fixed-width code can be streamed without
framing its tokens. A finite-state reader identifies one token at a time.
-/

namespace ForMathlib

open Turing.MultiTapeTM

/-- Concatenate the fixed-width codes of a list of tokens. -/
def fixedWidthStreamEncoding {α : Type*} {width : ℕ}
    (code : α ↪ List Bool) (hwidth : 0 < width) (hlen : ∀ a, (code a).length = width) :
    List α ↪ List Bool where
  toFun xs := xs.flatMap code
  inj' := List.flatMap_injective_of_forall_length_eq hwidth hlen code.injective

/-- Replacing each fixed-width token by its output word takes linear time
and constant workspace. The output words may have different lengths. -/
theorem exists_computableTidily_fixedWidthSubstitution {α : Type*} {Q : Type}
    [Finite α] [Finite Q] {width : ℕ}
    (code : α ↪ List Bool) (hwidth : 0 < width) (hlen : ∀ a, (code a).length = width)
    (reader : InputReader Bool Q)
    (hread : ∀ a rest, reader.read reader.q₀ (code a ++ rest) = (code a, width))
    (emit : α → List Bool) :
    ∃ c : ℕ, ComputableTidilyInTimeAndSpace (fun xs : List α => xs.flatMap emit)
      (fixedWidthStreamEncoding code hwidth hlen) encBits
      (fun xs => c * (xs.length + 1)) (fun _ => c) := by
  let encIn := fixedWidthStreamEncoding code hwidth hlen
  obtain ⟨ci, hi⟩ := computableInTimeAndSpace_of_const (encIn := encIn) (encOut := encUnit) ()
  obtain ⟨cn, hn⟩ := computableInTimeAndSpace_of_const
    (encIn := encPair encUnit code) (encOut := encUnit) ()
  obtain ⟨ce, he⟩ := computableInTimeAndSpace_of_finite
    (encIn := encPair encUnit code) (encOut := encBits) (fun p => emit p.2)
  obtain ⟨cf, hf⟩ := computableInTimeAndSpace_of_const (encIn := encUnit) (encOut := encBits) []
  have hEmit (s : Unit) (xs : List α) :
      streamEmit (fun _ : Unit × α => ()) (fun p => emit p.2) s xs = xs.flatMap emit := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => simp only [streamEmit, List.flatMap_cons, ih]
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold
    (encIn := encIn) (encOut := encBits) (g := fun xs : List α => xs.flatMap emit)
    reader code (fun a h => by
      have hlen' := hlen a
      simp [h] at hlen'
      omega) (fun a rest => by rw [hlen]; exact hread a rest)
    id (fun _ => rfl) hi.computableTidilyInTimeAndSpace hn.computableTidilyInTimeAndSpace
    he.computableTidilyInTimeAndSpace hf.computableTidilyInTimeAndSpace
    (fun xs => by simp [hEmit])
    (tMax := fun _ => 2 * cn + 2 * ce + 4) (sMax := fun _ => 0) (lMax := fun _ => width)
    (fun _ _ _ => by omega) (fun _ _ _ => le_rfl)
    (fun _ _ _ => by simp) (fun _ _ _ => (hlen _).le)
  refine ⟨c * (2 * (ci + cf + cn + ce + width) + 8), hc.mono (fun xs => ?_) (fun _ => ?_)⟩
  · have hlen' : (encIn xs).length = xs.length * width := by
      exact List.length_flatMap_of_forall_length_eq fun a _ => hlen a
    simp only [id_eq, hlen']
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith
  · apply Nat.mul_le_mul_left
    omega

end ForMathlib
