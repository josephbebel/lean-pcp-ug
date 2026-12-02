import PCP.BGHSV05.Theorem25.Parameters
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier

/-! The CSLib Frontier source language and its certificate verifier for BGHSV05. -/

namespace PCP.BGHSV05

open Cslib.Complexity Turing.MultiTapeTM

/-- A binary pair language decided in nondeterministic time on the concatenated input.
The clock dominates the input length, as required for the later normalization. -/
structure FrontierBinaryPairLanguageInNTIME where
  language : BinaryPairLanguageFamily
  acceptedWords : Set (List Bool)
  time : ℕ → ℕ
  time_pos : ∀ m, 0 < time m
  time_ge_input : ∀ m, m ≤ time m
  time_mono : Monotone time
  decides : acceptedWords ∈ NTIME encBits time
  recognizes : ∀ (x : List Bool) (K : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
    language K x y ↔ x ++ List.ofFn (fun i => finTwoToBool (y i)) ∈ acceptedWords

/-- A deterministic linear-time verifier for the concatenated input and a certificate.
Every certificate length above the same linear bound in the source clock is valid. -/
theorem FrontierBinaryPairLanguageInNTIME.exists_verifier
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool × List Bool → Bool) (c : ℕ),
      ComputableInO V (encPair encBits encBits) encBool
        (fun p => (encPair encBits encBits p).length)
        (fun p => (encPair encBits encBits p).length) ∧
      ∀ (x : List Bool) (K : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1) (len : ℕ),
        c * L.time (x.length + K) + c ≤ len →
        (L.language K x y ↔ ∃ w : List Bool, w.length = len ∧
          V (x ++ List.ofFn (fun i => finTwoToBool (y i)), w) = true) := by
  obtain ⟨V, c, hV, hcert⟩ := exists_verifier_of_mem_NTIME L.decides
  refine ⟨V, c, hV, fun x K y len hlen => (L.recognizes x K y).trans ?_⟩
  apply hcert
  simpa [encBits] using hlen

theorem FrontierBinaryPairLanguageInNTIME.restrictedPCPPFamily_of_one_le_soundness
    (L : FrontierBinaryPairLanguageInNTIME) (s : ℝ) (hs : 1 ≤ s) :
    RestrictedPCPPFamily L.language (theorem25Log L.time) (fun _ => 1)
      (fun m => 2 ^ theorem25Log L.time m) (fun m => 1 / (theorem25Log L.time m : ℝ))
      s (fun _ _ => 1) :=
  restrictedPCPPFamily_of_language_one_le_soundness L.language L.time s hs

theorem FrontierBinaryPairLanguageInNTIME.theorem25_of_one_le_soundness
    (L : FrontierBinaryPairLanguageInNTIME) (s : ℝ) (hs : 1 ≤ s) :
    ∃ (r q proofLen : ℕ → ℕ) (δ : ℕ → ℝ) (timeBound : ℕ → ℕ → ℕ),
      Theorem25ParameterBounds L.time r q proofLen δ timeBound ∧
        RestrictedPCPPFamily L.language r q proofLen δ s timeBound :=
  ⟨theorem25Log L.time, fun _ => 1, fun m => 2 ^ theorem25Log L.time m,
    fun m => 1 / (theorem25Log L.time m : ℝ), fun _ _ => 1,
    theorem25_explicitParameterBounds L.time L.time_pos, L.restrictedPCPPFamily_of_one_le_soundness s hs⟩

theorem FrontierBinaryPairLanguageInNTIME.restrictedPCPP_zero_entry
    (L : FrontierBinaryPairLanguageInNTIME) (s : ℝ) (hs : 0 < s) (n rexp proofLen queryCount : ℕ)
    (hproof : 0 < proofLen) :
    Nonempty (RestrictedPCPP (Fin n → Bool) 0 proofLen 1 queryCount (Fin (2 ^ rexp))
      (fun x y => L.language 0 (List.ofFn x) y) (1 / (theorem25Log L.time n : ℝ)) s 1) :=
  restrictedPCPP_zero_entry_of_language L.language L.time s hs n rexp proofLen queryCount hproof

end PCP.BGHSV05
