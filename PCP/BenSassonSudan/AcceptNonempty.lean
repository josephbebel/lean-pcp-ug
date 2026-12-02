import PCP.BenSassonSudan.Basic

/-!
# The local test of a Reed–Solomon PCPP verifier is satisfiable

A probabilistically checkable proof of proximity (PCPP) verifier for a nonempty code accepts some
answer tuple at every random string (`PCPPVerifier.exists_accept`): a codeword together with the
proof given by completeness yields an accepted local view. The file also shows that the
Reed–Solomon and vanishing Reed–Solomon codes are nonempty, since they contain the zero word.

These facts are used by `PCP.BGHSV05.FieldCSP.fieldCSPAcceptLocal_nonempty`, which needs an
accepted answer tuple for each of the two Reed–Solomon PCPP children of the local predicate of
Section 6.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs Verifiable in
Polylogarithmic Time*. The tuple produced here is an accepted view of an arbitrary codeword, not
of the word the verifier is run on, and its existence uses no soundness or distance hypothesis.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- The all-zero word lies in every vanishing Reed–Solomon code: the zero polynomial has degree
`⊥ < d` and vanishes everywhere. This is the `vanishingReedSolomonCode` analogue of
`zero_mem_reedSolomonCode`. -/
theorem zero_mem_vanishingReedSolomonCode {F : Type*} [Field F]
    (S H : Finset F) (d : ℕ) :
    (fun _ : S => (0 : F)) ∈ vanishingReedSolomonCode S H d := by
  refine ⟨0, ?_, ?_, ?_⟩
  · change (⊥ : WithBot ℕ) < (d : WithBot ℕ)
    exact WithBot.bot_lt_coe _
  · intro h _
    simp
  · funext s
    simp [evaluationTable]

theorem vanishingReedSolomonCode_nonempty {F : Type*} [Field F]
    (S H : Finset F) (d : ℕ) :
    (vanishingReedSolomonCode S H d).Nonempty :=
  ⟨_, zero_mem_vanishingReedSolomonCode S H d⟩

theorem reedSolomonCode_nonempty {F : Type*} [Field F]
    (S : Finset F) (d : ℕ) :
    (reedSolomonCode S d).Nonempty :=
  ⟨_, zero_mem_reedSolomonCode S d⟩

namespace PCPPVerifier

variable {Index ProofIndex Alphabet : Type*} [Fintype Index] [DecidableEq Index]
  [Fintype ProofIndex] [Fintype Alphabet] [DecidableEq Alphabet]
  {queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {C : Set (Word Index Alphabet)} {s : ℝ → ℝ}

/-- **The local test accepts some tuple, at every random string.** If the code `C` is nonempty,
then for every random string `R` some answer tuple is accepted.

The hypothesis `C.Nonempty` cannot be dropped: a verifier for the empty code has no completeness
requirement, so nothing forces any tuple to be accepted. For Reed–Solomon codes it is
`reedSolomonCode_nonempty` and `vanishingReedSolomonCode_nonempty`. -/
theorem exists_accept
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) queryCount Rand C s)
    (hC : C.Nonempty) (R : Rand) :
    ∃ v : Fin queryCount → Alphabet, V.accept R v := by
  obtain ⟨x, hx⟩ := hC
  obtain ⟨π, hπ⟩ := V.completeness_localView x hx
  exact ⟨V.localView x π R, hπ R⟩

end PCPPVerifier

end

end
end PCP.BenSassonSudan
