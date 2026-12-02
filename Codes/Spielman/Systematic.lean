import Codes.Spielman.StrongExpander
import Codes.Spielman.LocalCircuit

/-!
# The systematic local code for the strong expander layers

The Gilbert–Varshamov (GV) code of `exists_strongGeneratorCode` (`Codes.Spielman.StrongExpander`)
is put into systematic form by choosing an information set `I` of message coordinates, of size
equal to the dimension; the complement of `I` consists of the `256 n - 1` check coordinates.
`systematicLocalCode` (`Codes.Spielman.LocalCircuit`) computes each check coordinate by a
fan-in-two XOR circuit, and `strongSystematicLocalCode_circuit_size` bounds its size by
`(256 n - 1) · strongFiberDegree`.
-/

namespace Codes.Spielman

open PCP
open PCP.DinurReingold

noncomputable section

/-- For some `n ≥ 1` with `strongFiberDegree = 1024 n`, there are a subspace `S` of
`(ZMod 2)^(strongFiberDegree + (256 n - 1))` of dimension `strongFiberDegree` and an information
set `I` of size `strongFiberDegree` (the projection of `S` onto `I` is injective), whose
complement has `256 n - 1` elements, and a `LocalBinaryCode strongFiberDegree (256 n - 1)`
exists (it is `systematicLocalCode S I …`). -/
theorem exists_strongSystematicLocalCode :
    ∃ (n : ℕ)
      (S : Submodule (ZMod 2)
        (Fin (strongFiberDegree + (256 * n - 1)) → ZMod 2))
      (I : Finset (Fin (strongFiberDegree + (256 * n - 1)))),
      strongFiberDegree = 1024 * n ∧
      1 ≤ n ∧
      Module.finrank (ZMod 2) S = strongFiberDegree ∧
      I.card = strongFiberDegree ∧
      Iᶜ.card = 256 * n - 1 ∧
      SeparatesOn S I ∧
      Nonempty (LocalBinaryCode strongFiberDegree (256 * n - 1)) := by
  obtain ⟨n, S, hn, hn1, hdim, hdist⟩ := exists_strongGeneratorCode
  obtain ⟨I, hIcard, hIsep⟩ := exists_separatingFinset S
  have hdim' : Module.finrank (ZMod 2) S = strongFiberDegree := by
    rw [hdim, hn]
  have hIcard' : I.card = strongFiberDegree := hIcard.trans hdim'
  have hJcard : Iᶜ.card = 256 * n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hIcard']
    omega
  refine ⟨n, S, I, hn, hn1, hdim', hIcard', hJcard, hIsep, ?_⟩
  exact ⟨systematicLocalCode S I hdim' hIcard' hIsep hJcard⟩

/-- The check circuit of `systematicLocalCode S I …` has at most
`(256 n - 1) · strongFiberDegree` gates. -/
theorem strongSystematicLocalCode_circuit_size
    {n : ℕ}
    (S : Submodule (ZMod 2)
      (Fin (strongFiberDegree + (256 * n - 1)) → ZMod 2))
    (I : Finset (Fin (strongFiberDegree + (256 * n - 1))))
    (hdim : Module.finrank (ZMod 2) S = strongFiberDegree)
    (hIcard : I.card = strongFiberDegree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = 256 * n - 1) :
    (systematicLocalCode S I hdim hIcard hsep hJcard).circuit.size ≤
      (256 * n - 1) * strongFiberDegree := by
  exact systematicLocalCode_circuit_size_le S I hdim hIcard hsep hJcard

end
end Codes.Spielman
