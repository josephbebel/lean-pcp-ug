import PCP.BGHSV04.Structured.Embedding

/-!
# Input locations in the structured `H^m` carrier

The Proximity Test compares the input oracle with the values of `A₀` at the locations that encode
the circuit input. This file fixes `K` such locations: enumerate the `2^(m h)` binary blocks in
the order of `Fintype.equivFin`, take the first `K`, and embed them into `F^m`
(`structuredInputLocations`); distinct indices give distinct locations
(`structuredInputLocations_injective`). The only size hypothesis is `K ≤ 2^(m h)`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The `K` input locations in `F^m`: the embeddings of the first `K` binary blocks in the order
of `Fintype.equivFin`. -/
def structuredInputLocations
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m K : ℕ}
    (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh : h ≤ f)
    (hK : K ≤ 2 ^ (m * h)) :
    Fin K → (Fin m → F) :=
  fun i =>
    structuredBinaryBlockEmbedding b hh
      ((Fintype.equivFin (Fin (m * h) → ZMod 2)).symm
        (Fin.castLE (by simpa [Fintype.card_fun] using hK) i))

theorem structuredInputLocations_injective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m K : ℕ}
    (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh : h ≤ f)
    (hK : K ≤ 2 ^ (m * h)) :
    Function.Injective (structuredInputLocations b hh hK) := by
  intro i j hij
  apply Fin.castLE_injective (by simpa [Fintype.card_fun] using hK)
  have hvec :
      (Fintype.equivFin (Fin (m * h) → ZMod 2)).symm
          (Fin.castLE (by simpa [Fintype.card_fun] using hK) i) =
        (Fintype.equivFin (Fin (m * h) → ZMod 2)).symm
          (Fin.castLE (by simpa [Fintype.card_fun] using hK) j) := by
    apply (structuredBinaryBlockEmbedding_injective b hh)
    simpa [structuredInputLocations] using hij
  simpa using congrArg (Fintype.equivFin (Fin (m * h) → ZMod 2)) hvec

end

end
end PCP.BGHSV04
