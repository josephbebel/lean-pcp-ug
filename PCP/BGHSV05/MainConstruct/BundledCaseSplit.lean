import PCP.BGHSV04.Bundle.Paper.ParameterData

/-!
# Bundled and flat binary proofs over a one-dimensional space

Over the space `Fin 1 → F`, this file compares two binary forms of the proof oracle of
`PCP.BGHSV04`. The flat proof stores one encoded field symbol per (point, slot) pair; the bundled
proof stores the complete Equation (5) bundle at each point as a single symbol
(`paperBundleEncode`). In dimension `1` the cyclic shift is the identity, so the paper's bundle
`paperBundledFieldOracle` coincides with `bundledFieldOracle`.

The main result, `paperBundled_binaryProof_invalid_or_valid`, is the bundled form of the dichotomy
`binaryProof_unbundle_or_invalid`: a bundled binary proof either contains a symbol that does not
decode, or decodes everywhere to the bundle of some assignment and constraint oracles, is the
encoding of that bundle, and its flattening `paperBundledFlatProof` decodes and encodes the same
oracle pointwise.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- From flat symbols to complete bundles. Suppose `source` decodes at each point to `bundle`, the
flat table `flat` holds the field encodings of the entries of `bundle`, and `flat` decodes pointwise
to the Equation (5) bundle `paperBundledFieldOracle assignment constraint h hh`. Then `source`
decodes at every point to that bundle, and is its encoding under `paperBundleEncode`. -/
theorem commonTwoIndexPaperBundled_hdecode_hencode_of_flat_source
    {F : Type} [Fintype F]
    {l answerBits h : ℕ} (hh : 0 < h)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbundle : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (source : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits))
    (bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F l 1)
    (flat : Fin (paperBundledProofLength F 1) → proofOracleSlot l 1 →
      Fin (2 ^ answerBits))
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hsource : ∀ x,
      paperBundleDecode (A := paperBundleAlphabet F l 1)
          (source (Fintype.equivFin (Fin 1 → F) x)) =
        some (bundle (Fintype.equivFin (Fin 1 → F) x)))
    (hflat : ∀ x s,
      flat (Fintype.equivFin (Fin 1 → F) x) s =
        fieldSymbolEncode hcard
          (bundle (Fintype.equivFin (Fin 1 → F) x) s))
    (hdecode : ∀ x s,
      fieldSymbolDecode (F := F)
          (flat (Fintype.equivFin (Fin 1 → F) x) s) =
        some (paperBundledFieldOracle assignment constraint h hh x s)) :
    (∀ x,
      paperBundleDecode (A := paperBundleAlphabet F l 1)
          (source (Fintype.equivFin (Fin 1 → F) x)) =
        some (paperBundledFieldOracle assignment constraint h hh x)) ∧
      (∀ x,
        paperBundleEncode hbundle
          (paperBundledFieldOracle assignment constraint h hh x) =
        source (Fintype.equivFin (Fin 1 → F) x)) := by
  constructor
  · intro x
    have hbundle_eq :
        bundle (Fintype.equivFin (Fin 1 → F) x) =
          paperBundledFieldOracle assignment constraint h hh x := by
      funext s
      have hpoint := hdecode x s
      rw [hflat x s, fieldSymbolDecode_encode hcard] at hpoint
      exact Option.some.inj hpoint
    calc
      paperBundleDecode (A := paperBundleAlphabet F l 1)
          (source (Fintype.equivFin (Fin 1 → F) x)) =
          some (bundle (Fintype.equivFin (Fin 1 → F) x)) := hsource x
      _ = some (paperBundledFieldOracle assignment constraint h hh x) := by
        rw [hbundle_eq]
  · intro x
    have hbundle_eq :
        bundle (Fintype.equivFin (Fin 1 → F) x) =
          paperBundledFieldOracle assignment constraint h hh x := by
      funext s
      have hpoint := hdecode x s
      rw [hflat x s, fieldSymbolDecode_encode hcard] at hpoint
      exact Option.some.inj hpoint
    calc
      paperBundleEncode hbundle
          (paperBundledFieldOracle assignment constraint h hh x) =
          paperBundleEncode hbundle
            (bundle (Fintype.equivFin (Fin 1 → F) x)) := by
              rw [hbundle_eq]
      _ = source (Fintype.equivFin (Fin 1 → F) x) :=
        paperBundleEncode_decode_of_some hbundle (hsource x)

/-- The flat binary proof of length `proofOracleLength F L 1` determined by a bundled proof:
position `Fin.castLE hlen (proofOraclePosition x s)` holds the field encoding of slot `s` of the
bundle at `x` (`paperBundledFlatProof_active`), and every position outside the image of
`Fin.castLE hlen` holds the symbol `0`. -/
noncomputable def paperBundledFlatProof
    {F : Type} [Fintype F] {l L answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hlen : proofOracleLength F l 1 ≤ proofOracleLength F L 1)
    (bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F l 1) :
    Fin (proofOracleLength F L 1) → Fin (2 ^ answerBits) :=
  fun p =>
    if hp : ∃ q : Fin (proofOracleLength F l 1), Fin.castLE hlen q = p then
      let q := Classical.choose hp
      let z := (Fintype.equivFin ((Fin 1 → F) × proofOracleSlot l 1)).symm q
      fieldSymbolEncode hcard (bundle (paperBundlePositionOfFlat q) z.2)
    else
      Fin.castLE hbits 0

theorem paperBundledFlatProof_active
    {F : Type} [Fintype F] {l L answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hlen : proofOracleLength F l 1 ≤ proofOracleLength F L 1)
    (bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F l 1)
    (x : Fin 1 → F) (s : proofOracleSlot l 1) :
    paperBundledFlatProof hcard hbits hlen bundle
        (Fin.castLE hlen (proofOraclePosition x s)) =
      fieldSymbolEncode hcard
        (bundle (Fintype.equivFin (Fin 1 → F) x) s) := by
  classical
  let hp : ∃ q : Fin (proofOracleLength F l 1),
      Fin.castLE hlen q = Fin.castLE hlen (proofOraclePosition x s) :=
    ⟨proofOraclePosition x s, rfl⟩
  have hchoose : Classical.choose hp = proofOraclePosition x s := by
    apply Fin.castLE_injective hlen
    exact Classical.choose_spec hp
  rw [paperBundledFlatProof, dite_eq_left hp, hchoose]
  dsimp [paperBundlePositionOfFlat]
  have hpair :
      (Fintype.equivFin ((Fin 1 → F) × proofOracleSlot l 1)).symm
          (proofOraclePosition x s) = (x, s) := by
    simp [proofOraclePosition]
  rw [hpair, paperBundlePointOfFlat_proofOraclePosition]

theorem paperBundledFlatProof_decode_some
    {F : Type} [Fintype F] [Nonempty F] {l L answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hlen : proofOracleLength F l 1 ≤ proofOracleLength F L 1)
    (bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F l 1)
    (p : Fin (proofOracleLength F L 1)) :
    ∃ v : F,
      fieldSymbolDecode (F := F) (paperBundledFlatProof hcard hbits hlen bundle p) = some v := by
  classical
  by_cases hp : ∃ q : Fin (proofOracleLength F l 1), Fin.castLE hlen q = p
  · let q := Classical.choose hp
    let z := (Fintype.equivFin ((Fin 1 → F) × proofOracleSlot l 1)).symm q
    refine ⟨bundle (paperBundlePositionOfFlat q) z.2, ?_⟩
    rw [paperBundledFlatProof, dite_eq_left hp]
    exact fieldSymbolDecode_encode hcard _
  · let v := (Fintype.equivFin F).symm ⟨0, Fintype.card_pos⟩
    refine ⟨v, ?_⟩
    rw [paperBundledFlatProof, dite_eq_right hp]
    simp [fieldSymbolDecode, PCP.BGHSV04.fieldSymbolDecodeWith, v]

theorem paperCyclicShiftIterate_one_eq_for_case_split
    {F : Type} (k : ℕ) (x : Fin 1 → F) :
    paperCyclicShiftIterate k x = x := by
  have hshift : paperCyclicShift (m := 1) x = x := by
    funext i
    fin_cases i
    rfl
  induction k with
  | zero => rfl
  | succ k ih =>
      change paperCyclicShiftIterate k (paperCyclicShift x) = x
      rw [hshift, ih]

theorem paperBundledFieldOracle_one_eq_bundledFieldOracle
    {F : Type} {l h : ℕ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hh : 0 < h) (x : Fin 1 → F) (s : proofOracleSlot l 1) :
    paperBundledFieldOracle assignment constraint h hh x s =
      bundledFieldOracle assignment constraint x s := by
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted,
    paperCyclicShiftIterate_one_eq_for_case_split]

/-- Dichotomy for bundled binary proofs over `Fin 1 → F`. Either some symbol of `source` does not
decode to a bundle, or `source` decodes everywhere to a bundle family `bundle`, and there are
assignment and constraint oracles such that `source` decodes to and is the encoding of their
Equation (5) bundle at every point, while the flattening `paperBundledFlatProof` of `bundle` decodes
to and is the encoding of `bundledFieldOracle assignment constraint` slot by slot. -/
theorem paperBundled_binaryProof_invalid_or_valid
    {F : Type} [Fintype F]
    {l L answerBits h : ℕ} (hh : 0 < h)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hbundle : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (hlen : proofOracleLength F l 1 ≤ proofOracleLength F L 1)
    (source : Fin (paperBundledProofLength F 1) → Fin (2 ^ answerBits)) :
    ((∃ p : Fin (paperBundledProofLength F 1),
        paperBundleDecode (A := paperBundleAlphabet F l 1) (source p) = none) ∨
      ∃ bundle : Fin (paperBundledProofLength F 1) → paperBundleAlphabet F l 1,
        (∀ p,
          paperBundleDecode (A := paperBundleAlphabet F l 1) (source p) =
            some (bundle p)) ∧
        ∃ assignment : Fin l → (Fin 1 → F) → F,
          ∃ constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F,
            (∀ x,
              paperBundleDecode (A := paperBundleAlphabet F l 1)
                  (source (Fintype.equivFin (Fin 1 → F) x)) =
                some (paperBundledFieldOracle assignment constraint h hh x)) ∧
            (∀ x,
              paperBundleEncode hbundle
                  (paperBundledFieldOracle assignment constraint h hh x) =
                source (Fintype.equivFin (Fin 1 → F) x)) ∧
            (∀ x s,
              fieldSymbolDecode (F := F)
                  (paperBundledFlatProof hcard hbits hlen bundle
                    (Fin.castLE hlen (proofOraclePosition x s))) =
                some (bundledFieldOracle assignment constraint x s)) ∧
            (∀ x s,
              fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
                paperBundledFlatProof hcard hbits hlen bundle
                  (Fin.castLE hlen (proofOraclePosition x s)))) := by
  classical
  by_cases hvalid : ∀ p, ∃ bundle : paperBundleAlphabet F l 1,
      paperBundleDecode (A := paperBundleAlphabet F l 1) (source p) =
        some bundle
  · let bundle : Fin (paperBundledProofLength F 1) →
        paperBundleAlphabet F l 1 := fun p => Classical.choose (hvalid p)
    have hsource : ∀ p,
        paperBundleDecode (A := paperBundleAlphabet F l 1) (source p) =
          some (bundle p) := by
      intro p
      exact Classical.choose_spec (hvalid p)
    have hsource' : ∀ x,
        paperBundleDecode (A := paperBundleAlphabet F l 1)
            (source (Fintype.equivFin (Fin 1 → F) x)) =
          some (bundle (Fintype.equivFin (Fin 1 → F) x)) := by
      intro x
      exact hsource (Fintype.equivFin (Fin 1 → F) x)
    let flat : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits) :=
      fun p => paperBundledFlatProof hcard hbits hlen bundle
        (Fin.castLE hlen p)
    have hflatValid : ∀ p,
        ∃ v : F, fieldSymbolDecode (F := F) (flat p) = some v := by
      intro p
      let e := Fintype.equivFin ((Fin 1 → F) × proofOracleSlot l 1)
      let q := e.symm p
      have hp : proofOraclePosition q.1 q.2 = p := by
        exact e.apply_symm_apply p
      refine ⟨bundle (Fintype.equivFin (Fin 1 → F) q.1) q.2, ?_⟩
      rw [← hp]
      simp only [flat]
      rw [paperBundledFlatProof_active]
      exact fieldSymbolDecode_encode hcard _
    rcases binaryProof_unbundle_or_invalid hcard flat with hbad | hvalidFlat
    · exact False.elim (hbad.elim fun p hp => by
        obtain ⟨v, hv⟩ := hflatValid p
        rw [hv] at hp
        cases hp)
    · rcases hvalidFlat with ⟨assignment, constraint, hdecode, hencode⟩
      let flatSource : Fin (paperBundledProofLength F 1) →
          proofOracleSlot l 1 → Fin (2 ^ answerBits) :=
        fun x s => flat (proofOraclePosition
          ((Fintype.equivFin (Fin 1 → F)).symm x) s)
      have hflatSource : ∀ (x : Fin 1 → F) (s : proofOracleSlot l 1),
          flatSource (Fintype.equivFin (Fin 1 → F) x) s =
            fieldSymbolEncode hcard
              (bundle (Fintype.equivFin (Fin 1 → F) x) s) := by
        intro x s
        simpa [flatSource, flat] using
          (paperBundledFlatProof_active hcard hbits hlen bundle
            x s)
      have hdecodeSource : ∀ (x : Fin 1 → F) (s : proofOracleSlot l 1),
          fieldSymbolDecode (F := F)
              (flatSource (Fintype.equivFin (Fin 1 → F) x) s) =
            some (paperBundledFieldOracle assignment constraint h hh x s) := by
        intro x s
        simpa [flatSource, paperBundledFieldOracle_one_eq_bundledFieldOracle] using
          hdecode x s
      have hpaper := commonTwoIndexPaperBundled_hdecode_hencode_of_flat_source
        hh hcard hbundle source bundle flatSource assignment constraint hsource'
        hflatSource hdecodeSource
      refine Or.inr ⟨bundle, hsource, assignment, constraint, hpaper.1, hpaper.2, ?_, ?_⟩
      · intro x s
        simpa [flat] using hdecode x s
      · intro x s
        simpa [flat] using hencode x s
  · left
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hvalid
    refine ⟨p, ?_⟩
    cases hd : paperBundleDecode (A := paperBundleAlphabet F l 1) (source p) with
    | none => rfl
    | some bundle => exact (hp ⟨bundle, hd⟩).elim

end

end
end PCP.BGHSV05
