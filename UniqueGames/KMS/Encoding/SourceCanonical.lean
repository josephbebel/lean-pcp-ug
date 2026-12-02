import UniqueGames.KMS.Raw.EncodedInput

/-! Successful parses of a regular source round-trip to the exact input wire. -/

namespace UniqueGames.KMS.ComputationalEncoding

open UniqueGames.DKKMS ExecutableSourceEncoding PCP.BGHSV05

/-- The validated table decoder preserves both dimensions and every payload bit. -/
theorem decodeBundledThreeLin_payload_eq {n m : ℕ}
    {bits : SourceBitString n m} {I : BundledThreeLin}
    (h : decodeBundledThreeLin? bits = some I) :
    (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) = (n, m, List.ofFn bits) := by
  unfold decodeBundledThreeLin? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · have hI := Option.some.inj h
        subst I
        refine congrArg (fun word => (n, m, List.ofFn word)) ?_
        funext q
        obtain ⟨⟨e, i⟩, rfl⟩ := finProdFinEquiv.surjective q
        change _ = bits (sourceBitIndex e i)
        simp only [encodeBundledThreeLinBits, Equiv.symm_apply_apply, sourceTableDecode]
        by_cases hi : i.val < n
        · simp [hi, sourceEquationVars, SourceEncoding.finsetBits]
        · have hiLast : i = Fin.last n := by
            apply Fin.ext
            simp only [Fin.val_last]
            have hbound : i.val < n + 1 := i.isLt
            omega
          subst i
          simp [sourceEquationRhs]
      · simp at h
    · simp at h
  · simp at h

/-- A successful parse is a right inverse of the source encoder. -/
theorem bundledThreeLinInputDecode_eq_some_iff {input : List Bool} {I : BundledThreeLin} :
    bundledThreeLinInputDecode input = some I ↔ input = bundledThreeLinInputWire I := by
  refine ⟨?_, fun h => h ▸ bundledThreeLinInputDecode_encode I⟩
  intro h
  cases hp : rawSourceThinDecodeInput input with
  | none => simp [bundledThreeLinInputDecode, hp] at h
  | some parsed =>
    obtain ⟨n, m, source⟩ := parsed
    by_cases hl : source.length = m * (n + 1)
    · simp only [bundledThreeLinInputDecode, hp, dite_eq_left hl] at h
      have hbits : List.ofFn (rawSourceBitsOfList n m source) = source := by
        apply List.ext_getElem
        · simp [hl]
        · intro i hi hj
          simp [rawSourceBitsOfList, List.getD_eq_getElem?_getD, hj]
      have hdata := decodeBundledThreeLin_payload_eq h
      rw [hbits] at hdata
      have hw := congrArg (fun p : ℕ × ℕ × List Bool =>
        universalUnaryNat p.1 ++ universalUnaryNat p.2.1 ++ universalEncodeWord p.2.2) hdata
      exact (rawSourceThinDecodeInput_eq_some_iff.mp hp).trans hw.symm
    · simp [bundledThreeLinInputDecode, hp, hl] at h

end UniqueGames.KMS.ComputationalEncoding
