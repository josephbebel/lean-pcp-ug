import PCP.BGHSV05.AdditiveFFT.InverseFFT
import PCP.BGHSV04.Verifier.TestPredicates

/-!
# Whole-line interpolation by the additive inverse FFT

The complete encoding-basis span enumerates the finite field.  Applying the inverse additive FFT
to values in that order therefore produces their unique degree-`< |F|` interpolant.  Membership
in the degree-`d` Reed--Solomon code is exactly vanishing of the transform coefficients above
`d`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- Field values ordered by the complete binary-span enumeration. -/
noncomputable def additiveEncodingOrderedValues
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (values : F → F) : ℕ → F :=
  fun k => values
    (binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard) b k)

/-- The polynomial synthesized from the inverse additive FFT of a complete field word. -/
noncomputable def additiveEncodingInterpolant
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (values : F → F) : Polynomial F :=
  let v := additiveEncodingBasisSequence enc hinj hcard
  novelPolynomialPrefix v b
    (inverseAdditiveFFT v b 0 (additiveEncodingOrderedValues enc hinj hcard values))

/-- The additive transform interpolant evaluates to the supplied value at every field point. -/
theorem additiveEncodingInterpolant_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (values : F → F) (t : F) :
    (additiveEncodingInterpolant enc hinj hcard values).eval t = values t := by
  let v := additiveEncodingBasisSequence enc hinj hcard
  let e := additiveEncodingSpanEquiv enc hinj hadd hcard
  let k : Fin (2 ^ b) := e.symm t
  have hnonzero :
      ∀ j < b, (additiveSubspacePolynomial v j).eval (v j) ≠ 0 := by
    intro j hj
    exact additiveSubspacePolynomial_eval_additiveEncodingBasis_ne_zero
      enc hinj hadd hcard hj
  have hinterp := inverseAdditiveFFT_correct v
    (additiveEncoding_two_eq_zero enc hinj hadd) hnonzero 0
      (additiveEncodingOrderedValues enc hinj hcard values) k.isLt
  have hpoint : binarySpanPoint v b k.val = t := by
    change e k = t
    exact e.apply_symm_apply t
  simpa [additiveEncodingInterpolant, v, zero_add,
    additiveEncodingOrderedValues, hpoint] using hinterp

/-- The transform interpolant always has degree strictly below the field cardinality. -/
theorem additiveEncodingInterpolant_natDegree_lt_card
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (values : F → F) :
    (additiveEncodingInterpolant enc hinj hcard values).natDegree < Fintype.card F := by
  let v := additiveEncodingBasisSequence enc hinj hcard
  have hle :
      (novelPolynomialPrefix v b
        (inverseAdditiveFFT v b 0
          (additiveEncodingOrderedValues enc hinj hcard values))).natDegree ≤
        2 ^ b - 1 := by
    rw [novelPolynomialPrefix_natDegree_le_iff]
    intro k hk hlarge
    omega
  rw [← hcard]
  change
    (novelPolynomialPrefix v b
      (inverseAdditiveFFT v b 0
        (additiveEncodingOrderedValues enc hinj hcard values))).natDegree < 2 ^ b
  have hpos : 0 < 2 ^ b := pow_pos (by omega) _
  omega

/-- The interpolant's degree bound is exactly its inverse-transform high-coordinate zero test. -/
theorem additiveEncodingInterpolant_natDegree_le_iff
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (values : F → F) (d : ℕ) :
    (additiveEncodingInterpolant enc hinj hcard values).natDegree ≤ d ↔
      ∀ k < 2 ^ b, d < k →
        inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard) b 0
          (additiveEncodingOrderedValues enc hinj hcard values) k = 0 := by
  change
    (novelPolynomialPrefix (additiveEncodingBasisSequence enc hinj hcard) b
      (inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard) b 0
        (additiveEncodingOrderedValues enc hinj hcard values))).natDegree ≤ d ↔ _
  exact novelPolynomialPrefix_natDegree_le_iff
    (additiveEncodingBasisSequence enc hinj hcard) b d
    (inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard) b 0
      (additiveEncodingOrderedValues enc hinj hcard values))

/-- Reed–Solomon membership of a function on the whole field (`lowDegreeLineAccepts d values`) holds
iff every inverse-additive-FFT coefficient of index greater than `d` vanishes, assuming
`100 (d + 1) ≤ |F|`. -/
theorem lowDegreeLineAccepts_iff_inverseAdditiveFFT_high_eq_zero
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ)
    (hmargin : 100 * (d + 1) ≤ Fintype.card F) (values : F → F) :
    PCP.BGHSV04.lowDegreeLineAccepts d values ↔
      ∀ k < 2 ^ b, d < k →
        inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard) b 0
          (additiveEncodingOrderedValues enc hinj hcard values) k = 0 := by
  have hdlt : d < Fintype.card F := by omega
  constructor
  · rintro ⟨p, hpDegree, hpEval⟩
    let q := additiveEncodingInterpolant enc hinj hcard values
    have hqDegree : q.natDegree < Fintype.card F :=
      additiveEncodingInterpolant_natDegree_lt_card enc hinj hcard values
    have hpDegreeLt : p.natDegree < Fintype.card F := lt_of_le_of_lt hpDegree hdlt
    have hqp : q = p := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq q p
        (ι := F) (f := id) (fun _ _ h => h)
      · intro t
        change q.eval t = p.eval t
        calc
          q.eval t = values t := additiveEncodingInterpolant_eval
            enc hinj hadd hcard values t
          _ = p.eval t := hpEval t
      · exact max_lt hqDegree hpDegreeLt
    apply (additiveEncodingInterpolant_natDegree_le_iff
      enc hinj hcard values d).mp
    change q.natDegree ≤ d
    rw [hqp]
    exact hpDegree
  · intro hzero
    refine ⟨additiveEncodingInterpolant enc hinj hcard values, ?_, ?_⟩
    · exact (additiveEncodingInterpolant_natDegree_le_iff
        enc hinj hcard values d).mpr hzero
    · intro t
      exact (additiveEncodingInterpolant_eval enc hinj hadd hcard values t).symm

end

end
end PCP.BGHSV05
