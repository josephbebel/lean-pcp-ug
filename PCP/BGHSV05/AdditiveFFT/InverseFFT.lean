import PCP.BGHSV05.AdditiveFFT.NovelBasis
import Mathlib.Data.List.Sort

/-!
# Inverse additive FFT in the novel basis

This file defines the inverse additive FFT `inverseAdditiveFFT`, which interpolates values given on
an affine coset `β + V_i` of the span `V_i` of `v 0, …, v (i-1)` (enumerated by `binarySpanPoint`).
At level `i + 1`, the coefficients `Q₀, Q₁` interpolating the two half-cosets `β + V_i` and
`β + v i + V_i` are combined by the characteristic-two butterfly

`P₁ = Sᵢ(vᵢ)⁻¹ (Q₀ + Q₁)` and `P₀ = Q₀ + Sᵢ(β) P₁`,

where `Sᵢ` is the subspace polynomial `additiveSubspacePolynomial v i`. The coefficients are with
respect to the novel basis `additiveNovelBasis` of `PCP.BGHSV05.AdditiveFFT.NovelBasis`.

## Main results

* `inverseAdditiveFFT_correct`: in characteristic two, if `Sⱼ(vⱼ) ≠ 0` for `j < i`, the polynomial
  with the computed coefficients takes the given values on `β + V_i`.
* `additiveEncodingSpanEquiv`: for the basis read off an additive bit encoding of `F`, the span
  enumeration is a bijection `Fin (2 ^ b) ≃ F`.
-/

namespace PCP.BGHSV05
section

noncomputable section

theorem additiveNovelPolynomial_add_two_pow
    {F : Type} [Field F] (v : ℕ → F) {k i : ℕ} (hk : k < 2 ^ i) :
    additiveNovelPolynomial v (k + 2 ^ i) =
      additiveNovelPolynomial v k * additiveSubspacePolynomial v i := by
  have hbits : (k + 2 ^ i).bitIndices = k.bitIndices ++ [i] := by
    have hsorted : (k.bitIndices ++ [i]).SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · exact List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted
      · intro a ha z hz
        simp only [List.mem_singleton] at hz
        subst z
        have hpow : 2 ^ a ≤ k := Nat.two_pow_le_of_mem_bitIndices ha
        exact (Nat.pow_lt_pow_iff_right (by omega)).mp (lt_of_le_of_lt hpow hk)
    have hsum :
        (List.map (fun j => 2 ^ j) (k.bitIndices ++ [i])).sum = k + 2 ^ i := by
      simp [Nat.sum_map_two_pow_bitIndices]
    rw [← hsum]
    exact Nat.bitIndices_sum_map_two_pow hsorted
  rw [additiveNovelPolynomial, hbits, List.map_append, List.prod_append]
  simp [additiveNovelPolynomial]

/-- Synthesize a polynomial from the first `2^i` novel-basis coefficients. -/
noncomputable def novelPolynomialPrefix {F : Type} [Field F]
    (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) : Polynomial F :=
  ∑ k ∈ Finset.range (2 ^ i),
    Polynomial.C (coeff k) * additiveNovelPolynomial v k

theorem novelPolynomialPrefix_add
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (f g : ℕ → F) :
    novelPolynomialPrefix v i (fun k => f k + g k) =
      novelPolynomialPrefix v i f + novelPolynomialPrefix v i g := by
  simp only [novelPolynomialPrefix, map_add, add_mul, Finset.sum_add_distrib]

theorem novelPolynomialPrefix_const_mul
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (a : F) (f : ℕ → F) :
    novelPolynomialPrefix v i (fun k => a * f k) =
      Polynomial.C a * novelPolynomialPrefix v i f := by
  rw [novelPolynomialPrefix, novelPolynomialPrefix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul]
  ring

theorem novelPolynomialPrefix_succ
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    novelPolynomialPrefix v (i + 1) coeff =
      novelPolynomialPrefix v i coeff +
        additiveSubspacePolynomial v i *
          novelPolynomialPrefix v i (fun k => coeff (k + 2 ^ i)) := by
  have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by
    rw [pow_succ]
    omega
  rw [novelPolynomialPrefix, hpow, Finset.sum_range_add]
  rw [novelPolynomialPrefix, novelPolynomialPrefix]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [add_comm (2 ^ i) k, additiveNovelPolynomial_add_two_pow v hk]
  ring

/-- The synthesized prefix has exactly the supplied novel-basis coordinates below `2^i`. -/
theorem additiveNovelBasis_repr_novelPolynomialPrefix_apply
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) (k : ℕ) :
    (additiveNovelBasis v).repr (novelPolynomialPrefix v i coeff) k =
      if k < 2 ^ i then coeff k else 0 := by
  classical
  by_cases hk : k < 2 ^ i
  · simp [novelPolynomialPrefix, ← Polynomial.smul_eq_C_mul,
      ← additiveNovelBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply, hk]
  · simp [novelPolynomialPrefix, ← Polynomial.smul_eq_C_mul,
      ← additiveNovelBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply, hk]

/-- A synthesized prefix has degree at most `d` exactly when every represented coefficient above
`d` vanishes. -/
theorem novelPolynomialPrefix_natDegree_le_iff
    {F : Type} [Field F] (v : ℕ → F) (i d : ℕ) (coeff : ℕ → F) :
    (novelPolynomialPrefix v i coeff).natDegree ≤ d ↔
      ∀ k < 2 ^ i, d < k → coeff k = 0 := by
  rw [← additiveNovelBasis_repr_support_subset_Iic_iff_natDegree_le]
  constructor
  · intro hsupport k hkN hdk
    by_contra hne
    have hmem :
        k ∈ ((additiveNovelBasis v).repr (novelPolynomialPrefix v i coeff)).support := by
      rw [Finsupp.mem_support_iff]
      rw [additiveNovelBasis_repr_novelPolynomialPrefix_apply]
      simp only [hkN, ↓reduceIte]
      exact hne
    have hle := hsupport hmem
    exact (not_le_of_gt hdk) hle
  · intro hzero k hk
    have hkN : k < 2 ^ i := by
      by_contra hnot
      have hrepr :
          (additiveNovelBasis v).repr (novelPolynomialPrefix v i coeff) k = 0 := by
        rw [additiveNovelBasis_repr_novelPolynomialPrefix_apply]
        simp only [hnot, ↓reduceIte]
      exact (Finsupp.mem_support_iff.mp hk) hrepr
    by_contra hnotle
    have hcoeff := hzero k hkN (lt_of_not_ge hnotle)
    have hrepr :
        (additiveNovelBasis v).repr (novelPolynomialPrefix v i coeff) k = 0 := by
      rw [additiveNovelBasis_repr_novelPolynomialPrefix_apply]
      simp only [hkN, ↓reduceIte, hcoeff]
    exact (Finsupp.mem_support_iff.mp hk) hrepr

/-- The binary enumeration of the span of the first `i` vectors. -/
noncomputable def binarySpanPoint {F : Type} [Field F]
    (v : ℕ → F) : ℕ → ℕ → F
  | 0, _ => 0
  | i + 1, k =>
      if k < 2 ^ i then binarySpanPoint v i k
      else v i + binarySpanPoint v i (k - 2 ^ i)

theorem binarySpanPoint_mem
    {F : Type} [Field F] (v : ℕ → F) :
    ∀ {i k : ℕ}, k < 2 ^ i → binarySpanMember v i (binarySpanPoint v i k) := by
  intro i
  induction i with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [binarySpanPoint, binarySpanMember]
  | succ i ih =>
      intro k hk
      by_cases hlow : k < 2 ^ i
      · simp only [binarySpanPoint, hlow, ↓reduceIte, binarySpanMember]
        exact Or.inl (ih hlow)
      ·
        have hrem : k - 2 ^ i < 2 ^ i := by
          rw [pow_succ] at hk
          omega
        simp only [binarySpanPoint, hlow, ↓reduceIte, binarySpanMember]
        right
        simpa using ih hrem

/-- A subspace polynomial is constant on every affine coset of its root span. -/
theorem additiveSubspacePolynomial_eval_add_binarySpanPoint
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0)
    {i k : ℕ} (hk : k < 2 ^ i) (beta : F) :
    (additiveSubspacePolynomial v i).eval (beta + binarySpanPoint v i k) =
      (additiveSubspacePolynomial v i).eval beta := by
  rw [additiveSubspacePolynomial_eval_add v htwo]
  have hroot :
      (additiveSubspacePolynomial v i).eval (binarySpanPoint v i k) = 0 :=
    (additiveSubspacePolynomial_eval_eq_zero_iff v htwo i
      (binarySpanPoint v i k)).mpr (binarySpanPoint_mem v hk)
  rw [hroot, add_zero]

/-- The inverse additive FFT: novel-basis coefficients (indices below `2 ^ i`) of the polynomial
taking the value `values k` at `beta + binarySpanPoint v i k`, computed recursively from the two
half-cosets by the inverse butterfly. -/
noncomputable def inverseAdditiveFFT {F : Type} [Field F]
    (v : ℕ → F) : ℕ → F → (ℕ → F) → ℕ → F
  | 0, _, values => fun _ => values 0
  | i + 1, beta, values =>
      let q0 := inverseAdditiveFFT v i beta values
      let q1 := inverseAdditiveFFT v i (beta + v i)
        (fun k => values (k + 2 ^ i))
      let cInv := ((additiveSubspacePolynomial v i).eval (v i))⁻¹
      let high := fun k => cInv * (q0 k + q1 k)
      fun k =>
        if k < 2 ^ i then
          q0 k + (additiveSubspacePolynomial v i).eval beta * high k
        else high (k - 2 ^ i)

/-- One level of the recursion is one inverse butterfly: the level-`(i + 1)` polynomial is
`P_low + Sᵢ(β) · P_high + Sᵢ · P_high`, where `P_low` and `P_high` are the polynomials with
coefficients `q₀` and `Sᵢ(vᵢ)⁻¹ (q₀ + q₁)`. -/
theorem novelPolynomialPrefix_inverseAdditiveFFT_succ
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (beta : F) (values : ℕ → F) :
    let q0 := inverseAdditiveFFT v i beta values
    let q1 := inverseAdditiveFFT v i (beta + v i) (fun k => values (k + 2 ^ i))
    let cInv := ((additiveSubspacePolynomial v i).eval (v i))⁻¹
    let high := fun k => cInv * (q0 k + q1 k)
    novelPolynomialPrefix v (i + 1) (inverseAdditiveFFT v (i + 1) beta values) =
      novelPolynomialPrefix v i q0 +
        Polynomial.C ((additiveSubspacePolynomial v i).eval beta) *
          novelPolynomialPrefix v i high +
        additiveSubspacePolynomial v i * novelPolynomialPrefix v i high := by
  dsimp only
  rw [novelPolynomialPrefix_succ]
  have hlow :
      novelPolynomialPrefix v i (inverseAdditiveFFT v (i + 1) beta values) =
        novelPolynomialPrefix v i
          (fun k =>
            inverseAdditiveFFT v i beta values k +
              (additiveSubspacePolynomial v i).eval beta *
                (((additiveSubspacePolynomial v i).eval (v i))⁻¹ *
                  (inverseAdditiveFFT v i beta values k +
                    inverseAdditiveFFT v i (beta + v i)
                      (fun j => values (j + 2 ^ i)) k))) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    simp only [inverseAdditiveFFT, hk, ↓reduceIte]
  rw [hlow, novelPolynomialPrefix_add, novelPolynomialPrefix_const_mul]
  have hhigh :
      novelPolynomialPrefix v i
          (fun k => inverseAdditiveFFT v (i + 1) beta values (k + 2 ^ i)) =
        novelPolynomialPrefix v i
          (fun k =>
            ((additiveSubspacePolynomial v i).eval (v i))⁻¹ *
              (inverseAdditiveFFT v i beta values k +
                inverseAdditiveFFT v i (beta + v i)
                  (fun j => values (j + 2 ^ i)) k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have hnot : ¬ k + 2 ^ i < 2 ^ i := by omega
    simp only [inverseAdditiveFFT, hnot, ↓reduceIte, Nat.add_sub_cancel]
  rw [hhigh]

/-- Correctness of the inverse additive FFT: in characteristic two, if `Sⱼ(vⱼ) ≠ 0` for every
`j < i`, the polynomial with coefficients `inverseAdditiveFFT v i beta values` takes the value
`values k` at `beta + binarySpanPoint v i k` for every `k < 2 ^ i`. -/
theorem inverseAdditiveFFT_correct
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0) :
    ∀ {i : ℕ},
      (∀ j < i, (additiveSubspacePolynomial v j).eval (v j) ≠ 0) →
      ∀ (beta : F) (values : ℕ → F) {k : ℕ}, k < 2 ^ i →
        (novelPolynomialPrefix v i (inverseAdditiveFFT v i beta values)).eval
            (beta + binarySpanPoint v i k) = values k := by
  intro i
  induction i with
  | zero =>
      intro hnonzero beta values k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [novelPolynomialPrefix, inverseAdditiveFFT, binarySpanPoint,
        additiveNovelPolynomial]
  | succ i ih =>
      intro hnonzero beta values k hk
      rw [novelPolynomialPrefix_inverseAdditiveFFT_succ]
      rw [novelPolynomialPrefix_const_mul, novelPolynomialPrefix_add]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      by_cases hlow : k < 2 ^ i
      · simp only [binarySpanPoint, hlow, ↓reduceIte]
        rw [additiveSubspacePolynomial_eval_add_binarySpanPoint v htwo hlow]
        rw [ih (fun j hj => hnonzero j (by omega)) beta values hlow]
        let z :=
          ((additiveSubspacePolynomial v i).eval (v i))⁻¹ *
            (values k +
              (novelPolynomialPrefix v i
                (inverseAdditiveFFT v i (beta + v i)
                  (fun j => values (j + 2 ^ i)))).eval
                (beta + binarySpanPoint v i k))
        have hself : (additiveSubspacePolynomial v i).eval beta * z +
            (additiveSubspacePolynomial v i).eval beta * z = 0 := by
          calc
            _ = (2 : F) * ((additiveSubspacePolynomial v i).eval beta * z) := by ring
            _ = 0 := by rw [htwo]; simp
        change values k +
              (additiveSubspacePolynomial v i).eval beta * z +
              (additiveSubspacePolynomial v i).eval beta * z = values k
        rw [add_assoc, hself, add_zero]
      ·
        have hrem : k - 2 ^ i < 2 ^ i := by
          rw [pow_succ] at hk
          omega
        simp only [binarySpanPoint, hlow, ↓reduceIte]
        have hpoint :
            beta + (v i + binarySpanPoint v i (k - 2 ^ i)) =
              (beta + v i) + binarySpanPoint v i (k - 2 ^ i) := by
          ring
        rw [hpoint]
        rw [additiveSubspacePolynomial_eval_add_binarySpanPoint v htwo hrem]
        let x := (beta + v i) + binarySpanPoint v i (k - 2 ^ i)
        let q0 := (novelPolynomialPrefix v i (inverseAdditiveFFT v i beta values)).eval x
        let q1 :=
          (novelPolynomialPrefix v i
            (inverseAdditiveFFT v i (beta + v i)
              (fun j => values (j + 2 ^ i)))).eval x
        have hq1 : q1 = values k := by
          dsimp only [q1, x]
          rw [ih (fun j hj => hnonzero j (by omega)) (beta + v i)
            (fun j => values (j + 2 ^ i)) hrem]
          congr 1
          omega
        have hc : (additiveSubspacePolynomial v i).eval (v i) ≠ 0 :=
          hnonzero i (by omega)
        let c := (additiveSubspacePolynomial v i).eval (v i)
        let a := (additiveSubspacePolynomial v i).eval beta
        have hsubspace :
            (additiveSubspacePolynomial v i).eval (beta + v i) = a + c := by
          dsimp only [a, c]
          rw [additiveSubspacePolynomial_eval_add v htwo]
        rw [hsubspace]
        let z := c⁻¹ * (q0 + q1)
        change q0 + a * z + (a + c) * z = values k
        rw [← hq1]
        have hcz : c * z = q0 + q1 := by
          dsimp only [z]
          exact mul_inv_cancel_left₀ hc (q0 + q1)
        have hself (w : F) : w + w = 0 := by
          calc
            w + w = (2 : F) * w := by ring
            _ = 0 := by rw [htwo]; simp
        calc
          q0 + a * z + (a + c) * z = (q0 + q0) + q1 := by
            rw [show (a + c) * z = a * z + c * z by ring, hcz]
            calc
              q0 + a * z + (a * z + (q0 + q1)) =
                  q0 + (a * z + a * z) + (q0 + q1) := by ring
              _ = (q0 + q0) + q1 := by rw [hself (a * z)]; ring
          _ = q1 := by rw [hself q0, zero_add]

/-- For the basis induced by an additive encoding, the binary span enumeration has no
collisions. -/
theorem binarySpanPoint_additiveEncoding_injective
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) :
    ∀ {i : ℕ}, i ≤ b → ∀ {k l : ℕ}, k < 2 ^ i → l < 2 ^ i →
      binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard) i k =
        binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard) i l →
      k = l := by
  intro i
  induction i with
  | zero =>
      intro hi k l hk hl heq
      omega
  | succ i ih =>
      intro hi k l hk hl heq
      have hi_lt : i < b := by omega
      let v := additiveEncodingBasisSequence enc hinj hcard
      let j : Fin b := ⟨i, hi_lt⟩
      by_cases hklow : k < 2 ^ i
      · by_cases hllow : l < 2 ^ i
        · simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          exact ih (by omega) hklow hllow heq
        ·
          have hlrem : l - 2 ^ i < 2 ^ i := by
            rw [pow_succ] at hl
            omega
          have hkzero : enc (binarySpanPoint v i k) j = false :=
            binarySpanMember_additiveEncoding_zero_above enc hinj hadd hcard
              (by omega) (binarySpanPoint_mem v hklow) j (by simp [j])
          have hlremzero : enc (binarySpanPoint v i (l - 2 ^ i)) j = false :=
            binarySpanMember_additiveEncoding_zero_above enc hinj hadd hcard
              (by omega) (binarySpanPoint_mem v hlrem) j (by simp [j])
          have hbasis : enc (v i) j = true := by
            dsimp only [v, j]
            simpa using
              (additiveEncodingBasisSequence_apply_of_lt enc hinj hcard hi_lt
                ⟨i, hi_lt⟩)
          have hltrue : enc (v i + binarySpanPoint v i (l - 2 ^ i)) j = true := by
            rw [hadd, hbasis, hlremzero]
            simp
          simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          have hbits := congrArg (fun x => enc x j) heq
          rw [hkzero, hltrue] at hbits
          exact Bool.noConfusion hbits
      ·
        by_cases hllow : l < 2 ^ i
        ·
          have hkrem : k - 2 ^ i < 2 ^ i := by
            rw [pow_succ] at hk
            omega
          have hlzero : enc (binarySpanPoint v i l) j = false :=
            binarySpanMember_additiveEncoding_zero_above enc hinj hadd hcard
              (by omega) (binarySpanPoint_mem v hllow) j (by simp [j])
          have hkremzero : enc (binarySpanPoint v i (k - 2 ^ i)) j = false :=
            binarySpanMember_additiveEncoding_zero_above enc hinj hadd hcard
              (by omega) (binarySpanPoint_mem v hkrem) j (by simp [j])
          have hbasis : enc (v i) j = true := by
            dsimp only [v, j]
            simpa using
              (additiveEncodingBasisSequence_apply_of_lt enc hinj hcard hi_lt
                ⟨i, hi_lt⟩)
          have hktrue : enc (v i + binarySpanPoint v i (k - 2 ^ i)) j = true := by
            rw [hadd, hbasis, hkremzero]
            simp
          simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          have hbits := congrArg (fun x => enc x j) heq
          rw [hktrue, hlzero] at hbits
          exact Bool.noConfusion hbits
        ·
          have hkrem : k - 2 ^ i < 2 ^ i := by
            rw [pow_succ] at hk
            omega
          have hlrem : l - 2 ^ i < 2 ^ i := by
            rw [pow_succ] at hl
            omega
          simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          have hremEq :
              binarySpanPoint v i (k - 2 ^ i) =
                binarySpanPoint v i (l - 2 ^ i) :=
            add_left_cancel heq
          have := ih (by omega) hkrem hlrem hremEq
          omega

/-- The complete binary span enumeration is an equivalence with the encoded field. -/
noncomputable def additiveEncodingSpanEquiv
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) : Fin (2 ^ b) ≃ F :=
  Equiv.ofBijective
    (fun k => binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard) b k.val)
    (by
      rw [Nat.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro k l heq
        apply Fin.ext
        exact binarySpanPoint_additiveEncoding_injective enc hinj hadd hcard
          (le_refl b) k.isLt l.isLt heq
      · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        simpa using hcard)

@[simp] theorem additiveEncodingSpanEquiv_apply
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (k : Fin (2 ^ b)) :
    additiveEncodingSpanEquiv enc hinj hadd hcard k =
      binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard) b k.val := rfl

end

end
end PCP.BGHSV05
