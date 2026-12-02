import PCP.BGHSV05.Circuit.Presentation
import ForMathlib.LinearAlgebra.BinaryBasis
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Subspace polynomials for the additive FFT

This file sets up the subspace polynomials on which the additive FFT is built. For a sequence
`v`, `additiveSubspacePolynomial v i` is the monic polynomial of degree `2 ^ i` defined by
`S₀ = X` and `S_{i+1} = S_i² - S_i(v_i) · S_i`. In characteristic two it is additive and its roots
are exactly the `𝔽₂`-span of `v 0, …, v (i-1)`. An injective bit encoding of the field that turns
addition into XOR supplies an ordered basis `additiveEncodingBasis` (the preimages of the coordinate
unit vectors); for that basis, `S_i` is nonzero at the next basis vector `v i`, which is the
nonvanishing condition the inverse additive FFT needs.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- Membership in the binary span of the first `i` vectors of `v`. -/
def binarySpanMember {F : Type} [Sub F] [Zero F] (v : ℕ → F) : ℕ → F → Prop
  | 0, x => x = 0
  | i + 1, x => binarySpanMember v i x ∨ binarySpanMember v i (x - v i)

/-- The subspace polynomial of the first `i` vectors of `v`: `S₀ = X` and
`S_{i+1} = S_i² - S_i(v_i) · S_i`. It is monic of degree `2 ^ i`, and in characteristic two its
roots are exactly the binary span of `v 0, …, v (i-1)`. -/
noncomputable def additiveSubspacePolynomial {F : Type} [Field F]
    (v : ℕ → F) : ℕ → Polynomial F
  | 0 => Polynomial.X
  | i + 1 =>
      let p := additiveSubspacePolynomial v i
      p ^ 2 - Polynomial.C (p.eval (v i)) * p

/-- In characteristic two, every subspace polynomial is additive. -/
theorem additiveSubspacePolynomial_eval_add
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0) :
    ∀ (i : ℕ) (x y : F),
      (additiveSubspacePolynomial v i).eval (x + y) =
        (additiveSubspacePolynomial v i).eval x +
          (additiveSubspacePolynomial v i).eval y := by
  intro i
  induction i with
  | zero =>
      intro x y
      simp [additiveSubspacePolynomial]
  | succ i ih =>
      intro x y
      simp only [additiveSubspacePolynomial, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C]
      rw [ih]
      have hsquare (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
        calc
          (a + b) ^ 2 = a ^ 2 + (2 : F) * (a * b) + b ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 := by rw [htwo]; simp
      rw [hsquare]
      ring

/-- Subspace-polynomial evaluation also preserves subtraction in characteristic two. -/
theorem additiveSubspacePolynomial_eval_sub
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0)
    (i : ℕ) (x y : F) :
    (additiveSubspacePolynomial v i).eval (x - y) =
      (additiveSubspacePolynomial v i).eval x -
        (additiveSubspacePolynomial v i).eval y := by
  apply eq_sub_iff_add_eq.mpr
  have h := additiveSubspacePolynomial_eval_add v htwo i (x - y) y
  simpa using h.symm

/-- The roots of the `i`th subspace polynomial are exactly the first-`i` binary span. -/
theorem additiveSubspacePolynomial_eval_eq_zero_iff
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0) :
    ∀ (i : ℕ) (x : F),
      (additiveSubspacePolynomial v i).eval x = 0 ↔ binarySpanMember v i x := by
  intro i
  induction i with
  | zero =>
      intro x
      simp [additiveSubspacePolynomial, binarySpanMember]
  | succ i ih =>
      intro x
      rw [binarySpanMember]
      simp only [additiveSubspacePolynomial, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C]
      rw [show
        (additiveSubspacePolynomial v i).eval x ^ 2 -
            (additiveSubspacePolynomial v i).eval (v i) *
              (additiveSubspacePolynomial v i).eval x =
          (additiveSubspacePolynomial v i).eval x *
            ((additiveSubspacePolynomial v i).eval x -
              (additiveSubspacePolynomial v i).eval (v i)) by ring]
      rw [mul_eq_zero, ih x, ← additiveSubspacePolynomial_eval_sub v htwo]
      exact or_congr Iff.rfl (ih (x - v i))

/-- The `i`th subspace polynomial is monic of degree `2^i`. -/
theorem additiveSubspacePolynomial_isMonicOfDegree
    {F : Type} [Field F] (v : ℕ → F) :
    ∀ i : ℕ, (additiveSubspacePolynomial v i).IsMonicOfDegree (2 ^ i) := by
  intro i
  induction i with
  | zero =>
      simpa [additiveSubspacePolynomial] using
        (Polynomial.isMonicOfDegree_X_pow F 1)
  | succ i ih =>
      rw [additiveSubspacePolynomial]
      have hpow :
          ((additiveSubspacePolynomial v i) ^ 2).IsMonicOfDegree (2 ^ (i + 1)) := by
        convert ih.pow 2 using 1
        simp [pow_succ]
      apply hpow.sub
      calc
        (Polynomial.C ((additiveSubspacePolynomial v i).eval (v i)) *
            additiveSubspacePolynomial v i).natDegree ≤
            (Polynomial.C ((additiveSubspacePolynomial v i).eval (v i))).natDegree +
              (additiveSubspacePolynomial v i).natDegree :=
          Polynomial.natDegree_mul_le
        _ = 2 ^ i := by
          rw [Polynomial.natDegree_C, ih.natDegree_eq]
          simp
        _ < 2 ^ (i + 1) := by
          rw [pow_succ]
          have hpos : 0 < 2 ^ i := pow_pos (by omega) _
          omega

/-- An additive coordinate encoding maps zero to the all-zero bit vector. -/
theorem additiveEncoding_zero {F : Type} [AddZeroClass F] {b : ℕ}
    (enc : F → Fin b → Bool)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j)) :
    enc 0 = fun _ => false := by
  funext j
  have h := hadd 0 0 j
  simp only [zero_add] at h
  cases henc : enc 0 j <;> simp [henc] at h ⊢

/-- An injective additive Boolean encoding forces the field to have characteristic two. -/
theorem additiveEncoding_two_eq_zero {F : Type} [Field F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j)) :
    (2 : F) = 0 := by
  apply hinj
  funext j
  rw [show (2 : F) = 1 + 1 by norm_num, hadd]
  have hzero := congrFun (additiveEncoding_zero enc hadd) j
  rw [hzero]
  simp

/-- Equal finite cardinalities upgrade an injective coordinate encoding to a bijection. -/
theorem additiveEncoding_bijective {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) :
    Function.Bijective enc := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hcard]
  simp

/-- The bijection between the field and `Fin b → Bool` given by an injective encoding, when
`2 ^ b = |F|`. -/
noncomputable def additiveEncodingEquiv {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) :
    F ≃ (Fin b → Bool) :=
  Equiv.ofBijective enc (additiveEncoding_bijective enc hinj hcard)

export ForMathlib (coordinateUnit)

/-- The ordered field basis obtained by pulling coordinate units through the encoding. -/
noncomputable def additiveEncodingBasis {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (i : Fin b) : F :=
  (additiveEncodingEquiv enc hinj hcard).symm (coordinateUnit i)

theorem additiveEncodingBasis_apply
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (i j : Fin b) :
    enc (additiveEncodingBasis enc hinj hcard i) j = decide (j = i) :=
  congrFun ((additiveEncodingEquiv enc hinj hcard).apply_symm_apply (coordinateUnit i)) j

/-- The encoding basis as a sequence, extended by zero beyond its `b` genuine vectors. -/
noncomputable def additiveEncodingBasisSequence
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (i : ℕ) : F :=
  if hi : i < b then additiveEncodingBasis enc hinj hcard ⟨i, hi⟩ else 0

theorem additiveEncodingBasisSequence_apply_of_lt
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) {i : ℕ} (hi : i < b) (j : Fin b) :
    enc (additiveEncodingBasisSequence enc hinj hcard i) j =
      decide (j = ⟨i, hi⟩) := by
  simp only [additiveEncodingBasisSequence, hi, dite_true]
  rw [additiveEncodingBasis_apply enc hinj hcard ⟨i, hi⟩ j]

/-- A vector in the first-`i` span has no nonzero encoded coordinate at or above `i`. -/
theorem binarySpanMember_additiveEncoding_zero_above
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) :
    ∀ {i : ℕ}, i ≤ b → ∀ {x : F},
      binarySpanMember (additiveEncodingBasisSequence enc hinj hcard) i x →
      ∀ j : Fin b, i ≤ j.val → enc x j = false := by
  intro i hi
  induction i with
  | zero =>
      intro x hx j hj
      simp only [binarySpanMember] at hx
      subst x
      exact congrFun (additiveEncoding_zero enc hadd) j
  | succ i ih =>
      intro x hx j hj
      rw [binarySpanMember] at hx
      rcases hx with hx | hx
      · exact ih (by omega) hx j (by omega)
      ·
        have hsub : enc (x - additiveEncodingBasisSequence enc hinj hcard i) j = false :=
          ih (by omega) hx j (by omega)
        have hi_lt : i < b := by omega
        have hbasis :
            enc (additiveEncodingBasisSequence enc hinj hcard i) j = false := by
          rw [additiveEncodingBasisSequence_apply_of_lt enc hinj hcard hi_lt j]
          simp only [decide_eq_false_iff_not]
          intro heq
          have : j.val = i := congrArg Fin.val heq
          omega
        have hsum := hadd
          (x - additiveEncodingBasisSequence enc hinj hcard i)
          (additiveEncodingBasisSequence enc hinj hcard i) j
        rw [sub_add_cancel, hsub, hbasis] at hsum
        simpa using hsum

/-- The next encoding-basis vector is not in the span of its predecessors. -/
theorem additiveEncodingBasisSequence_not_binarySpanMember
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) {i : ℕ} (hi : i < b) :
    ¬ binarySpanMember (additiveEncodingBasisSequence enc hinj hcard) i
      (additiveEncodingBasisSequence enc hinj hcard i) := by
  intro hmem
  have hhigh := binarySpanMember_additiveEncoding_zero_above enc hinj hadd hcard
    (Nat.le_of_lt hi) hmem ⟨i, hi⟩ (by simp)
  have hone :
      enc (additiveEncodingBasisSequence enc hinj hcard i) ⟨i, hi⟩ = true := by
    simpa using
      (additiveEncodingBasisSequence_apply_of_lt enc hinj hcard hi ⟨i, hi⟩)
  rw [hone] at hhigh
  exact Bool.noConfusion hhigh

/-- For `i < b`, the subspace polynomial of the first `i` encoding-basis vectors is nonzero at the
`i`-th basis vector. -/
theorem additiveSubspacePolynomial_eval_additiveEncodingBasis_ne_zero
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) {i : ℕ} (hi : i < b) :
    (additiveSubspacePolynomial (additiveEncodingBasisSequence enc hinj hcard) i).eval
        (additiveEncodingBasisSequence enc hinj hcard i) ≠ 0 := by
  intro hzero
  apply additiveEncodingBasisSequence_not_binarySpanMember enc hinj hadd hcard hi
  exact (additiveSubspacePolynomial_eval_eq_zero_iff
    (additiveEncodingBasisSequence enc hinj hcard)
    (additiveEncoding_two_eq_zero enc hinj hadd) i
    (additiveEncodingBasisSequence enc hinj hcard i)).mp hzero

end

end
end PCP.BGHSV05
