import PCP.BenSassonSudan.DeBruijn.FiniteField

/-!
# Concrete finite-field choices for the §6.1 embedding

This module records the finite-field part of the Ben-Sasson–Sudan affine embedding in a form that
the `UniAlgCSP` constructions use.  If `k = t + 3`, take the primitive period
degree `s = log₂(k² + 1) + 1` and a quotient modulus of degree `s + k + 1`.  This is enough for
the period-room inequality used by the embedding while keeping the field degree logarithmic in
the window parameter (`exists_univariateFieldChoice`).

This file only supplies `S`, `q`, and the field-size room; the input cube and the coloring
constraint are assembled into a `UniAlgCSP` in the module `PCP.BGHSV05.CSP.Universality`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan

/-- The field data for the §6.1 embedding at window parameter `t`: the word length `k = t + 3`,
a primitive polynomial `S` over `GF(2)` of degree `s` with `k² < 2 ^ s - 1` and
`s ≤ log₂(k² + 1) + 1`, and an irreducible quotient modulus `q` of degree greater than `s + k`. -/
structure UnivariateFieldChoice (t : ℕ) where
  /-- The number of bits in one extended-de Bruijn word. -/
  k : ℕ
  hk : k = t + 3
  /-- Degree of the primitive period polynomial. -/
  s : ℕ
  S : Polynomial (ZMod 2)
  q : Polynomial (ZMod 2)
  hs : 1 < s
  hS : S.Monic
  hSdeg : S.natDegree = s
  hSirr : Irreducible S
  hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1)
  hprimitive : PrimitivePolynomial s S
  hq : q.Monic
  hqdeg : s + k < q.natDegree
  hqirr : Irreducible q
  hlbound : k ^ 2 < 2 ^ s - 1
  /-- The period degree is *logarithmic* in the window parameter.

  The period-room lower bound `hlbound` alone admits arbitrarily large `s`; this upper bound keeps
  the field rank of the §6.1 carrier bounded, which the polylogarithmic query count of the
  verifier needs. The concrete choice built by `exists_univariateFieldChoice` satisfies it with
  equality. -/
  hsbound : s ≤ Nat.log 2 (k ^ 2 + 1) + 1

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; simp [Nat.mul_comm]

/-- A `UnivariateFieldChoice` exists for every `t`, with `s = log₂(k² + 1) + 1` and `q` of degree
`s + k + 1`. -/
theorem exists_univariateFieldChoice (t : ℕ) :
    Nonempty (UnivariateFieldChoice t) := by
  let k := t + 3
  let s := Nat.log 2 (k ^ 2 + 1) + 1
  have hkpos : 0 < k := by
    dsimp [k]
    omega
  have hs : 1 < s := by
    dsimp [s]
    have hpow : 2 ^ 1 ≤ k ^ 2 + 1 := by
      nlinarith [sq_nonneg k]
    have hlog : 1 ≤ Nat.log 2 (k ^ 2 + 1) :=
      Nat.le_log_of_pow_le (by norm_num) hpow
    omega
  obtain ⟨S, hS⟩ := exists_primitivePolynomial s (by omega)
  obtain ⟨q, hq, hqdeg', hqirr⟩ :=
    exists_irreduciblePolynomial (s + k + 1) (by omega)
  have hlbound : k ^ 2 < 2 ^ s - 1 := by
    have hp := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (k ^ 2 + 1)
    dsimp [s] at hp ⊢
    omega
  refine ⟨{
    k := k
    hk := rfl
    s := s
    S := S
    q := q
    hs := hs
    hS := hS.1
    hSdeg := hS.2.1
    hSirr := hS.2.2.1
    hperiod := hS.2.2.2.1
    hprimitive := hS
    hq := hq
    hqdeg := by rw [hqdeg']; omega
    hqirr := hqirr
    hlbound := hlbound
    hsbound := le_refl _ }⟩

end
end
end PCP.BGHSV05
