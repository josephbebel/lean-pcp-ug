import PCP.GoldreichSudan.Theorem57.MainCode
import PCP.GoldreichSudan.BSVW.Theorem52Rate

/-!
# BSVW03 Section 5: the locally testable codes, constructed

The module `PCP.BSVW03.LocallyTestableCodes` defines the objects of Section 5 of Ben-Sasson,
Sudan, Vadhan and Wigderson (BSVW03): `LTCFamily`, `localView`, `rejectionProb`, `sqrtLog`. This
module states the two existence results of that section, **Lemma 5.1** and **Theorem 5.2**, and
proves both from a concrete construction built in this library.

## Why the statements live here and not next to `LTCFamily`

Both theorems are witnessed by families defined under `PCP.GoldreichSudan`, this library's
formalization of Goldreich--Sudan [17] (*Locally Testable Codes and PCPs of Almost-Linear
Length*, ECCC TR02-050), which is the reference BSVW cite when they defer Section 5's proofs
to "the final version". That component imports `PCP.BSVW03.LocallyTestableCodes` for the
`LTCFamily` structure itself (for instance through `PCP.GoldreichSudan.BSVW.FamilyParameters`),
so the statements cannot be proved in the module that defines the structure. They are placed
here instead, in a module downstream of both. The namespace is the same, so the names are
`PCP.BSVW03.lemma5_1` and `PCP.BSVW03.theorem5_2`.

## The witnesses

* Lemma 5.1: `PCP.GoldreichSudan.bsvwLTCFamily 6` (module `PCP.GoldreichSudan.BSVW.LTCFamily`),
  a two-query `GF(2)`-linear family with `soundnessConst = 1/2^45` and `distanceConst = 1/2`,
  built from the collision-aware canonical-line carrier augmented by normalized
  projective-origin lines (module `PCP.GoldreichSudan.BSVW.AugmentedTester`). Its properties are
  collected in `PCP.GoldreichSudan.bsvw_lemma5_1_bridge`.
* Theorem 5.2: `PCP.GoldreichSudan.bsvwBinaryLTCFamily`, the alphabet-collapsed binary family,
  whose properties are collected in `PCP.GoldreichSudan.bsvw_theorem5_2_bridge`.

Both `_bridge` lemmas state these conclusions verbatim, so each theorem below is the corresponding
lemma applied directly.
-/

namespace PCP.BSVW03
section

noncomputable section

/--
**Lemma 5.1** (§5).

> For infinitely many `k`, there exists a polynomial-time constructible family
> of `GF(2)`-linear locally testable codes mapping `k` bits to
> `n = k · 2^{O(√log k)}` symbols over alphabet `{0,1}^l`, where
> `l = 2^{Õ(√log k)}`. Furthermore the codes have distance `Ω(n)`.

The paper's own proof sketch derives this from the derandomized low-degree
test of Section 4 together with the truncated Friedl--Sudan code construction
of Goldreich--Sudan [17]. Proved here from this library's own
formalization of [17]; see the module docstring for the witness and for why
the statement lives in this module rather than beside `LTCFamily`.

The alphabet bound is needed for non-vacuity: see item 2 of the non-degeneracy analysis in the
module docstring of `PCP.BSVW03.LocallyTestableCodes`.
-/
theorem lemma5_1 :
    ∃ q : ℕ, ∃ Fam : LTCFamily (ZMod 2) q,
      (∃ C : ℝ, 0 < C ∧ ∀ k ∈ Fam.Idx,
        (Fam.blockLength k : ℝ) ≤ (k : ℝ) * Real.rpow 2 (C * sqrtLog k)) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ k ∈ Fam.Idx,
        (Fam.alphabetBits k : ℝ) ≤
          Real.rpow 2 (C * sqrtLog k * (Real.log (sqrtLog k + 2)) ^ c)) :=
  PCP.GoldreichSudan.bsvw_lemma5_1_bridge

/--
**Theorem 5.2** (§5), which is Theorem 1.2 of the introduction (§1.2).

> For infinitely many `k`, there exists a polynomial-time constructible family
> of linear locally testable codes mapping `k` bits to `n = k · 2^{Õ(√log k)}`
> bits. Furthermore the codes have distance `Ω(n)`.

This upgrades Lemma 5.1 by collapsing the alphabet to plain bits
(`alphabetBits = 1`), at the cost of folding the alphabet blowup into the
block length's exponent (`O` becomes `Õ`). The paper's own derivation
(§5) reduces the large-alphabet problem to a PCP-based
alphabet reduction that it attributes entirely to Goldreich--Sudan [17]:
"This problem was once again solved by [17], so plugging in our explicit
constructions we get the following theorem. (A proof can be reconstructed
using [17] and details will be given in the final version.)"
Proved here from this library's formalization of [17]:
the alphabet reduction is the Stage-1/Stage-2 composition assembled in
`PCP.GoldreichSudan.BSVW.Theorem52`, with its rate bounded in
`PCP.GoldreichSudan.BSVW.Theorem52Rate`.

`alphabetBits ≡ 1` is what makes this statement's non-vacuity independent of
any alphabet bound: it forces `blockLength k ≥ k`, so a `q`-query tester reads
a vanishing fraction of the codeword.
-/
theorem theorem5_2 :
    ∃ q : ℕ, ∃ Fam : LTCFamily (ZMod 2) q,
      (∀ k, Fam.alphabetBits k = 1) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ k ∈ Fam.Idx,
        (Fam.blockLength k : ℝ) ≤ (k : ℝ) *
          Real.rpow 2 (C * sqrtLog k * (Real.log (sqrtLog k + 2)) ^ c)) :=
  PCP.GoldreichSudan.bsvw_theorem5_2_bridge

end

end
end PCP.BSVW03
