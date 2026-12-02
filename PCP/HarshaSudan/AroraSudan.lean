import PCP.HarshaSudan.AroraSudan.Lemma5

/-!
# Lemma 5 of Harsha–Sudan: the Arora–Sudan composition

Harsha and Sudan, *Small PCPs with low query complexity* (ECCC TR00-061), §2.1 states:

> The first composition lemma we use is an off-the-shelf product due to [3]. Similar lemmas are
> implicit in the works of Bellare et al. [5] and Raz and Safra [13].
>
> Lemma 5 ([3]) For every `ε > 0` and `p < ∞`, there exist constants `c₁, c₂, c₃` such that for
> every `r, a : ℤ⁺ → ℤ⁺`,
>
> `MIP_{1,ε}[p, r, a] ⊆ MIP_{1, ε^{1/(2p+2)}}[p+3, r + c₁ log a, c₂ (log a)^{c₃}]`.

Reference `[3]` is Arora–Sudan, *Improved low degree testing and its applications* (STOC 1997).
Harsha–Sudan apply the lemma twice in the proof of Theorem 2 (`3 → 6 → 9` provers). This
component proves it from Arora–Sudan's Lemma 31 and Appendix B instead of citing it:
`PCP.HarshaSudan.lemma5_cs` (module `PCP.HarshaSudan.AroraSudan.Lemma5CS`) is the lemma on the
circuit-size class `MIPMembershipCS` of Arora–Sudan's Definition 5, with soundness
`α·ε^{1/(2p+2)}` for a constant `α`. The paper's constant-free statement is
`PCP.HarshaSudan.lemma5_paper` (module `PCP.HarshaSudan.AroraSudan.Lemma5`), which the argument of
Appendix B does not prove (`ERRATA.md` E166); it is stated with a `sorry`.

## Formalization choices

* **`Nat.clog 2 (a n + 2)` for `log a`.** Definition 3's `a : ℤ⁺ → ℤ⁺` is a positive-integer
  function, and the `log a` in Lemma 5 is a logarithm of `a(n)` whose base is absorbed into the
  constants `c₁, c₂, c₃`. The shift by `2` keeps the logarithm at least `1` when `a n ∈ {0, 1}`,
  where a literal `log₂` would be `≤ 0` and useless as an additive bound on randomness or answer
  size. The same shift appears in `PCP.logNatSize` (module `PCP.Verifier.AsymptoticScale`).
* **`≤`, not `=`, for the new randomness and answer length.** The paper's `r + c₁ log a` and
  `c₂ (log a)^{c₃}` are upper bounds on what the composed verifier needs (a verifier using less
  randomness or answer length is at least as good), so `lemma5_cs` produces functions `r', a'`
  with `r' n ≤ r n + c₁ * clog ...` and `a' n ≤ c₂ * clog ... ^ c₃`. `MIPMembership.mono`
  (module `PCP.HarshaSudan.MIPClass`) pads a verifier up to a larger bound when equality is
  needed.
* **`ε ^ ((1:ℝ)/(2*(p:ℝ)+2))` via `Real.rpow`.** The exponent `1/(2p+2)` is not an integer, so
  the new soundness `ε^{1/(2p+2)}` is a real power, matching `ε : ℝ` throughout
  `PCP.HarshaSudan.MIPVerifier`.
* **`Nonempty (MIPMembershipCS ...)` on both sides.** `MIPMembershipCS` contains a `Question`
  type family and is therefore `Type`-valued, not `Prop`-valued. The containment
  `MIP_{1,ε}[...] ⊆ MIP_{1,ε'}[...]` is a statement about which languages belong to which class,
  so it reads "if `L` has a verifier on the left, it has one on the right":
  `Nonempty (MIPMembershipCS p Stmt L 1 ε r a size B) → ∃ r' a' size', Nonempty
  (MIPMembershipCS (p+3) Stmt L 1 (…) r' a' size' B)`.

Lemmas 5 and 6 are the two composition steps of Theorem 2 ("We first apply Lemma 4 to get a
3-prover MIP for SAT, then apply Lemma 5 twice to get a 6- and then a 9-prover MIP for SAT."):
Lemma 4's 3-prover MIP passes through `lemma5_cs` once to give a 6-prover MIP, then again to give
a 9-prover MIP, before Lemma 6 turns it into a 16-query PCP.

## Contents

This module declares nothing; it imports `PCP.HarshaSudan.AroraSudan.Lemma5`, which contains
`lemma5_paper`. `lemma5_cs` is in `PCP.HarshaSudan.AroraSudan.Lemma5CS`.
-/
