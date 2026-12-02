import Mathlib

/-!
# The outer-field randomness obstruction in Harsha–Sudan

Harsha–Sudan, *Small PCPs with low query complexity* (ECCC TR00-061), Theorem 2,
claims `SAT ∈ PCP_{1,½+μ}[(3+ε) log n, 16]`.  The randomness is spent by the §3.4 MIP verifier,
which samples `a, b, c ∈ 𝔽^m` and therefore costs `3·m·log₂ q` bits (§3.4).

This file proves the arithmetic showing that this randomness bound cannot be reached by the
paper's own construction in Appendices A and B.  The obstruction is an *integrality* one, and it
does not show up in the paper because the proof of Lemma 4 only manipulates `log q` and `log h`
as real numbers.

The three facts the paper's own construction forces:

* **Routing capacity** (Lemma 8's `h^{m-c} ≥ n`, and the embedding of `GF(2^{n'/m'})` into `H`
  in Appendix A.3): the sum-check grid `H` is a *field*, and its `m`-fold power must be
  able to index the instance, so `log₂ n ≤ m · log₂ h`.
* **Schwartz–Zippel headroom** (Lemma 26's `q ≥ c·m·h`): the outer field is a
  *proper* extension, `h < q`.
* **`H` is a subfield of `𝔽`** (proof of Lemma 26, "let `𝔽` be a field of size `q(n)` … such that
  `H ⊆ 𝔽`"): the interpolations `Ŝ`, `T̂`, `ψ̂`, `ρ̂ᵢ` in that proof need a ring
  homomorphism `H →+* 𝔽`.  Hence `q = h ^ k` for an integer `k = [𝔽 : H]`.

Together these give `k ≥ 2` and hence `3 · m · log₂ q ≥ 6 · log₂ n`: the verifier spends at least
`(6 - o(1)) log n` random bits, not `(3 + ε) log n`, and the associated proof size is
`n^{6-o(1)}` rather than `n^{3+o(1)}`.

**Scope.** The obstruction concerns the paper's proof, not the statement of Theorem 2, which is
very likely true.  Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (BGHSV), whose §6 arithmetization
follows "[HS00]", describe the mechanism: "If `H` were a subfield of the field `F` this step would
have caused a quadratic blow-up, and we avoid this problem by not insisting that `H` be a field…
We cannot take this approach because we will be using a total low-degree test, which needs to
refer to the entire vector space `F^m`."  The Harsha–Sudan construction does use a total
(plane-point) test on all of `𝔽^m`, and does insist that `H` is a field.  Relaxing Definition 7 so
that `H` is only a subset does not help either: Appendix A.2's `α`-multiplication independently
forces `GF(2^{n'/m'}) ⊆ 𝔽`, and grid-interpolating `ψ`, `ρᵢ` instead of transporting them raises
`deg p₁` to `≈ m²h²`, forcing `q ≳ h²` anyway.

The paper's parameter choice (proof of Lemma 4: `m = ε log n / log log n`,
`b = (log n)^{3+1/ε}`, `q = (log n)^{9+c₁+1/ε}`, whence `h ≈ b/(2cm)` and
`log q / log h = (9+c₁+1/ε)/(2+1/ε)`) asks for `[𝔽 : H] → 1⁺` as `ε → 0`.  No field extension has
degree strictly between `1` and `2`, so the parameter schedule is unsatisfiable exactly where it
is needed.

**Corrected statements.**  `PCP.HarshaSudan.lemma4` and `PCP.HarshaSudan.theorem2` are proved at
the corrected `(6 + ε) log n`, with the schedule attaining `outerDegree = 2`, the least value
`outerDegree_ge_two` permits.  The paper's own `(3 + ε)` statements are stated as
`PCP.HarshaSudan.lemma4_paper` / `PCP.HarshaSudan.theorem2_paper`; both rest on
`PCP.HarshaSudan.lemma4_paper_cube`, whose labelled `sorry`
(`TODO(small-lemma4-paper-coefficient)`) refers to this file.

See `PCP/HarshaSudan/ERRATA.md` entry E163.

## Main results

* `outerDegree_ge_two` — a proper subfield extension has degree at least `2`.
* `randomness_ge_two_mul_capacity` — the field-sample cost is at least twice the routing capacity.
* `planePoint_randomness_ge_six_log` — the §3.4 verifier's `3m log q` bits are at least `6 log₂ n`.
* `paper_schedule_infeasible` — no integer extension degree meets the paper's randomness bound.
-/

namespace PCP.HarshaSudan
section
namespace Obstruction

/-- A proper subfield extension has degree at least `2`.

Stated on cardinalities: if `|𝔽| = |H|^k` (which holds with `k = [𝔽 : H]` whenever `H` is a
subfield of the finite field `𝔽`) and the extension is proper, then `2 ≤ k`.  The proof of Lemma 26
needs this fact but does not account for it: Lemma 26's `q ≥ c·m·h` makes the extension proper,
so its degree can never be the `1 + Θ(ε)` that the parameter choice in the proof of Lemma 4
requires. -/
theorem outerDegree_ge_two {h q k : ℕ} (hh : 2 ≤ h) (hqk : q = h ^ k) (hlt : h < q) : 2 ≤ k := by
  by_contra hk
  interval_cases k <;> simp_all

/-- The `m` field samples cost at least twice the routing capacity.

`L` is `log₂` of the instance size, `e = log₂ h` the grid field's binary degree, and `e * k`
is `log₂ q` for the outer field.  Routing (Lemma 8, Appendix A.3) forces `L ≤ m * e`, and
`outerDegree_ge_two` forces `2 ≤ k`. -/
theorem randomness_ge_two_mul_capacity {L m e k : ℕ} (hcap : L ≤ m * e) (hk : 2 ≤ k) :
    2 * L ≤ m * (e * k) := by
  calc 2 * L ≤ 2 * (m * e) := by omega
    _ = m * (e * 2) := by ring
    _ ≤ m * (e * k) := by
        exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left e hk)

/-- **The obstruction.**  The §3.4 verifier's `3·m·log₂ q` plane-point random bits are at
least `6·log₂ n`, against Theorem 2's claimed `(3+ε) log n`.

Hypotheses, all forced by the paper's own construction:
* `hcap : L ≤ m * e` — routing capacity, `h^m` must index the instance;
* `hh : 2 ≤ h`, `hqk : q = h ^ k` — `H` is a subfield of `𝔽` of integer degree `k`;
* `hlt : h < q` — Lemma 26's `q ≥ c·m·h` makes the extension proper.

Read `e = log₂ h`, so that `e * k = log₂ q` and `3 * (m * (e * k))` is the paper's
`3 m log q`; the hypotheses do not tie `e` to `h`, and the bound holds for any `e` satisfying
`hcap`. -/
theorem planePoint_randomness_ge_six_log {L m e h q k : ℕ}
    (hcap : L ≤ m * e) (hh : 2 ≤ h) (hqk : q = h ^ k) (hlt : h < q) :
    6 * L ≤ 3 * (m * (e * k)) := by
  have hk : 2 ≤ k := outerDegree_ge_two hh hqk hlt
  have := randomness_ge_two_mul_capacity (L := L) (m := m) (e := e) (k := k) hcap hk
  omega

/-- **The paper's schedule is infeasible.**  The proof of Lemma 4 needs the outer field to satisfy
`m * log₂ q ≤ (1 + t) * L` for a slack `t < 1` (this is what turns `3 m log q` into
`(3+ε) log n`), while routing needs `L ≤ m * log₂ h` and Lemma 26 needs a proper extension.
No integer extension degree does both.

Here `t` is a natural number, so `t < 1` means `t = 0` and the statement covers only
`m * (e * k) ≤ L`; for a real slack `t < 1` the contradiction follows in the same way from
`randomness_ge_two_mul_capacity`. -/
theorem paper_schedule_infeasible {L m e h q k t : ℕ}
    (hL : 0 < L) (ht : t < 1)
    (hcap : L ≤ m * e) (hh : 2 ≤ h) (hqk : q = h ^ k) (hlt : h < q)
    (hslack : m * (e * k) ≤ (1 + t) * L) : False := by
  have hk : 2 ≤ k := outerDegree_ge_two hh hqk hlt
  have h2 : 2 * L ≤ m * (e * k) :=
    randomness_ge_two_mul_capacity (L := L) (m := m) (e := e) (k := k) hcap hk
  interval_cases t
  omega

end Obstruction
end
end PCP.HarshaSudan
