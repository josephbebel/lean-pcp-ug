import Invariance.FKMW.Applications.Defs
import Invariance.FKMW.Applications.Intersecting.MeasuresClose
import Invariance.FKMW.Applications.Intersecting.Cross
import Invariance.FKMW.Applications.Intersecting.MuP
import Invariance.FKMW.Applications.Intersecting.MuPFriedgut
import Boolean.Friedgut.Endpoint

/-!
# Combinatorial inputs to the `t`-intersecting stability theorem

Statements of the combinatorial results used in the proof of Theorem 9.3 (stability of
`t`-intersecting families) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*.

* `measures_close`: Lemma 3.4 for events depending on the coordinates in `J`: the slice and
  `μ_p` probabilities agree up to relative error `|J|²/(2p(1-p)n)`. The constant is `1/2`, not the
  paper's `1/4`: with `1/4` the lemma fails (`r = |J| = 3`, the all-ones pattern, has relative error
  tending to `7/9 > 3/4`); see `ERRATA.md` E126.
* `cross_intersecting_weak'`: `|F| + |G| ≤ C(n,b)` for cross-intersecting `a`-uniform and
  `b`-uniform families, `a ≤ b`, `a + b ≤ n`. This weak form of Theorem 9.9 (Frankl–Tokushige) is
  the one Theorem 9.3 uses. The sharp bound `C(n,b) - C(n-a,b) + 1` needs both families nonempty
  (`F = ∅` and `G` everything is a counterexample otherwise); the corrected form is
  `cross_intersecting_FT`.
* `tEKR_mup`: Theorem 9.4, the `t`-intersecting Erdős–Ko–Rado theorem for `μ_p`. Part (a), the
  bound `μ_p(F) ≤ p^t` for `p ≤ 1/(t+1)`, is `tEKR_mup_le'` (from `Boolean.Friedgut.muP_le_pow`
  and continuity at the endpoint); a second proof by lifting to slices (Dinur–Safra) is
  `tEKR_mup_le`. Part (b), uniqueness of the extremal families for `p < 1/(t+1)`, is
  `tEKR_mup_star`. Part (c), the endpoint `p = 1/(t+1)`, is `tEKR_mup_frankl`, from
  `Boolean.Friedgut.isUmvirate_or_frankl_of_muP_eq_endpoint`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability

open scoped BigOperators

noncomputable section

/-- **Lemma 3.4** for events on the coordinates `coords` (`A` is the set of admissible patterns
`S ∩ coords`): if `|coords|² ≤ n`, the slice probability of the event differs from its `μ_p`
probability by at most `|coords|²/(2p(1-p)n)` times the latter. The constant `1/2` replaces the
paper's `1/4` (`ERRATA.md` E126). -/
theorem measures_close {n r : ℕ} (hn : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n)
    (hp0 : 0 < p) (hp1 : p < 1) {coords : Finset (Fin n)} (hJ : coords.card ^ 2 ≤ n)
    (A : Finset (Finset (Fin n))) (hA : ∀ B ∈ A, B ⊆ coords) :
    |avg (fun S : Slice n r => if S.1 ∩ coords ∈ A then (1 : ℝ) else 0) -
        ∑ B ∈ A, p ^ B.card * (1 - p) ^ (coords.card - B.card)| ≤
      ((coords.card : ℝ) ^ 2 / (2 * p * (1 - p) * n)) *
        ∑ B ∈ A, p ^ B.card * (1 - p) ^ (coords.card - B.card) :=
  measures_close_events hn hp hp0 hp1 hJ A hA

/-- Weak Frankl–Tokushige bound: cross-intersecting `a`-uniform and `b`-uniform families on `[n]`
(`a ≤ b`, `a + b ≤ n`) satisfy `|F| + |G| ≤ C(n,b)`. -/
theorem cross_intersecting_weak' {n a b : ℕ} (hab : a ≤ b) (hn : a + b ≤ n)
    (F G : Finset (Finset (Fin n))) (hF : IsUniform a F) (hG : IsUniform b G)
    (hcross : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) :
    F.card + G.card ≤ Nat.choose n b :=
  cross_intersecting_weak hab hn F G hF hG hcross

/-- **Theorem 9.4 (b)**: for `0 < p < 1/(t+1)`, a `t`-intersecting family with `μ_p(F) = p^t` is a
`t`-star `{A : S ⊆ A}`, `|S| = t`. -/
theorem tEKR_mup_star {J t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hp' : p < 1 / (t + 1))
    (F : Finset (Finset (Fin J))) (hF : IsTIntersecting t F) (hμ : muP J p F = p ^ t) :
    ∃ S : Finset (Fin J), S.card = t ∧ F = Finset.univ.powerset.filter fun A => S ⊆ A := by
  exact tEKR_mup_star' ht hp hp' F hF hμ

/-- **Theorem 9.4 (c)**: at `p = 1/(t+1)` with `t ≥ 2`, a `t`-intersecting family with
`μ_p(F) = p^t` is a `t`-star or a Frankl family `{A : |A ∩ S| ≥ t+1}` with `|S| = t+2`. -/
theorem tEKR_mup_frankl {J t : ℕ} (ht : 2 ≤ t) {p : ℝ} (hp : p = 1 / (t + 1))
    (F : Finset (Finset (Fin J))) (hF : IsTIntersecting t F) (hμ : muP J p F = p ^ t) :
    (∃ S : Finset (Fin J), S.card = t ∧ F = Finset.univ.powerset.filter fun A => S ⊆ A) ∨
    (∃ S : Finset (Fin J), S.card = t + 2 ∧
      F = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card) := by
  rw [muP_eq_friedgut] at hμ
  rcases Boolean.Friedgut.isUmvirate_or_frankl_of_muP_eq_endpoint ht hp hF hμ with
    ⟨T, hT, hFT⟩ | ⟨S, hS, hFS⟩
  · exact Or.inl ⟨T, hT, by rw [Finset.powerset_univ]; exact hFT⟩
  · exact Or.inr ⟨S, hS, by rw [Finset.powerset_univ]; exact hFS⟩

/-- **Theorem 9.4** (`t`-intersecting Erdős–Ko–Rado for `μ_p`), parts (a), (b) and (c), for
families on `J` points and `0 < p ≤ 1/(t+1)`. -/
theorem tEKR_mup {J t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / (t + 1))
    (F : Finset (Finset (Fin J))) (hF : IsTIntersecting t F) :
    muP J p F ≤ p ^ t ∧
    (p < 1 / (t + 1) → muP J p F = p ^ t → ∃ S : Finset (Fin J), S.card = t ∧
        F = Finset.univ.powerset.filter fun A => S ⊆ A) ∧
    (2 ≤ t → p = 1 / (t + 1) → muP J p F = p ^ t →
      (∃ S : Finset (Fin J), S.card = t ∧ F = Finset.univ.powerset.filter fun A => S ⊆ A) ∨
      (∃ S : Finset (Fin J), S.card = t + 2 ∧
        F = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card)) :=
  ⟨tEKR_mup_le' ht hp hp' hF, fun h1 h2 => tEKR_mup_star ht hp h1 F hF h2,
    fun h1 h2 h3 => tEKR_mup_frankl h1 h2 F hF h3⟩

end

end Applications

end

end Invariance.FKMW
