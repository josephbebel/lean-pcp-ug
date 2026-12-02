import Slice.LowDegreeTest.Matching.Reindex
import Slice.LowDegreeTest.BooleanCube.Subcube
import Slice.LowDegreeTest.Matching.Polynomial
import Slice.LowDegreeTest.Matching.Switch
import Slice.LowDegreeTest.Section4.ErrorUnion

/-!
# Reindexing local matching polynomials

Relabelling the edges of a matching relabels the cube coordinates of its restriction. This file
transports local polynomials, their degree and their error sets along such a relabelling.
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- The relabelling of matching variables induced by `τ`: cube variables are fixed and the edge
variable `k` is sent to `τ.symm k`. -/
def matchingReindexVariableMap {n₁ n₀ : ℕ}
    (τ : Fin n₀ ≃ Fin n₀) :
    MatchingVariable n₁ n₀ → MatchingVariable n₁ n₀ :=
  Sum.elim Sum.inl (fun k => Sum.inr (τ.symm k))

/-- The polynomial `p` with its edge variables relabelled by `τ`. Evaluated at
`(x, matchingReindexCube τ b)` it agrees with `p` at `(x, b)`
(`matchingReindexPolynomial_eval`). -/
noncomputable def matchingReindexPolynomial {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (τ : Fin n₀ ≃ Fin n₀)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    GroupPolynomial (MatchingVariable n₁ n₀) G :=
  groupPolynomialMap (matchingReindexVariableMap τ) p

lemma matchingReindexPolynomial_eval {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (τ : Fin n₀ ≃ Fin n₀)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (x : BooleanCube n₁) (b : BooleanCube n₀) :
    GroupPolynomial.eval (matchingReindexPolynomial τ p) matchingCoordinate
        (x, matchingReindexCube τ b) =
      GroupPolynomial.eval p matchingCoordinate (x, b) := by
  have hcoord : ∀ i,
      matchingCoordinate (x, matchingReindexCube τ b)
          (matchingReindexVariableMap τ i) =
        matchingCoordinate (x, b) i := by
    intro i
    cases i with
    | inl i => rfl
    | inr k =>
        simp [matchingCoordinate, matchingReindexVariableMap,
          matchingReindexCube]
  calc
    GroupPolynomial.eval (matchingReindexPolynomial τ p) matchingCoordinate
        (x, matchingReindexCube τ b) =
        GroupPolynomial.eval p
          (fun y i => matchingCoordinate y (matchingReindexVariableMap τ i))
          (x, matchingReindexCube τ b) := by
      change GroupPolynomial.eval
        (groupPolynomialMap (matchingReindexVariableMap τ) p) matchingCoordinate
          (x, matchingReindexCube τ b) = _
      exact eval_groupPolynomialMap matchingCoordinate
        (matchingReindexVariableMap τ) p
        (x, matchingReindexCube τ b)
    _ = GroupPolynomial.eval p matchingCoordinate (x, b) := by
      exact eval_groupPolynomial_congr p
        (fun y i => matchingCoordinate y (matchingReindexVariableMap τ i))
        matchingCoordinate (x, matchingReindexCube τ b) (x, b) hcoord

lemma matchingReindexPolynomial_degree {n₁ n₀ d : ℕ} {G : Type*}
    [AddCommGroup G] (τ : Fin n₀ ≃ Fin n₀)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (matchingReindexPolynomial τ p).HasDegreeAtMost d := by
  exact hasDegreeAtMost_groupPolynomialMap
    (matchingReindexVariableMap τ) p d hp

/-- `matchingReindexCube τ`, `b ↦ b ∘ τ`, as an equivalence of `BooleanCube n`. -/
def matchingReindexCubeEquiv {n : ℕ} (τ : Fin n ≃ Fin n) :
    BooleanCube n ≃ BooleanCube n :=
  { toFun := matchingReindexCube τ
    invFun := matchingReindexCube τ.symm
    left_inv := by
      intro b
      funext k
      simp [matchingReindexCube]
    right_inv := by
      intro b
      funext k
      simp [matchingReindexCube] }

/-- The equivalence of `BooleanCube n₁ × BooleanCube n₀` that relabels the second factor by
`matchingReindexCubeEquiv τ` and fixes the first. -/
def matchingReindexPointEquiv {n₁ n₀ : ℕ} (τ : Fin n₀ ≃ Fin n₀) :
    (BooleanCube n₁ × BooleanCube n₀) ≃
      (BooleanCube n₁ × BooleanCube n₀) :=
  Equiv.prodCongr (Equiv.refl _) (matchingReindexCubeEquiv τ)

lemma matchingErrorSet_mem_reindex_iff {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (τ : Fin n₀ ≃ Fin n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (z : BooleanCube n₁ × BooleanCube n₀) :
    matchingReindexPointEquiv τ z ∈
        matchingErrorSet (matchingReindex M τ) f
          (matchingReindexPolynomial τ p) ↔
      z ∈ matchingErrorSet M f p := by
  rcases z with ⟨x, b⟩
  rw [mem_matchingErrorSet, mem_matchingErrorSet]
  change
    GroupPolynomial.eval (matchingReindexPolynomial τ p) matchingCoordinate
        (x, matchingReindexCube τ b) ≠
      f x (matchingCompletion (matchingReindex M τ)
        (matchingReindexCube τ b)) ↔
    GroupPolynomial.eval p matchingCoordinate (x, b) ≠
      f x (matchingCompletion M b)
  rw [matchingReindexPolynomial_eval, matchingReindex_completion]

lemma matchingErrorSet_reindex_image {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (τ : Fin n₀ ≃ Fin n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    matchingErrorSet (matchingReindex M τ) f
          (matchingReindexPolynomial τ p) =
      (matchingErrorSet M f p).image (matchingReindexPointEquiv τ) := by
  classical
  apply Finset.ext
  intro y
  constructor
  · intro hy
    let z := (matchingReindexPointEquiv τ).symm y
    have hz : z ∈ matchingErrorSet M f p := by
      apply (matchingErrorSet_mem_reindex_iff M τ f p z).mp
      simpa [z] using hy
    apply Finset.mem_image.mpr
    exact ⟨z, hz, (matchingReindexPointEquiv τ).apply_symm_apply y⟩
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
    rw [← hzy]
    exact (matchingErrorSet_mem_reindex_iff M τ f p z).mpr hz

lemma matchingErrorSet_card_reindex {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (τ : Fin n₀ ≃ Fin n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    (matchingErrorSet (matchingReindex M τ) f
      (matchingReindexPolynomial τ p)).card =
      (matchingErrorSet M f p).card := by
  rw [matchingErrorSet_reindex_image]
  exact Finset.card_image_of_injective _
    (matchingReindexPointEquiv τ).injective

/-- Relabelling the edges preserves a local approximation: if `p` has degree at most `d` and
disagrees with the restriction of `f` along `M` on at most a `δ` fraction of
`BooleanCube n₁ × BooleanCube n₀`, then the relabelled polynomial has the same properties for
the relabelled matching `matchingReindex M τ`. -/
lemma matchingReindex_preserves_local_bounds
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀) (τ : Fin n₀ ≃ Fin n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (δ : ℚ)
    (herror : ((matchingErrorSet M f p).card : ℚ) ≤
      δ * (2 : ℚ) ^ (n₁ + n₀)) :
    (matchingReindexPolynomial τ p).HasDegreeAtMost d ∧
      ((matchingErrorSet (matchingReindex M τ) f
        (matchingReindexPolynomial τ p)).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀) := by
  constructor
  · exact matchingReindexPolynomial_degree τ p hp
  · rw [matchingErrorSet_card_reindex]
    exact herror

end Slice.LowDegreeTest
