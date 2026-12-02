import PCP.MRLowDegree.Section6.PointConsistency.Variance
import PCP.MRLowDegree.Section6.PointConsistency.LineVariance

/-!
# Subspace variance of the point agreement rate for multi-line subspaces

This file applies the Jensen subspace-reduction lemma
`pointSetAgreementRate_variance_le_of_lineProduct` to subspaces made of several lines: each
subspace `ω : Ω` presents its points as a product `L × F` of an internal-line index `L` and the
line's `F`-points, with candidate and prover values `q ω, b ω : L × F → F`.

If every pair `(ω, ℓ)` is identified, via an equivalence
`e : Ω × L ≃ (Fin m → K) × (Fin m → F)`, with a subfield-line sample `(y, z)` carrying the
candidate values `t ↦ Q₀(z + t·y)` and prover values `t ↦ B₀(z + t·y)`, then the variance over
`ω : Ω` of the per-subspace `pointSetAgreementRate` around `g = lowDegreeAgreementProb B₀ Q₀`
is at most `1 / |K|`.

The proof has three steps:

1. `pointSetAgreementRate_variance_le_of_lineProduct` (Jensen) bounds the variance over `Ω` by
   the variance over the lines `Ω × L`. The single-line bound fixes one line per `ω`, so it does
   not cover this case.
2. `Probability.avg_eq_of_const` rewrites each line term from `q`, `b` to the subfield-line
   values, using `hq` and `hb`.
3. `pointSetAgreementRate_perSubspaceVariance_le_inv_card`, applied with index set `Ω × L`,
   gives the bound `1/|K|` (Corollary 5.6 of Moshkovitz–Raz, *Sub-constant error low degree
   test of almost-linear size*, tightened to `1/|K|`).

The conclusion is a variance bound over subspaces `Ω`, the form of the hypothesis `hvar` of
the point-consistency consolidation `subspaceLDT_pointConsistency_consolidation`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/--
**Variance bound for multi-line subspaces.**

Let each subspace `ω : Ω` have points `L × F` (internal line, point on the line) with
candidate and prover values `q ω, b ω : L × F → F`. If every line `(ω, ℓ)`, identified via `e`
with a subfield-line sample `(y, z)`, carries the candidate `t ↦ Q₀(z + t·y)` and the prover
`t ↦ B₀(z + t·y)`, then the variance over `ω` of `pointSetAgreementRate (q ω) (b ω)` around
`g = lowDegreeAgreementProb B₀ Q₀` is at most `1 / |K|`.
-/
theorem pointSetAgreementRate_subspaceVariance_le_inv_card_of_multiLine
    {Ω L : Type*} [Fintype Ω] [Nonempty Ω] [Fintype L] [Nonempty L]
    {m : ℕ} (q b : Ω → L × F → F) {g : ℝ}
    (B₀ : (Fin m → F) → F) (Q₀ : MvPolynomial (Fin m) F)
    (e : Ω × L ≃ (Fin m → K) × (Fin m → F))
    (hg : g = lowDegreeAgreementProb (K := F) (n := m) B₀ Q₀)
    (hq : ∀ (p : Ω × L) (t : F),
      q p.1 (p.2, t) =
        MvPolynomial.eval
          ((e p).2 + subfieldLineMap (K := K) (F := F) m (e p).1 t) Q₀)
    (hb : ∀ (p : Ω × L) (t : F),
      b p.1 (p.2, t) =
        B₀ ((e p).2 + subfieldLineMap (K := K) (F := F) m (e p).1 t)) :
    Probability.avg (fun ω : Ω => (pointSetAgreementRate (q ω) (b ω) - g) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  -- Step 1: Jensen reduction from `Ω` to `Ω × L`.
  refine pointSetAgreementRate_variance_le_of_lineProduct (M := F) q b g ?_
  -- Step 2: rewrite each line term to the subfield-line values.
  have hterm : ∀ p : Ω × L,
      (pointSetAgreementRate (fun t : F => q p.1 (p.2, t))
          (fun t : F => b p.1 (p.2, t)) - g) ^ (2 : ℕ) =
      (pointSetAgreementRate
          (fun t : F =>
            MvPolynomial.eval
              ((e p).2 + subfieldLineMap (K := K) (F := F) m (e p).1 t) Q₀)
          (fun t : F =>
            B₀ ((e p).2 + subfieldLineMap (K := K) (F := F) m (e p).1 t)) - g) ^
        (2 : ℕ) := by
    intro p
    have h1 : (fun t : F => q p.1 (p.2, t)) =
        (fun t : F =>
          MvPolynomial.eval
            ((e p).2 + subfieldLineMap (K := K) (F := F) m (e p).1 t) Q₀) := by
      funext t; exact hq p t
    have h2 : (fun t : F => b p.1 (p.2, t)) =
        (fun t : F =>
          B₀ ((e p).2 + subfieldLineMap (K := K) (F := F) m (e p).1 t)) := by
      funext t; exact hb p t
    rw [h1, h2]
  rw [Probability.avg_eq_of_const hterm]
  -- Step 3: per-subspace bound at the composite index `Ω × L`.
  exact pointSetAgreementRate_perSubspaceVariance_le_inv_card
    (Ω := Ω × L) (m := m)
    (B := fun _ => B₀) (Q := fun _ => Q₀)
    (basePt := fun p => (e p).2) (dir := fun p => (e p).1)
    B₀ Q₀ e
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => hg.symm)

end

end
end PCP.MRLowDegree
