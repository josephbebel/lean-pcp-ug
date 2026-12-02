import PCP.MRLowDegree.Section5.LineAgreementVariance
import PCP.MRLowDegree.Sampling.InternalLineVariance

/-!
# Variance of point-set agreement rates on subfield lines

This file restates the second-moment bound of Corollary 5.6 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size* (`agreementHittingRate_jointVariance_le_inv_card`), in
terms of `pointSetAgreementRate`, in the form of the variance hypothesis of
`subspaceLDT_pointConsistency_consolidation`. The index set `Ω` is identified, by an equivalence
`e : Ω ≃ (Fin m → K) × (Fin m → F)`, with the subfield-line samples (a direction `y ∈ K^m` and a
base point `z ∈ F^m`). Averaged over `ω`, the squared deviation of the agreement rate of `Q` with
`B` on the line `t ↦ z + t y` from the global agreement `g` is at most `1/|K|`. The per-`ω` term
is rewritten with `agreementHittingRate_eq_pointSetAgreementRate_onLine` and `hglobal`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/-- Reindexing of a finite average along an `Equiv`: averaging `f` over `α`
equals averaging `f ∘ e.symm` over `β` (the two finite types have equal
cardinality and the sum is reindexed bijectively). -/
theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) :
    Probability.avg f = Probability.avg (fun b : β => f (e.symm b)) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_congr e]
  congr 1
  rw [← Equiv.sum_comp e.symm f]

/--
Let `ω : Ω` index a prover `B ω`, a candidate polynomial `Q ω`, a base point `basePt ω` and a
subfield direction `dir ω`. Assume an equivalence `e : Ω ≃ (Fin m → K) × (Fin m → F)` with
`dir ω = (e ω).1` and `basePt ω = (e ω).2`, that `B ω = B₀` and `Q ω = Q₀` for every `ω`, and that
`lowDegreeAgreementProb (B ω) (Q ω) = g`. Then the average over `ω` of the squared deviation from
`g` of the agreement rate of `Q ω` with `B ω` on the line `t ↦ basePt ω + t · dir ω` is at most
`1/|K|`.

This is `agreementHittingRate_jointVariance_le_inv_card` (Corollary 5.6), rewritten with
`agreementHittingRate_eq_pointSetAgreementRate_onLine` and reindexed along `e`.
-/
theorem pointSetAgreementRate_perSubspaceVariance_le_inv_card
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ}
    (B : Ω → (Fin m → F) → F) (Q : Ω → MvPolynomial (Fin m) F)
    (basePt : Ω → (Fin m → F)) (dir : Ω → (Fin m → K)) {g : ℝ}
    (B₀ : (Fin m → F) → F) (Q₀ : MvPolynomial (Fin m) F)
    (e : Ω ≃ (Fin m → K) × (Fin m → F))
    (hdir : ∀ ω : Ω, dir ω = (e ω).1)
    (hbase : ∀ ω : Ω, basePt ω = (e ω).2)
    (hB : ∀ ω : Ω, B ω = B₀) (hQ : ∀ ω : Ω, Q ω = Q₀)
    (hglobal : ∀ ω : Ω,
      Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) (B ω) (Q ω) = g) :
    Probability.avg
        (fun ω : Ω =>
          (pointSetAgreementRate
              (fun t : F =>
                MvPolynomial.eval
                  (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t) (Q ω))
              (fun t : F =>
                B ω (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t)) - g) ^
            (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  -- Step 1: rewrite each per-`ω` term to the agreement-hitting-rate deviation.
  have hterm : ∀ ω : Ω,
      (pointSetAgreementRate
          (fun t : F =>
            MvPolynomial.eval
              (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t) (Q ω))
          (fun t : F =>
            B ω (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t)) - g) ^
        (2 : ℕ) =
      (agreementHittingRate (K := K) (F := F) B₀ Q₀ (e ω) -
        lowDegreeAgreementProb (K := F) (n := m) B₀ Q₀) ^ (2 : ℕ) := by
    intro ω
    have hQω : Q ω = Q₀ := hQ ω
    have hBω : B ω = B₀ := hB ω
    have hgω : lowDegreeAgreementProb (K := F) (n := m) B₀ Q₀ = g := by
      have := hglobal ω
      rwa [hBω, hQω] at this
    have heq := agreementHittingRate_eq_pointSetAgreementRate_onLine
      (K := K) (F := F) B₀ Q₀ (e ω)
    rw [hdir ω, hbase ω, hBω, hQω, heq, hgω]
  -- Step 2: rewrite the whole average using `hterm`.
  have hrw :
      Probability.avg
          (fun ω : Ω =>
            (pointSetAgreementRate
                (fun t : F =>
                  MvPolynomial.eval
                    (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t) (Q ω))
                (fun t : F =>
                  B ω (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t)) - g) ^
              (2 : ℕ)) =
      Probability.avg
          (fun ω : Ω =>
            (agreementHittingRate (K := K) (F := F) B₀ Q₀ (e ω) -
              lowDegreeAgreementProb (K := F) (n := m) B₀ Q₀) ^ (2 : ℕ)) :=
    Probability.avg_eq_of_const hterm
  rw [hrw]
  -- Step 3: reindex along `e` and apply Corollary 5.6.
  rw [avg_equiv e
      (fun ω : Ω =>
        (agreementHittingRate (K := K) (F := F) B₀ Q₀ (e ω) -
          lowDegreeAgreementProb (K := F) (n := m) B₀ Q₀) ^ (2 : ℕ))]
  simp only [Equiv.apply_symm_apply]
  exact agreementHittingRate_jointVariance_le_inv_card (K := K) (F := F) B₀ Q₀

/--
The bound of `pointSetAgreementRate_perSubspaceVariance_le_inv_card` (the same statement), in the
form used for the variance hypothesis `hvar` of the point-consistency consolidation with
`H = |K|` (applied through `pointSetAgreementRate_variance_le_of_lineProduct`): candidate values
`t ↦ Q(z + t·y)`, prover values `t ↦ B(z + t·y)` and centre `g = lowDegreeAgreementProb B Q`.

The identification `e` of `Ω` with the line sample space and the constant pair `(B₀, Q₀)` are
needed: for a non-uniform family of lines, the average per-line second moment is not controlled
by the full-space variance.
-/
theorem pointSetAgreementRate_jointLineVariance_le_inv_card
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ}
    (B : Ω → (Fin m → F) → F) (Q : Ω → MvPolynomial (Fin m) F)
    (basePt : Ω → (Fin m → F)) (dir : Ω → (Fin m → K)) {g : ℝ}
    (B₀ : (Fin m → F) → F) (Q₀ : MvPolynomial (Fin m) F)
    (e : Ω ≃ (Fin m → K) × (Fin m → F))
    (hdir : ∀ ω : Ω, dir ω = (e ω).1)
    (hbase : ∀ ω : Ω, basePt ω = (e ω).2)
    (hB : ∀ ω : Ω, B ω = B₀) (hQ : ∀ ω : Ω, Q ω = Q₀)
    (hglobal : ∀ ω : Ω,
      Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) (B ω) (Q ω) = g) :
    Probability.avg
        (fun ω : Ω =>
          (pointSetAgreementRate
              (fun t : F =>
                MvPolynomial.eval
                  (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t) (Q ω))
              (fun t : F =>
                B ω (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t)) - g) ^
            (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) :=
  pointSetAgreementRate_perSubspaceVariance_le_inv_card
    B Q basePt dir B₀ Q₀ e hdir hbase hB hQ hglobal

end

end
end PCP.MRLowDegree
