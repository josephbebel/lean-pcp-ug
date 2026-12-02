import PCP.MRLowDegree.Sampling.ProductPointMarginal
import PCP.MRLowDegree.ManifoldLDT.Nonzero

/-!
# Point marginal of the nonzero manifold sampler

The manifold sampler of Figure 8 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, chooses `t₀ ≠ 0` and then a uniform base point `z`.  For fixed `t₀, t₁, t₂`
and directions, the query `t₀ z + t₁ y₁ + t₂ y₂` is then uniform on the ambient space.  This file
proves the consequence `pointMarginalDomination_manifoldNonzeroQuery`: no point event is more
likely under the query than under the uniform distribution.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m : ℕ}

/-- The data of a nonzero manifold sample other than `t₀` and the base point: the two directions
`y₁, y₂` and the scalars `t₁, t₂`. -/
abbrev ManifoldNonzeroPointMarginalAux (K F : Type*) [Field K] (m : ℕ) :=
  ManifoldDirection K m × ManifoldDirection K m × F × F

/--
The reordering of a nonzero manifold sample as `((t₀, (y₁, y₂, t₁, t₂)), z)`, with the base point
`z` last.
-/
def manifoldNonzeroPointMarginalEquiv :
    ManifoldLDTNonzeroSample K F m ≃
      ({a : F // a ≠ 0} × ManifoldNonzeroPointMarginalAux K F m) ×
        ManifoldAmbient F m where
  toFun R :=
    ((⟨(R.1 : F), R.1.ne_zero⟩, (R.2.y₁, R.2.y₂, R.2.t₁, R.2.t₂)), R.2.z)
  invFun S :=
    (Units.mk0 S.1.1.1 S.1.1.2,
      (S.2, (S.1.2.1, (S.1.2.2.1, (S.1.2.2.2.1, S.1.2.2.2.2)))))
  left_inv := by
    intro R
    cases R with
    | mk t rest =>
      cases rest with
      | mk z rest =>
        cases rest with
        | mk y₁ rest =>
          cases rest with
          | mk y₂ rest =>
            cases rest with
            | mk t₁ t₂ =>
              ext <;> rfl
  right_inv := by
    intro S
    rcases S with ⟨⟨a, y₁, y₂, t₁, t₂⟩, z⟩
    cases a with
    | mk a ha =>
      rfl

/-- The part `t₁ y₁ + t₂ y₂` of the nonzero query that does not depend on the base point. -/
def manifoldNonzeroPointMarginalShift
    (fixed :
      {a : F // a ≠ 0} × ManifoldNonzeroPointMarginalAux K F m) :
    ManifoldAmbient F m :=
  fixed.2.2.2.1 • embeddedDirection (K := K) (F := F) fixed.2.1 +
    fixed.2.2.2.2 • embeddedDirection (K := K) (F := F) fixed.2.2.1

/--
The query point of the nonzero manifold sampler satisfies `PointMarginalDomination`: every point
event has probability at most its uniform probability.
-/
theorem pointMarginalDomination_manifoldNonzeroQuery :
    PointMarginalDomination
      (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroQuery (K := K) (F := F) (m := m) R) := by
  classical
  intro E
  have :
      Nonempty ({a : F // a ≠ 0} × ManifoldNonzeroPointMarginalAux K F m) :=
    ⟨(⟨1, one_ne_zero⟩, (fun _ => 0, fun _ => 0, 0, 0))⟩
  have hpoint :
      PointMarginalDomination
        (fun sample :
            ({a : F // a ≠ 0} × ManifoldNonzeroPointMarginalAux K F m) ×
              ManifoldAmbient F m =>
          sample.1.1.1 • sample.2 + manifoldNonzeroPointMarginalShift
            (K := K) (F := F) (m := m) sample.1) :=
    pointMarginalDomination_nonzero_smul_add
      (F := F) (V := ManifoldAmbient F m)
      (Aux := ManifoldNonzeroPointMarginalAux K F m)
      (manifoldNonzeroPointMarginalShift (K := K) (F := F) (m := m))
  have heq :
      eventProb
          (fun R : ManifoldLDTNonzeroSample K F m =>
            E (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)) =
        eventProb
          (fun sample :
              ({a : F // a ≠ 0} × ManifoldNonzeroPointMarginalAux K F m) ×
                ManifoldAmbient F m =>
            E (sample.1.1.1 • sample.2 +
              manifoldNonzeroPointMarginalShift
                (K := K) (F := F) (m := m) sample.1)) := by
    refine eventProb_equiv
      (manifoldNonzeroPointMarginalEquiv (K := K) (F := F) (m := m))
      (fun R : ManifoldLDTNonzeroSample K F m =>
        E (manifoldNonzeroQuery (K := K) (F := F) (m := m) R))
      (fun sample :
          ({a : F // a ≠ 0} × ManifoldNonzeroPointMarginalAux K F m) ×
            ManifoldAmbient F m =>
        E (sample.1.1.1 • sample.2 +
          manifoldNonzeroPointMarginalShift (K := K) (F := F) (m := m) sample.1))
      ?_
    intro R
    simp [manifoldNonzeroPointMarginalEquiv, manifoldNonzeroPointMarginalShift,
      manifoldNonzeroQuery, manifoldNonzeroToFull, manifoldQuery,
      ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
      ManifoldLDTRest.t₁, ManifoldLDTRest.t₂, add_assoc]
  rw [heq]
  exact hpoint E

end

end
end PCP.MRLowDegree
