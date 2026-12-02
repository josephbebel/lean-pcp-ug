import UniqueGames.GrassmannAgreement.DualEvalF2
import UniqueGames.GrassmannAgreement.Plane.DecodeF2
import Mathlib.Algebra.Field.ZMod

/-!
# Planar decoding over `F₂`

This file combines the union bounds of `UniqueGames.GrassmannAgreement.Plane.DecodeF2` with
the BLR theorem of `UniqueGames.GrassmannAgreement.Plane.BLRF2` into the planar decoding
statement, for abstract line checks and plane predicates. The argument has four steps:

* three line checks, each failing with probability at most `ε`, give BLR acceptance at least
  `1 - 3ε`;
* the BLR theorem gives a linear functional agreeing with the plurality function `G` on at least
  a `1 - 3ε` fraction of points;
* two line-incidence checks and two closeness checks explain all but an `8ε` fraction of the
  planes (`exists_linear_explaining_planes_of_blrLineChecks`);
* when the BLR domain is the dual of a finite-dimensional `F₂`-space, the linear functional is
  evaluation at a vector (`exists_vector_explaining_planes_of_blrLineChecks_on_dual`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open Boolean

/--
Planar decoding by a linear functional. Suppose the three line checks each fail with probability
at most `ε` and together force `G x + G y = G (x + y)`, the plane checks `Line₁`, `Line₂` each fail
with probability at most `ε`, a functional `F` that agrees with `G` on a `1 - 3ε` fraction of
points fails each closeness check `Close₁ F`, `Close₂ F` with probability at most `3ε`, and the
four plane checks together imply `Explained F P`. Then some linear functional `F` explains at
least a `1 - 8ε` fraction of the planes.

The proof composes `blrAcceptance_ge_one_sub_three_mul_of_three_line_checks`,
`blr_linear_close_of_high_acceptance_F2` and `planeExplainedMass_ge_one_sub_eight_mul`.
-/
theorem exists_linear_explaining_planes_of_blrLineChecks
    {X Plane : Type*}
    [AddCommGroup X] [Fintype X] [Nonempty X] [DecidableEq X] [Module F2 X]
    [Fintype Plane] [Nonempty Plane]
    (B : Pairing X) (hB : B.flip.Nondegenerate)
    (G : X → F2)
    (LineCheck : Fin 3 → X → X → Prop)
    (Explained : (X →ₗ[F2] F2) → Plane → Prop)
    (Line₁ Line₂ : Plane → Prop)
    (Close₁ Close₂ : (X →ₗ[F2] F2) → Plane → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    [∀ F, DecidablePred (Explained F)]
    [DecidablePred Line₁] [DecidablePred Line₂]
    [∀ F, DecidablePred (Close₁ F)] [∀ F, DecidablePred (Close₂ F)]
    {ε : ℝ}
    (hblr_point :
      ∀ x y, (∀ i, LineCheck i x y) → G x + G y = G (x + y))
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x => Probability.avg (fun y =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε)
    (hplane_point :
      ∀ F P, Line₁ P → Line₂ P → Close₁ F P → Close₂ F P → Explained F P)
    (hLine₁ :
      Probability.avg (fun P => if Line₁ P then (0 : ℝ) else 1) ≤ ε)
    (hLine₂ :
      Probability.avg (fun P => if Line₂ P then (0 : ℝ) else 1) ≤ ε)
    (hClose₁_transfer :
      ∀ F : X →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₁ F P then (0 : ℝ) else 1) ≤ 3 * ε)
    (hClose₂_transfer :
      ∀ F : X →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₂ F P then (0 : ℝ) else 1) ≤ 3 * ε) :
    ∃ F : X →ₗ[F2] F2,
      1 - 8 * ε ≤ Probability.avg (fun P => if Explained F P then (1 : ℝ) else 0) := by
  have haccept :
      1 - 3 * ε ≤ blrAcceptanceF2 G :=
    blrAcceptance_ge_one_sub_three_mul_of_three_line_checks
      G LineCheck hblr_point hblr_fail
  rcases blr_linear_close_of_high_acceptance_F2 B hB G haccept with ⟨F, hclose⟩
  refine ⟨F, ?_⟩
  exact planeExplainedMass_ge_one_sub_eight_mul
    (Explained F) Line₁ Line₂ (Close₁ F) (Close₂ F)
    (hplane_point F) hLine₁ hLine₂
    (hClose₁_transfer F hclose)
    (hClose₂_transfer F hclose)

/--
Planar decoding by a vector, when the BLR domain is the dual space `Module.Dual F₂ V` of a
finite-dimensional `F₂`-space `V`. Under the hypotheses of
`exists_linear_explaining_planes_of_blrLineChecks`, and assuming (`hvector`) that a plane
explained by a functional `F` is explained by any vector `v` with `F x = x v` for all `x`, some
`v : V` explains at least a `1 - 8ε` fraction of the planes. The vector comes from surjectivity
of the double-dual evaluation map (`dual_dual_eval_surjective_finiteDimensional`).
-/
theorem exists_vector_explaining_planes_of_blrLineChecks_on_dual
    {V Plane : Type*}
    [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]
    [Fintype Plane] [Nonempty Plane]
    (B : Pairing (Module.Dual F2 V)) (hB : B.flip.Nondegenerate)
    (G : Module.Dual F2 V → F2)
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    (ExplainedLinear : (Module.Dual F2 V →ₗ[F2] F2) → Plane → Prop)
    (ExplainedVector : V → Plane → Prop)
    (Line₁ Line₂ : Plane → Prop)
    (Close₁ Close₂ : (Module.Dual F2 V →ₗ[F2] F2) → Plane → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    [∀ F, DecidablePred (ExplainedLinear F)]
    [∀ v, DecidablePred (ExplainedVector v)]
    [DecidablePred Line₁] [DecidablePred Line₂]
    [∀ F, DecidablePred (Close₁ F)] [∀ F, DecidablePred (Close₂ F)]
    {ε : ℝ}
    (hblr_point :
      ∀ x y, (∀ i, LineCheck i x y) → G x + G y = G (x + y))
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x => Probability.avg (fun y =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε)
    (hplane_point :
      ∀ F P, Line₁ P → Line₂ P → Close₁ F P → Close₂ F P → ExplainedLinear F P)
    (hLine₁ :
      Probability.avg (fun P => if Line₁ P then (0 : ℝ) else 1) ≤ ε)
    (hLine₂ :
      Probability.avg (fun P => if Line₂ P then (0 : ℝ) else 1) ≤ ε)
    (hClose₁_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₁ F P then (0 : ℝ) else 1) ≤ 3 * ε)
    (hClose₂_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₂ F P then (0 : ℝ) else 1) ≤ 3 * ε)
    (hvector :
      ∀ F v, (∀ x : Module.Dual F2 V, F x = x v) →
        ∀ P, ExplainedLinear F P → ExplainedVector v P) :
    ∃ v : V,
      1 - 8 * ε ≤ Probability.avg (fun P => if ExplainedVector v P then (1 : ℝ) else 0) := by
  have : Nonempty (Module.Dual F2 V) := ⟨0⟩
  rcases exists_linear_explaining_planes_of_blrLineChecks
      B hB G LineCheck ExplainedLinear Line₁ Line₂ Close₁ Close₂
      hblr_point hblr_fail hplane_point hLine₁ hLine₂
      hClose₁_transfer hClose₂_transfer with
    ⟨F, hFmass⟩
  rcases dual_dual_eval_surjective_finiteDimensional F2 V F with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  have hmass_mono :
      Probability.avg (fun P => if ExplainedLinear F P then (1 : ℝ) else 0) ≤
        Probability.avg (fun P => if ExplainedVector v P then (1 : ℝ) else 0) := by
    apply finiteAvg_le_of_forall_le
    intro P
    by_cases hP : ExplainedLinear F P
    · have hvP : ExplainedVector v P := hvector F v hv P hP
      simp [hP, hvP]
    · by_cases hvP : ExplainedVector v P <;> simp [hP, hvP]
  exact le_trans hFmass hmass_mono

end GrassmannAgreement

end

end
end UniqueGames
