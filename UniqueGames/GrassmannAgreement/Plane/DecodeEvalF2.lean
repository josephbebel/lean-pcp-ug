import UniqueGames.GrassmannAgreement.Plane.DecodeCompositionF2

/-!
# Planar decoding as evaluation at a vector

This file states planar decoding over a finite-dimensional `F₂`-space `V` with the decoded label
written as evaluation at a vector: after the BLR theorem on the dual space produces a linear
functional on `Module.Dual F₂ V`, surjectivity of the double-dual map shows that this functional
is `dualEvalLinearF2 v` for some `v : V`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open Boolean

/-- Evaluation at `v`, as a linear functional on the dual space. -/
def dualEvalLinearF2 {V : Type*} [AddCommGroup V] [Module F2 V] (v : V) :
    Module.Dual F2 V →ₗ[F2] F2 where
  toFun x := x v
  map_add' x y := by
    simp
  map_smul' c x := by
    simp

@[simp]
theorem dualEvalLinearF2_apply
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (v : V) (x : Module.Dual F2 V) :
    dualEvalLinearF2 v x = x v := rfl

/--
Planar decoding over a finite-dimensional `F₂`-space `V`, in evaluation form: under the
hypotheses of `exists_linear_explaining_planes_of_blrLineChecks` on the dual space, some
`v : V` is such that `Explained (dualEvalLinearF2 v)` holds on at least a `1 - 8ε` fraction of
the planes.
-/
theorem exists_eval_explaining_planes_of_blrLineChecks_on_dual
    {V Plane : Type*}
    [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]
    [Fintype Plane] [Nonempty Plane]
    (B : Pairing (Module.Dual F2 V)) (hB : B.flip.Nondegenerate)
    (G : Module.Dual F2 V → F2)
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    (Explained : (Module.Dual F2 V →ₗ[F2] F2) → Plane → Prop)
    (Line₁ Line₂ : Plane → Prop)
    (Close₁ Close₂ : (Module.Dual F2 V →ₗ[F2] F2) → Plane → Prop)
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
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₁ F P then (0 : ℝ) else 1) ≤ 3 * ε)
    (hClose₂_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₂ F P then (0 : ℝ) else 1) ≤ 3 * ε) :
    ∃ v : V,
      1 - 8 * ε ≤
        Probability.avg (fun P => if Explained (dualEvalLinearF2 v) P then (1 : ℝ) else 0) := by
  have : Nonempty (Module.Dual F2 V) := ⟨0⟩
  rcases exists_linear_explaining_planes_of_blrLineChecks
      B hB G LineCheck Explained Line₁ Line₂ Close₁ Close₂
      hblr_point hblr_fail hplane_point hLine₁ hLine₂
      hClose₁_transfer hClose₂_transfer with
    ⟨F, hFmass⟩
  rcases dual_dual_eval_surjective_finiteDimensional F2 V F with ⟨v, hv⟩
  have hF_eq : F = dualEvalLinearF2 v := by
    ext x
    exact hv x
  refine ⟨v, ?_⟩
  simpa [hF_eq] using hFmass

end GrassmannAgreement

end

end
end UniqueGames
