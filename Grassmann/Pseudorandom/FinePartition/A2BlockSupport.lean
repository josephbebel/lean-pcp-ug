import Grassmann.Pseudorandom.FinePartition.FullA2.Coordinates

/-!
# Block support under the stronger Lemma A.2 shear

Lemma A.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), is the seven-block decomposition A₁, …, A₇ of `W ⊆ A ⊕ Y ⊕ Z` used
in §5.3; "A2" in Lean names refers to that lemma. This file studies
`FinePartition.SevenBlockData.a2ClearingShearStrong`, the shear `(α, β, γ) ↦ (α, β - N α, γ)` on
the `a`, `y` and `z` coefficient families, where `N` is the noise map `σ₄` of the block
A₄ = {a_i + σ(y_{Φ₁,Φ₅}) : i ∈ Σ₄}. This shear is not used in the construction of basis (26);
the shear used there, `a2ClearingShear`, is the identity, as in Step 1 of §5.5.

A vector with zero `a` component is fixed, so the stronger shear preserves the equation-(26)
blocks `M1Block = {v,p,u,y}` and `M2Block = {v,q,w,z}` (the form-(18) variables read by `M₁`
and `M₂`). A pure `Σ₄` coefficient vector, however, acquires `y` component `σ₄ j`; when this is
nonzero it leaves `M3Block = {a,p,q,u,w}`. So the stronger shear does not preserve all the
equation-(26) blocks.

The paper keeps the displayed tail of the A₄ rows (equations (19) and (20)), as does
`a2DisplayedCoordinateEquiv_block4`:

```
A₄ = { a_i + σ(v,p,u,q,w) + σ(y_{Φ₁,Φ₅}) | i ∈ Σ₄ }.
```

The absorptions the paper allows go into the `y,z,p,q` pivots, not into the `a` pivots. The
analogous statement for the shear of Step 3, which acts on the family
A₁₁ = {q_j + σ(v,u) : j ∈ Ω₂}, is in `Grassmann.Pseudorandom.Basis26.A11BlockObstruction`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal : ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-- The stronger Lemma A.2 shear sends `((α, β), γ)` to `((α, β - σ₄ α), γ)`. -/
theorem FinePartition.SevenBlockData.a2ClearingShearStrong_apply
    (S : FinePartition.SevenBlockData A hPairDis)
    (α : NormalForm.BlockCount.AIndex U →₀ F2)
    (β : NormalForm.BlockCount.YIndex A →₀ F2)
    (γ : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.a2ClearingShearStrong A hnormal hUsup ((α, β), γ) =
      ((α, β - S.a4NoiseLinearMap A hnormal hUsup α), γ) := by
  rw [FinePartition.SevenBlockData.a2ClearingShearStrong]
  simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    FinePartition.GraphSplits.pivotAbsorbShear_apply]

/-- A coefficient vector with zero `a` part is fixed by the stronger Lemma A.2 shear. Hence the
equation-(26) blocks `M1Block` and `M2Block`, which exclude the `a` family, are preserved. -/
theorem FinePartition.SevenBlockData.a2ClearingShearStrong_apply_of_aPart_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (β : NormalForm.BlockCount.YIndex A →₀ F2)
    (γ : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.a2ClearingShearStrong A hnormal hUsup ((0, β), γ) = ((0, β), γ) := by
  rw [S.a2ClearingShearStrong_apply A hnormal hUsup 0 β γ]
  simp

/-- The stronger Lemma A.2 shear sends a pure `a` coefficient vector `α` to one whose `y`
coefficient is `-σ₄ α`, the Lemma A.2 noise. -/
theorem FinePartition.SevenBlockData.a2ClearingShearStrong_apply_pureA
    (S : FinePartition.SevenBlockData A hPairDis)
    (α : NormalForm.BlockCount.AIndex U →₀ F2) :
    S.a2ClearingShearStrong A hnormal hUsup ((α, 0), 0) =
      ((α, -S.a4NoiseLinearMap A hnormal hUsup α), 0) := by
  rw [S.a2ClearingShearStrong_apply A hnormal hUsup α 0 0]
  simp

/--
The stronger Lemma A.2 shear does not preserve support in the equation-(26) block `M₃`.

The `Σ₄` basis vector of the `a` family is a pure `a` coefficient vector, hence supported
inside `M3Block = {a, p, q, u, w}`. If `σ₄ j ≠ 0`, its image under the stronger shear has
nonzero `y` coefficient, which lies outside `M3Block`.

The paper does not perform this absorption (see the module docstring): eq. (19) and both
restatements of eq. (20) keep `A₄ = {a_i + σ(v,p,u,q,w) + σ(y_{Φ₁,Φ₅})}`. Under the paper's
Step 1 the `a` family is unchanged, and the `M₃` block support is preserved.
-/
theorem FinePartition.SevenBlockData.a2ClearingShearStrong_yPart_ne_zero_of_sigma4_ne_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : Fin S.n4) (hj : S.sigma4 j ≠ 0) :
    (S.a2ClearingShearStrong A hnormal hUsup
        ((AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inr j), 0), 0)).1.2 ≠ 0 := by
  rw [S.a2ClearingShearStrong_apply_pureA A hnormal hUsup]
  simpa [S.a4NoiseLinearMap_right A hnormal hUsup j] using hj

/-- If `σ₄ j ≠ 0`, the pure `a` coefficient vector of the `Σ₄` basis vector `j` is not fixed by
the stronger Lemma A.2 shear. -/
theorem FinePartition.SevenBlockData.a2ClearingShearStrong_not_family_preserving
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : Fin S.n4) (hj : S.sigma4 j ≠ 0) :
    S.a2ClearingShearStrong A hnormal hUsup
        ((AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inr j), 0), 0) ≠
      ((AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 (Sum.inr j), 0), 0) := by
  intro hcontra
  exact S.a2ClearingShearStrong_yPart_ne_zero_of_sigma4_ne_zero A hnormal hUsup j hj
    (by rw [hcontra])

end Grassmann.Pseudorandom
