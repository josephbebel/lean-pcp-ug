import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear

/-!
# Step 1 of §5.5: the ambient `y`-pivot shear

Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), opens with

> `(v, p, u)` variables can be "absorbed into" the pivot `y`-variables

and uses that to strip the `σ(v, p, u)` half off the four §5.4 form-(19) blocks
that have a `y`-pivot, turning

* `A₁ = {a_i + y_j + z_k + σ(v,p,u,q,w)}`  into  `{a_i + y_j + z_k}`,
* `A₂ = {a_i + y_j     + σ(v,p,u,q,w)}`    into  `{a_i + y_j + σ(q,w)}`,
* `A₅ = {      y_j + z_k + σ(v,p,u,q,w)}`  into  `{y_j + z_k}`,
* `A₆ = {      y_j     + σ(v,p,u,q,w)}`    into  `{y_j + σ(q,w)}`,

while leaving `A₃` (a `z`-pivot, which absorbs `v,q,w` and not `p,u`) and
`A₄` (an `a`-pivot, which absorbs nothing) with their `σ(p,u)` intact.  That
asymmetry is the one of eq. (20), and it is why `A₃` and `A₄`
are the two residual columns of `Eq29.residualShift1`.  This file builds the `p`-part of the
substitution, `y_j ↦ y_j + σ_j(p)`.

## The direction of the substitution, and why the A.2 projection does not move

The pivot being renamed is `y_j`, and the variables absorbed into it are `v, p, u`.  So the
ambient change of variable is

  `y_j ↦ y_j + σ_j(v, p, u)`,

which on coefficient vectors reads the `y` (tail-pair) coordinate and
writes into the core block.  The A.2 projection (onto the coordinates on which Lemma A.2 of
Appendix A operates) `NormalForm.Assembly.generatedFactorFirstThreeA2Projection` retains the `a`
block `α` and the `y,z` tail-pair block `γ` and forgets the entire core block
`β = (v,p,u,q,w)`.  Hence the `y`-pivot shear lands wholly inside the summand
the A.2 projection forgets, and `a2Projection_step1YAmbientShear` says that projection
is unchanged, as for the `p`-pivot shear (`FinePartition.Step1.a2Projection_step1AmbientShear`).

Consequently `NormalForm.BlockCount.YIndex`, `NormalForm.BlockCount.ZIndex`,
`NormalForm.BlockCount.fourthA2Kernel` and `FinePartition.SevenBlockData` are the same for the
`y`-normalised ambient: `A₁,…,A₇` are the same seven blocks, because the shear writes into the
core-`p` block forgotten by the A.2 projection (`a2Projection_corePAxisMap`).

What the shear does move is the core-`p` readout, by an amount
that is a function of the A.2 projection:

  `corePProj (shear x) = corePProj x + T (a2Projection x)`   (`corePProj_step1YAmbientShear`).

This is consistent with `FinePartition.deltaZeroProjection_eq_of_a2Projection_eq`
(the `Δ₀` readout of a lift is determined by its A.2 projection): that lemma
holds within one fixed ambient, and says the readout descends to a functional
`Φ` on the A.2 image; the shear replaces the ambient and hence replaces `Φ` by
`Φ + Δ₀ ∘ T`, which is again a functional of the A.2 projection.  So re-choosing
a lift cannot repair the `Δ₀` readout, but re-choosing the ambient basis
can, and that is what Step 1 does.

## Construction

`N = corePAxisMap ∘ T ∘ a2Projection` for an arbitrary absorption map
`T : A2Coeff →ₗ CoreP`.  `N ∘ N = 0` because `a2Projection ∘ corePAxisMap = 0`
(`a2Projection_corePAxisMap`), so `id + N` is an
automorphism of the form-(18) coefficient space via
`linearEquivIdAddOfSquareZero`, as for the A₁₁ shear of `FinePartition.A11.AmbientShear`.

The absorption itself is `corePProj_step1YAmbientShear_eq_zero`: whenever `T` is
chosen so that `T (a2Projection x) = corePProj x`, the sheared vector `x` is
`p`-free.  Since the four `y`-pivot blocks contribute linearly independent
A.2 columns (`FinePartition.SevenBlockFamily.hY`, and the whole
`AppendixA2.sevenBlockFamily` is independent), such a `T` can be prescribed on
those columns alone and taken to be `0` on the `A₃`, `A₄`, `A₇` and `A₈`
columns, which keeps the `A₈` `p_i` pivot.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

/-! ### The core-`p` coordinate axis inside the full form-(18) variable index -/

/-- The core-`p` variable, as a coordinate of the complete form-(18) variable
index `α ⊕ (β ⊕ γ)`: it sits in the core summand `β`, which is the summand the
A.2 projection forgets. -/
def corePVariableIncl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  fun s =>
    Sum.inr (Sum.inl (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A s))

theorem corePVariableIncl_injective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    Function.Injective (corePVariableIncl A U) := by
  intro a b hab
  exact NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A
    (by simpa [corePVariableIncl] using hab)

/-- Embed core-`p` coordinates as the corresponding coordinate axis in the
complete form-(18) coefficient space.  This is the `p`-mirror of
`FinePartition.A11.AmbientShear.pureLeftAxisMap`. -/
def corePAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    NormalForm.BlockCount.CoreP A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (corePVariableIncl A U)

/-- Reading a core-`p` axis lift returns the original coordinate vector. -/
theorem corePProj_corePAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreP A) :
    NormalForm.BlockCount.corePProj A U (corePAxisMap A U x) = x := by
  classical
  ext s
  change (Finsupp.mapDomain (corePVariableIncl A U) x)
      (corePVariableIncl A U s) = x s
  exact Finsupp.mapDomain_apply_of_injective (corePVariableIncl_injective A U) x s

/-- A core-`p` axis lift has no core-`q` component. -/
theorem coreQProj_corePAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreP A) :
    NormalForm.BlockCount.coreQProj A U (corePAxisMap A U x) = 0 := by
  classical
  ext q
  simp [NormalForm.BlockCount.coreQProj,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection,
    corePAxisMap]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨p, hp⟩
  simp [corePVariableIncl,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def,
    NormalForm.BlockCount.coreQIndexIncl.eq_def] at hp

/-- A core-`p` axis lift has no pure-left component. -/
theorem pureLeftProj_corePAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreP A) :
    FinePartition.FourthRowRank.pureLeftProj A U (corePAxisMap A U x) = 0 := by
  classical
  ext u
  simp [FinePartition.FourthRowRank.pureLeftProj, corePAxisMap]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨p, hp⟩
  simp [corePVariableIncl,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hp

/-- **The A.2 projection annihilates every core-`p` axis vector.**  The A.2
projection retains the `a` block and the `y,z` tail pairs and forgets the whole
core block, in which the `p` variables sit.

So the substitution `y_j ↦ y_j + σ(p)` writes into the core, is invisible to the A.2
projection, and the seven-block family does not move. -/
theorem a2Projection_corePAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreP A) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (corePAxisMap A U x) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have hmap : ∀ t : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U,
      (¬ ∃ p, corePVariableIncl A U p = t) →
      (Finsupp.mapDomain (corePVariableIncl A U) x) t = 0 := by
    intro t ht
    exact Finsupp.mapDomain_of_notMem_range _ _ ht
  cases s with
  | inl a =>
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
      exact hmap _ (by rintro ⟨p, hp⟩; exact absurd hp (by simp [corePVariableIncl]))
  | inr t =>
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      exact hmap _ (by rintro ⟨p, hp⟩; exact absurd hp (by simp [corePVariableIncl]))

/-! ### The ambient `y`-pivot shear -/

/-- The square-zero form-(18) perturbation `corePAxisMap ∘ T ∘ a2Projection` implementing
`y_j ↦ y_j + σ_j(p)`, for a prescribed absorption map `T`.

`T` is a linear map on the A.2 coefficient space, not on the raw tail-pair
block: by `FinePartition.deltaZeroProjection_eq_of_a2Projection_eq` the core-`p` content
that Step 1 must absorb is a function of the A.2 projection alone. -/
def step1YAmbientNilpotent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (corePAxisMap A U).comp
    (T.comp (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U))

/-- Applying the `y`-pivot correction twice is zero: it reads the tail/`a`
blocks and writes into the core block, and those are distinct summands. -/
theorem step1YAmbientNilpotent_square
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A) :
    (step1YAmbientNilpotent A U T).comp (step1YAmbientNilpotent A U T) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, step1YAmbientNilpotent, LinearMap.zero_apply]
  rw [a2Projection_corePAxisMap]
  simp

/-- **The ambient Step-1 `y`-pivot shear**: a dimension-preserving
automorphism of the complete form-(18) coefficient space realising the paper's
substitution `y_j ↦ y_j + σ_j(p)`. -/
def step1YAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  linearEquivIdAddOfSquareZero (step1YAmbientNilpotent A U T)
    (step1YAmbientNilpotent_square A U T)

/-- The `y`-pivot shear fixes a coefficient vector whenever its prescribed
correction vanishes. -/
theorem step1YAmbientShear_eq_self_of_correction_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) = 0) :
    step1YAmbientShear A U T x = x := by
  change x + corePAxisMap A U
      (T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = x
  rw [hx, map_zero, add_zero]

/-- The `y`-pivot shear fixes every coefficient vector whose A.2 projection is zero. -/
theorem step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x = 0) :
    step1YAmbientShear A U T x = x := by
  apply step1YAmbientShear_eq_self_of_correction_eq_zero
  rw [hx, map_zero]

/-- **The `y`-pivot shear of Step 1 does not disturb the seven A.2 blocks.**

The `y`-pivot shear leaves the A.2 projection unchanged, so
`A₁,…,A₇`, `NormalForm.BlockCount.fourthA2Kernel` and
`FinePartition.SevenBlockData` are the same for the `y`-normalised
ambient, as for the `p`-pivot shear
(`FinePartition.Step1.a2Projection_step1AmbientShear`) and for the same reason:
the shear writes into the core block that the A.2 projection forgets. -/
theorem a2Projection_step1YAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (step1YAmbientShear A U T x) =
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x := by
  change NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
      (x + step1YAmbientNilpotent A U T x) = _
  rw [map_add, step1YAmbientNilpotent, LinearMap.comp_apply,
    a2Projection_corePAxisMap, add_zero]

/-- The core-`p` readout after the Step-1 `y`-pivot shear: it is corrected by
`T` applied to the A.2 projection. -/
theorem corePProj_step1YAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U (step1YAmbientShear A U T x) =
      NormalForm.BlockCount.corePProj A U x +
        T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) := by
  change NormalForm.BlockCount.corePProj A U (x + step1YAmbientNilpotent A U T x) = _
  rw [map_add]
  congr 1
  exact corePProj_corePAxisMap A U _

/-- The Step-1 `y`-pivot shear leaves every core-`q` readout unchanged. -/
theorem coreQProj_step1YAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.coreQProj A U (step1YAmbientShear A U T x) =
      NormalForm.BlockCount.coreQProj A U x := by
  change NormalForm.BlockCount.coreQProj A U
      (x + step1YAmbientNilpotent A U T x) = _
  rw [map_add, step1YAmbientNilpotent, LinearMap.comp_apply,
    coreQProj_corePAxisMap, add_zero]

/-- The Step-1 `y`-pivot shear leaves every pure-left readout unchanged. -/
theorem pureLeftProj_step1YAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (step1YAmbientShear A U T x) =
      FinePartition.FourthRowRank.pureLeftProj A U x := by
  change FinePartition.FourthRowRank.pureLeftProj A U
      (x + step1YAmbientNilpotent A U T x) = _
  rw [map_add, step1YAmbientNilpotent, LinearMap.comp_apply,
    pureLeftProj_corePAxisMap, add_zero]

/-- **The absorption.**  If `T` is chosen to reproduce the core-`p` readout of a
coefficient vector from its A.2 projection, then that vector becomes `p`-free
after the shear.  This is "the `(v,p,u)` variables can be
absorbed into the pivot `y`-variables", specialised to the `p` half, which is
the half the `Δ₀`/`Δ₁` readouts of `Eq29.residualShift1` see. -/
theorem corePProj_step1YAmbientShear_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx :
      T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) =
        NormalForm.BlockCount.corePProj A U x) :
    NormalForm.BlockCount.corePProj A U (step1YAmbientShear A U T x) = 0 := by
  rw [corePProj_step1YAmbientShear, hx]
  have h2 : (2 : F2) = 0 := by decide
  have h := congrArg (fun a : F2 => a • NormalForm.BlockCount.corePProj A U x) h2
  simpa [two_smul] using h

/-- The Step-1 `y`-pivot shear fixes the core-`p` readout of every coefficient
vector whose A.2 projection is killed by `T`.  In particular, once `T` is
supported on the four `y`-pivot columns, it fixes the `A₃`, `A₄`, `A₇` and `A₈`
rows, so the `A₈` `p_i` pivot survives Step 1. -/
theorem corePProj_step1YAmbientShear_of_correction_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) = 0) :
    NormalForm.BlockCount.corePProj A U (step1YAmbientShear A U T x) =
      NormalForm.BlockCount.corePProj A U x := by
  rw [corePProj_step1YAmbientShear, hx, add_zero]

end FinePartition.Step1

end Grassmann.Pseudorandom
