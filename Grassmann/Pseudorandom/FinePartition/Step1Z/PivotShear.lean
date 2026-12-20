import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear

/-!
# TR18-006 §5.5 Step 1: the ambient `z`-pivot shear

Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), lists four absorptions (the first is built in
`Grassmann.Pseudorandom.FinePartition.Step1Y.PivotShear`, the third in
`Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear`):

> * `(v, p, u)` variables can be "absorbed into" the pivot `y`-variables,
> * `(v, q, w)` variables can be absorbed into the pivot `z`-variables,
> * `u`-variables can be absorbed into the pivot `p`-variables, and
> * `w`-variables can be absorbed into the pivot `q`-variables.

This file builds the second one. It removes the `σ(v,q,w)` part of the four
§5.4 form-(19) blocks that carry a `z`-pivot, turning

* `A₁ = {a_i + y_j + z_k + σ(v,p,u,q,w)}` into `{a_i + y_j + z_k}`,
* `A₃ = {a_i     + z_k + σ(v,p,u,q,w)}`   into `{a_i + z_k + σ(p,u)}`,
* `A₅ = {      y_j + z_k + σ(v,p,u,q,w)}` into `{y_j + z_k}`,
* `A₇ = {            z_k + σ(v,p,u,q,w)}` into `{z_k + σ(p,u)}`,

while leaving `A₂`, `A₆` (`y`-pivots, which absorb `v,p,u` and not `q,w`)
and `A₄` (an `a`-pivot, which absorbs nothing) with their `σ(q,w)` intact.

The `A₇` line is the one Step 2 needs. TR18-006 §5.5 Step 2 opens with

> Consider `A₇` and its vectors `{z_k + σ(p,u) | k ∈ Ψ₇}`,

so Step 2 presupposes the `z`-absorption performed here, and every later
statement about `Ψ₇` relies on it. In particular the statement that the `Ψ₇b` rows have zero
`Q`-head coordinates (the basis-(26) coordinates at the matched `q` pivots),
`Basis26.Source.a7Kernel_qHeadTarget_eq_zero`
(in `Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing`) is false in ambient
coordinates without this step, and holds by construction with it:
Lemma 5.2 of the paper gives the `A₇` rows as `z_k + σ(v,p,u,q,w)` with arbitrary
`σ(q)`, and no row operation inside `rowspan(M₄)` can clear it (corrections by the
rows displayed in `K₄` are forced to be zero by the live pivots, namely the `a, y, z`
coordinates of the first six Lemma A.2 blocks, `z_{Ψ₇a}` and `p_{Δ₁}`, and the `A₈`
corrections change `p_{Δ₁}` one for one). What clears it is a change of the
ambient variables, which is what Step 1 is.

## The direction of the substitution, and why A.2 does not move

Read the substitution the way the paper writes it: the pivot being renamed is
`z_k`, and the variables being absorbed into it are `v, q, w`. So the ambient
change of variable is

  `z_k ↦ z_k + σ_k(v, q, w)`,

which on coefficient vectors reads the `z` (tail-pair) coordinate and
writes into the core block. The A.2 projection
`NormalForm.Assembly.generatedFactorFirstThreeA2Projection` retains the `a`
block `α` and the `y,z` tail-pair block `γ` and forgets the whole core block
`β = (v,p,u,q,w)`. Hence the `z`-pivot shear lands inside the summand that
A.2 forgets, and `a2Projection_step1ZAmbientShear` below says the A.2 projection
is unchanged, for the same reason as
`a2Projection_step1AmbientShear` (`p`-pivot clause) and
`a2Projection_step1YAmbientShear` (`y`-pivot clause).

Consequently `NormalForm.BlockCount.YIndex`, `NormalForm.BlockCount.ZIndex`,
`NormalForm.BlockCount.fourthA2Kernel` and `FinePartition.SevenBlockData` are the
same for the `z`-normalised ambient: `A₁,…,A₇` are the same
seven blocks, with the same seven counts, and `FinePartition.exists_sevenBlockData`
applies unchanged.

What the shear does change is the core-`q` readout, by an amount
that is a function of the A.2 projection:

  `coreQProj (shear x) = coreQProj x + T (a2Projection x)`   (`coreQProj_step1ZAmbientShear`).

The core-`p` readout and the pure-left readout are unchanged
(`corePProj_step1ZAmbientShear`, `pureLeftProj_step1ZAmbientShear`), so the `y`
clause and this one are independent: their nilpotents annihilate each other and
the two shears commute.

## Main definitions and results

`N = coreQAxisMap ∘ T ∘ a2Projection` (`step1ZAmbientNilpotent`) for an arbitrary
absorption map `T : A2Coeff →ₗ CoreQ`. `N ∘ N = 0` because `a2Projection ∘ coreQAxisMap = 0`
(`a2Projection_coreQAxisMap`), so `id + N` (`step1ZAmbientShear`) is an
automorphism of the form-(18) coefficient space via
`linearEquivIdAddOfSquareZero`, built the same way as the shear in
`Grassmann.Pseudorandom.FinePartition.A11.AmbientShear`.

The absorption itself is `coreQProj_step1ZAmbientShear_eq_zero`: whenever `T` is
chosen so that `T (a2Projection x) = coreQProj x`, the sheared vector `x` is
`q`-free. `Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption` makes that choice
on the four `z`-pivot A.2 columns, which is possible because they contribute
linearly independent `Z` coordinates (`FinePartition.SevenBlockData.hZ`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

/-- The core-`q` variable, as a coordinate of the complete form-(18) variable
index `α ⊕ (β ⊕ γ)`. -/
def coreQVariableIncl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    NormalForm.BlockCount.CoreQIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  fun s => Sum.inr (Sum.inl (NormalForm.BlockCount.coreQIndexIncl A s))

/-- The core-`q` coordinate axis inclusion is injective. -/
theorem coreQVariableIncl_injective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    Function.Injective (coreQVariableIncl A U) := by
  intro a b hab
  exact NormalForm.BlockCount.coreQIndexIncl_injective A
    (by simpa [coreQVariableIncl] using hab)

/-- Embed core-`q` coordinates as the corresponding coordinate axis. -/
def coreQAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    NormalForm.BlockCount.CoreQ A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (coreQVariableIncl A U)

/-- Reading a core-`q` axis lift returns the original coordinate vector. -/
theorem coreQProj_coreQAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreQ A) :
    NormalForm.BlockCount.coreQProj A U (coreQAxisMap A U x) = x := by
  classical
  ext s
  change (Finsupp.mapDomain (coreQVariableIncl A U) x)
      (coreQVariableIncl A U s) = x s
  exact Finsupp.mapDomain_apply_of_injective (coreQVariableIncl_injective A U) x s

/-- A core-`q` axis lift has no core-`p` component: the `z`-pivot clause and
the `y`-pivot clause of Step 1 write into disjoint core sub-blocks. -/
theorem corePProj_coreQAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreQ A) :
    NormalForm.BlockCount.corePProj A U (coreQAxisMap A U x) = 0 := by
  classical
  ext p
  simp [NormalForm.BlockCount.corePProj,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection,
    coreQAxisMap]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨q, hq⟩
  simp [coreQVariableIncl,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def,
    NormalForm.BlockCount.coreQIndexIncl.eq_def] at hq

/-- A core-`q` axis lift has no pure-left component. -/
theorem pureLeftProj_coreQAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreQ A) :
    FinePartition.FourthRowRank.pureLeftProj A U (coreQAxisMap A U x) = 0 := by
  classical
  ext u
  simp [FinePartition.FourthRowRank.pureLeftProj, coreQAxisMap]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨q, hq⟩
  simp [coreQVariableIncl,
    NormalForm.BlockCount.coreQIndexIncl.eq_def,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hq

/-- **The A.2 projection annihilates every core-`q` axis vector.** -/
theorem a2Projection_coreQAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.BlockCount.CoreQ A) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (coreQAxisMap A U x) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have hmap : ∀ t : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U,
      (¬ ∃ q, coreQVariableIncl A U q = t) →
      (Finsupp.mapDomain (coreQVariableIncl A U) x) t = 0 := by
    intro t ht
    exact Finsupp.mapDomain_of_notMem_range _ _ ht
  cases s with
  | inl a =>
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
      exact hmap _ (by rintro ⟨q, hq⟩; exact absurd hq (by simp [coreQVariableIncl]))
  | inr t =>
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      exact hmap _ (by rintro ⟨q, hq⟩; exact absurd hq (by simp [coreQVariableIncl]))

/-- The square-zero perturbation implementing `z_k ↦ z_k + σ_k(q)`. -/
def step1ZAmbientNilpotent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (coreQAxisMap A U).comp
    (T.comp (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U))

/-- Applying the `z`-pivot correction twice is zero: it reads the tail/`a`
blocks and writes into the core block, and those are distinct summands. -/
theorem step1ZAmbientNilpotent_square
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A) :
    (step1ZAmbientNilpotent A U T).comp (step1ZAmbientNilpotent A U T) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, step1ZAmbientNilpotent, LinearMap.zero_apply]
  rw [a2Projection_coreQAxisMap]
  simp

/-- **The ambient Step-1 `z`-pivot shear** `id + N`, where `N = step1ZAmbientNilpotent A U T`;
it is a linear automorphism of the form-(18) coefficient space because `N ∘ N = 0`. -/
def step1ZAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  linearEquivIdAddOfSquareZero (step1ZAmbientNilpotent A U T)
    (step1ZAmbientNilpotent_square A U T)

/-- The `z`-pivot shear fixes a coefficient vector whenever its prescribed
correction vanishes. -/
theorem step1ZAmbientShear_eq_self_of_correction_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) = 0) :
    step1ZAmbientShear A U T x = x := by
  change x + coreQAxisMap A U
      (T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = x
  rw [hx, map_zero, add_zero]

/-- In particular, the `z`-pivot shear fixes the complete post-A.2 kernel — so
every `NormalForm.BlockCount.fourthA2Kernel` vector, hence the whole static
`A₉`--`A₁₃` block, is untouched by Step 1's `z` clause. -/
theorem step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x = 0) :
    step1ZAmbientShear A U T x = x := by
  apply step1ZAmbientShear_eq_self_of_correction_eq_zero
  rw [hx, map_zero]

/-- **Step 1's `z`-pivot clause does not disturb the seven A.2 blocks.** -/
theorem a2Projection_step1ZAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (step1ZAmbientShear A U T x) =
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x := by
  change NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
      (x + step1ZAmbientNilpotent A U T x) = _
  rw [map_add, step1ZAmbientNilpotent, LinearMap.comp_apply,
    a2Projection_coreQAxisMap, add_zero]

/-- The core-`q` readout after the Step-1 `z`-pivot shear: it is corrected by
`T` applied to the A.2 projection. -/
theorem coreQProj_step1ZAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.coreQProj A U (step1ZAmbientShear A U T x) =
      NormalForm.BlockCount.coreQProj A U x +
        T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) := by
  change NormalForm.BlockCount.coreQProj A U (x + step1ZAmbientNilpotent A U T x) = _
  rw [map_add]
  congr 1
  exact coreQProj_coreQAxisMap A U _

/-- The Step-1 `z`-pivot shear leaves every core-`p` readout unchanged, so the
`A₈` `p_{Δ₁}` pivot normalisation, the `A₇a` `p_s` graph split and the
vanishings at the matched `p` pivot coordinates (`P` heads) are unaffected by it. -/
theorem corePProj_step1ZAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U (step1ZAmbientShear A U T x) =
      NormalForm.BlockCount.corePProj A U x := by
  change NormalForm.BlockCount.corePProj A U
      (x + step1ZAmbientNilpotent A U T x) = _
  rw [map_add, step1ZAmbientNilpotent, LinearMap.comp_apply,
    corePProj_coreQAxisMap, add_zero]

/-- The Step-1 `z`-pivot shear leaves every pure-left readout unchanged. -/
theorem pureLeftProj_step1ZAmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (step1ZAmbientShear A U T x) =
      FinePartition.FourthRowRank.pureLeftProj A U x := by
  change FinePartition.FourthRowRank.pureLeftProj A U
      (x + step1ZAmbientNilpotent A U T x) = _
  rw [map_add, step1ZAmbientNilpotent, LinearMap.comp_apply,
    pureLeftProj_coreQAxisMap, add_zero]

/-- **The absorption.** If `T` is chosen to reproduce the core-`q` readout of a
coefficient vector from its A.2 projection, then that vector becomes `q`-free
after the shear. This is "the `(v, q, w)` variables can be
absorbed into the pivot `z`-variables", restricted to the `q` part, which is
the part on which the readouts of the `M₄` rows at the matched `q` pivot coordinates
(`Q` heads) in equation (30) depend. -/
theorem coreQProj_step1ZAmbientShear_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx :
      T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) =
        NormalForm.BlockCount.coreQProj A U x) :
    NormalForm.BlockCount.coreQProj A U (step1ZAmbientShear A U T x) = 0 := by
  rw [coreQProj_step1ZAmbientShear, hx]
  have h2 : (2 : F2) = 0 := by decide
  have h := congrArg (fun a : F2 => a • NormalForm.BlockCount.coreQProj A U x) h2
  simpa [two_smul] using h

/-- The Step-1 `z`-pivot shear fixes the core-`q` readout of every coefficient
vector whose A.2 projection is killed by `T` — in particular, once `T` is
supported on the four `z`-pivot columns, it fixes the `A₂`, `A₄` and `A₆` rows,
so their paper `σ(q, w)` forms survive Step 1. -/
theorem coreQProj_step1ZAmbientShear_of_correction_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x) = 0) :
    NormalForm.BlockCount.coreQProj A U (step1ZAmbientShear A U T x) =
      NormalForm.BlockCount.coreQProj A U x := by
  rw [coreQProj_step1ZAmbientShear, hx, add_zero]

end FinePartition.Step1

end Grassmann.Pseudorandom
