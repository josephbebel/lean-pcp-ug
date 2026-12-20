import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear
import Grassmann.Pseudorandom.FinePartition.Core.PQLiftChoice

/-!
# Step 1 of §5.5: the ambient `p`-pivot shear

Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), observes that

> `u`-variables can be absorbed into the pivot `p`-variables

and uses that to turn the §5.4 form-(19) blocks

* `A₈  = {p_i + σ(q) + σ(v,u,w) ∣ i ∈ Δ₁}`,
* `A₁₀ = {p_i + σ(q_{Ω₁}) + σ(v,u,w) ∣ i ∈ Ω₁ ∪ Ω₂}`

into their `u`-free normalised shapes `{p_i + σ(q) + σ(v,w)}` and
`{p_i + σ(q_{Ω₁}) + σ(v,w)}`.  The paper does not clear `u` from

* `A₉ = B_s = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u) ∣ j ∈ Δ_s}`  (kept, and handled
  analytically by the `(p_{Δ_s}, q_{Δ_s})` Cauchy–Schwarz), nor from
* `A₁₁ = {q_j + σ(v,u) ∣ j ∈ Ω₂}`  (kept, and cleared by Step 3).

So the `p`-part of Step 1 is a normalisation of the `p`-pivots, and this file builds it.

## Construction

The substitution `p_i ↦ p_i + σ_i(u)` is a change of the *ambient* form-(18)
variable basis.  On coefficient vectors it acts as `id + N` for the square-zero

  `N = pureLeftAxisMap ∘ T ∘ corePProj`,

where `T : CoreP A →ₗ[F2] PureLeftCoeff A` records, for each matched `p`-basis
vector, the `u`-content that Step 1 absorbs into it.  `N ∘ N = 0` because
`N` lands in the pure-left (`u`) coordinate block while it reads the core-`p`
block, and those are distinct summands of the form-(18) variable index
(`corePProj_pureLeftAxisMap`).  Hence `id + N` is an automorphism of the form-(18)
coefficient space, given by `linearEquivIdAddOfSquareZero` as for the A₁₁ shear of
`FinePartition.A11.AmbientShear`.

The Step-1 choice of `T` is `step1PCorrection`: on the matched `p`-basis vector
at a `Δ₁` index it is the pure-left readout of the corresponding A₈ row
lift, at an `Ω₁`/`Ω₂` index the pure-left readout of the corresponding A₁₀
row lift, and `0` on the `Δ₀`/`Δ_{[2:m]}` blocks.  This is well defined because
`FinePartition.TriangularPartition` pins those first coordinates to distinct
matched basis vectors: `a8_fst` gives `pBasis` at the `Δ₁` index and `a10_fst`
gives `pBasis` at the `Ω₁ ⊕ Ω₂` index.

Consequently (all in characteristic two, where `x + x = 0`):

* `pureLeftProj_step1AmbientShear_a8`  — the sheared A₈ lift is `u`-free;
* `pureLeftProj_step1AmbientShear_a10` — the sheared A₁₀ lift is `u`-free;
* `pureLeftProj_step1AmbientShear_of_corePProj_eq_zero` — the shear does not
  move any coefficient vector whose core-`p` readout vanishes, which covers the
  A₁₁ rows (`a11_fst`) and the whole A₁₂/A₁₃ residual
  `FinePartition.FourthRowRank.fourthAfterPQ`;
* `a2Projection_step1AmbientShear` — the shear does not change the Appendix A.2 projection
  (onto the `a` block and the `y,z` tail pairs, the coordinates on which Lemma A.2 operates).

`exists_step1PPivotShear` collects these properties in one existence statement.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

/-! ### The ambient core-`p` / pure-`u` block separation -/

/-- The core-`p` readout annihilates every pure-left (`u`) axis vector: the two
blocks are distinct summands of the form-(18) full variable index. -/
theorem corePProj_pureLeftAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    NormalForm.BlockCount.corePProj A U
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U) x)
      (Sum.inr (Sum.inl
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨pl, hpl⟩
  simp only [FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hpl
  exact absurd hpl (by simp)

/-- The A.2 projection annihilates every pure-left (`u`) axis vector: the A.2
projection retains the `a` block and the `y,z` tail pairs and forgets the whole
core block, in which the pure-left variables sit. -/
theorem a2Projection_pureLeftAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have hmap : ∀ t : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U,
      (¬ ∃ pl, FinePartition.FourthRowRank.pureLeftVariableIncl A U pl = t) →
      (Finsupp.mapDomain
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U) x) t = 0 := by
    intro t ht
    apply Finsupp.mapDomain_of_notMem_range
    exact ht
  cases s with
  | inl a =>
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
      exact hmap _ (by rintro ⟨pl, hpl⟩; exact absurd hpl (by simp
        [FinePartition.FourthRowRank.pureLeftVariableIncl,
          NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable]))
  | inr t =>
      rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      exact hmap _ (by rintro ⟨pl, hpl⟩; exact absurd hpl (by simp
        [FinePartition.FourthRowRank.pureLeftVariableIncl,
          NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable]))

/-- The core-`q` readout annihilates every pure-left (`u`) axis vector: the two
blocks are distinct summands of the form-(18) full variable index. -/
theorem coreQProj_pureLeftAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    NormalForm.BlockCount.coreQProj A U
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U) x)
      (Sum.inr (Sum.inl (NormalForm.BlockCount.coreQIndexIncl A s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨pl, hpl⟩
  simp only [FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.BlockCount.coreQIndexIncl.eq_def] at hpl
  exact absurd hpl (by simp)

/-! ### The Step-1 correction family -/

/-- The pure-left (`u`) readout of a chosen A₈–A₁₁ row lift. -/
def fineCorePQLiftPureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    FinePartition.FourthRowRank.PureLeftCoeff A :=
  FinePartition.FourthRowRank.pureLeftProj A U
    ((FinePartition.CorePQLift.fineCorePQLift A H j :
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)

/-- The Step-1 absorption value carried by one matched `p`-basis direction:
the pure-left content of the A₈ row at a `Δ₁` index, of the A₁₀ row at an
`Ω₁`/`Ω₂` index, and zero on the `Δ₀` and `Δ_{[2:m]}` blocks. -/
def step1Value
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    ((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2) →
      FinePartition.FourthRowRank.PureLeftCoeff A
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr d))) =>
      fineCorePQLiftPureLeft A H (Sum.inl (Sum.inl (Sum.inl d)))
  | Sum.inl (Sum.inr o) =>
      fineCorePQLiftPureLeft A H (Sum.inl (Sum.inr (Sum.inl o)))
  | Sum.inr o =>
      fineCorePQLiftPureLeft A H (Sum.inl (Sum.inr (Sum.inr o)))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl _))) => 0
  | Sum.inl (Sum.inl (Sum.inr _)) => 0

/-- **The Step-1 `p`-pivot absorption map.**  `T` of the module docstring: the
`u`-content that `p_i ↦ p_i + σ_i(u)` absorbs into each matched `p`-pivot. -/
def step1PCorrection
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    NormalForm.BlockCount.CoreP A →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
  H.pBasis.constr F2 (fun s => step1Value A H (H.partition s))

/-- Value of the Step-1 absorption map on a matched `p`-basis vector. -/
theorem step1PCorrection_pBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (s : H.ι) :
    step1PCorrection A H (H.pBasis s) = step1Value A H (H.partition s) :=
  Module.Basis.constr_basis _ _ _ _

/-- Value of the Step-1 absorption map at a `Δ₁` (`A₈`) matched `p`-pivot. -/
theorem step1PCorrection_delta1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (d : H.delta1) :
    step1PCorrection A H
        (H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr d)))))) =
      fineCorePQLiftPureLeft A H (Sum.inl (Sum.inl (Sum.inl d))) := by
  rw [step1PCorrection_pBasis, Equiv.apply_symm_apply]
  rfl

/-- Value of the Step-1 absorption map at an `Ω₁ ⊕ Ω₂` (`A₁₀`) matched
`p`-pivot. -/
theorem step1PCorrection_omega
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (o : H.omega1 ⊕ H.omega2) :
    step1PCorrection A H
        (H.pBasis (H.partition.symm
          (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) o))) =
      fineCorePQLiftPureLeft A H (Sum.inl (Sum.inr o)) := by
  cases o with
  | inl o =>
      rw [step1PCorrection_pBasis]
      simp only [Sum.elim_inl, Equiv.apply_symm_apply]
      rfl
  | inr o =>
      rw [step1PCorrection_pBasis]
      simp only [Sum.elim_inr, Equiv.apply_symm_apply]
      rfl

/-! ### The ambient shear -/

/-- The square-zero form-(18) perturbation implementing `p_i ↦ p_i + σ_i(u)`. -/
def step1AmbientNilpotent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (FinePartition.A11.AmbientShear.pureLeftAxisMap A U).comp
    ((step1PCorrection A H).comp (NormalForm.BlockCount.corePProj A U))

/-- Applying the Step-1 ambient correction twice is zero. -/
theorem step1AmbientNilpotent_square
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (step1AmbientNilpotent A H).comp (step1AmbientNilpotent A H) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, step1AmbientNilpotent, LinearMap.zero_apply]
  rw [corePProj_pureLeftAxisMap]
  simp

/-- **The ambient Step-1 `p`-pivot shear**: a dimension-preserving
automorphism of the complete form-(18) coefficient space realising the paper's
substitution `p_i ↦ p_i + σ_i(u)`. -/
def step1AmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  linearEquivIdAddOfSquareZero (step1AmbientNilpotent A H)
    (step1AmbientNilpotent_square A H)

/-- The pure-left readout after the Step-1 shear. -/
theorem pureLeftProj_step1AmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.FourthRowRank.pureLeftProj A U (step1AmbientShear A H x) =
      FinePartition.FourthRowRank.pureLeftProj A U x +
        step1PCorrection A H (NormalForm.BlockCount.corePProj A U x) := by
  change FinePartition.FourthRowRank.pureLeftProj A U
      (x + step1AmbientNilpotent A H x) = _
  rw [map_add]
  congr 1
  exact FinePartition.A11.AmbientShear.pureLeftProj_axisMap A U _

/-- The Step-1 shear fixes the pure-left readout of every coefficient vector
with vanishing core-`p` readout — in particular the **A₁₁** rows and the whole
A₁₂/A₁₃ residual. -/
theorem pureLeftProj_step1AmbientShear_of_corePProj_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : NormalForm.BlockCount.corePProj A U x = 0) :
    FinePartition.FourthRowRank.pureLeftProj A U (step1AmbientShear A H x) =
      FinePartition.FourthRowRank.pureLeftProj A U x := by
  rw [pureLeftProj_step1AmbientShear, hx, map_zero, add_zero]

/-- The Step-1 `p`-pivot shear, written out as identity plus its pure-left
correction. -/
theorem step1AmbientShear_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    step1AmbientShear A H x =
      x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (step1PCorrection A H (NormalForm.BlockCount.corePProj A U x)) :=
  rfl

/-- **The `p`-pivot shear fixes every coefficient vector with vanishing
core-`p` readout.**  Of the nine form-(18) coordinate axes only the core-`p` axis has
nonzero core-`p` readout, so every other axis is fixed. -/
theorem step1AmbientShear_eq_self_of_corePProj_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : NormalForm.BlockCount.corePProj A U x = 0) :
    step1AmbientShear A H x = x := by
  rw [step1AmbientShear_apply, hx, map_zero, map_zero, add_zero]

/-- The `p`-pivot shear leaves every core-`p` readout unchanged: it writes only
into the pure-left block, which the core-`p` readout forgets. -/
theorem corePProj_step1AmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U (step1AmbientShear A H x) =
      NormalForm.BlockCount.corePProj A U x := by
  rw [step1AmbientShear_apply, map_add, corePProj_pureLeftAxisMap, add_zero]

/-- The inverse of the `p`-pivot shear is the shear itself: `id + N` with
`N ∘ N = 0` is an involution in characteristic two. -/
theorem step1AmbientShear_symm_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    (step1AmbientShear A H).symm x =
      x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (step1PCorrection A H (NormalForm.BlockCount.corePProj A U x)) := by
  apply (step1AmbientShear A H).injective
  have hself : ∀ w :
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2),
      w + w = 0 := by
    intro w
    have h2 : (2 : F2) = 0 := by decide
    have h : (2 : F2) • w = (0 : F2) • w := congrArg (fun a : F2 => a • w) h2
    simpa [two_smul] using h
  rw [LinearEquiv.apply_symm_apply, step1AmbientShear_apply, map_add,
    corePProj_pureLeftAxisMap, add_zero, add_assoc, hself, add_zero]

/-- The `p`-pivot shear leaves every core-`q` readout unchanged: it writes only
into the pure-left block. -/
theorem coreQProj_step1AmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.coreQProj A U (step1AmbientShear A H x) =
      NormalForm.BlockCount.coreQProj A U x := by
  rw [step1AmbientShear_apply, map_add, coreQProj_pureLeftAxisMap, add_zero]

/-- **The `p`-pivot shear fixes every pure-left (`u`) axis vector.**  Its
correction is read off the core-`p` block and written into the pure-left block,
and those are distinct summands of the form-(18) variable index. -/
theorem step1AmbientShear_apply_pureLeftAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    step1AmbientShear A H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U v :=
  step1AmbientShear_eq_self_of_corePProj_eq_zero A H _
    (corePProj_pureLeftAxisMap A U v)

/-- **Step 1 does not disturb the seven A.2 blocks.**  The `p`-pivot shear
leaves the A.2 projection unchanged, so `A₁,…,A₇`,
`NormalForm.BlockCount.fourthA2Kernel` and `FinePartition.SevenBlockData` are the same
for the Step-1 normalised ambient.  The `y`-pivot part of Step 1 is invisible to the A.2
projection for the same reason: it substitutes `y_j ↦ y_j + σ_j(v,p,u)`, whose target is
again the forgotten core block; see `FinePartition.Step1.a2Projection_step1YAmbientShear`. -/
theorem a2Projection_step1AmbientShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (step1AmbientShear A H x) =
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x := by
  change NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
      (x + step1AmbientNilpotent A H x) = _
  rw [map_add, step1AmbientNilpotent, LinearMap.comp_apply,
    a2Projection_pureLeftAxisMap, add_zero]

/-! ### The A₈ and A₁₀ rows become `u`-free -/

/-- In an `F₂`-module every vector satisfies `x + x = 0`. -/
theorem add_self_eq_zero_f2 {V : Type*} [AddCommGroup V] [Module F2 V] (x : V) :
    x + x = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  have h : (2 : F2) • x = (0 : F2) • x := congrArg (fun a : F2 => a • x) h2
  simpa [two_smul] using h

/-- The core-`p` readout of a chosen A₈–A₁₁ row lift is the first coordinate of
its Lemma A.3 basis row. -/
theorem corePProj_fineCorePQLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    NormalForm.BlockCount.corePProj A U
        ((FinePartition.CorePQLift.fineCorePQLift A H j :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) =
      ((H.wBasis j : NormalForm.BlockCount.corePQBlock A hPairDis) :
        NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A).1 :=
  congrArg Prod.fst
    (FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H j)

/-- **Step 1 clears `u` from `A₈`.**  After the ambient `p`-pivot shear the
chosen A₈ row lift (`p_i + σ(q) + σ(v,u,w)`, `i ∈ Δ₁`) has vanishing pure-left
readout — the paper's `{p_i + σ(q) + σ(v,w)}`. -/
theorem pureLeftProj_step1AmbientShear_a8
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (d : H.delta1) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (step1AmbientShear A H
          ((FinePartition.CorePQLift.fineCorePQLift A H
              (Sum.inl (Sum.inl (Sum.inl d))) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0 := by
  rw [pureLeftProj_step1AmbientShear, corePProj_fineCorePQLift A H,
    H.a8_fst d, step1PCorrection_delta1 A H d]
  exact add_self_eq_zero_f2 _

/-- **Step 1 clears `u` from `A₁₀`.**  After the ambient `p`-pivot shear the
chosen A₁₀ row lift (`p_i + σ(q_{Ω₁}) + σ(v,u,w)`, `i ∈ Ω₁ ∪ Ω₂`) has vanishing
pure-left readout — the paper's `{p_i + σ(q_{Ω₁}) + σ(v,w)}`. -/
theorem pureLeftProj_step1AmbientShear_a10
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (o : H.omega1 ⊕ H.omega2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (step1AmbientShear A H
          ((FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o)) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0 := by
  rw [pureLeftProj_step1AmbientShear, corePProj_fineCorePQLift A H,
    H.a10_fst o, step1PCorrection_omega A H o]
  exact add_self_eq_zero_f2 _

/-- **Step 1 leaves `A₁₁` alone.**  The A₁₁ rows are pure-`q`
(`TriangularPartition.a11_fst`), so the `p`-pivot shear does not move their
pure-left readout — Step 3, not Step 1, clears those. -/
theorem pureLeftProj_step1AmbientShear_a11
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (o : H.omega2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (step1AmbientShear A H
          ((FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      fineCorePQLiftPureLeft A H (Sum.inr o) := by
  apply pureLeftProj_step1AmbientShear_of_corePProj_eq_zero
  rw [corePProj_fineCorePQLift A H, H.a11_fst o]

/-- **The ambient `p`-pivot shear of Step 1 of §5.5 exists.**

There is a dimension-preserving automorphism `Φ` of the complete form-(18)
coefficient space which

* is the identity plus a correction supported on the pure-left (`u`) block and
  read off the core-`p` block only, i.e. it is the paper's ambient
  substitution `p_i ↦ p_i + σ_i(u)`, changing no `p`, `q`, `v`, `w`, `a`, `y`
  or `z` coordinate;
* makes every chosen A₈ row lift `u`-free;
* makes every chosen A₁₀ row lift `u`-free;
* fixes the pure-left readout of every coefficient vector with vanishing
  core-`p` readout, which covers the A₁₁ rows and the whole A₁₂/A₁₃
  residual `FinePartition.FourthRowRank.fourthAfterPQ`.

The A₉ rows (`B_s = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u)}`) are not
constrained: the paper keeps their `u`, and handles it analytically with the
`(p_{Δ_s}, q_{Δ_s})` Cauchy–Schwarz. -/
theorem exists_step1PPivotShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    ∃ (T : NormalForm.BlockCount.CoreP A →ₗ[F2]
          FinePartition.FourthRowRank.PureLeftCoeff A)
        (Φ : (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
            F2) ≃ₗ[F2]
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)),
      (∀ x, Φ x = x +
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (T (NormalForm.BlockCount.corePProj A U x))) ∧
      (∀ x, FinePartition.FourthRowRank.pureLeftProj A U (Φ x) =
          FinePartition.FourthRowRank.pureLeftProj A U x +
            T (NormalForm.BlockCount.corePProj A U x)) ∧
      (∀ d : H.delta1,
        FinePartition.FourthRowRank.pureLeftProj A U
          (Φ ((FinePartition.CorePQLift.fineCorePQLift A H
              (Sum.inl (Sum.inl (Sum.inl d))) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0) ∧
      (∀ o : H.omega1 ⊕ H.omega2,
        FinePartition.FourthRowRank.pureLeftProj A U
          (Φ ((FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o)) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0) ∧
      (∀ x, NormalForm.BlockCount.corePProj A U x = 0 →
        FinePartition.FourthRowRank.pureLeftProj A U (Φ x) =
          FinePartition.FourthRowRank.pureLeftProj A U x) := by
  refine ⟨step1PCorrection A H, step1AmbientShear A H, fun x => rfl,
    pureLeftProj_step1AmbientShear A H,
    pureLeftProj_step1AmbientShear_a8 A H,
    pureLeftProj_step1AmbientShear_a10 A H,
    pureLeftProj_step1AmbientShear_of_corePProj_eq_zero A H⟩

end FinePartition.Step1

end Grassmann.Pseudorandom
