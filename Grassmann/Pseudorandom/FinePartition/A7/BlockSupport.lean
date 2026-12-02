import Grassmann.Pseudorandom.FinePartition.A7.PureDomainCoordinates
import Grassmann.Pseudorandom.FinePartition.A7.CoefficientShear

/-!
# Block support under the A₇ coordinate change (§5.5, Step 2)

Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the family A₇ = {z_k : k ∈ Ψ₇} of basis (19) into A₇a
(`k ∈ Ψ₇a`) and A₇b (`k ∈ Ψ₇b`) along the map `z_{Ψ₇} → p_{Δ₀}` read off its `p_{Δ₀}` part. It
changes the matched basis for `p_{Δ₀}` (`p ↦ p`) and the basis for `z_{Ψ₇}` (`z ↦ z`); it moves
no coefficient mass between the two variable families. This file proves this for the A₇
coordinate change `FinePartition.A7.CoordinateBasis.coordinateEquiv`: it is block diagonal with
respect to the `Z`/`P` splitting, i.e. the `Z` axis is read only on the `Sum.inl` (`Ψ₇a ⊕ Ψ₇b`)
output block and the `P` axis only on the `Sum.inr` (`Δ₀' ⊕ Δ₀''`) output block.

This is the Step 2 analogue of `FinePartition.A11.AmbientShear.fineA11AmbientShear_support_subset`
(Step 3). It makes the equation-(26) blocks `M1Block = {v, p, u, y}`, `M2Block = {v, q, w, z}`
and `M3Block = {a, p, q, u, w}` (the form-(18) variables read by `M₁`, `M₂`, `M₃`) coordinate
subspaces after Step 2: each is a union of whole variable families, so a family-preserving
coordinate change maps a block-supported coefficient vector to a block-supported one
(`a7MatchedCoordinateEquiv_support_subset`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x

variable {K : Type u} {Z : Type v} {P : Type w} {ι : Type x}
variable [Field K] [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

/-- The index of the `Ψ₇a ⊕ Ψ₇b` output block of the A₇ split: the paper's
`Ψ₇ = Ψ₇a ∪ Ψ₇b`. -/
abbrev FinePartition.A7.DomainBranchIndex (f : Z →ₗ[K] P) :=
  Fin (Module.finrank K (LinearMap.range f)) ⊕ Fin (Module.finrank K (LinearMap.ker f))

/-- The index of the `Δ₀' ⊕ Δ₀''` output block of the A₇ split: the paper's
`Δ₀ = Δ₀' ∪ Δ₀''`. -/
abbrev FinePartition.A7.CodomainBranchIndex
    [FiniteDimensional K P] (f : Z →ₗ[K] P) :=
  Fin (Module.finrank K (LinearMap.range f)) ⊕
    Fin (Module.finrank K (FinePartition.PQ.a7GraphCodomainComplement f))

/-- The `Ψ₇a ⊕ Ψ₇b` part of the A₇ basis `axisSplitBasis` spans the `z` axis `Z × 0`. -/
theorem FinePartition.A7.CoordinateBasis.axisSplitBasis_leftBranch_span
    [FiniteDimensional K Z] [FiniteDimensional K P]
    {f : Z →ₗ[K] P}
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)] :
    Submodule.span K
        (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f) ''
          Set.range (Sum.inl :
            (Fin (Module.finrank K (LinearMap.range f)) ⊕
              Fin (Module.finrank K (LinearMap.ker f))) → _)) =
      LinearMap.range (LinearMap.inl K Z P) := by
  classical
  have hsplit :
      (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f) ''
        Set.range (Sum.inl :
          (Fin (Module.finrank K (LinearMap.range f)) ⊕
            Fin (Module.finrank K (LinearMap.ker f))) → _)) =
        (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
            FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)
              (Sum.inl (Sum.inl i))) ∪
          (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
            FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)
              (Sum.inl (Sum.inr k))) := by
    ext x
    constructor
    · rintro ⟨c, ⟨s, rfl⟩, rfl⟩
      cases s with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr k => exact Or.inr ⟨k, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨Sum.inl (Sum.inl i), ⟨Sum.inl i, rfl⟩, rfl⟩
      · exact ⟨Sum.inl (Sum.inr k), ⟨Sum.inr k, rfl⟩, rfl⟩
  rw [hsplit, Submodule.span_union]
  exact FinePartition.A7Shear.imageKernel_span_eq_leftAxis
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
    (linearMapKernelBasisInclusion f)
    (FinePartition.A7.CoordinateBasis.codomainSplitBasis f)
    (linearMapRangeBasisLift_apply f)
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)

/-- **Step 2 block law, `z` half.** A pure `z` vector `(z, 0)` has A₇ coordinates supported
on the `Ψ₇a ⊕ Ψ₇b` output block: Step 2 puts no `z_{Ψ₇}` mass into the `p_{Δ₀}` coordinates. -/
theorem FinePartition.A7.CoordinateBasis.coordinateEquiv_pureDomain_support
    [FiniteDimensional K Z] [FiniteDimensional K P]
    {f : Z →ₗ[K] P}
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (z : Z) :
    ↑(FinePartition.A7.CoordinateBasis.coordinateEquiv (f := f) (z, 0)).support ⊆
      Set.range (Sum.inl :
        FinePartition.A7.DomainBranchIndex f →
          FinePartition.A7.DomainBranchIndex f ⊕
            FinePartition.A7.CodomainBranchIndex f) := by
  classical
  rw [FinePartition.A7.CoordinateBasis.coordinateEquiv,
    ← Module.Basis.mem_span_image,
    FinePartition.A7.CoordinateBasis.axisSplitBasis_leftBranch_span]
  exact ⟨z, rfl⟩

/-- **Step 2 block law, `z` half, in an arbitrary domain basis.** The coordinates
`coordinateEquivOfBasis b f (z, 0)` are supported on the `Ψ₇a ⊕ Ψ₇b` output block. -/
theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_pureDomain_support
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (z : ι →₀ K) :
    ↑(FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (z, 0)).support ⊆
      Set.range (Sum.inl :
        FinePartition.A7.DomainBranchIndex f →
          FinePartition.A7.DomainBranchIndex f ⊕
            FinePartition.A7.CodomainBranchIndex f) := by
  classical
  rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply]
  simp only [LinearEquiv.refl_apply]
  exact FinePartition.A7.CoordinateBasis.coordinateEquiv_pureDomain_support (b.repr.symm z)

/-- **Step 2 block law, `p` half.** A pure `p_{Δ₀}` vector `(0, p)` has A₇ coordinates
supported on the `Δ₀' ⊕ Δ₀''` output block: Step 2 puts no `p_{Δ₀}` mass into the `z_{Ψ₇}`
coordinates. -/
theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_pureCodomain_support
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (p : P) :
    ↑(FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p)).support ⊆
      Set.range (Sum.inr :
        FinePartition.A7.CodomainBranchIndex f →
          FinePartition.A7.DomainBranchIndex f ⊕
            FinePartition.A7.CodomainBranchIndex f) := by
  classical
  rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureDelta0]
  intro c hc
  simp only [Finset.mem_coe] at hc
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
  exact ⟨j, rfl⟩

/-- **Step 2 family preservation.** If a set `s` of A₇ coordinates contains the whole `Ψ₇`
output block whenever the `z` input is nonzero, and the whole `Δ₀` output block whenever the `p`
input is nonzero, then the A₇ coordinates of `(z, p)` are supported in `s`. The equation-(26)
blocks are unions of whole variable families, so they satisfy this hypothesis. -/
theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_support_subset
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (z : ι →₀ K) (p : P)
    (s : Set
      (FinePartition.A7.DomainBranchIndex f ⊕
        FinePartition.A7.CodomainBranchIndex f))
    (hz : z = 0 ∨ Set.range Sum.inl ⊆ s)
    (hp : p = 0 ∨ Set.range Sum.inr ⊆ s) :
    ↑(FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (z, p)).support ⊆ s := by
  classical
  have hsplit :
      FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (z, p) =
        FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (z, 0) +
          FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [hsplit]
  intro c hc
  simp only [Finset.mem_coe] at hc
  rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
  · rcases hz with hz | hz
    · exact absurd h (by simp [hz])
    · exact hz
        (FinePartition.A7.BasisWiring.coordinateEquivOfBasis_pureDomain_support b f z h)
  · rcases hp with hp | hp
    · exact absurd h (by simp [hp])
    · exact hp
        (FinePartition.A7.BasisWiring.coordinateEquivOfBasis_pureCodomain_support b f p h)


section Concrete

open Boolean

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- **Step 2 family preservation for the A₇ coefficient change.** The A₇ coefficient change on
`z_{Ψ₇} × p_{Δ₀}` never moves mass between the two families. -/
theorem FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (z : Fin S.n7 →₀ F2) (p : H.delta0 →₀ F2)
    (s : Set (S.a7CoefficientIndex H))
    (hz : z = 0 ∨ Set.range Sum.inl ⊆ s)
    (hp : p = 0 ∨ Set.range Sum.inr ⊆ s) :
    ↑(S.a7CoefficientCoordinateEquiv H (z, p)).support ⊆ s := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv]
  exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_support_subset
    S.z7CoordinateBasis (S.a7CoefficientGraphMap H) z p s hz hp


/-- The image of a block of coefficient coordinates under the change of coordinates of
§5.5, Step 2.

Coordinates outside the pair `z_{Ψ₇} ⊕ p_{Δ₀}` are only renamed, so their membership is read
back through `separateA7CoefficientIndexEquiv`. A new `Ψ₇a ⊕ Ψ₇b` coordinate belongs to the
transported block exactly when the block meets the old `z_{Ψ₇}` family, and likewise for
`Δ₀' ⊕ Δ₀''` and `p_{Δ₀}`. For a block that is a union of whole variable families, as the
equation-(26) blocks `M1Block`, `M2Block`, `M3Block` are, the transported block contains the whole
new family iff the block contained the old one. -/
def FinePartition.SevenBlockData.a7BlockTransport
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (block : Set (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H)) :
    Set (S.fullA7CoefficientIndex H) :=
  Set.ofPred fun c =>
    match c with
    | Sum.inl r =>
        (S.separateA7CoefficientIndexEquiv H).symm (Sum.inl r) ∈ block
    | Sum.inr (Sum.inl _) =>
        ∃ k : Fin S.n7,
          (S.separateA7CoefficientIndexEquiv H).symm (Sum.inr (Sum.inl k)) ∈ block
    | Sum.inr (Sum.inr _) =>
        ∃ d : H.delta0,
          (S.separateA7CoefficientIndexEquiv H).symm (Sum.inr (Sum.inr d)) ∈ block

/-- **The Step 2 analogue of `fineA11AmbientShear_support_subset`.** The full Step 2 change of
basis on the matched coordinates maps a coefficient vector supported on a block to a vector
supported on the transported block `a7BlockTransport`, for an arbitrary block. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2)
    (block : Set (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H))
    (hx : ↑x.support ⊆ block) :
    ↑(S.a7MatchedCoordinateEquiv H x).support ⊆ S.a7BlockTransport H block := by
  classical
  set e := S.separateA7CoefficientIndexEquiv H with he
  set y : (S.a7CoefficientRestIndex H ⊕ (Fin S.n7 ⊕ H.delta0)) →₀ F2 :=
    (Finsupp.domLCongr (R := F2) (M := F2) e) x with hy
  have hyval : ∀ c, y c = x (e.symm c) := by
    intro c
    rw [hy, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  have hyblock : ∀ c, y c ≠ 0 → e.symm c ∈ block := by
    intro c hc
    exact hx (by simpa [Finsupp.mem_support_iff] using (hyval c) ▸ hc)
  set zp := Finsupp.sumFinsuppLEquivProdFinsupp F2
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2 y).2) with hzp
  have hres :
      S.a7MatchedCoordinateEquiv H x =
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2 y).1,
            S.a7CoefficientCoordinateEquiv H zp) := by
    rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv]
    rfl
  have hz1 : ∀ k : Fin S.n7, zp.1 k = y (Sum.inr (Sum.inl k)) := by
    intro k
    rw [hzp]
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp, Finsupp.snd_sumFinsuppLEquivProdFinsupp]
  have hz2 : ∀ d : H.delta0, zp.2 d = y (Sum.inr (Sum.inr d)) := by
    intro d
    rw [hzp]
    rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp, Finsupp.snd_sumFinsuppLEquivProdFinsupp]
  intro c hc
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, hres] at hc
  cases c with
  | inl r =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl,
        Finsupp.fst_sumFinsuppLEquivProdFinsupp] at hc
      exact hyblock (Sum.inl r) hc
  | inr c' =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr] at hc
      refine S.a7CoefficientCoordinateEquiv_support_subset H zp.1 zp.2
        {c'' | (Sum.inr c'' : S.fullA7CoefficientIndex H) ∈ S.a7BlockTransport H block}
        ?_ ?_ ?_
      · by_cases hzero : zp.1 = 0
        · exact Or.inl hzero
        · refine Or.inr ?_
          obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hzero
          rintro c'' ⟨j, rfl⟩
          exact ⟨k, hyblock _ (by simpa [hz1 k] using hk)⟩
      · by_cases hzero : zp.2 = 0
        · exact Or.inl hzero
        · refine Or.inr ?_
          obtain ⟨d, hd⟩ := Finsupp.ne_iff.mp hzero
          rintro c'' ⟨j, rfl⟩
          exact ⟨d, hyblock _ (by simpa [hz2 d] using hd)⟩
      · simpa [Finsupp.mem_support_iff] using hc

end Concrete

end Grassmann.Pseudorandom
