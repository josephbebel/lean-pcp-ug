import Grassmann.Pseudorandom.Basis26.GraphBasisSupport
import Grassmann.Pseudorandom.FinePartition.A2FamilySupport
import Grassmann.Pseudorandom.FinePartition.A7.BlockSupport
import Grassmann.Pseudorandom.Basis26.MappedBasis

/-!
# The block transport of the whole basis-(26) coordinate change

The basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), §5.5, is reached by the coordinate change
`FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv` (`Φ`), a
composite:

```text
Φ = extendByTwoKernelBlocks fullBasis26CoordinateEquiv
      ≫ fullA7SimultaneousOriginalRefinement
```

with

```text
fullBasis26CoordinateEquiv = step1AmbientShear ≫ step1YAmbientShear ≫ step1ZAmbientShear
                             ≫ postStep1Basis26CoordinateEquiv
postStep1Basis26CoordinateEquiv
                           = fineA11AmbientShear ≫ fullA7CoordinateEquiv
fullA7CoordinateEquiv      = fullA2FineMatchedCoordinateEquiv ≫ a7MatchedCoordinateEquiv
fullA2FineMatchedCoordinateEquiv
                           = fullA2DisplayedCoordinateEquiv
                             ≫ refineLeftFinsuppEquiv fineMatchedCoreCoordinateEquiv
```

In these names `A2` refers to Lemma A.2 (the seven blocks `A₁ … A₇` of §5.3 on the `a, y, z`
variables), `A7` to Step 2 of §5.5 (the split of `A₇ = {z_k + σ(p,u) | k ∈ Ψ₇}` into `A₇a`,
`A₇b` by a change of the matched basis of `p_{Δ₀}`), and `A11` to Step 3 (the treatment of
`A₁₁ = {q_j + σ(v,u) | j ∈ Ω₂}`). Each factor preserves the variable families up to an explicit
enlargement of the block, recorded as a `Basis26.SupportTransport` law (a vector supported on a
block `b` is mapped to one supported on `T b`):

| factor | law | paper step |
|---|---|---|
| `step1AmbientShear` (`p` pivots) | this file, `step1PBlockTransport` | §5.5 Step 1 |
| `step1YAmbientShear` (`Y` pivots) | this file, `step1YBlockTransport` | §5.5 Step 1 |
| `step1ZAmbientShear` (`Z` pivots) | this file, `step1ZBlockTransport` | §5.5 Step 1 |
| `fineA11AmbientShear` | identity | §5.5 Step 3 |
| `fullA2DisplayedCoordinateEquiv` | this file, from `a2DisplayedCoordinateEquiv_support_subset` | Lemma A.2, with the Step 1 `a`-pivot clearing (the identity) |
| `fineMatchedCoreCoordinateEquiv` | this file, block diagonal on `v,(p,u),(q,w)` | Lemma A.3 |
| `a7MatchedCoordinateEquiv` | `a7MatchedCoordinateEquiv_support_subset` | §5.5 Step 2 |
| `fullA7SimultaneousOriginalRefinementEquiv` | `fullA7SimultaneousOriginalRefinementEquiv_support_subset` | Step 2 change of `p_{Δ₀}` repeated on `q_{Δ₀}` |

This file composes them into `Basis26.SupportTransport Φ …`
(`supportTransport_fullBasis26SimultaneousOriginalCoordinateEquiv`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Componentwise reading of the four-block reassociation -/

section Reassociate

variable {α β γ δ : Type*}

theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_core
    (x : (α ⊕ (β ⊕ (γ ⊕ δ))) →₀ F2) (j : β) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv (α := α) (β := β) (γ := γ) (δ := δ)
      x).1 j = x (Sum.inr (Sum.inl j)) := rfl

theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_a
    (x : (α ⊕ (β ⊕ (γ ⊕ δ))) →₀ F2) (j : α) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv (α := α) (β := β) (γ := γ) (δ := δ)
      x).2.1.1 j = x (Sum.inl j) := rfl

theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_y
    (x : (α ⊕ (β ⊕ (γ ⊕ δ))) →₀ F2) (j : γ) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv (α := α) (β := β) (γ := γ) (δ := δ)
      x).2.1.2 j = x (Sum.inr (Sum.inr (Sum.inl j))) := rfl

theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_z
    (x : (α ⊕ (β ⊕ (γ ⊕ δ))) →₀ F2) (j : δ) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv (α := α) (β := β) (γ := γ) (δ := δ)
      x).2.2 j = x (Sum.inr (Sum.inr (Sum.inr j))) := rfl

end Reassociate

section Concrete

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

/-! ### §5.5 Step 1: the `p`-pivot ambient shear -/

/-- The family transport of the `p`-pivot shear: the block itself, together with the whole
pure-left (`u`) family if the block contains a core-`P` coordinate. -/
def FinePartition.Step1.step1PBlockTransport
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :=
  {j | j ∈ block ∨
    ((∃ p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A,
        FinePartition.Step1.corePVariableIncl A U p ∈ block) ∧
      j ∈ Set.range (FinePartition.FourthRowRank.pureLeftVariableIncl A U))}

/-- A block is unchanged by the core-`P`-to-pure-left transport whenever it contains the whole
pure-left family as soon as it contains any core-`P` coordinate. Equation (26) puts `p` and `u`
together in both `M₁` and `M₃`, so those blocks are closed; `M₂` is closed vacuously because it
contains no `p`. -/
theorem FinePartition.Step1.step1PBlockTransport_eq_self_of_closed
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))
    (hclosed :
      (∃ p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A,
          FinePartition.Step1.corePVariableIncl A U p ∈ block) →
        Set.range (FinePartition.FourthRowRank.pureLeftVariableIncl A U) ⊆ block) :
    FinePartition.Step1.step1PBlockTransport A block = block := by
  ext j
  constructor
  · rintro (hj | ⟨hp, hj⟩)
    · exact hj
    · exact hclosed hp hj
  · exact Or.inl

/-- The Step-1 `p`-pivot shear has exactly the conditional core-P-to-pure-left
support transport above. -/
theorem FinePartition.Step1.supportTransport_step1AmbientShear
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport
      (FinePartition.Step1.step1AmbientShear A H)
      (FinePartition.Step1.step1PBlockTransport (U := U) A) := by
  classical
  intro x block hx
  by_cases hp :
      ∃ p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A,
        FinePartition.Step1.corePVariableIncl A U p ∈ block
  · intro j hj
    change j ∈ (x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U
      (FinePartition.Step1.step1PCorrection A H
        (NormalForm.BlockCount.corePProj A U x))).support at hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj | hj
    · exact Or.inl (hx hj)
    · refine Or.inr ⟨hp, ?_⟩
      change j ∈ (Finsupp.mapDomain
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U) _).support at hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
      exact ⟨u, rfl⟩
  · have hP : NormalForm.BlockCount.corePProj A U x = 0 := by
      ext s
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      change x (FinePartition.Step1.corePVariableIncl A U s) = 0
      apply Finsupp.notMem_support_iff.mp
      intro hsupport
      exact hp ⟨s, hx hsupport⟩
    rw [FinePartition.Step1.step1AmbientShear_eq_self_of_corePProj_eq_zero A H x hP]
    intro j hj
    exact Or.inl (hx hj)

/-! ### §5.5 Step 1: the `Y`-pivot ambient shear -/

/-- The family transport of the `Y`-pivot shear: the block itself, together with the whole
core-`P` family if the block contains a `Y` coordinate. -/
def FinePartition.Step1.step1YBlockTransport
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :=
  {j | j ∈ block ∨
    ((∃ y : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A,
        (Sum.inr (Sum.inr (Sum.inl y)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block) ∧
      j ∈ Set.range (FinePartition.Step1.corePVariableIncl A U))}

/-- A block is unchanged by the `Y`-to-core-`P` transport whenever it contains every core-`P`
coordinate as soon as it contains any `Y` coordinate. The paper's `M₁` block has this closure
property; the `M₂` and `M₃` blocks satisfy it vacuously because they contain no `Y` coordinate. -/
theorem FinePartition.Step1.step1YBlockTransport_eq_self_of_closed
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))
    (hclosed :
      (∃ y : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A,
          (Sum.inr (Sum.inr (Sum.inl y)) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
              block) →
        Set.range (FinePartition.Step1.corePVariableIncl A U) ⊆ block) :
    FinePartition.Step1.step1YBlockTransport A block = block := by
  ext j
  constructor
  · rintro (hj | ⟨hy, hj⟩)
    · exact hj
    · exact hclosed hy hj
  · exact Or.inl

/-- The Step-1 Y-pivot shear has exactly the conditional Y-to-P support
transport above. -/
theorem FinePartition.Step1.supportTransport_step1YAmbientShear
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport
      (FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H))
      (FinePartition.Step1.step1YBlockTransport (U := U) A) := by
  classical
  intro x block hx
  by_cases hy :
      ∃ y : NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A,
        (Sum.inr (Sum.inr (Sum.inl y)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block
  · intro j hj
    change j ∈ (x + FinePartition.Step1.step1YAmbientNilpotent A U
      (FinePartition.Step1.step1YSupportedCorrection S H) x).support at hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj | hj
    · exact Or.inl (hx hj)
    · refine Or.inr ⟨hy, ?_⟩
      change j ∈ (FinePartition.Step1.corePAxisMap A U _).support at hj
      change j ∈ (Finsupp.mapDomain
        (FinePartition.Step1.corePVariableIncl A U) _).support at hj
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
      exact ⟨p, rfl⟩
  · have hY :
        threeWayY (R := F2)
            (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
              (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = 0 := by
      ext y
      change x (Sum.inr (Sum.inr (Sum.inl y))) = 0
      apply Finsupp.notMem_support_iff.mp
      intro hySupport
      exact hy ⟨y, hx hySupport⟩
    have hfix :
        FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection S H) x = x := by
      apply FinePartition.Step1.step1YAmbientShear_eq_self_of_correction_eq_zero
      simp [FinePartition.Step1.step1YSupportedCorrection, hY]
    rw [hfix]
    intro j hj
    exact Or.inl (hx hj)

/-! ### §5.5 Step 1: the `Z`-pivot ambient shear -/

/-- The family transport of the `Z`-pivot shear: the block itself, together with the whole
core-`Q` family if the block contains a `Z` coordinate. -/
def FinePartition.Step1.step1ZBlockTransport
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :=
  {j | j ∈ block ∨
    ((∃ z : NormalForm.BlockCount.ZIndex A,
        (Sum.inr (Sum.inr (Sum.inr z)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block) ∧
      j ∈ Set.range (FinePartition.Step1.coreQVariableIncl A U))}

/-- A block is unchanged by the `Z`-to-core-`Q` transport whenever it contains every core-`Q`
coordinate as soon as it contains any `Z` coordinate. The paper's `M₂` block has this closure
property; the `M₁` and `M₃` blocks satisfy it vacuously because they contain no `Z` coordinate. -/
theorem FinePartition.Step1.step1ZBlockTransport_eq_self_of_closed
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))
    (hclosed :
      (∃ z : NormalForm.BlockCount.ZIndex A,
          (Sum.inr (Sum.inr (Sum.inr z)) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
              block) →
        Set.range (FinePartition.Step1.coreQVariableIncl A U) ⊆ block) :
    FinePartition.Step1.step1ZBlockTransport A block = block := by
  ext j
  constructor
  · rintro (hj | ⟨hz, hj⟩)
    · exact hj
    · exact hclosed hz hj
  · exact Or.inl

/-- The Step-1 Z-pivot shear has exactly the conditional Z-to-Q support
transport above. -/
theorem FinePartition.Step1.supportTransport_step1ZAmbientShear
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport
      (FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection S H))
      (FinePartition.Step1.step1ZBlockTransport (U := U) A) := by
  classical
  intro x block hx
  by_cases hz :
      ∃ z : NormalForm.BlockCount.ZIndex A,
        (Sum.inr (Sum.inr (Sum.inr z)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block
  · intro j hj
    change j ∈ (x + FinePartition.Step1.step1ZAmbientNilpotent A U
      (FinePartition.Step1.step1ZSupportedCorrection S H) x).support at hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj | hj
    · exact Or.inl (hx hj)
    · refine Or.inr ⟨hz, ?_⟩
      change j ∈ (FinePartition.Step1.coreQAxisMap A U _).support at hj
      change j ∈ (Finsupp.mapDomain
        (FinePartition.Step1.coreQVariableIncl A U) _).support at hj
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
      exact ⟨q, rfl⟩
  · have hZ :
        threeWayZ (R := F2)
            (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
              (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = 0 := by
      ext z
      change x (Sum.inr (Sum.inr (Sum.inr z))) = 0
      apply Finsupp.notMem_support_iff.mp
      intro hzSupport
      exact hz ⟨z, hx hzSupport⟩
    have hfix :
        FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection S H) x = x := by
      apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_correction_eq_zero
      simp [FinePartition.Step1.step1ZSupportedCorrection, hZ]
    rw [hfix]
    intro j hj
    exact Or.inl (hx hj)

/-! ### The Lemma A.2 coordinate change -/

/-- The block transported through the complete Lemma A.2 coordinate change.  The
form-(18) core coordinates keep their names; the `a`, `y` and `z` families each
land wholly inside their own displayed family whenever the block met them. -/
def FinePartition.SevenBlockData.a2FullBlockTransport
    (S : FinePartition.SevenBlockData A hPairDis)
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    Set (FinePartition.FullA2Coordinates.FullA2DisplayedIndex A S) :=
  Set.ofPred <| Sum.elim (fun c => Sum.inr (Sum.inl c) ∈ block)
    (fun d =>
      ((∃ j, (Sum.inl j :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block) ∧ d ∈ S.a2AFamily A) ∨
      ((∃ j, (Sum.inr (Sum.inr (Sum.inl j)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block) ∧ d ∈ S.a2YFamily A) ∨
      ((∃ j, (Sum.inr (Sum.inr (Sum.inr j)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈
            block) ∧ d ∈ S.a2ZFamily A))

/-- The family-preservation law on the complete form-(18) index: the complete Lemma A.2
coordinate change (preceded by the Step-1 `a`-pivot clearing, the identity) maps a vector
supported on `block` to one supported on `a2FullBlockTransport block`. -/
theorem FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))
    (hx : ↑x.support ⊆ block) :
    ↑(S.fullA2DisplayedCoordinateEquiv A hnormal hUsup x).support ⊆
      S.a2FullBlockTransport A block := by
  classical
  set t := FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U x with ht
  have hval :
      S.fullA2DisplayedCoordinateEquiv A hnormal hUsup x =
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
          (t.1, S.a2DisplayedCoordinateEquiv A hnormal hUsup t.2) := rfl
  have hcore : ∀ j, t.1 j = x (Sum.inr (Sum.inl j)) := fun j => by
    rw [ht]
    exact Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_core x j
  have ha : ∀ j, t.2.1.1 j = x (Sum.inl j) := fun j => by
    rw [ht]
    exact Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_a x j
  have hy : ∀ j, t.2.1.2 j = x (Sum.inr (Sum.inr (Sum.inl j))) := fun j => by
    rw [ht]
    exact Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_y x j
  have hz : ∀ j, t.2.2 j = x (Sum.inr (Sum.inr (Sum.inr j))) := fun j => by
    rw [ht]
    exact Basis26.reassociateCoreThreeWayFinsuppEquiv_apply_z x j
  have hAzero : (¬ ∃ j, (Sum.inl j :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈ block) →
      t.2.1.1 = 0 := by
    intro hno
    ext j
    by_contra hj
    exact hno ⟨j, hx (by
      simpa [Finsupp.mem_support_iff, ha j] using (fun hzero => hj (by
        rw [ha j] at hj ⊢; exact absurd hzero hj)))⟩
  have hYzero : (¬ ∃ j, (Sum.inr (Sum.inr (Sum.inl j)) :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈ block) →
      t.2.1.2 = 0 := by
    intro hno
    ext j
    by_contra hj
    rw [hy j] at hj
    exact hno ⟨j, hx (by simpa [Finsupp.mem_support_iff] using hj)⟩
  have hZzero : (¬ ∃ j, (Sum.inr (Sum.inr (Sum.inr j)) :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈ block) →
      t.2.2 = 0 := by
    intro hno
    ext j
    by_contra hj
    rw [hz j] at hj
    exact hno ⟨j, hx (by simpa [Finsupp.mem_support_iff] using hj)⟩
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hval] at hc
  cases c with
  | inl j =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, hcore j] at hc
      exact hx (by simpa [Finsupp.mem_support_iff] using hc)
  | inr d =>
      rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr] at hc
      have hpair : t.2 = ((t.2.1.1, t.2.1.2), t.2.2) := rfl
      rw [hpair] at hc
      refine S.a2DisplayedCoordinateEquiv_support_subset A hnormal hUsup
        t.2.1.1 t.2.1.2 t.2.2
        {d' | (Sum.inr d' : FinePartition.FullA2Coordinates.FullA2DisplayedIndex A S) ∈
          S.a2FullBlockTransport A block} ?_ ?_ ?_
        (by simpa [Finsupp.mem_support_iff] using hc)
      · by_cases hex : ∃ j, (Sum.inl j :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈ block
        · exact Or.inr (fun d' hd' => Or.inl ⟨hex, hd'⟩)
        · exact Or.inl (hAzero hex)
      · by_cases hex : ∃ j, (Sum.inr (Sum.inr (Sum.inl j)) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈ block
        · exact Or.inr (fun d' hd' => Or.inr (Or.inl ⟨hex, hd'⟩))
        · exact Or.inl (hYzero hex)
      · by_cases hex : ∃ j, (Sum.inr (Sum.inr (Sum.inr j)) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) ∈ block
        · exact Or.inr (fun d' hd' => Or.inr (Or.inr ⟨hex, hd'⟩))
        · exact Or.inl (hZzero hex)

/-- The Lemma A.2 family-preservation law in composable form. -/
theorem FinePartition.SevenBlockData.supportTransport_fullA2DisplayedCoordinateEquiv
    (S : FinePartition.SevenBlockData A hPairDis) :
    Basis26.SupportTransport (S.fullA2DisplayedCoordinateEquiv A hnormal hUsup)
      (S.a2FullBlockTransport A) :=
  fun x block hx =>
    S.fullA2DisplayedCoordinateEquiv_support_subset A hnormal hUsup x block hx

/-! ### Lemma A.3: the matched `p`/`q` core bases -/

/-- The Lemma A.3 core change of basis is block diagonal on `v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))`: the
`v`, `u` and `w` families are untouched, and the `p` and `q` families are read in their own
matched bases. -/
theorem FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_eq_sumCongr
    (H : Basis26.FinePartition A hPairDis) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H =
      Basis26.sumCongrFinsuppEquiv (LinearEquiv.refl F2 _)
        (Basis26.sumCongrFinsuppEquiv
          (Basis26.sumCongrFinsuppEquiv
            (H.pBasis.repr.trans (Finsupp.domLCongr H.partition))
            (LinearEquiv.refl F2 _))
          (Basis26.sumCongrFinsuppEquiv
            (H.qBasis.repr.trans (Finsupp.domLCongr H.partition))
            (LinearEquiv.refl F2 _))) := by
  unfold FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
    Basis26.sumCongrFinsuppEquiv
  rfl

/-- The block transported through the Lemma A.3 core change of basis. -/
def FinePartition.MatchedCoreCoordinates.coreBasesBlockTransport
    (H : Basis26.FinePartition A hPairDis)
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A)) :
    Set (FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H) :=
  Basis26.sumCongrBlockTransport id
    (Basis26.sumCongrBlockTransport
      (Basis26.sumCongrBlockTransport
        (Basis26.fullFamilyBlockTransport
          (δ := FinePartition.MatchedCoreCoordinates.FineMatchedIndex H)) id)
      (Basis26.sumCongrBlockTransport
        (Basis26.fullFamilyBlockTransport
          (δ := FinePartition.MatchedCoreCoordinates.FineMatchedIndex H)) id))
    block

/-- The Lemma A.3 family-preservation law: the matched core change of basis maps a vector
supported on a block to one supported on `coreBasesBlockTransport` of that block. -/
theorem
    FinePartition.MatchedCoreCoordinates.supportTransport_fineMatchedCoreCoordinateEquiv
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport
      (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H)
      (FinePartition.MatchedCoreCoordinates.coreBasesBlockTransport A H) := by
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_eq_sumCongr]
  exact Basis26.supportTransport_sumCongrFinsuppEquiv _ _
    Basis26.supportTransport_refl
    (Basis26.supportTransport_sumCongrFinsuppEquiv _ _
      (Basis26.supportTransport_sumCongrFinsuppEquiv _ _
        (Basis26.supportTransport_fullFamily _) Basis26.supportTransport_refl)
      (Basis26.supportTransport_sumCongrFinsuppEquiv _ _
        (Basis26.supportTransport_fullFamily _) Basis26.supportTransport_refl))

/-! ### The four-factor first-three quotient composite -/

/-- The combined Lemma A.2 / Lemma A.3 coordinate change is the Lemma A.2 change followed by the
block-diagonal Lemma A.3 change on the core summand. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_eq
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H =
      (S.fullA2DisplayedCoordinateEquiv A hnormal hUsup).trans
        (Basis26.sumCongrFinsuppEquiv
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H)
          (LinearEquiv.refl F2 _)) := rfl

/-- The block transported through the combined Lemma A.2 / Lemma A.3 coordinate change. -/
def FinePartition.SevenBlockData.a2FineMatchedBlockTransport
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    Set (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H) :=
  Basis26.sumCongrBlockTransport
    (FinePartition.MatchedCoreCoordinates.coreBasesBlockTransport A H) id
    (S.a2FullBlockTransport A block)

/-- The combined Lemma A.2 / Lemma A.3 coordinate change satisfies the support-transport law
for `a2FineMatchedBlockTransport`. -/
theorem FinePartition.SevenBlockData.supportTransport_fullA2FineMatchedCoordinateEquiv
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport (S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H)
      (S.a2FineMatchedBlockTransport A H) := by
  rw [S.fullA2FineMatchedCoordinateEquiv_eq A hnormal hUsup H]
  exact (S.supportTransport_fullA2DisplayedCoordinateEquiv A hnormal hUsup).trans
    (Basis26.supportTransport_sumCongrFinsuppEquiv _ _
      (FinePartition.MatchedCoreCoordinates.supportTransport_fineMatchedCoreCoordinateEquiv
        A H)
      Basis26.supportTransport_refl)

/-- The block transported through the complete first-three quotient coordinate
change (Step 1, Lemmas A.2 and A.3, Steps 2 and 3). -/
def FinePartition.SevenBlockData.basis26QuotientBlockTransport
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (block :
      Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) :
    Set (S.fullA7CoefficientIndex H) :=
  S.a7BlockTransport H
    (S.a2FineMatchedBlockTransport A H
      (FinePartition.Step1.step1ZBlockTransport (U := U) A
        (FinePartition.Step1.step1YBlockTransport (U := U) A
          (FinePartition.Step1.step1PBlockTransport (U := U) A block))))

/-- The family-preservation law for the first-three quotient coordinate change
`fullBasis26CoordinateEquiv` (the Step-1 `p`-, `Y`- and `Z`-pivot shears, then the Step-3 `A₁₁`
map (the identity), the Lemma A.2 change, the Lemma A.3 core bases and the Step-2 `A₇` change): a
vector supported on a block is mapped to one supported on `basis26QuotientBlockTransport` of that
block. -/
theorem FinePartition.SevenBlockData.supportTransport_fullBasis26CoordinateEquiv
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport (S.fullBasis26CoordinateEquiv A hnormal hUsup H)
      (S.basis26QuotientBlockTransport A H) := by
  intro x block hx
  refine S.a7MatchedCoordinateEquiv_support_subset H _ _ ?_
  refine S.supportTransport_fullA2FineMatchedCoordinateEquiv A hnormal hUsup H _ _ ?_
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_support_subset
  refine FinePartition.Step1.supportTransport_step1ZAmbientShear A S H _ _ ?_
  refine FinePartition.Step1.supportTransport_step1YAmbientShear A S H _ _ ?_
  exact FinePartition.Step1.supportTransport_step1AmbientShear A H x block hx

/-! ### The complete five-factor original-ambient composite -/

/-- The block transported through the complete basis-(26) coordinate change
`Φ = fullBasis26SimultaneousOriginalCoordinateEquiv`. -/
def FinePartition.SevenBlockData.basis26SimultaneousBlockTransport
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (block :
      Set (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :
    Set (((S.fullA7SimultaneousCoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) :=
  twoKernelBlockTransport (S.qDelta0BlockTransport H)
    (twoKernelBlockTransport (S.basis26QuotientBlockTransport A H) block)

/--
The family-preservation law for `Φ` (§5.5, Lemma A.3, and the Step-2 change of `p_{Δ₀}` repeated
on `q_{Δ₀}`).

`FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv` maps a
form-(18) coefficient vector supported on an arbitrary block to a vector supported on the
transported block `basis26SimultaneousBlockTransport`. The factors:

1. the Step-1 `p`-, `Y`- and `Z`-pivot shears: a block containing a core-`p`, `Y` or `Z`
   coordinate is enlarged by the whole pure-left, core-`P` or core-`Q` family (§5.5 Step 1);
2. `fineA11AmbientShear`: the identity (§5.5 Step 3);
3. `fullA2DisplayedCoordinateEquiv`: the `a`/`y`/`z` families separately (Lemma A.2);
4. `fineMatchedCoreCoordinateEquiv`: block diagonal on `v,(p,u),(q,w)` (Lemma A.3);
5. `a7MatchedCoordinateEquiv`: block diagonal on `z_{Ψ₇}`/`p_{Δ₀}` (§5.5 Step 2);
6. `fullA7SimultaneousOriginalRefinementEquiv`: acts inside the `q_{Δ₀}` family only.

Both kernel blocks (`g`, the `r` rows) are fixed throughout.
-/
theorem
    FinePartition.SevenBlockData.supportTransport_fullBasis26SimultaneousOriginalCoordinateEquiv
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.SupportTransport
      (S.fullBasis26SimultaneousOriginalCoordinateEquiv A hnormal hUsup H)
      (S.basis26SimultaneousBlockTransport A H) := by
  intro x block hx
  refine S.fullA7SimultaneousOriginalRefinementEquiv_support_subset H _ _ ?_
  exact extendFinsuppLinearEquivByTwoKernelBlocks_support_subset _ _
    (S.supportTransport_fullBasis26CoordinateEquiv A hnormal hUsup H) x block hx

end Concrete

end Grassmann.Pseudorandom
