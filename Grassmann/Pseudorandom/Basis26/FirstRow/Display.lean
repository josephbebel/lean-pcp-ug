import Grassmann.Pseudorandom.Basis26.NormalForm

/-!
# The first coefficient map of the basis-(26) normal form

The first row `M₁` of the basis-(26) normal form (Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion*, ECCC TR18-006, §5.5 and Section 7) and its
coefficient maps. In §7 the inputs of `M₁` in (26) are split as `(J₁, K₁)`, where
`K₁ = (p_{Δ₀∪Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆})` are the variables on which
`λ₁ = f_{=i}(J₁, ·)` is Fourier-expanded; the *live* coordinates are the variables of all the
`K_s` (after the `σ(·)` shifts are cleared, `CleanKVariableIndex`), the *static* ones the rest.
The file contains the adapted-row construction `exists_adaptedFirstRow_display`,
full-row-rank sub-maps of the first coefficient map, the coefficient maps
`reprCoeffMap`/`reprCoeffMapFun` read through `form18Basis.repr`, the live `M₁` coefficient map
`m1LiveCoeffMap`, the `K₁` source read-off `m1K1SourceMap`, and the equation-(26) row selector
`m1FirstRowK1SourceRow`, which says which input row each `K₁` column of `M₁` reads.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- If a readout `c` is dual to the rows `T0` along `ρ` (`c (T0 j) k = 1` exactly when
`j = ρ k`), then `c` reads the combination `∑ⱼ x j • T0 j` back as `x (ρ k)`. -/
theorem selectedReadout_frequencyCombination {i d : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (T0 : Fin i → (Fin d → F2))
    (c : (Fin d → F2) →ₗ[F2] (κ → F2)) (ρ : κ → Fin i)
    (hvanish : ∀ (j : Fin i) (k : κ),
      c (T0 j) k = if j = ρ k then 1 else 0)
    (x : Fin i → F2) (k : κ) :
    c (frequencyCombination T0 x) k = x (ρ k) := by
  classical
  rw [frequencyCombination, Fintype.linearCombination_apply, map_sum,
    Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, hvanish, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (ρ k) (fun j => x j)]
  simp

/--
Adapted first row: given a linearly independent family `P` in `W` with a dual readout `c`
(`c (P k) = Pi.single k 1`) and an injective row selector `ρ`, there is a full-row-rank map `C0`
with row space `W` whose row `ρ k` is `P k` and such that `c (C0 x) k = x (ρ k)`. The rows `P k`
need not be form-(18) basis vectors; this is used for the pure-left `u_{Γ̄}` rows, which are the
final pure-left vectors after the A₁₁ split of §5.5 Step 3.
-/
theorem exists_adaptedFirstRow_display {i d : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (W : Submodule F2 (Fin d → F2))
    (P : κ → (Fin d → F2)) (hPli : LinearIndependent F2 P)
    (hPmem : ∀ k, P k ∈ W)
    (c : (Fin d → F2) →ₗ[F2] (κ → F2))
    (hc : ∀ k, c (P k) = Pi.single k 1)
    (ρ : κ → Fin i) (hρ : Function.Injective ρ)
    (hfr : Module.finrank F2 W = i) :
    ∃ C0 : FullRowRankMap (Fin i) (Fin d),
      C0.rowSpace = W ∧
        (∀ (x : Fin i → F2) (k : κ),
          c ((C0 : (Fin i → F2) →ₗ[F2] (Fin d → F2)) x) k = x (ρ k)) ∧
        ∀ k, ((C0 : (Fin i → F2) →ₗ[F2] (Fin d → F2)) (Pi.single (ρ k) 1)) =
          P k := by
  classical
  -- Reindex `ρ` up to `Fin (finrank W)` via `finCongr`.
  let e : Fin i ≃ Fin (Module.finrank F2 W) := finCongr hfr.symm
  have hρW : Function.Injective (fun k => e (ρ k)) := e.injective.comp hρ
  obtain ⟨T0, hT0li, hT0span, hselected, hvanish⟩ :=
    exists_full_rows_extending_independent_subfamily_vanishing
      (fun k => e (ρ k)) hρW P hPli hPmem c hc
  -- Reindex the rows back down to `Fin i`.
  let T0' : Fin i → (Fin d → F2) := fun j => T0 (e j)
  have hT0'li : LinearIndependent F2 T0' := hT0li.comp e e.injective
  refine ⟨FullRowRankMap.ofRows T0' hT0'li, ?_, ?_, ?_⟩
  · rw [FullRowRankMap.rowSpace_ofRows]
    have hrange : Set.range T0' = Set.range T0 := by
      ext y; constructor
      · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
      · rintro ⟨j0, rfl⟩; exact ⟨e.symm j0, by simp [T0']⟩
    rw [hrange]; exact hT0span
  · intro x k
    rw [FullRowRankMap.coe_ofRows]
    refine selectedReadout_frequencyCombination T0' c ρ ?_ x k
    intro j k'
    have hv := hvanish (e j) k'
    rw [hv]
    simp only [Equiv.apply_eq_iff_eq]
  · intro k
    rw [FullRowRankMap.coe_ofRows]
    unfold frequencyCombination
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single (ρ k)]
    · simp only [Pi.single_eq_same, one_smul]
      unfold T0'
      exact hselected k
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      simp
    · simp

/--
Selected rows of the first coefficient map have full row rank.

For any injective selector `ρ : κ → Fin i`, the rows `data.HN.coeffMap 0 (Pi.single (ρ k) 1)` of
the first coefficient map form a full-row-rank map `Bstat` with values in the ambient
coordinate space, and its row space is contained in the row space of
`FullRowRankMap.fourRowSpaceFactorMap A 0`. -/
theorem Basis26.NormalForm.m1FirstRowStaticRows_fullRowRank
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : κ → Fin i) (hρ : Function.Injective ρ) :
    ∃ Bstat : FullRowRankMap κ (Fin (FullRowRankMap.fourRowSpaceDim A)),
      (∀ k, (Bstat : (κ → F2) →ₗ[F2] (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
          (Pi.single k 1) = data.HN.coeffMap 0 (Pi.single (ρ k) 1)) ∧
        Bstat.rowSpace ≤ (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  classical
  set T : κ → (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
    fun k => data.HN.coeffMap 0 (Pi.single (ρ k) 1) with hTdef
  have hLIrows :
      LinearIndependent F2 (fun k : κ => (Pi.single (ρ k) (1 : F2) : Fin i → F2)) := by
    have h := (Pi.basisFun F2 (Fin i)).linearIndependent.comp ρ hρ
    have hfun : (⇑(Pi.basisFun F2 (Fin i)) ∘ ρ) =
        fun k : κ => (Pi.single (ρ k) (1 : F2) : Fin i → F2) := by
      funext k; simp [Pi.basisFun_apply]
    rwa [hfun] at h
  have hinj : Function.Injective (data.HN.coeffMap 0) := (data.HN.normalForm.C 0).2
  have hker : LinearMap.ker (data.HN.coeffMap 0) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hLI : LinearIndependent F2 T := hLIrows.map' (data.HN.coeffMap 0) hker
  refine ⟨FullRowRankMap.ofRows T hLI, ?_, ?_⟩
  · intro k
    exact FullRowRankMap.ofRows_apply_single T hLI k
  · rw [FullRowRankMap.rowSpace_ofRows]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    rw [← data.HN.normalForm.rowSpace_eq 0]
    exact ⟨Pi.single (ρ k) 1, rfl⟩

/--
The first `i - R` rows of the first coefficient map have full row rank, where
`R = σ1+σ2+d0R+ψ7a+δ1+φ5+φ6` is the total `K₁` count.

These are the rows that the `K₁` tail selector `termOneFirstRowK1SourceRow` does not read (its
image is the last `R` rows, `termOneFirstRowK1SourceRow_val`). This is
`m1FirstRowStaticRows_fullRowRank` for the injective selector `Fin.castLE`. -/
theorem Basis26.NormalForm.m1FirstRowComplementRows_fullRowRank
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    ∃ Bstat :
        FullRowRankMap
          (Fin
            (i -
              (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                  data.HN.carriers.d0Right +
                data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                  data.HN.carriers.phi5 + data.HN.carriers.phi6)))
          (Fin (FullRowRankMap.fourRowSpaceDim A)),
      (∀ j,
          (Bstat :
              (Fin
                  (i -
                    (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right +
                      data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)) →
                F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
              (Pi.single j 1) =
            data.HN.coeffMap 0 (Pi.single (Fin.castLE (Nat.sub_le i _) j) 1)) ∧
        Bstat.rowSpace ≤ (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace :=
  data.m1FirstRowStaticRows_fullRowRank (Fin.castLE (Nat.sub_le i _))
    (Fin.castLE_injective _)

/-- First-input row count identity: `firstInputRows … = i` at the block counts of the normal
form, from the `M₁` source-row equivalence `data.firstRowEquiv`. The Lemma 3.20 prefix reduction
in the bound on `Term₁` of (30) uses it (`t + p + q ≤ i` via
`termOneRankBlocks_le_firstInputRows`); it includes `phi6`, which neither the second- nor the
third-row equivalence contains. -/
theorem Basis26.NormalForm.hfirst {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    FourWiseGeneral.firstInputRows data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.d0Left data.HN.carriers.d0Right
        data.HN.carriers.delta1 data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.phi5
        data.HN.carriers.phi6 = i := by
  have h := Fintype.card_congr data.firstRowEquiv
  simp only [Fintype.card_fin, card_firstInputRowsIndex] at h
  exact h.symm

/--
Block classification of `namedAmbientEquiv`: its value at a coordinate is
`cleanKAmbientSplitEquivAmbient … (blockSplitEquiv coord)`, the ambient index of that
coordinate's static/live class. This is the field `namedAmbientEquiv_eq` in applied form; a case
split on `blockSplitEquiv coord` together with `ambientFrequency_static` and
`ambientFrequency_live` then evaluates ambient frequencies at `namedAmbientEquiv coord`. -/
theorem Basis26.NormalForm.namedAmbientEquiv_apply {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (coord : data.form18BasisIndex) :
    data.namedAmbientEquiv coord =
      cleanKAmbientSplitEquivAmbient data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.d0Left data.HN.carriers.d0Right
        data.HN.carriers.delta1 data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.psi7b
        data.HN.carriers.hpsi (data.blockSplitEquiv coord) := by
  rw [data.namedAmbientEquiv_eq]; rfl

/--
The coefficient map `HN.coeffMap s` read through the form-(18) change of basis
`form18Basis.repr`, with values in finitely supported functions on the equation-(26)
named-variable index `data.form18BasisIndex`.
-/
noncomputable def Basis26.NormalForm.reprCoeffMap {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4) :
    (Fin i → F2) →ₗ[F2] (data.form18BasisIndex →₀ F2) :=
  data.form18Basis.repr.toLinearMap.comp (data.HN.coeffMap s)

/--
`reprCoeffMap` with values in functions `data.form18BasisIndex → F2` (via
`Finsupp.linearEquivFunOnFinite`), the form in which `dualFrequencyAction` applies. The index is
finite by `NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype`.
-/
noncomputable def Basis26.NormalForm.reprCoeffMapFun {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4) :
    (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2) := by
  letI := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  exact (Finsupp.linearEquivFunOnFinite F2 F2 data.form18BasisIndex).toLinearMap.comp
    (data.reprCoeffMap s)

/--
The reindexed coefficient map: `HN.coeffMap s` read through `form18Basis.repr` and then moved to
the Section 7 ambient index `HN.ambientIndex` along the block-respecting `namedAmbientEquiv`
(not the cardinality-based `ambientIndexEquiv`).

The map is `funCongrLeft namedAmbientEquiv.symm ∘ reprCoeffMapFun s`, so each named
equation-(26) coordinate goes to its `Kⱼ` ambient position.
-/
noncomputable def Basis26.NormalForm.genuineReindexedCoeffMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4) :
    (Fin i → F2) →ₗ[F2] (data.HN.ambientIndex → F2) :=
  ((LinearEquiv.funCongrLeft F2 F2 data.namedAmbientEquiv.symm).toLinearMap).comp
    (data.reprCoeffMapFun s)

/-! ### The live and `K₁` coefficient maps of `M₁`

The live projection `m1LiveCoeffMap` of `reprCoeffMapFun 0` and the `K₁` read-off
`m1K1SourceMap`. The factorization of the live projection through the §7 first-factor map
`eq29ClearedK1Map` is `m1LiveCoeffMap_eq_K1Map_comp` (in
`Grassmann.Pseudorandom.Basis26.FirstRowSupport.Basic`). -/

/-- The dual frequency action of a `funLeft` reindex evaluates by precomposition:
`dualFrequencyAction (funLeft f) S a = S (f a)`. -/
theorem dualFrequencyAction_funLeft_apply {α β : Type*} {V : Type*}
    [Fintype β] [DecidableEq β] [AddCommMonoid V] [Module F2 V]
    (f : α → β) (S : β → V) (a : α) :
    dualFrequencyAction (LinearMap.funLeft F2 F2 f) S a = S (f a) := by
  classical
  simp only [dualFrequencyAction, LinearMap.funLeft_apply]
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, ite_eq_right (Ne.symm hb), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ (f a)) h

/--
The live coefficient map of `M₁`: the projection of `reprCoeffMapFun 0` onto the live
coordinates, reading each form-(18) coordinate at `blockSplitEquiv.symm (Sum.inr live)` for
`live : CleanKVariableIndex`. It is the live part of the form-(18) matrix of `C₀`. -/
noncomputable def Basis26.NormalForm.m1LiveCoeffMap {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun live => data.blockSplitEquiv.symm (Sum.inr live))).comp
    (data.reprCoeffMapFun 0)

/--
The `K₁` source read-off map: the projection of `reprCoeffMapFun 0` onto the seven `K₁` source
blocks (`Y1, Y2, Y5, Y6, P0, P0'', P1`, the `Eq29.ClearedK1Index` coordinates), reading the
form-(18) coordinate at the live coordinate `eq29ClearedK1Target k` for each `K₁` slot `k`.
These are the coordinates on which `eq29ClearedK1Map` is supported. -/
noncomputable def Basis26.NormalForm.m1K1SourceMap {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun k => data.blockSplitEquiv.symm (Sum.inr
      (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
        (sigma4 := data.HN.carriers.sigma4) k)))).comp
    (data.reprCoeffMapFun 0)

/-- The eq. (26) `M₁` row display: there is a row selector `ρ` with
`m1K1SourceMap = funLeft ρ`, such that input row `ρ k` of the first coefficient map is the
form-(18) basis vector at the `K₁` target `eq29ClearedK1Target k`, and
`ρ k = (i − R) + termOneFirstRowK1TailOffset k` with `R = σ1+σ2+d0R+ψ7a+δ1+φ5+φ6`.

So each of the seven `K₁` source columns of `reprCoeffMapFun 0` reads a single input row; this is
the row-side counterpart of the `m1Routing` field and of `m1LiveCoeffMap_eq_K1Map_comp`. It
follows from the field `m1FirstRowK1SourceRowDisplay` of the normal form (established in
`Basis26.exists_normalForm`) by unfolding `m1K1SourceMap` and `reprCoeffMapFun`. -/
theorem Basis26.NormalForm.m1FirstRowK1SourceRowExists
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    ∃ ρ : Eq29.ClearedK1Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1 →
        Fin i,
      data.m1K1SourceMap = LinearMap.funLeft F2 F2 ρ ∧
      (∀ k, data.HN.coeffMap 0 (Pi.single (ρ k) 1) =
        data.form18Basis (data.blockSplitEquiv.symm (Sum.inr
          (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) k)))) ∧
      ∀ k, (ρ k : ℕ) =
        (i - (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right + data.HN.carriers.psi7a +
            data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6)) +
          termOneFirstRowK1TailOffset k := by
  obtain ⟨ρ, hval, hselected, htail⟩ := data.m1FirstRowK1SourceRowDisplay
  refine ⟨ρ, ?_, hselected, htail⟩
  refine LinearMap.ext fun T => funext fun k => ?_
  rw [LinearMap.funLeft_apply]
  simpa [Basis26.NormalForm.m1K1SourceMap,
    Basis26.NormalForm.reprCoeffMapFun,
    Basis26.NormalForm.reprCoeffMap,
    LinearMap.comp_apply, LinearMap.funLeft_apply] using hval T k

/-- The eq. (26) `M₁` first-input row-selector: the ambient source row read by each
`K₁` source column of `reprCoeffMapFun 0`.  Chosen from
`m1FirstRowK1SourceRowExists`. -/
noncomputable def Basis26.NormalForm.m1FirstRowK1SourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → Fin i :=
  data.m1FirstRowK1SourceRowExists.choose

/-- `m1K1SourceMap` is the `funLeft` reindex along the eq. (26) row-selector
`m1FirstRowK1SourceRow` — each `K₁` column is a single source row
(derived from `m1FirstRowK1SourceRowExists`). -/
theorem Basis26.NormalForm.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.m1K1SourceMap =
      LinearMap.funLeft F2 F2 data.m1FirstRowK1SourceRow :=
  data.m1FirstRowK1SourceRowExists.choose_spec.1

/-- The eq. (26) row-selector lands each `K₁` slot on its designated position
`(i − R) + termOneFirstRowK1TailOffset k` in the rank tail used for `Term₁`
(derived from `m1FirstRowK1SourceRowExists`). -/
theorem Basis26.NormalForm.m1FirstRowK1SourceRow_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1) :
    (data.m1FirstRowK1SourceRow k : ℕ) =
      (i - (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right + data.HN.carriers.psi7a +
          data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6)) +
        termOneFirstRowK1TailOffset k :=
  data.m1FirstRowK1SourceRowExists.choose_spec.2.2 k

/-- The selected `K₁` input row of the adapted first matrix is the corresponding form-(18) basis
vector. -/
theorem Basis26.NormalForm.coeffMap_zero_single_m1FirstRowK1SourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1) :
    data.HN.coeffMap 0 (Pi.single (data.m1FirstRowK1SourceRow k) 1) =
      data.form18Basis (data.blockSplitEquiv.symm (Sum.inr
        (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) k))) :=
  data.m1FirstRowK1SourceRowExists.choose_spec.2.1 k

/-- Every selected `K₁` input row has zero coefficient on every static coordinate of the
form-(18) split. -/
theorem Basis26.NormalForm.reprCoeffMapFun_zero_single_m1FirstRowK1SourceRow_static
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1)
    (staticCoord : CleanKAmbientStaticIndex data.HN.carriers.g
      data.HN.carriers.rRows data.HN.carriers.v data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
      data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.psi7b) :
    data.reprCoeffMapFun 0 (Pi.single (data.m1FirstRowK1SourceRow k) 1)
        (data.blockSplitEquiv.symm (Sum.inl staticCoord)) = 0 := by
  classical
  rw [Basis26.NormalForm.reprCoeffMapFun,
    Basis26.NormalForm.reprCoeffMap]
  change data.form18Basis.repr
      (data.HN.coeffMap 0 (Pi.single (data.m1FirstRowK1SourceRow k) 1))
      (data.blockSplitEquiv.symm (Sum.inl staticCoord)) = 0
  rw [data.coeffMap_zero_single_m1FirstRowK1SourceRow k]
  rw [data.form18Basis.repr_self_apply]
  simp

/-- The dual-frequency action of `m1LiveCoeffMap` on a source tuple `T` reads the
dual action of `reprCoeffMapFun 0` at the named live ambient coordinate. -/
theorem Basis26.NormalForm.dualFrequencyAction_m1LiveCoeffMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (live : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    dualFrequencyAction data.m1LiveCoeffMap T live =
      dualFrequencyAction (data.reprCoeffMapFun 0) T
        (data.blockSplitEquiv.symm (Sum.inr live)) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.m1LiveCoeffMap,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]


end

end Grassmann.Pseudorandom
