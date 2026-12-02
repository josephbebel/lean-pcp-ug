import Grassmann.Pseudorandom.Theorem215.FourierBounds.Lemma43ZoomLevelTable

/-!
# Source-frequency expansion of a common-ambient pair-square mass

For Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), this file expands a common-ambient pair-square mass as a sum over
quadruples of source frequencies `(T₁, T₂, T₃, T₄)` of products of zoom-table Fourier
coefficients, restricted to quadruples whose transported frequencies sum to zero. For the
normal-form maps `termOneCreprFin` (the coefficient maps of `M₁, …, M₄` in the ambient
coordinates indexed by the variables of the §5.2 form (18)) it splits that constraint for the
Term₁ pair `(0,2)` of (30) (zero-based indices, so `(0,2)` is `(M₁, M₃)`) into a static and a
live half, and reads the live half through the coefficient maps of `M₁` and `M₃`. The live
coordinates are the variables `K_s` of the §7 split `(J_s, K_s)` of the inputs of (26), with the
`σ(·)` terms cleared; the static ones are the rest.
It ends with counting lemmas comparing an existential `0/1` indicator with the sum of its witness
indicators.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
Source-frequency expansion of a common-ambient pair-square mass, with the ambient coordinates
relabeled by `e : Fin d ≃ Fin d'`. By orthogonality of tuple characters the average over the
ambient space becomes the indicator that
`M_s T₁ + M_t T₂ + M_s T₃ + M_t T₄ = 0` at every ambient coordinate, where `M_s` is the dual
frequency action of the `s`-th coefficient map.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainEquivAction_sourceFourFreqIndicator
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (e : Fin d ≃ Fin d') (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if ∀ i : Fin d',
                dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T1
                    (e.symm i) +
                  dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T2
                      (e.symm i) +
                    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T3
                        (e.symm i) +
                      dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T4
                        (e.symm i) =
                  0
              then 1 else 0) := by
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainEquivAction_sourceFourFreq
    B hB F idx C e s t]
  apply Finset.sum_congr rfl
  intro T4 _
  apply Finset.sum_congr rfl
  intro T3 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T1 _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
  simp

open Boolean
/-- Source-frequency quadruples `((T₁, T₂), (T₃, T₄))`. -/
abbrev MainTheorem.FourierBounds.SourceFourFreq (idx : ℕ) (V : Type v) :=
  ((Fin idx → V) × (Fin idx → V)) × ((Fin idx → V) × (Fin idx → V))

/-- The product `∏ᵢ (zoom table)^(Tᵢ)` of the four zoom-table Fourier coefficients. -/
def MainTheorem.FourierBounds.sourceFourFreqCoeff
    {l : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    (q : MainTheorem.FourierBounds.SourceFourFreq j.1 V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F j) q.1.1 *
      fourierCoeff B (theorem213ZoomLevelTable F j) q.1.2 *
        fourierCoeff B (theorem213ZoomLevelTable F j) q.2.1 *
        fourierCoeff B (theorem213ZoomLevelTable F j) q.2.2

open Boolean
/--
Two transported `termOneCreprFin` dual frequencies are equal if and only if they agree at every
coordinate of the static/live split, read through the maps `reprCoeffMapFun`.
-/
theorem dualFrequencyAction_termOneCreprFin_eq_iff_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s t : Fin 4) (T U : Fin idx.1 → V) :
    dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T =
      dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) t) U ↔
      ∀ x : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
          data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1,
        dualFrequencyAction
            (data.reprCoeffMapFun s :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm x) =
          dualFrequencyAction
            (data.reprCoeffMapFun t :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            U (data.blockSplitEquiv.symm x) := by
  constructor
  · intro h x
    have hx := congrFun h ((termOneReprSplit data).symm x)
    simpa [MainTheorem.Boundary.commonAmbientCoeffMap,
      termOneCreprFin_dualFrequencyAction_split_row] using hx
  · intro h
    funext j
    have hj := h ((termOneReprSplit data) j)
    calc
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T j =
        dualFrequencyAction
          (data.reprCoeffMapFun s :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          T (data.blockSplitEquiv.symm ((termOneReprSplit data) j)) := by
          simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
            (termOneCreprFin_dualFrequencyAction_split_row data s T
              ((termOneReprSplit data) j))
      _ =
        dualFrequencyAction
          (data.reprCoeffMapFun t :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          U (data.blockSplitEquiv.symm ((termOneReprSplit data) j)) := hj
      _ =
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) t) U j := by
          symm
          simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
            (termOneCreprFin_dualFrequencyAction_split_row data t U
              ((termOneReprSplit data) j))

open Boolean
/--
The Term 1 pair constraint for a source quadruple `q = ((T₁, T₂), (T₃, T₄))` in split
coordinates: the transported pair equation `M_s (T₁ + T₃) = M_t (T₂ + T₄)`, with `M_s` read
through `reprCoeffMapFun s`, holds at every coordinate of the static/live split of the ambient
index set.
-/
def MainTheorem.FourierBounds.sourceFourFreqSplitPairEq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (s t : Fin 4)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) : Prop :=
  ∀ x : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1,
    dualFrequencyAction
        (data.reprCoeffMapFun s :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm x) =
      dualFrequencyAction
        (data.reprCoeffMapFun t :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm x)

noncomputable instance MainTheorem.FourierBounds.sourceFourFreqSplitPairEqDecidable
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (s t : Fin 4)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    Decidable (MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data s t q) :=
  Classical.dec _

open Boolean
/-- The static-coordinate half of `MainTheorem.FourierBounds.sourceFourFreqSplitPairEq`. -/
def MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (s t : Fin 4)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) : Prop :=
  ∀ x : CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b,
    dualFrequencyAction
        (data.reprCoeffMapFun s :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm (Sum.inl x)) =
      dualFrequencyAction
        (data.reprCoeffMapFun t :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm (Sum.inl x))

noncomputable instance MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStaticDecidable
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (s t : Fin 4)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    Decidable (MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data s t q) :=
  Classical.dec _

open Boolean
/-- The live-coordinate half of `MainTheorem.FourierBounds.sourceFourFreqSplitPairEq`. -/
def MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (s t : Fin 4)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) : Prop :=
  ∀ x : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1,
    dualFrequencyAction
        (data.reprCoeffMapFun s :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm (Sum.inr x)) =
      dualFrequencyAction
        (data.reprCoeffMapFun t :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm (Sum.inr x))

open Boolean
/-- The split pair constraint holds if and only if both its static and its live halves hold. -/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (s t : Fin 4)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data s t q ↔
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data s t q ∧
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data s t q := by
  constructor
  · intro h
    exact ⟨fun x => h (Sum.inl x), fun x => h (Sum.inr x)⟩
  · rintro ⟨hstatic, hlive⟩ (x | x)
    · exact hstatic x
    · exact hlive x

open Boolean
/--
For the Term 1 pair `(0,2)`, the live half of the split pair constraint is equivalent to equality
of the `M₁` and `M₃` live projections, `data.m1LiveCoeffMap` and `data.m3LiveCoeffMap`, of the
paired source frequencies `T₁ + T₃` and `T₂ + T₄`.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_m1_m3LiveCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q ↔
      dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) := by
  constructor
  · intro h
    funext live
    calc
      dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) live =
        dualFrequencyAction
          (data.reprCoeffMapFun 0 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm (Sum.inr live)) := by
          rw [data.dualFrequencyAction_m1LiveCoeffMap_apply]
      _ =
        dualFrequencyAction
          (data.reprCoeffMapFun 2 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm (Sum.inr live)) := h live
      _ = dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) live := by
          rw [data.dualFrequencyAction_m3LiveCoeffMap_apply]
  · intro h live
    have hlive := congrFun h live
    calc
      dualFrequencyAction
          (data.reprCoeffMapFun 0 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm (Sum.inr live)) =
        dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) live := by
          rw [data.dualFrequencyAction_m1LiveCoeffMap_apply]
      _ =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) live := hlive
      _ =
        dualFrequencyAction
          (data.reprCoeffMapFun 2 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm (Sum.inr live)) := by
          rw [data.dualFrequencyAction_m3LiveCoeffMap_apply]

open Boolean
/--
If the live half of the Term 1 pair constraint holds, then at each of the seven `K₃` coordinates
(the inputs `a_{Σ₁}, …, a_{Σ₄}, (p+q)_{Δ₀'}, (p+q)_{Δ₀''}, (p+q)_{Δ₁}` of `λ₃`, a `(p+q)` block
read at its `p` copy) the `M₁` live projection of `T₁ + T₃` equals the `K₃` source projection
`data.m3K3SourceMap` of `T₂ + T₄`.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_m1_eq_m3K3SourceMap_K3TargetP
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V)
    (h : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q)
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m1LiveCoeffMap (fun r => q.1.1 r + q.2.1 r)
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      dualFrequencyAction data.m3K3SourceMap (fun r => q.1.2 r + q.2.2 r) k := by
  have hmap :=
    (MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_m1_m3LiveCoeffMap data q).mp h
  have htarget := congrFun hmap
    (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6) k)
  rwa [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP] at htarget

open Boolean
/--
If the `M₃` live projection of a source frequency is zero, then its `K₃` source projection
`data.m3K3SourceMap` is zero.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_eq_zero_of_m3LiveCoeffMap_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (T : Fin idx.1 → V)
    (hzero : dualFrequencyAction data.m3LiveCoeffMap T = fun _ => 0) :
    dualFrequencyAction data.m3K3SourceMap T = fun _ => 0 := by
  funext k
  have htarget := congrFun hzero
    (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6) k)
  rwa [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP] at htarget

open Boolean
/--
Diagonal form of `m3K3SourceMap_eq_zero_of_m3LiveCoeffMap_eq_zero`: if the `M₃` live projection
of `T₂ + T₄` vanishes, then the `K₃` source projections of `T₂` and `T₄` are equal.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_eq_of_m3LiveCoeffMap_pair_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (T2 T4 : Fin idx.1 → V)
    (hzero :
      dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) =
        fun _ => 0) :
    dualFrequencyAction data.m3K3SourceMap T2 =
      dualFrequencyAction data.m3K3SourceMap T4 := by
  have hk3zero :=
    MainTheorem.FourierBounds.m3K3SourceMap_eq_zero_of_m3LiveCoeffMap_eq_zero data
      (fun k => T2 k + T4 k) hzero
  exact
    (dualFrequencyAction_add_eq_zero_iff_eq_of_f2 data.m3K3SourceMap T2 T4).mp
      hk3zero

/--
The indicator of `∃ a b, P a b` is at most the sum over `a, b` of the indicators of `P a b`.
-/
theorem indicator_exists_pair_le_sum_indicator
    {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop)
    [Decidable (∃ a : α, ∃ b : β, P a b)]
    [∀ a b, Decidable (P a b)] :
    (if ∃ a : α, ∃ b : β, P a b then (1 : ℝ) else 0) ≤
      ∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∃ a : α, ∃ b : β, P a b
  · rcases h with ⟨a0, b0, hP⟩
    rw [ite_eq_left ⟨a0, b0, hP⟩]
    have hinner_nonneg :
        0 ≤ (Finset.univ.erase b0).sum
            (fun b => if P a0 b then (1 : ℝ) else 0) := by
      apply Finset.sum_nonneg
      intro b _
      by_cases hb : P a0 b <;> simp [hb]
    have hinner :
        (1 : ℝ) ≤ ∑ b : β, if P a0 b then (1 : ℝ) else 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b0)]
      rw [ite_eq_left hP]
      linarith
    have houter_nonneg :
        0 ≤ (Finset.univ.erase a0).sum
            (fun a => ∑ b : β, if P a b then (1 : ℝ) else 0) := by
      apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro b _
      by_cases hb : P a b <;> simp [hb]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a0)]
    linarith
  · rw [ite_eq_right h]
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    by_cases hb : P a b <;> simp [hb]

/--
If a predicate `P` on `α × β` has at most one witness, the sum over `a, b` of the indicators of
`P a b` is at most one.
-/
theorem sum_pair_indicator_le_one_of_unique
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    (huniq : ∀ a b a' b', P a b → P a' b' → a = a' ∧ b = b') :
    (∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hex : ∃ a : α, ∃ b : β, P a b
  · rcases hex with ⟨a0, b0, hP0⟩
    have hsum :
        (∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single b0]
        · simp [hP0]
        · intro b _ hbne
          have hnot : ¬ P a0 b := by
            intro hP
            exact hbne ((huniq a0 b a0 b0 hP hP0).2)
          simp [hnot]
        · intro hbnot
          simp at hbnot
      · intro a _ hane
        apply Finset.sum_eq_zero
        intro b _
        have hnot : ¬ P a b := by
          intro hP
          exact hane ((huniq a b a0 b0 hP hP0).1)
        simp [hnot]
      · intro hanot
        simp at hanot
    rw [hsum]
  · have hsum :
        (∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      have hnot : ¬ P a b := by
        intro hP
        exact hex ⟨a, b, hP⟩
      simp [hnot]
    rw [hsum]
    norm_num

/--
If `P` has at most one witness, the sum over `a, b` of the indicators of `P a b` equals the
indicator of `∃ a b, P a b`; this is the equality case of `indicator_exists_pair_le_sum_indicator`.
-/
theorem sum_pair_indicator_eq_exists_indicator_of_unique
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : α → β → Prop)
    [Decidable (∃ a : α, ∃ b : β, P a b)]
    [∀ a b, Decidable (P a b)]
    (huniq : ∀ a b a' b', P a b → P a' b' → a = a' ∧ b = b') :
    (∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) =
      if ∃ a : α, ∃ b : β, P a b then (1 : ℝ) else 0 := by
  classical
  apply le_antisymm
  · by_cases hex : ∃ a : α, ∃ b : β, P a b
    · rw [ite_eq_left hex]
      exact sum_pair_indicator_le_one_of_unique P huniq
    · have hsum :
          (∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro b _
        have hnot : ¬ P a b := by
          intro hP
          exact hex ⟨a, b, hP⟩
        simp [hnot]
      rw [ite_eq_right hex, hsum]
  · exact indicator_exists_pair_le_sum_indicator P


end Grassmann.Pseudorandom
