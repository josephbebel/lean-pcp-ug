import Grassmann.Pseudorandom.Theorem215.TermOne.K3OverlapVanishing

/-!
# K₃ source-frequency slice and the Term₁ M₁ coefficient

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs
`λ₁` on `M₁` with `λ₃` on `M₃`. `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` is the set of §7 live variables of
`M₃`, its seven blocks carrying the frequency blocks `(W, Y, Z, B, S, D, X)` of (29); the Term₁
role blocks are `shared = (W, Y, D)` and `left = (Q, N, P, T)`, and `(Z, B)` is the residual
block. The file defines the forced-support K₃ source-frequency
slice `TermOneK3RoleSource` of the third factor and splits it into the common `(W,Y,D)` and
residual `(Z,B)` frequencies. It characterizes which live frequencies are realized by the Term₁
third-factor live frequency on the `K₃TargetP` slice and on the matched `K₃TargetP/Q` slices
(the `P`- and `Q`-copy targets of the `(p+q)` coordinates), defines the M₁ coefficient
`termOneM1Coeff` and computes it in repr coordinates, and proves the rank bound
`termOneRankBlocks_le_dataRank` for the blocks of Lemma 3.20.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/-- The K₃ source-frequency slice of the third factor in Lemma 7.2: the `S0` and `X1` coordinates
are forced to zero, and the five remaining blocks are `(W,Y,D,Z,B)`. -/
abbrev TermOneK3RoleSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A) :=
  {source :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 → V //
    (∀ i : Fin data.HN.carriers.psi7a,
      source (Sum.inr (Sum.inl (Sum.inl i))) = 0) ∧
    (∀ i : Fin data.HN.carriers.delta1,
      source (Sum.inr (Sum.inr i)) = 0)}

/-- The equivalence between the forced-support K₃ source slice and pairs consisting of the
common `(W,Y,D)` frequency and the residual `(Z,B)` frequency. -/
def termOneK3RoleSourceEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    (Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) ≃
      TermOneK3RoleSource (V := V) data where
  toFun roles :=
    ⟨termOneK3SourceOfRoles data roles.1 left roles.2,
      ⟨termOneK3SourceOfRoles_PQ0 data roles.1 left roles.2,
        termOneK3SourceOfRoles_PQ1 data roles.1 left roles.2⟩⟩
  invFun source :=
    (⟨fun i => source.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))),
       fun i => source.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))),
       fun i => source.1 (Sum.inr (Sum.inl (Sum.inr i)))⟩,
      ⟨fun i => source.1 (Sum.inl (Sum.inl (Sum.inr i))),
       fun i => source.1 (Sum.inl (Sum.inr i))⟩)
  left_inv roles := by
    rcases roles with ⟨⟨W, Y, D⟩, ⟨Z, B⟩⟩
    rfl
  right_inv source := by
    apply Subtype.ext
    funext k
    rcases k with (((i | i) | i) | i) | ((i | i) | i)
    · rfl
    · rfl
    · rfl
    · rfl
    · simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
        Eq29.ClearedFrequency.ofForcedProduct,
        Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
        (source.2.1 i).symm
    · rfl
    · simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
        Eq29.ClearedFrequency.ofForcedProduct,
        Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
        (source.2.2 i).symm

/-- Sum form of `termOneK3RoleSourceEquiv`: a sum over the K₃ source slice equals the double sum
over the common `(W,Y,D)` frequency and the residual `(Z,B)` frequency. -/
theorem sum_termOneK3RoleSource_eq_sum_shared_freq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (G : TermOneK3RoleSource (V := V) data → ℝ) :
    (∑ source : TermOneK3RoleSource (V := V) data, G source) =
      ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ freq :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4,
          G ((termOneK3RoleSourceEquiv data left) (shared, freq)) := by
  calc
    _ = ∑ roles :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4,
        G ((termOneK3RoleSourceEquiv data left) roles) :=
      (Equiv.sum_comp (termOneK3RoleSourceEquiv data left) G).symm
    _ = _ := by rw [Fintype.sum_prod_type]

/-- Average form of `sum_termOneK3RoleSource_eq_sum_shared_freq`: the average over the K₃ source
slice is the iterated average over the common `(W,Y,D)` and the residual `(Z,B)` frequency. -/
theorem avg_termOneK3RoleSource_eq_avg_shared_freq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (G : TermOneK3RoleSource (V := V) data → ℝ) :
    Probability.avg G =
      Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          Probability.avg
            (fun freq :
                Eq29.ClearedFrequency.TermOneFreq V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4 =>
              G ((termOneK3RoleSourceEquiv data left) (shared, freq)))) := by
  calc
    Probability.avg G =
        Probability.avg (fun roles => G ((termOneK3RoleSourceEquiv data left) roles)) :=
      (avg_comp_equiv (termOneK3RoleSourceEquiv data left) G).symm
    _ = _ := Probability.avg_prod_eq_avg_avg
      (fun shared freq => G ((termOneK3RoleSourceEquiv data left) (shared, freq)))

/--
Range of the Term₁ third-factor live frequency on the `P`-copy coordinates: a clean live frequency
agrees on the seven `K₃TargetP` slots with some role-derived `T3` frequency if and only if its
forced `S0` and `X1` target slots are zero. This is the live-coordinate form of
`termOneK3SourceOfRoles_mem_range_iff_forced_zero`.
-/
theorem termOneThirdLiveFreqOfRoles_K3TargetP_exists_iff_forced_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (live :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V) :
    (∃ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∃ freq :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
        ∀ k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1,
          termOneThirdLiveFreqOfRoles data shared left freq
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) =
            live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k)) ↔
      (∀ i : Fin data.HN.carriers.psi7a,
          live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6)
                (Sum.inr (Sum.inl (Sum.inl i)))) = 0) ∧
        (∀ i : Fin data.HN.carriers.delta1,
          live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr i))) = 0) := by
  constructor
  · rintro ⟨shared, freq, htarget⟩
    constructor
    · intro i
      have hi := htarget (Sum.inr (Sum.inl (Sum.inl i)))
      rw [termOneThirdLiveFreqOfRoles_K3TargetP,
        termOneK3SourceOfRoles_PQ0] at hi
      exact hi.symm
    · intro i
      have hi := htarget (Sum.inr (Sum.inr i))
      rw [termOneThirdLiveFreqOfRoles_K3TargetP,
        termOneK3SourceOfRoles_PQ1] at hi
      exact hi.symm
  · rintro ⟨hS0, hX1⟩
    let source :
        Eq29.ClearedK3Index data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 → V :=
      fun k =>
        live
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k)
    obtain ⟨shared, freq, hsource⟩ :=
      termOneK3SourceOfRoles_exists_of_forced_zero data left source hS0 hX1
    refine ⟨shared, freq, ?_⟩
    intro k
    rw [termOneThirdLiveFreqOfRoles_K3TargetP, hsource]

/--
Matched-copy range of the Term₁ third-factor live frequency: a clean live assignment agrees with
one role-derived `T3` on both the `K₃TargetP` and `K₃TargetQ` slices if and only if the two slices
agree and the forced `S0`/`X1` slots vanish. This expresses the `(p+q)` copy matching of the paper
after the forced-support collapse of equation (29).
-/
theorem termOneThirdLiveFreqOfRoles_K3TargetPQ_exists_iff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (live :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V) :
    (∃ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∃ freq :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
        (∀ k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1,
          termOneThirdLiveFreqOfRoles data shared left freq
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) =
            live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k)) ∧
        (∀ k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1,
          termOneThirdLiveFreqOfRoles data shared left freq
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) =
            live
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k))) ↔
      (∀ k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1,
        live
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) =
          live
            (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) ∧
        (∀ i : Fin data.HN.carriers.psi7a,
          live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6)
                (Sum.inr (Sum.inl (Sum.inl i)))) = 0) ∧
        (∀ i : Fin data.HN.carriers.delta1,
          live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr i))) = 0) := by
  constructor
  · rintro ⟨shared, freq, hP, hQ⟩
    constructor
    · intro k
      calc
        live
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)
            = termOneThirdLiveFreqOfRoles data shared left freq
                (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                  (phi6 := data.HN.carriers.phi6) k) := (hP k).symm
        _ = termOneThirdLiveFreqOfRoles data shared left freq
                (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                  (phi6 := data.HN.carriers.phi6) k) :=
              termOneThirdLiveFreqOfRoles_K3TargetP_eq_K3TargetQ data shared left freq k
        _ = live
                (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                  (phi6 := data.HN.carriers.phi6) k) := hQ k
    · exact
        (termOneThirdLiveFreqOfRoles_K3TargetP_exists_iff_forced_zero
          data left live).mp ⟨shared, freq, hP⟩
  · rintro ⟨hPQ, hS0, hX1⟩
    obtain ⟨shared, freq, hP⟩ :=
      (termOneThirdLiveFreqOfRoles_K3TargetP_exists_iff_forced_zero
        data left live).mpr ⟨hS0, hX1⟩
    refine ⟨shared, freq, hP, ?_⟩
    intro k
    calc
      termOneThirdLiveFreqOfRoles data shared left freq
          (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k)
          = termOneThirdLiveFreqOfRoles data shared left freq
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) := by
            rw [termOneThirdLiveFreqOfRoles_K3TargetP_eq_K3TargetQ]
      _ = live
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) := hP k
      _ = live
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) := hPQ k

/-- The role-derived Term₁ `T3` live frequency does not read the private left role. -/
theorem termOneThirdLiveFreqOfRoles_left_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneThirdLiveFreqOfRoles data shared left freq =
      termOneThirdLiveFreqOfRoles data shared left' freq := by
  rw [termOneThirdLiveFreqOfRoles_eq_dualFrequencyAction_K3Map,
    termOneThirdLiveFreqOfRoles_eq_dualFrequencyAction_K3Map,
    termOneK3SourceOfRoles_left_irrel data shared left left' freq]

/--
The Term₁ M₁ coefficient: the Fourier coefficient, at the role-derived live frequency
`termOneLiveFreqOfRoles`, of the M₁ factor
`CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 0` as a function of the live
(`CleanKVariableIndex`) block, with the static (`CleanKAmbientStaticIndex`) block set to `0`.

The ambient map is the repr coefficient map `data.reprCoeffFullRowRankMap 0` (through
`termOneCreprFin`); `termOneM1Coeff_eq_reprCleared` computes the coefficient in repr coordinates.
-/
def termOneM1Coeff {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) : ℝ :=
  fourierCoeff B
    (fun live : HVertex
        (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1) V =>
      CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 0
        (fun j => Sum.elim (0 : HVertex _ V) live (termOneReprSplit data j)))
    (termOneLiveFreqOfRoles data shared left freq)

/-! ## Repr-coordinate readout -/

/--
For every row `s`, the `dualFrequencyAction` of the relabelled repr coefficient map
`termOneCreprFin data s` at a `termOneReprSplit`-inverse coordinate equals the
`dualFrequencyAction` of the repr coefficient map `data.reprCoeffMapFun s` at the corresponding
`blockSplitEquiv`-inverse coordinate.
-/
theorem termOneCreprFin_dualFrequencyAction_split_row
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V)
    (x : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction
        ((termOneCreprFin data s :
          FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2))
        T ((termOneReprSplit data).symm x) =
      dualFrequencyAction
        (data.reprCoeffMapFun s :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        T (data.blockSplitEquiv.symm x) := by
  rw [termOneCreprFin, FullRowRankMap.dualFrequencyAction_codomainEquivAction]
  simp only []
  rw [Basis26.NormalForm.coe_reprCoeffFullRowRankMap]
  congr 1
  show (termOneReprAmbientEquiv data).symm ((termOneReprSplit data).symm x) =
    data.blockSplitEquiv.symm x
  simp only [termOneReprSplit, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]

/--
The row-0 case of `termOneCreprFin_dualFrequencyAction_split_row`: the `dualFrequencyAction` of
`termOneCreprFin data 0` at a `termOneReprSplit`-inverse coordinate equals that of
`data.reprCoeffMapFun 0` at the corresponding `blockSplitEquiv`-inverse coordinate.
-/
theorem termOneCreprFin_dualFrequencyAction_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V)
    (x : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction
        ((termOneCreprFin data 0 :
          FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2))
        T ((termOneReprSplit data).symm x) =
      dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        T (data.blockSplitEquiv.symm x) := by
  rw [termOneCreprFin, FullRowRankMap.dualFrequencyAction_codomainEquivAction]
  simp only []
  rw [Basis26.NormalForm.coe_reprCoeffFullRowRankMap]
  congr 1
  show (termOneReprAmbientEquiv data).symm ((termOneReprSplit data).symm x) =
    data.blockSplitEquiv.symm x
  simp only [termOneReprSplit, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]

/--
The Term₁ M₁ coefficient in repr coordinates: it equals the sum over `T` of `λ̂(T)` times the
static character at `0`, restricted to those `T` whose live repr coordinates under
`data.reprCoeffMapFun 0` equal `termOneLiveFreqOfRoles`.

The proof applies `m1_commonAmbientFactor_fixedStatic_cleared` with the static block set to `0`,
then `termOneCreprFin_dualFrequencyAction_split`.
-/
theorem termOneM1Coeff_eq_reprCleared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneM1Coeff data B F shared left freq =
      ∑ T : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T *
          (if (fun live => dualFrequencyAction
                (data.reprCoeffMapFun 0 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T
                (data.blockSplitEquiv.symm (Sum.inr live))) =
                termOneLiveFreqOfRoles data shared left freq
            then
              hCharacter B
                (fun s => dualFrequencyAction
                  (data.reprCoeffMapFun 0 :
                    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T
                  (data.blockSplitEquiv.symm (Sum.inl s)))
                (0 : HVertex _ V)
            else 0) := by
  refine (m1_commonAmbientFactor_fixedStatic_cleared B hB F idx
      (termOneCreprFin data) (termOneReprSplit data) (0 : HVertex _ V)
      (termOneLiveFreqOfRoles data shared left freq)).trans ?_
  simp only [termOneCreprFin_dualFrequencyAction_split]

/-! ## Rank bound for the Term₁ role blocks -/


/--
The Term₁ role blocks of Lemma 3.20,
```
t = r13 + deltaTail + omega1 + omega2 + v + gammaBar
p = sigma1 + sigma2 + d0Right
q = psi7a + delta1 + phi5 + phi6
```
with the §5.5 block sizes of `data.HN.carriers`, satisfy `t + (p + q) ≤ idx.1`. The proof applies
`termOneRankBlocks_le_firstInputRows`, using `r13 = n2 ≤ rRows`, the identity
`data.HN.carriers.hpsi` (`psi7a = d0Left`) and the first-row count `data.hfirst`
(`firstInputRows … = idx.1`). -/
theorem termOneRankBlocks_le_dataRank {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
      ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6)) ≤ idx.1 := by
  have hr13 : data.HN.carriers.r13 ≤ data.HN.carriers.rRows := by
    have hrows : data.HN.carriers.rRows =
        data.HN.carriers.n0 + data.HN.carriers.n1 + data.HN.carriers.n2 +
          data.HN.carriers.n3 := rfl
    rw [data.HN.carriers.r13_eq_n2, hrows]; omega
  have hbound := termOneRankBlocks_le_firstInputRows
    data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.r13 data.HN.carriers.v
    data.HN.carriers.d0Left data.HN.carriers.d0Right data.HN.carriers.delta1
    data.HN.carriers.deltaTail data.HN.carriers.omega1 data.HN.carriers.omega2
    data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a hr13 data.HN.carriers.hpsi
  rw [data.hfirst] at hbound
  exact hbound

end Grassmann.Pseudorandom
