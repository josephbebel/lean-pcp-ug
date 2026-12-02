import Grassmann.Pseudorandom.Theorem215.TermOne.ClearedIndicatorBridge

/-!
# Signed diagonal fourfold reindex and the static/live coordinate split

Part of the proof of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the bounds on `Term₁` and `Term₂` of
equation (30). The file proves:

* the reindexing of the signed diagonal fourfold sum as the filtered `SourceFourFreq` sum, and
  the signed source-filter Cauchy–Schwarz bound of Lemmas 7.2 and 7.3;
* for `Term₁` (`λ₁` on `M₁` paired with `λ₃` on `M₃`), the §7 split of the coordinates of basis
  (26) into *static* coordinates (`termOneD1StaticIndex`, held fixed) and *live* coordinates
  (`termOneD1LiveIndex`, the `K_s` variables on which the factors are Fourier-expanded), the
  partition of the static coordinates by whether M₁ and M₃ read them, to which Lemma A.5
  applies, and the splitting `termOneD1LiveRoleEquiv` of the live coordinates into the M₁ role
  blocks `shared = (W, Y, D)`, `left = (Q, N, P, T)` of (29) and the remaining coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean

universe v


/--
Reindexing of the signed diagonal fourfold sum as the filtered `SourceFourFreq` sum. This is
the signed counterpart of `sum_abs_diag_sourceFourFreqCoeff_eq_filter`; keeping the signs
preserves the Fourier cancellations used by Parseval in Lemma 7.2.
-/
theorem sum_diag_sourceFourFreqCoeff_eq_filter
    {l d : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (M0 M2 : (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) :
    (∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            if
                dualFrequencyAction M0 (fun k => T1 k + T3 k) =
                  dualFrequencyAction M2 (fun k => T2 k + T4 k) then
              1
            else 0) =
      ∑ q ∈
        (Finset.univ :
          Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
          (fun q =>
            dualFrequencyAction M0 (fun k => q.1.1 k + q.2.1 k) =
              dualFrequencyAction M2 (fun k => q.1.2 k + q.2.2 k)),
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q := by
  classical
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type, MainTheorem.FourierBounds.sourceFourFreqCoeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T4 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T3 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T1 _
  have hM0 :
      dualFrequencyAction M0 (fun k => T2 k + T4 k) =
        dualFrequencyAction M0 (fun k => T4 k + T2 k) := by
    congr 1
    funext k
    rw [add_comm]
  rw [hM0]
  by_cases hdiag :
      dualFrequencyAction M0 (fun k => T4 k + T2 k) =
        dualFrequencyAction M2 (fun k => T3 k + T1 k)
  · simp only [hdiag, ite_true, mul_one]; ring
  · simp [hdiag]

open Boolean
/--
Signed Cauchy–Schwarz bound for the source filter, with the D1 predicate transported through
`termOneCreprFin`.  This is the finite form of the Cauchy-Schwarz step of Lemma 7.2
and Lemma 7.3 as in the paper: the signed source filter is grouped by the common ambient
frequency of the first/third pair and the second/fourth pair, preserving the
Fourier cancellations inside each fiber.
-/
theorem MainTheorem.RoleReindexing.signedSourceFilter_le_commonAmbientFiberSums
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s t : Fin 4) :
    (∑ q ∈
        (Finset.univ :
          Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
          (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data s t q),
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q) ≤
      √(∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
          (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
                    (fun k => p.1 k + p.2 k) = freq then
                1 else 0)) ^ 2) *
        √(∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
          (∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) t)
                    (fun k => q.1 k + q.2 k) = freq then
                1 else 0)) ^ 2) := by
  classical
  let Mleft :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s
  let Mright :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) t
  have hfilter :
      ((Finset.univ :
          Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
          (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data s t q)) =
        (Finset.univ.filter
          (fun q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V =>
            dualFrequencyAction Mleft (fun k => q.1.1 k + q.2.1 k) =
              dualFrequencyAction Mright (fun k => q.1.2 k + q.2.2 k))) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact MainTheorem.RoleReindexing.sourceFourFreqSplitPairEq_iff_creprFin data s t q
  rw [hfilter]
  rw [← sum_diag_sourceFourFreqCoeff_eq_filter B F idx Mleft Mright]
  exact sum_diag_sourceFourFreqCoeff_le_sqrt_commonAmbientFiberSums B F idx Mleft Mright

/--
The row product `avg_x F_idx(M₀ x)² · F_idx(M₂ x)²`, where `F_idx` is the zoom-level table of
`F` and `M_j` is the common-ambient coefficient map of row `j` for `termOneCreprFin data`. It is
what Parseval gives for the Term₁ D1 row-frequency convolution over the common ambient space.
-/
noncomputable def MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg
    (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
      (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0) x)) ^
          2 *
        (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) x)) ^
          2)

open Fourier.NormalForm in
/-- Index type of the static coordinates in the §7 static/live split of Term₁. -/
abbrev termOneD1StaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    data.HN.carriers.w data.HN.carriers.psi7b

open Fourier.NormalForm in
/-- Whether a static coordinate belongs to the block `M1Block` of coordinates read by M₁. -/
def termOneD1StaticIsM1
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coord : termOneD1StaticIndex data) : Prop :=
  data.blockSplitEquiv.symm (Sum.inl coord) ∈ data.M1Block

open Fourier.NormalForm in
/-- Whether a static coordinate belongs to the block `M3Block` of coordinates read by M₃. -/
def termOneD1StaticIsM3
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coord : termOneD1StaticIndex data) : Prop :=
  data.blockSplitEquiv.symm (Sum.inl coord) ∈ data.M3Block

noncomputable instance termOneD1StaticIsM1DecidablePred
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    DecidablePred (termOneD1StaticIsM1 data) := Classical.decPred _

noncomputable instance termOneD1StaticIsM3DecidablePred
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    DecidablePred (termOneD1StaticIsM3 data) := Classical.decPred _

/-- Static coordinates read by both M₁ and M₃. -/
abbrev TermOneD1StaticSharedIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  {coord : termOneD1StaticIndex data //
    termOneD1StaticIsM1 data coord ∧ termOneD1StaticIsM3 data coord}

/-- Static coordinates read by M₁ but not M₃. -/
abbrev TermOneD1StaticM1OnlyIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  {coord : termOneD1StaticIndex data //
    termOneD1StaticIsM1 data coord ∧ ¬ termOneD1StaticIsM3 data coord}

/-- Static coordinates read by M₃ but not M₁. -/
abbrev TermOneD1StaticM3OnlyIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  {coord : termOneD1StaticIndex data //
    ¬ termOneD1StaticIsM1 data coord ∧ termOneD1StaticIsM3 data coord}

/-- Static coordinates read by neither M₁ nor M₃. -/
abbrev TermOneD1StaticUnusedIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  {coord : termOneD1StaticIndex data //
    ¬ termOneD1StaticIsM1 data coord ∧ ¬ termOneD1StaticIsM3 data coord}

/-- The four-way partition of the static coordinates by whether M₁ and M₃ read them, the
partition to which Lemma A.5 is applied. -/
noncomputable def termOneD1StaticM1M3PartitionEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    TermOneD1StaticSharedIndex data ⊕
        (TermOneD1StaticM1OnlyIndex data ⊕
          (TermOneD1StaticM3OnlyIndex data ⊕ TermOneD1StaticUnusedIndex data)) ≃
      termOneD1StaticIndex data where
  toFun
    | Sum.inl coord => coord.1
    | Sum.inr (Sum.inl coord) => coord.1
    | Sum.inr (Sum.inr (Sum.inl coord)) => coord.1
    | Sum.inr (Sum.inr (Sum.inr coord)) => coord.1
  invFun coord :=
    if h1 : termOneD1StaticIsM1 data coord then
      if h3 : termOneD1StaticIsM3 data coord then
        Sum.inl ⟨coord, h1, h3⟩
      else Sum.inr (Sum.inl ⟨coord, h1, h3⟩)
    else if h3 : termOneD1StaticIsM3 data coord then
      Sum.inr (Sum.inr (Sum.inl ⟨coord, h1, h3⟩))
    else Sum.inr (Sum.inr (Sum.inr ⟨coord, h1, h3⟩))
  left_inv coord := by
    rcases coord with coord | coord | coord | coord
    · simp [coord.2.1, coord.2.2]
    · simp [coord.2.1, coord.2.2]
    · simp [coord.2.1, coord.2.2]
    · simp [coord.2.1, coord.2.2]
  right_inv coord := by
    by_cases h1 : termOneD1StaticIsM1 data coord <;>
      by_cases h3 : termOneD1StaticIsM3 data coord <;> simp [h1, h3]

/-- Assemble a static assignment from the four M₁/M₃ dependency blocks. -/
noncomputable def termOneD1StaticM1M3Assemble
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (shared : TermOneD1StaticSharedIndex data → V)
    (m1Only : TermOneD1StaticM1OnlyIndex data → V)
    (m3Only : TermOneD1StaticM3OnlyIndex data → V)
    (unused : TermOneD1StaticUnusedIndex data → V) :
    termOneD1StaticIndex data → V :=
  fun coord =>
    Sum.elim shared (Sum.elim m1Only (Sum.elim m3Only unused))
      ((termOneD1StaticM1M3PartitionEquiv data).symm coord)

/-- Uniform static assignments disintegrate into the four M₁/M₃ dependency blocks of
`termOneD1StaticM1M3PartitionEquiv`. -/
theorem avg_termOneD1Static_eq_avg_M1M3_partition
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [Nonempty V]
    (data : Basis26.NormalForm A)
    [Fintype (termOneD1StaticIndex data)]
    [DecidableEq (termOneD1StaticIndex data)]
    (G : HVertex (termOneD1StaticIndex data) V → ℝ) :
    Probability.avg G =
      Probability.avg
        (fun shared : HVertex (TermOneD1StaticSharedIndex data) V =>
          Probability.avg
            (fun m1Only : HVertex (TermOneD1StaticM1OnlyIndex data) V =>
              Probability.avg
                (fun m3Only : HVertex (TermOneD1StaticM3OnlyIndex data) V =>
                  Probability.avg
                    (fun unused : HVertex (TermOneD1StaticUnusedIndex data) V =>
                      G (termOneD1StaticM1M3Assemble data shared m1Only m3Only
                        unused))))) := by
  classical
  let e := termOneD1StaticM1M3PartitionEquiv data
  let H : HVertex
      (TermOneD1StaticSharedIndex data ⊕
        (TermOneD1StaticM1OnlyIndex data ⊕
          (TermOneD1StaticM3OnlyIndex data ⊕ TermOneD1StaticUnusedIndex data))) V → ℝ :=
    fun x => G (fun coord => x (e.symm coord))
  calc
    Probability.avg G = Probability.avg H := by
      rw [← avg_comp_equiv (Equiv.arrowCongr e (Equiv.refl V)) G]
      rfl
    _ = Probability.avg
        (fun shared : HVertex (TermOneD1StaticSharedIndex data) V =>
          Probability.avg
            (fun rest : HVertex
                (TermOneD1StaticM1OnlyIndex data ⊕
                  (TermOneD1StaticM3OnlyIndex data ⊕
                    TermOneD1StaticUnusedIndex data)) V =>
              H (Sum.elim shared rest))) :=
        Fourier.NormalForm.avg_sumElim_eq_avg_avg H
    _ = Probability.avg
        (fun shared : HVertex (TermOneD1StaticSharedIndex data) V =>
          Probability.avg
            (fun m1Only : HVertex (TermOneD1StaticM1OnlyIndex data) V =>
              Probability.avg
                (fun rest : HVertex
                    (TermOneD1StaticM3OnlyIndex data ⊕
                      TermOneD1StaticUnusedIndex data) V =>
                  H (Sum.elim shared (Sum.elim m1Only rest))))) := by
        apply Probability.avg_eq_of_const
        intro shared
        exact Fourier.NormalForm.avg_sumElim_eq_avg_avg _
    _ = _ := by
        apply Probability.avg_eq_of_const
        intro shared
        apply Probability.avg_eq_of_const
        intro m1Only
        rw [Fourier.NormalForm.avg_sumElim_eq_avg_avg]
        rfl

open Fourier.NormalForm in
/-- Index type of the live `K` coordinates in the §7 static/live split of Term₁. -/
abbrev termOneD1LiveIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
    data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1

open Fourier.NormalForm in
/-- Assignments to the live `a, y, z` coordinates (`CleanKAYZAssignment`: the copies `A1 = a_{Σ₁}`,
`Y1 = y_{Φ₁}`, `Z1 = z_{Ψ₁}`, ..., `Y6 = y_{Φ₆}` of the Lemma A.2 blocks). -/
abbrev termOneD1AYZAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  CleanKAYZAssignment V data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
    data.HN.carriers.phi6

open Fourier.NormalForm in
/-- Assignments to the live `p, q, z` coordinates (`CleanKPQAssignment`: `P0 = p_{Δ₀'}`,
`Q0 = q_{Δ₀'}`, `Z0 = z_{Ψ₇a}`, `P0'' = p_{Δ₀''}`, `Q0''`, `P1 = p_{Δ₁}`, `Q1`). -/
abbrev termOneD1PQAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  CleanKPQAssignment V data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1

open Fourier.NormalForm in
/--
The live coordinates not read by the Term₁ M₁ role block `(W,Y,D,Q,N,P,T)`.

Among the live coordinates M₁ reads `Y1,Y2,P0'',P0,P1,Y5,Y6`; the remaining live
coordinates are the right-hand coordinates in the value split of Lemma 7.2.
-/
structure TermOneD1LiveRightAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) where
  a1 : Fin data.HN.carriers.sigma1 → V
  z1 : Fin data.HN.carriers.sigma1 → V
  a2 : Fin data.HN.carriers.sigma2 → V
  a3 : Fin data.HN.carriers.sigma3 → V
  z3 : Fin data.HN.carriers.sigma3 → V
  a4 : Fin data.HN.carriers.sigma4 → V
  z5 : Fin data.HN.carriers.phi5 → V
  q0 : Fin data.HN.carriers.psi7a → V
  z0 : Fin data.HN.carriers.psi7a → V
  q0pp : Fin data.HN.carriers.d0Right → V
  q1 : Fin data.HN.carriers.delta1 → V
  deriving DecidableEq

open Fourier.NormalForm in
/-- The product of the field types of `TermOneD1LiveRightAssignment`. -/
abbrev TermOneD1LiveRightAssignmentTuple
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  (Fin data.HN.carriers.sigma1 → V) ×
    (Fin data.HN.carriers.sigma1 → V) ×
      (Fin data.HN.carriers.sigma2 → V) ×
        (Fin data.HN.carriers.sigma3 → V) ×
          (Fin data.HN.carriers.sigma3 → V) ×
            (Fin data.HN.carriers.sigma4 → V) ×
              (Fin data.HN.carriers.phi5 → V) ×
                (Fin data.HN.carriers.psi7a → V) ×
                  (Fin data.HN.carriers.psi7a → V) ×
                    (Fin data.HN.carriers.d0Right → V) ×
                      (Fin data.HN.carriers.delta1 → V)

open Fourier.NormalForm in
/-- The equivalence between `TermOneD1LiveRightAssignment` and the product
`TermOneD1LiveRightAssignmentTuple` of its fields. -/
def termOneD1LiveRightAssignmentEquivTuple
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    TermOneD1LiveRightAssignment data V ≃
      TermOneD1LiveRightAssignmentTuple data V where
  toFun right :=
    (right.a1, right.z1, right.a2, right.a3, right.z3, right.a4,
      right.z5, right.q0, right.z0, right.q0pp, right.q1)
  invFun
    | (a1, z1, a2, a3, z3, a4, z5, q0, z0, q0pp, q1) =>
        {
          a1 := a1
          z1 := z1
          a2 := a2
          a3 := a3
          z3 := z3
          a4 := a4
          z5 := z5
          q0 := q0
          z0 := z0
          q0pp := q0pp
          q1 := q1 }
  left_inv right := by
    cases right
    rfl
  right_inv := by
    rintro ⟨a1, z1, a2, a3, z3, a4, z5, q0, z0, q0pp, q1⟩
    rfl

open Fourier.NormalForm in
instance instFintypeTermOneD1LiveRightAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A) :
    Fintype (TermOneD1LiveRightAssignment data V) :=
  Fintype.ofEquiv (TermOneD1LiveRightAssignmentTuple data V)
    (termOneD1LiveRightAssignmentEquivTuple data V).symm

open Fourier.NormalForm in
instance instNonemptyTermOneD1LiveRightAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A) :
    Nonempty (TermOneD1LiveRightAssignment data V) :=
  ⟨{
    a1 := 0
    z1 := 0
    a2 := 0
    a3 := 0
    z3 := 0
    a4 := 0
    z5 := 0
    q0 := 0
    z0 := 0
    q0pp := 0
    q1 := 0 }⟩

open Boolean
/--
The live-coordinate splitting used in Lemma 7.2 for Term₁: the live `A,Y,Z` and `P,Q`
assignments are equivalent to triples consisting of the M₁ shared block `(W,Y,D)`, the M₁ private
left block `(Q,N,P,T)`, and the remaining live coordinates `TermOneD1LiveRightAssignment`.
-/
def termOneD1LiveRoleEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V] :
    termOneD1AYZAssignment data V × termOneD1PQAssignment data V ≃
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 ×
          TermOneD1LiveRightAssignment data V where
  toFun blocks :=
    let ayz := blocks.1
    let pq := blocks.2
    ({ W := ayz.y1, Y := ayz.y2, D := pq.p0pp },
      { Q := pq.p0, N := pq.p1, P := ayz.y5, T := ayz.y6 },
      {
        a1 := ayz.a1
        z1 := ayz.z1
        a2 := ayz.a2
        a3 := ayz.a3
        z3 := ayz.z3
        a4 := ayz.a4
        z5 := ayz.z5
        q0 := fun i => pq.p0 i + pq.q0 i
        z0 := pq.z0
        q0pp := fun i => pq.p0pp i + pq.q0pp i
        q1 := fun i => pq.p1 i + pq.q1 i })
  invFun roles :=
    let shared := roles.1
    let left := roles.2.1
    let right := roles.2.2
    ({
        a1 := right.a1
        y1 := shared.W
        z1 := right.z1
        a2 := right.a2
        y2 := shared.Y
        a3 := right.a3
        z3 := right.z3
        a4 := right.a4
        y5 := left.P
        z5 := right.z5
        y6 := left.T },
      {
        p0 := left.Q
        q0 := fun i => left.Q i + right.q0 i
        z0 := right.z0
        p0pp := shared.D
        q0pp := fun i => shared.D i + right.q0pp i
        p1 := left.N
        q1 := fun i => left.N i + right.q1 i })
  left_inv blocks := by
    cases blocks with
    | mk ayz pq =>
      cases pq with
      | mk p0 q0 z0 p0pp q0pp p1 q1 =>
        have hq0 : (fun i => p0 i + (p0 i + q0 i)) = q0 := by
          funext i
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
        have hq0pp : (fun i => p0pp i + (p0pp i + q0pp i)) = q0pp := by
          funext i
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
        have hq1 : (fun i => p1 i + (p1 i + q1 i)) = q1 := by
          funext i
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
        dsimp
        rw [hq0, hq0pp, hq1]
  right_inv roles := by
    rcases roles with ⟨shared, left, right⟩
    cases shared with
    | mk W Y D =>
      cases left with
      | mk Q N P T =>
        cases right with
        | mk a1 z1 a2 a3 z3 a4 z5 q0 z0 q0pp q1 =>
          have hq0 : (fun i => Q i + (Q i + q0 i)) = q0 := by
            funext i
            rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
          have hq0pp : (fun i => D i + (D i + q0pp i)) = q0pp := by
            funext i
            rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
          have hq1 : (fun i => N i + (N i + q1 i)) = q1 := by
            funext i
            rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
          dsimp
          rw [hq0, hq0pp, hq1]


end Grassmann.Pseudorandom
