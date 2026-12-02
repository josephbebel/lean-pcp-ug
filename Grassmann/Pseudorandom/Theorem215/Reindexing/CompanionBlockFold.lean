import Grassmann.Pseudorandom.Theorem215.Reindexing.SameRoleCompanionNormalization

/-!
# Summing out `T₂, T₄` in the diagonal part of `Term₁`

Identities from the proof of Lemma 7.2 (the bound on `Term₁` in Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). The frequencies `T₁, T₃` of the first and third factors are written in the Term₁
rank layout `termOneRankLayoutFrequency data pref Qt shared left`, where `shared = (W, Y, D)` and
`left = (Q, N, P, T)` are the role blocks of Lemma 7.2. When `T₁` and `T₃` have the same `Qt`,
`shared` and `left` blocks, the sum over the frequencies `T₂, T₄` of the second and fourth
factors, constrained on the `K₃` coordinates, is the mean square of the zoom-level table pulled
back along `m3K3SourceMap` (Parseval), times `f̂(T₁) f̂(T₃)`.

Summing over the remaining coordinates turns the first/third coefficient products into
`termOneCorrectedFirstFactor`; the file gives this identity at each shared frequency, averaged
over shared frequencies, and in the existential form
`termOne_sameRoleCompanionSum_split_sharedRight`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
For `T₁`, `T₃` in the Term₁ rank layout with prefixes `pref1`, `pref2` and common blocks `Qt`,
`shared`, `left`, the sum over `T₂, T₄` of `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄) · [m3K3SourceMap T₂ =
m3K3SourceMap T₄]` equals `f̂(T₁)f̂(T₃)` times the average of the square of the zoom-level table
pulled back along `m3K3SourceMap`. The average is over the `K₃` coordinates, not over all of
`Fin idx`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_m3DiagonalSum_eq_m1Product_mul_m3PullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap T2 =
                  dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0))) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  dsimp only
  let c13 : ℝ :=
    fourierCoeff B (theorem213ZoomLevelTable F idx)
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append pref1
            (Fin.append Qt
              (Fin.append
                (Fin.append (Fin.append shared.W shared.Y) shared.D)
                (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                  left.T))))) *
      fourierCoeff B (theorem213ZoomLevelTable F idx)
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append pref2
            (Fin.append Qt
              (Fin.append
                (Fin.append (Fin.append shared.W shared.Y) shared.D)
                (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                  left.T)))))
  let companion : (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ :=
    fun T2 T4 =>
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap T2 =
              dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0)
  have hfactor :
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          c13 * companion T2 T4) =
        c13 * (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          companion T2 T4) := by
    calc
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          c13 * companion T2 T4)
          = ∑ T2 : Fin idx.1 → V,
              c13 * (∑ T4 : Fin idx.1 → V, companion T2 T4) := by
            apply Finset.sum_congr rfl
            intro T2 _
            rw [Finset.mul_sum]
      _ = c13 * (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            companion T2 T4) := by
            rw [Finset.mul_sum]
  calc
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        c13 * companion T2 T4)
        = c13 * (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            companion T2 T4) := hfactor
    _ = c13 *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
          rw [MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_pullbackAvgSq
            data B hB F]

open Boolean
/--
The identity of `rankLayoutPair_m3DiagonalSum_eq_m1Product_mul_m3PullbackAvgSq` with the
constraint `m3K3SourceMap (T₂ + T₄) = s + s`, where `s = termOneK1OnK3TargetPOfRoles shared left`.
By `MainTheorem.FrequencyFilters.m3K3SourceMap_shiftedGuard_sameRole` this constraint is the
diagonal one.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_m3ShiftedSameRoleSum_eq_m1Product_mul_m3PullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt shared left
    let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt shared left
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                  fun k =>
                    termOneK1OnK3TargetPOfRoles data shared left k +
                      termOneK1OnK3TargetPOfRoles data shared left k then
                (1 : ℝ) else 0))) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  dsimp only
  calc
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx)
            (termOneRankLayoutFrequency data pref1 Qt shared left) *
            fourierCoeff B (theorem213ZoomLevelTable F idx)
              (termOneRankLayoutFrequency data pref2 Qt shared left)) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                  fun k =>
                    termOneK1OnK3TargetPOfRoles data shared left k +
                      termOneK1OnK3TargetPOfRoles data shared left k then
                (1 : ℝ) else 0)))
        = ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            (fourierCoeff B (theorem213ZoomLevelTable F idx)
                (termOneRankLayoutFrequency data pref1 Qt shared left) *
                fourierCoeff B (theorem213ZoomLevelTable F idx)
                  (termOneRankLayoutFrequency data pref2 Qt shared left)) *
              (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                  (if dualFrequencyAction data.m3K3SourceMap T2 =
                      dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro T2 _
          apply Finset.sum_congr rfl
          intro T4 _
          rw [MainTheorem.FrequencyFilters.m3K3SourceMap_shiftedGuard_sameRole data shared left T2 T4]
    _ =
      (fourierCoeff B (theorem213ZoomLevelTable F idx)
          (termOneRankLayoutFrequency data pref1 Qt shared left) *
        fourierCoeff B (theorem213ZoomLevelTable F idx)
          (termOneRankLayoutFrequency data pref2 Qt shared left)) *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
          exact MainTheorem.FrequencyFilters.rankLayoutPair_m3DiagonalSum_eq_m1Product_mul_m3PullbackAvgSq
            data B hB F pref1 pref2 Qt shared left

open Boolean
/-- The diagonal part of `Term₁` at a shared frequency `(W, Y, D)`: the sum over `Qt`, `left`,
the two prefixes `pref1`, `pref2` and over `T₂, T₄` of `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)`, where `T₁`,
`T₃` are the rank-layout frequencies with these blocks and `T₂, T₄` satisfy the constraint
`m3K3SourceMap (T₂ + T₄) = s + s` of
`rankLayoutPair_m3ShiftedSameRoleSum_eq_m1Product_mul_m3PullbackAvgSq`. -/
noncomputable def termOneSameRoleCompanionSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  ∑ Qt : (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V),
    ∑ left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
      ∑ pref1 :
        (Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V),
        ∑ pref2 :
          (Fin (idx.1 -
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                  data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                  data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V),
          let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt shared left;
          let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt shared left;
          ∑ T2 : (Fin idx.1 → V), ∑ T4 : (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
              (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                  (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                      (fun k =>
                        termOneK1OnK3TargetPOfRoles data shared left k +
                          termOneK1OnK3TargetPOfRoles data shared left k) then
                    (1 : ℝ) else 0))

open Boolean
/--
At each shared frequency, `termOneSameRoleCompanionSum` equals `termOneCorrectedFirstFactor`
times the mean square of the zoom-level table pulled back along `m3K3SourceMap`. This is the
diagonal part of Lemma 7.2.
-/
theorem MainTheorem.FrequencyFilters.termOne_sameRoleCompanionSum_eq_correctedFirstFactor_mul_m3PullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneSameRoleCompanionSum data B F shared =
      termOneCorrectedFirstFactor data B F shared *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  unfold termOneSameRoleCompanionSum
  let pullbackMass : ℝ :=
    Probability.avg
      (fun x :
          HVertex
            (Eq29.ClearedK3Index data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2)
  rw [termOneCorrectedFirstFactor_eq_rankLayoutPrefixPairSum data B F shared]
  simp_rw [MainTheorem.FrequencyFilters.rankLayoutPair_m3ShiftedSameRoleSum_eq_m1Product_mul_m3PullbackAvgSq
    data B hB F]
  simp_rw [← Finset.sum_mul]

open Boolean
/--
The average over shared frequencies `(W, Y, D)` of `termOneSameRoleCompanionSum` equals the
average of `termOneCorrectedFirstFactor` times the mean square of the zoom-level table pulled
back along `m3K3SourceMap`.
-/
theorem MainTheorem.FrequencyFilters.termOne_sameRoleCompanionSum_avg_shared_eq_correctedFirstFactor_avg_mul_m3PullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          termOneSameRoleCompanionSum data B F shared) =
      Probability.avg
          (fun shared :
              Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
            termOneCorrectedFirstFactor data B F shared) *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  simp_rw [MainTheorem.FrequencyFilters.termOne_sameRoleCompanionSum_eq_correctedFirstFactor_mul_m3PullbackAvgSq
    data B hB F]
  rw [avg_mul_right]

open Boolean
/--
There are a finite nonempty type `Right` and a nonnegative `psi : shared → Right → ℝ` such that
the average of `termOneSameRoleCompanionSum` over shared frequencies equals the average of
`termOneCorrectedFirstFactor shared * E_right[psi shared right]`, and the average of `psi` over
`shared × Right` is the mean square of the zoom-level table pulled back along `m3K3SourceMap`.
The proof takes `Right` to be the `K₃` coordinates and `psi` independent of `shared`.
-/
theorem MainTheorem.FrequencyFilters.termOne_sameRoleCompanionSum_split_sharedRight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    ∃ Right : Type v, ∃ instRight : Fintype Right, ∃ nonemptyRight : Nonempty Right,
      letI : Fintype Right := instRight
      letI : Nonempty Right := nonemptyRight
      ∃ psi :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right → Right → ℝ,
        (∀ shared right, 0 ≤ psi shared right) ∧
          Probability.avg
              (fun shared :
                  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
                termOneSameRoleCompanionSum data B F shared) =
            Probability.avg
              (fun shared :
                  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
                termOneCorrectedFirstFactor data B F shared * Probability.avg (psi shared)) ∧
          Probability.avg
              (fun x :
                  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.d0Right × Right =>
                psi x.1 x.2) =
            Probability.avg
              (fun right :
                  HVertex
                    (Eq29.ClearedK3Index data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                (theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let Right :=
    HVertex
      (Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) V
  let psi : Shared → Right → ℝ :=
    fun _ right =>
      (theorem213ZoomLevelTable F idx
        (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2
  refine ⟨Right, inferInstance, inferInstance, psi, ?_, ?_, ?_⟩
  · intro shared right
    exact sq_nonneg _
  · rw [
      MainTheorem.FrequencyFilters.termOne_sameRoleCompanionSum_avg_shared_eq_correctedFirstFactor_avg_mul_m3PullbackAvgSq
        data B hB F]
    change
      Probability.avg
          (fun shared : Shared => termOneCorrectedFirstFactor data B F shared) *
        Probability.avg
          (fun right : Right =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2) =
        Probability.avg
          (fun shared : Shared =>
            termOneCorrectedFirstFactor data B F shared *
              Probability.avg
                (fun right : Right =>
                  (theorem213ZoomLevelTable F idx
                    (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2))
    rw [avg_mul_right]
  · change
      Probability.avg
          (fun x : Shared × Right =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x.2)) ^ 2) =
        Probability.avg
          (fun right : Right =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2)
    calc
      Probability.avg
          (fun x : Shared × Right =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x.2)) ^ 2)
          =
        Probability.avg
          (fun shared : Shared =>
            Probability.avg
              (fun right : Right =>
                (theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2)) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun (_ : Shared) right =>
              (theorem213ZoomLevelTable F idx
                (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2)
      _ =
        Probability.avg
          (fun right : Right =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap right)) ^ 2) := by
          rw [Probability.avg_const]

open Fourier.NormalForm in
/-- The coordinates of one Term₁ rank-layout frequency: `(pref, Qt)` and `(shared, left)`. -/
abbrev termOneD1LayoutIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) : Type v :=
  ((Fin (idx.1 -
      ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V) ×
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)) ×
    (Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)


end Grassmann.Pseudorandom
