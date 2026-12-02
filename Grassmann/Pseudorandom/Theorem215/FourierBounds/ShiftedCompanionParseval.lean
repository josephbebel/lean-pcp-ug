import Grassmann.Pseudorandom.Theorem215.FourierBounds.SourceFourFreqCauchySchwarz

/-!
# A shifted Parseval bound on the `K₃` coordinates, and the `K₃` split of the live coordinates

Part of the proof of Lemma 7.2 (the bound on `Term₁` in the proof of Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). The *live* coordinates are the `K`-coordinates of the split `(J_s, K_s)` of
Section 7, indexed by `CleanKVariableIndex`; the seven `K₃` inputs of `λ₃` are indexed by
`Eq29.ClearedK3Index` and embedded into the live coordinates by `eq29ClearedK3TargetP`, which
sends `a_{Σ₁}, …, a_{Σ₄}` to themselves and each `(p+q)` block to its `p` copy (the *`P`-copy*
image).

## Main results

* `MainTheorem.FourierBounds.m3K3SourceMap_shiftedCoeffSum_abs_le_pullbackAvgSq`: for every
  shift `δ`, `|∑_{T₂,T₄} f̂(T₂) f̂(T₄) [m3K3SourceMap (T₂ + T₄) = δ]|` is at most the mean
  square of the zoom-level table pulled back along `m3K3SourceMap`.
* `eq29ClearedK3TargetPRange`, `eq29ClearedK3TargetPComplement`: the image of
  `eq29ClearedK3TargetP` in the live coordinates and its complement, with the maps assembling a
  live assignment from assignments on the two parts and the corresponding iterated averages.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
For every `δ`, the shifted Fourier correlation
`∑_{T₂,T₄} f̂(T₂) f̂(T₄) [m3K3SourceMap (T₂ + T₄) = δ]` of the zoom-level table `f` has absolute
value at most the average of `f(m3K3SourceMap x)²` over the `K₃` coordinates `x`, the value of
the diagonal case. The proof is Cauchy–Schwarz: translation by `δ` permutes the fibers of
`m3K3SourceMap`. Used for `Term₁`.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_shiftedCoeffSum_abs_le_pullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (δ :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V) :
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ then
            1 else 0)| ≤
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
  let coeff : (Fin idx.1 → V) → ℝ :=
    fun T => fourierCoeff B (theorem213ZoomLevelTable F idx) T
  let K3 :=
    Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
  let freq : (Fin idx.1 → V) → K3 → V :=
    fun T => dualFrequencyAction data.m3K3SourceMap T
  let shift : (K3 → V) ≃ (K3 → V) := Equiv.addRight δ
  have hguard : ∀ T2 T4 : Fin idx.1 → V,
      (dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ) ↔
        freq T4 = shift (freq T2) := by
    intro T2 T4
    rw [dualFrequencyAction_add data.m3K3SourceMap T2 T4]
    constructor
    · intro h
      funext k
      have hk : freq T4 k + freq T2 k = δ k := by
        simpa [add_comm] using congrFun h k
      exact (add_eq_iff_eq_add_of_f2 (freq T4 k) (freq T2 k) (δ k)).mp hk
    · intro h
      funext k
      have hk : freq T4 k + freq T2 k = δ k :=
        (add_eq_iff_eq_add_of_f2 (freq T4 k) (freq T2 k) (δ k)).mpr
          (congrFun h k)
      simpa [add_comm] using hk
  have hfinite :
      |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          coeff T2 * coeff T4 * (if freq T4 = shift (freq T2) then 1 else 0)| ≤
        ∑ S : K3 → V,
          (∑ T : Fin idx.1 → V,
            coeff T * (if freq T = S then 1 else 0)) ^ 2 :=
    abs_sum_pair_coeff_if_freq_eq_equiv_le_sum_sq_fiberSums
      (σ := Fin idx.1 → V) (α := K3 → V) coeff freq shift
  have hleft :
      |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ then
              1 else 0)| =
        |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          coeff T2 * coeff T4 * (if freq T4 = shift (freq T2) then 1 else 0)| := by
    apply congrArg abs
    apply Finset.sum_congr rfl
    intro T2 _
    apply Finset.sum_congr rfl
    intro T4 _
    rw [show coeff T2 = fourierCoeff B (theorem213ZoomLevelTable F idx) T2 by rfl]
    rw [show coeff T4 = fourierCoeff B (theorem213ZoomLevelTable F idx) T4 by rfl]
    by_cases h :
        dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ
    · rw [ite_eq_left h, ite_eq_left ((hguard T2 T4).mp h)]
    · rw [ite_eq_right h]
      have h' : freq T4 ≠ shift (freq T2) := by
        intro hshift
        exact h ((hguard T2 T4).mpr hshift)
      rw [ite_eq_right h']
  calc
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ then
            1 else 0)|
        = |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            coeff T2 * coeff T4 * (if freq T4 = shift (freq T2) then 1 else 0)| :=
          hleft
    _ ≤ ∑ S : K3 → V,
          (∑ T : Fin idx.1 → V,
            coeff T * (if freq T = S then 1 else 0)) ^ 2 := hfinite
    _ = Probability.avg
        (fun x : HVertex K3 V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
          exact MainTheorem.FourierBounds.m3K3SourceMap_fiberSq_eq_pullbackAvgSq
            data B hB F

open Boolean
/--
The bound of `m3K3SourceMap_shiftedCoeffSum_abs_le_pullbackAvgSq` with a constant factor `c`:
the shifted correlation multiplied by `c` has absolute value at most `|c|` times the mean square
of the zoom-level table pulled back along `m3K3SourceMap`.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_const_shiftedCoeffSum_abs_le
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (c : ℝ)
    (δ :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V) :
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        c *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ then
              1 else 0))| ≤
      |c| *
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
  let companion : (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ :=
    fun T2 T4 =>
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ then
          1 else 0)
  have hfactor :
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V, c * companion T2 T4) =
        c * (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V, companion T2 T4) := by
    calc
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V, c * companion T2 T4)
          = ∑ T2 : Fin idx.1 → V,
              c * (∑ T4 : Fin idx.1 → V, companion T2 T4) := by
            apply Finset.sum_congr rfl
            intro T2 _
            rw [Finset.mul_sum]
      _ = c * (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            companion T2 T4) := by
            rw [Finset.mul_sum]
  have hcompanion :
      |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V, companion T2 T4| ≤
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
    exact MainTheorem.FourierBounds.m3K3SourceMap_shiftedCoeffSum_abs_le_pullbackAvgSq
      data B hB F δ
  calc
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        c *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = δ then
              1 else 0))|
        = |c * (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V, companion T2 T4)| := by
          rw [hfactor]
    _ = |c| * |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          companion T2 T4| := by
          rw [abs_mul]
    _ ≤ |c| *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hcompanion (abs_nonneg c)

open Fourier.NormalForm in
/-- A live coordinate `x` lies in the image of `eq29ClearedK3TargetP`, the `P`-copy image of the
`K₃` coordinates. -/
def eq29ClearedK3TargetPInRange
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (x :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) : Prop :=
  x ∈ Set.range
    (eq29ClearedK3TargetP
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
      (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1))

open Fourier.NormalForm in
noncomputable instance eq29ClearedK3TargetPInRangeDecidablePred
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    DecidablePred
      (eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1) :=
  Classical.decPred _

open Fourier.NormalForm in
/-- The live coordinates in the `P`-copy image of the `K₃` coordinates. -/
abbrev eq29ClearedK3TargetPRange
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  {x :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 //
    eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1 x}

open Fourier.NormalForm in
/-- The live coordinates outside the `P`-copy image of the `K₃` coordinates. -/
abbrev eq29ClearedK3TargetPComplement
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  {x :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 //
    ¬ eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1 x}

open Fourier.NormalForm in
/--
The seven `K₃` coordinates are in bijection with their `P`-copy image
`eq29ClearedK3TargetPRange` in the live coordinates, via the injective map
`eq29ClearedK3TargetP`.
-/
noncomputable def eq29ClearedK3TargetPRangeEquiv
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 ≃
      eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 :=
  Equiv.ofInjective
    (eq29ClearedK3TargetP
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
      (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1))
    (eq29ClearedK3TargetP_injective sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1)

open Fourier.NormalForm in
@[simp] theorem eq29ClearedK3TargetPRangeEquiv_apply_coe
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1) :
    ((eq29ClearedK3TargetPRangeEquiv sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 k :
      eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1).1) =
      eq29ClearedK3TargetP
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k := by
  rfl

open Fourier.NormalForm in
/--
The live assignment that agrees with `selected` on the image of `eq29ClearedK3TargetP` and with
`complement` on the remaining live coordinates.
-/
def eq29ClearedK3TargetPRangeAssemble
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1) V)
    (complement :
      HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V) :
    HVertex
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) V :=
  fun x =>
    Sum.elim selected complement
      ((Equiv.sumCompl
        (eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1)).symm x)

open Fourier.NormalForm in
/--
The live assignment that takes the value `selected k` at `eq29ClearedK3TargetP k` for each
`K₃` coordinate `k` and agrees with `complement` on the remaining live coordinates.
-/
def eq29ClearedK3TargetPAssemble
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1) V)
    (complement :
      HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V) :
    HVertex
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) V :=
  fun x =>
    Sum.elim
      (fun y :
          eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5
            phi6 psi7a d0Right delta1 =>
        selected ((eq29ClearedK3TargetPRangeEquiv sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1).symm y))
      complement
      ((Equiv.sumCompl
        (eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1)).symm x)

open Fourier.NormalForm in
/-- `eq29ClearedK3TargetPRangeAssemble` takes the value `selected ⟨x, hx⟩` at a coordinate `x`
in the image of `eq29ClearedK3TargetP`. -/
theorem eq29ClearedK3TargetPRangeAssemble_apply_mem
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1) V)
    (complement :
      HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V)
    (x :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1)
    (hx :
      eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 x) :
    eq29ClearedK3TargetPRangeAssemble sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 selected complement x =
      selected ⟨x, hx⟩ := by
  classical
  unfold eq29ClearedK3TargetPRangeAssemble
  simp [Equiv.sumCompl_symm_apply_of_pos hx]

open Fourier.NormalForm in
/--
`eq29ClearedK3TargetPAssemble selected complement` takes the value `selected k` at
`eq29ClearedK3TargetP k`.
-/
theorem eq29ClearedK3TargetPAssemble_apply_target
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1) V)
    (complement :
      HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V)
    (k :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1) :
    eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 selected complement
        (eq29ClearedK3TargetP
          (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
          (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
          (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k) =
      selected k := by
  classical
  unfold eq29ClearedK3TargetPAssemble
  let target :=
    eq29ClearedK3TargetP
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
      (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k
  have hmem :
      eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 target := by
    exact ⟨k, rfl⟩
  have htarget :
      (⟨target, hmem⟩ :
        eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1) =
        eq29ClearedK3TargetPRangeEquiv sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k := by
    apply Subtype.ext
    simp [target]
  simp [target, Equiv.sumCompl_symm_apply_of_pos hmem, htarget]

open Fourier.NormalForm in
/-- `eq29ClearedK3TargetPAssemble` commutes with translation: translating an assembled live
frequency by `shift` is the assembly of the translated `K₃` part and the translated
complementary part. Used for the `M₃` autocorrelation in Lemma 7.2. -/
theorem eq29ClearedK3TargetPAssemble_add
    {V : Type v} [Add V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1) V)
    (complement :
      HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V)
    (shift :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V) :
    (fun live =>
      eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1 selected complement live + shift live) =
      eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1
        (fun k =>
          selected k +
            shift
              (eq29ClearedK3TargetP
                (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
                (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
                (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k))
        (fun k => complement k + shift k.1) := by
  classical
  funext live
  by_cases hlive :
      eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 live
  · rcases hlive with ⟨k, rfl⟩
    simp only [eq29ClearedK3TargetPAssemble_apply_target]
  · unfold eq29ClearedK3TargetPAssemble
    simp [Equiv.sumCompl_symm_apply_of_neg hlive]

open Fourier.NormalForm in
/-- The iterated average of a function of the live coordinates: the outer average is over
assignments to the image of `eq29ClearedK3TargetP`, the inner one over assignments to the
remaining live coordinates. -/
def eq29ClearedK3TargetPRangeSplitAvg
    {V : Type v} [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ) : ℝ :=
  Probability.avg (fun selected :
      HVertex
        (eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1) V =>
    Probability.avg (fun complement :
        HVertex
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1) V =>
      F (eq29ClearedK3TargetPRangeAssemble sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1 selected complement)))

open Fourier.NormalForm in
/-- The iterated average of `eq29ClearedK3TargetPRangeSplitAvg` with the image of
`eq29ClearedK3TargetP` reindexed by the `K₃` coordinates `Eq29.ClearedK3Index`. -/
def eq29ClearedK3TargetPSplitAvg
    {V : Type v} [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ) : ℝ :=
  Probability.avg (fun selected :
      HVertex
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1) V =>
    Probability.avg (fun complement :
        HVertex
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1) V =>
      F (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 selected complement)))

open Fourier.NormalForm in
/-- The uniform average over live assignments equals the iterated average
`eq29ClearedK3TargetPRangeSplitAvg`. -/
theorem avg_cleanKVariableIndex_eq_K3TargetPRangeSplitAvg
    {V : Type v} [Fintype V] [Nonempty V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ) :
    Probability.avg F =
      eq29ClearedK3TargetPRangeSplitAvg sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 F := by
  classical
  unfold eq29ClearedK3TargetPRangeSplitAvg
  unfold eq29ClearedK3TargetPRangeAssemble
  exact avg_subtypeComplIndexTuple_eq_avg_avg
    (p := eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1)
    F


end Grassmann.Pseudorandom
