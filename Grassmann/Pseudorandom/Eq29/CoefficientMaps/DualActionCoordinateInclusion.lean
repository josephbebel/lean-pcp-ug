import Grassmann.Pseudorandom.Section7.AmbientDualFrequency
import Grassmann.Pseudorandom.Fourier.Support

/-!
# Dual action of a coordinate-inclusion row family, and the cleared `K₁` map

Part of the proof of equation (29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), which writes the Fourier frequencies of the
four factors `λ₁, …, λ₄` in terms of shared frequency blocks. Each factor `λ_s` is expanded in the
variables `K_s` of the §7 split of (26); its *coefficient map* sends the `K_s` variables to the
*live* coordinates (`CleanKVariableIndex`, the union of the `K` variables with the `σ(·)` shifts
removed, hence "cleared"). The *dual action* `dualFrequencyAction A T` of a coefficient map `A`
on a frequency tuple `T` is the transpose action `i ↦ ∑ k, (A e_k)_i • T_k`.

For a row family made of coordinate inclusions, the dual action at a coordinate hit by a unique
source row returns that source frequency, and vanishes at a coordinate hit by no row; the same
holds for general row families with a unique source row per coordinate
(`dualFrequencyAction_frequencyCombination_eq_option_source`).  For an `F2`-valued map the dual
action is ordinary application (`dualFrequencyAction_eq_linearMap_apply`).

The file then defines the first coefficient map `eq29ClearedK1Map` of the cleared equation (29),
whose seven source blocks are sent to live coordinates by `eq29ClearedK1Target`, and shows that
its dual action is the cleared frequency map `T₁` (`dualFrequencyAction_eq29ClearedK1Map`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean


/--
For a row family made of coordinate inclusions, the dual action at a coordinate
hit by a unique source row returns exactly that source frequency.
-/
theorem dualFrequencyAction_frequencyCombination_piSingle_target_eq
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (target : κ → ι) (T : κ → V)
    (k0 : κ) (hunique : ∀ k, target k = target k0 → k = k0) :
    dualFrequencyAction (frequencyCombination (fun k => Pi.single (target k) (1 : F2)))
        T (target k0) =
      T k0 := by
  classical
  unfold dualFrequencyAction
  rw [Finset.sum_eq_single k0]
  · simp
  · intro k _ hk
    have htarget : target k ≠ target k0 := by
      intro h
      exact hk (hunique k h)
    rw [frequencyCombination_piSingle]
    rw [Pi.single_eq_of_ne (Ne.symm htarget)]
    simp
  · intro hk
    simp at hk

/--
For a row family made of coordinate inclusions, the dual action vanishes at any
coordinate that is not hit by a source row.
-/
theorem dualFrequencyAction_frequencyCombination_piSingle_target_eq_zero
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (target : κ → ι) (T : κ → V)
    (i0 : ι) (hmissing : ∀ k, target k ≠ i0) :
    dualFrequencyAction (frequencyCombination (fun k => Pi.single (target k) (1 : F2)))
        T i0 =
      0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [frequencyCombination_piSingle]
  rw [Pi.single_eq_of_ne (Ne.symm (hmissing k))]
  simp

/--
For an arbitrary row family, if exactly one source row has coefficient `1` at
an output coordinate and every other row has coefficient `0`, the dual action
at that coordinate is the corresponding source frequency.
-/
theorem dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V] (rows : κ → ι → F2) (T : κ → V)
    (i0 : ι) (k0 : κ) (hone : rows k0 i0 = 1)
    (hzero : ∀ k, k ≠ k0 → rows k i0 = 0) :
    dualFrequencyAction (frequencyCombination rows) T i0 =
      T k0 := by
  classical
  unfold dualFrequencyAction
  rw [Finset.sum_eq_single k0]
  · rw [frequencyCombination_piSingle, hone]
    simp
  · intro k _ hk
    rw [frequencyCombination_piSingle, hzero k hk]
    simp
  · intro hk
    simp at hk

/--
For an arbitrary row family, if every source row has coefficient `0` at an
output coordinate, the dual action at that coordinate vanishes.
-/
theorem dualFrequencyAction_frequencyCombination_eq_zero_of_row_coeffs
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V] (rows : κ → ι → F2) (T : κ → V)
    (i0 : ι) (hzero : ∀ k, rows k i0 = 0) :
    dualFrequencyAction (frequencyCombination rows) T i0 =
      0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [frequencyCombination_piSingle, hzero k]
  simp

/--
If a row family is described by an optional source row for each output
coordinate, then the dual action reads off that source frequency and vanishes
where there is no source.
-/
theorem dualFrequencyAction_frequencyCombination_eq_option_source
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V] (rows : κ → ι → F2)
    (source : ι → Option κ)
    (hrows : ∀ k i, rows k i = if source i = some k then 1 else 0)
    (T : κ → V) (i : ι) :
    dualFrequencyAction (frequencyCombination rows) T i =
      match source i with
      | some k => T k
      | none => 0 := by
  classical
  cases hsource : source i with
  | none =>
      simpa [hsource] using
        (dualFrequencyAction_frequencyCombination_eq_zero_of_row_coeffs rows T i
          (by
            intro k
            rw [hrows k i, hsource]
            simp))
  | some k0 =>
      simpa [hsource] using
        (dualFrequencyAction_frequencyCombination_eq_of_row_coeffs rows T i k0
          (by
            rw [hrows k0 i, hsource]
            simp)
          (by
            intro k hk
            rw [hrows k i, hsource]
            simp [Ne.symm hk]))

/-- For an `F2`-valued coefficient map, the dual frequency action is the map's ordinary
application. -/
theorem dualFrequencyAction_eq_linearMap_apply {κ ι : Type*}
    [Fintype κ] [DecidableEq κ]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (w : κ → F2) :
    dualFrequencyAction A w = A w := by
  classical
  ext i
  simp only [dualFrequencyAction]
  have hwdecomp : w = ∑ k, w k • Pi.single k (1 : F2) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  have hAw : A w = ∑ k, w k • A (Pi.single k (1 : F2)) := by
    conv_lhs => rw [hwdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul]
  rw [hAw]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_comm]

/--
The index type of the source of the first coefficient map `K₁` of the cleared equation (29),
with blocks `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}, p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` (the `K₁` of §7, with
`Δ₀ = Δ₀' ∪ Δ₀''`); the first two blocks have sizes `sigma1 = |Φ₁|` and `sigma2 = |Φ₂|`.
-/
abbrev Eq29.ClearedK1Index
    (sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  ((((Fin sigma1 ⊕ Fin sigma2) ⊕ Fin phi5) ⊕ Fin phi6) ⊕
    ((Fin psi7a ⊕ Fin d0Right) ⊕ Fin delta1))

/-- The inclusion of the `y_{Φ₁}` block into the `K₁` source index. -/
def eq29ClearedK1_Y1
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma1) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))

/-- The inclusion of the `y_{Φ₂}` block into the `K₁` source index. -/
def eq29ClearedK1_Y2
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma2) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The inclusion of the `y_Φ5` block into the `K₁` source index. -/
def eq29ClearedK1_Y5
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin phi5) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inr i))

/-- The inclusion of the `y_Φ6` block into the `K₁` source index. -/
def eq29ClearedK1_Y6
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin phi6) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inl (Sum.inr i)

/-- The inclusion of the `p_Δ0'` block into the `K₁` source index. -/
def eq29ClearedK1_P0
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin psi7a) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inr (Sum.inl (Sum.inl i))

/-- The inclusion of the `p_Δ0''` block into the `K₁` source index. -/
def eq29ClearedK1_P0pp
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin d0Right) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inr (Sum.inl (Sum.inr i))

/-- The inclusion of the `p_Δ1` block into the `K₁` source index. -/
def eq29ClearedK1_P1
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (i : Fin delta1) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 :=
  Sum.inr (Sum.inr i)

/-- The live coordinate (in `CleanKVariableIndex`) hit by each `K₁` source coordinate. -/
def eq29ClearedK1Target
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => Sum.inl (cleanKAYZ_Y1Index i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => Sum.inl (cleanKAYZ_Y2Index i)
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (cleanKAYZ_Y5Index i)
  | Sum.inl (Sum.inr i) => Sum.inl (cleanKAYZ_Y6Index i)
  | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inr (cleanKPQ_P0Index i)
  | Sum.inr (Sum.inl (Sum.inr i)) => Sum.inr (cleanKPQ_P0ppIndex i)
  | Sum.inr (Sum.inr i) => Sum.inr (cleanKPQ_P1Index i)

/-- The rows of the first coefficient map of the cleared equation (29): the row of a source
coordinate `k` is the unit vector at `eq29ClearedK1Target k`. -/
def eq29ClearedK1Rows
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 → F2 :=
  Pi.single (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k) 1

/-- The first-factor coefficient map of the cleared equation (29). -/
def eq29ClearedK1Map
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 →
        F2) →ₗ[F2]
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) :=
  frequencyCombination
    (eq29ClearedK1Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1)

/-- The target map of `K₁` is injective. -/
theorem eq29ClearedK1Target_injective
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (eq29ClearedK1Target
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)) := by
  intro a b h
  rcases a with (((a | a) | a) | a) | ((a | a) | a) <;>
    rcases b with (((b | b) | b) | b) | ((b | b) | b) <;>
      simp [eq29ClearedK1Target, cleanKAYZ_Y1Index,
        cleanKAYZ_Y2Index, cleanKAYZ_Y5Index, cleanKAYZ_Y6Index,
        cleanKPQ_P0Index, cleanKPQ_P0ppIndex, cleanKPQ_P1Index] at h ⊢ <;>
        assumption

/--
The dual action of the first-factor coefficient map at one of its target
coordinates returns the corresponding source frequency.
-/
theorem dualFrequencyAction_eq29ClearedK1Map_target
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → V)
    (k0 :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1) :
    dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T
        (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4)
          k0) =
      T k0 := by
  classical
  let target :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 →
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4)
  have htarget : Function.Injective target := by
    simpa [target] using
      (eq29ClearedK1Target_injective sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1)
  change dualFrequencyAction (frequencyCombination (fun k => Pi.single (target k) 1)) T
      (target k0) =
    T k0
  exact dualFrequencyAction_frequencyCombination_piSingle_target_eq target T k0
    (fun k h => htarget h)

/--
The dual action of the first-factor coefficient map vanishes at every clean
coordinate outside the target image of its seven source blocks.
-/
theorem dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → V)
    (i0 :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1)
    (hmissing :
      ∀ k :
        Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1,
        eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4)
          k ≠ i0) :
    dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T i0 =
      0 := by
  classical
  let target :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 →
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4)
  have hmissing' : ∀ k, target k ≠ i0 := by
    intro k
    exact hmissing k
  change dualFrequencyAction (frequencyCombination (fun k => Pi.single (target k) 1)) T i0 =
    0
  exact dualFrequencyAction_frequencyCombination_piSingle_target_eq_zero target T i0 hmissing'

/--
The dual action of the first-factor coefficient map is exactly the cleared
equation (29) frequency map `T₁`.
-/
@[simp] theorem dualFrequencyAction_eq29ClearedK1Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → V) :
    dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T =
      eq29ClearedT1
        (fun i => T (eq29ClearedK1_Y1 i))
        (fun i => T (eq29ClearedK1_Y2 i))
        (fun i => T (eq29ClearedK1_Y5 i))
        (fun i => T (eq29ClearedK1_Y6 i))
        (fun i => T (eq29ClearedK1_P0 i))
        (fun i => T (eq29ClearedK1_P0pp i))
        (fun i => T (eq29ClearedK1_P1 i)) := by
  classical
  let S :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V :=
    eq29ClearedT1
      (fun i => T (eq29ClearedK1_Y1 i))
      (fun i => T (eq29ClearedK1_Y2 i))
      (fun i => T (eq29ClearedK1_Y5 i))
      (fun i => T (eq29ClearedK1_Y6 i))
      (fun i => T (eq29ClearedK1_P0 i))
      (fun i => T (eq29ClearedK1_P0pp i))
      (fun i => T (eq29ClearedK1_P1 i))
  let target :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 →
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4)
  have missingA1 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_A1Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_A1Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingZ1 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_Z1Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Z1Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingA2 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_A2Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_A2Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingA3 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_A3Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_A3Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingZ3 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_Z3Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Z3Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingA4 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_A4Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_A4Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingZ5 : ∀ i, ∀ k, target k ≠ Sum.inl (cleanKAYZ_Z5Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Z5Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingQ0 : ∀ i, ∀ k, target k ≠ Sum.inr (cleanKPQ_Q0Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Y1Index,
        cleanKAYZ_Y2Index, cleanKAYZ_Y5Index, cleanKAYZ_Y6Index,
        cleanKPQ_P0Index, cleanKPQ_Q0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingZ0 : ∀ i, ∀ k, target k ≠ Sum.inr (cleanKPQ_Z0Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Y1Index,
        cleanKAYZ_Y2Index, cleanKAYZ_Y5Index, cleanKAYZ_Y6Index,
        cleanKPQ_P0Index, cleanKPQ_Z0Index, cleanKPQ_P0ppIndex,
        cleanKPQ_P1Index]
  have missingQ0pp : ∀ i, ∀ k, target k ≠ Sum.inr (cleanKPQ_Q0ppIndex i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Y1Index,
        cleanKAYZ_Y2Index, cleanKAYZ_Y5Index, cleanKAYZ_Y6Index,
        cleanKPQ_P0Index, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
        cleanKPQ_P1Index]
  have missingQ1 : ∀ i, ∀ k, target k ≠ Sum.inr (cleanKPQ_Q1Index i) := by
    intro i k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [target, eq29ClearedK1Target, cleanKAYZ_Y1Index,
        cleanKAYZ_Y2Index, cleanKAYZ_Y5Index, cleanKAYZ_Y6Index,
        cleanKPQ_P0Index, cleanKPQ_P0ppIndex, cleanKPQ_P1Index,
        cleanKPQ_Q1Index]
  change
    dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T =
      S
  funext x
  rcases x with x | x
  · exact congrFun (show
        (fun y : CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          dualFrequencyAction
            (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inl y)) =
            fun y => S (Sum.inl y) by
        apply cleanKAYZ_function_ext
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A1Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A1Index i)) (by
                intro k
                simpa [target] using missingA1 i k))
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_Y1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y1Index] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_Y1 i))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z1Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Z1Index i)) (by
                intro k
                simpa [target] using missingZ1 i k))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A2Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A2Index i)) (by
                intro k
                simpa [target] using missingA2 i k))
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_Y2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y2Index] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_Y2 i))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A3Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A3Index i)) (by
                intro k
                simpa [target] using missingA3 i k))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z3Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Z3Index i)) (by
                intro k
                simpa [target] using missingZ3 i k))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A4Index i)) (by
                intro k
                simpa [target] using missingA4 i k))
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_Y5, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y5Index] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_Y5 i))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z5Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Z5Index i)) (by
                intro k
                simpa [target] using missingZ5 i k))
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_Y6, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y6Index] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_Y6 i))) x
  · exact congrFun (show
        (fun y : CleanKPQIndex psi7a d0Right delta1 =>
          dualFrequencyAction
            (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inr y)) =
            fun y => S (Sum.inr y) by
        apply cleanKPQ_function_ext
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_P0, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0Index] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_P0 i))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_Q0Index i)) (by
                intro k
                simpa [target] using missingQ0 i k))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Z0Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_Z0Index i)) (by
                intro k
                simpa [target] using missingZ0 i k))
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_P0pp, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0ppIndex] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_P0pp i))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0ppIndex] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_Q0ppIndex i)) (by
                intro k
                simpa [target] using missingQ0pp i k))
        · intro i
          simpa [S, eq29ClearedT1, eq29ClearedK1Target,
            eq29ClearedK1_P1, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P1Index] using
            (dualFrequencyAction_eq29ClearedK1Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK1_P1 i))
        · intro i
          simpa [S, eq29ClearedT1, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q1Index] using
            (dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_Q1Index i)) (by
                intro k
                simpa [target] using missingQ1 i k))) x


end Fourier.NormalForm
end Grassmann.Pseudorandom
