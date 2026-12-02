import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.Basic

/-!
# Third-row live-coordinate routing

The third coefficient map of equation (29), `eq29ClearedK3Map`, read in the `P`-copy and
`Q`-copy conventions for its three `(p+q)` blocks, in the basis-(26) construction of §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). The live coordinates are the Fourier-expanded variables of the `K₃` part
`(a, (p+q)_{Δ₀∪Δ₁})` of the third line of (26), and "cleared" means with the `σ(·)` shifts
removed. The main results are the matched-copy identity
`Basis26.NormalForm.reprCoeffMapFun_two_matchedPQCopies` (the third row of equation (26) has
the same coefficient on `p_j` and `q_j`) and the factorization `m3LiveCoeffMap_eq_K3Map_comp` of
the `M₃` live coefficient map through `eq29ClearedK3Map`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-! ### Third-row live read-off using the `P` copies

The seven `K₃` source blocks are `A1, A2, A3, A4` (the live `a` coordinates `a_{Σ₁}, …, a_{Σ₄}`
of the Lemma A.2 blocks) and `(p+q)_{Δ₀'}`, `(p+q)_{Δ₀''}`, `(p+q)_{Δ₁}`. Each `PQ` source
contributes to both its `P` and `Q` live coordinates. `m3K3SourceMap` reads the
`reprCoeffMapFun 2` entry at the `P` copy; the `A` blocks each have a single live coordinate.

The factorization `m3LiveCoeffMap_eq_K3Map_comp` (under `ReadsM3Block`) combines three facts:
`eq29ClearedK3Rows` gives the on-target coefficients;
`reprCoeffMapFun_two_matchedPQCopies` identifies the paired `P` and `Q`
columns; and `data.m3LiveSupport` rules out other live targets. The matched
copies come from `RoutingData.matchedPQRoutes` and
`thirdRow_repr_matchedPQ_of_routes`. The field `m3LiveSupport` comes from
`Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_live_is_M3`, which exhausts
the ten named `A`/`P`/`Q` slots.
-/

/-- The clean live coordinate hit, on the **`P`-copy convention**, by each
third-factor `K₃` source coordinate.  Mirrors `eq29ClearedK1Target`;
the `PQ`-type source blocks read only their `P` copy (the matched `Q`-copy identity is
`Basis26.NormalForm.reprCoeffMapFun_two_matchedPQCopies`). -/

def eq29ClearedK3TargetP
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => Sum.inl (cleanKAYZ_A1Index i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => Sum.inl (cleanKAYZ_A2Index i)
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (cleanKAYZ_A3Index i)
  | Sum.inl (Sum.inr i) => Sum.inl (cleanKAYZ_A4Index i)
  | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inr (cleanKPQ_P0Index i)
  | Sum.inr (Sum.inl (Sum.inr i)) => Sum.inr (cleanKPQ_P0ppIndex i)
  | Sum.inr (Sum.inr i) => Sum.inr (cleanKPQ_P1Index i)

/-- The clean live coordinate hit by each third-factor `K₃` source coordinate, using the
**`Q`-copy convention** for the three `(p+q)` blocks.  The four `A` blocks are as in
`eq29ClearedK3TargetP`; only the `PQ` source rows are read at their matched `Q` copy. -/
def eq29ClearedK3TargetQ
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => Sum.inl (cleanKAYZ_A1Index i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => Sum.inl (cleanKAYZ_A2Index i)
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (cleanKAYZ_A3Index i)
  | Sum.inl (Sum.inr i) => Sum.inl (cleanKAYZ_A4Index i)
  | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inr (cleanKPQ_Q0Index i)
  | Sum.inr (Sum.inl (Sum.inr i)) => Sum.inr (cleanKPQ_Q0ppIndex i)
  | Sum.inr (Sum.inr i) => Sum.inr (cleanKPQ_Q1Index i)

/-- The third-factor `P`-copy target map embeds its seven source blocks. -/
theorem eq29ClearedK3TargetP_injective
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (eq29ClearedK3TargetP
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)) := by
  intro a b h
  rcases a with (((a | a) | a) | a) | ((a | a) | a) <;>
    rcases b with (((b | b) | b) | b) | ((b | b) | b) <;>
      simp [eq29ClearedK3TargetP, cleanKAYZ_A1Index,
        cleanKAYZ_A2Index, cleanKAYZ_A3Index, cleanKAYZ_A4Index,
        cleanKPQ_P0Index, cleanKPQ_P0ppIndex, cleanKPQ_P1Index] at h ⊢ <;>
        assumption

/-- The preimage under `data.blockSplitEquiv` of the `K₃` `P`-copy target of the `P0`
coordinate `j` is `data.sourceP0 j`.  This is the `P0` case of the first-row routing
`data.m1Routing` (`m1K1SourceCoord_blockSplitEquiv_symm`). -/
theorem Basis26.NormalForm.blockSplitEquiv_symm_K3TargetP_P0
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (j : Fin data.HN.carriers.psi7a) :
    data.blockSplitEquiv.symm
        (Sum.inr (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inl j))))) =
      data.sourceP0 j := by
  have h :=
    m1K1SourceCoord_blockSplitEquiv_symm data.blockSplitEquiv data.sourceP0
      data.sourceP0pp data.sourceP1 data.sourceY1 data.sourceY2 data.sourceY5
      data.sourceY6 data.m1Routing (Sum.inr (Sum.inl (Sum.inl j)))
  unfold Eq29.AmbientSourceIndex NormalForm.BlockCounts.firstThreeIntersectionCount
    NormalForm.BlockCounts.fourwiseIntersectionCount at h
  simpa [eq29ClearedK3TargetP, eq29ClearedK1Target, m1K1SourceCoord]
    using h

/-- The preimage under `data.blockSplitEquiv` of the `K₃` `P`-copy target of the `P0''`
coordinate `j` is `data.sourceP0pp j`. -/
theorem Basis26.NormalForm.blockSplitEquiv_symm_K3TargetP_P0pp
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (j : Fin data.HN.carriers.d0Right) :
    data.blockSplitEquiv.symm
        (Sum.inr (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inr j))))) =
      data.sourceP0pp j := by
  have h :=
    m1K1SourceCoord_blockSplitEquiv_symm data.blockSplitEquiv data.sourceP0
      data.sourceP0pp data.sourceP1 data.sourceY1 data.sourceY2 data.sourceY5
      data.sourceY6 data.m1Routing (Sum.inr (Sum.inl (Sum.inr j)))
  unfold Eq29.AmbientSourceIndex NormalForm.BlockCounts.firstThreeIntersectionCount
    NormalForm.BlockCounts.fourwiseIntersectionCount at h
  simpa [eq29ClearedK3TargetP, eq29ClearedK1Target, m1K1SourceCoord]
    using h

/-- The preimage under `data.blockSplitEquiv` of the `K₃` `P`-copy target of the `P1`
coordinate `j` is `data.sourceP1 j`. -/
theorem Basis26.NormalForm.blockSplitEquiv_symm_K3TargetP_P1
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (j : Fin data.HN.carriers.delta1) :
    data.blockSplitEquiv.symm
        (Sum.inr (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr j)))) =
      data.sourceP1 j := by
  have h :=
    m1K1SourceCoord_blockSplitEquiv_symm data.blockSplitEquiv data.sourceP0
      data.sourceP0pp data.sourceP1 data.sourceY1 data.sourceY2 data.sourceY5
      data.sourceY6 data.m1Routing (Sum.inr (Sum.inr j))
  unfold Eq29.AmbientSourceIndex NormalForm.BlockCounts.firstThreeIntersectionCount
    NormalForm.BlockCounts.fourwiseIntersectionCount at h
  simpa [eq29ClearedK3TargetP, eq29ClearedK1Target, m1K1SourceCoord]
    using h

/--
The dual action of `eq29ClearedK3Map` at a `P`-copy target coordinate
returns the corresponding source frequency.  Mirrors
`dualFrequencyAction_eq29ClearedK1Map_target`; it follows from the row-coefficient facts
`eq29ClearedK3Rows_*_coeff_one` and `eq29ClearedK3Rows_*_coeff_zero_of_ne`. -/
theorem dualFrequencyAction_eq29ClearedK3Map_targetP
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (k0 :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1) :
    dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T
        (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k0) =
      T k0 := by
  rcases k0 with (((k0 | k0) | k0) | k0) | ((k0 | k0) | k0)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_A1] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A1 k0)
        (eq29ClearedK3Rows_A1_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A1_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_A2] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A2 k0)
        (eq29ClearedK3Rows_A2_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A2_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_A3] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A3 k0)
        (eq29ClearedK3Rows_A3_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A3_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_A4] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A4 k0)
        (eq29ClearedK3Rows_A4_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A4_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_PQ0] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_PQ0 k0)
        (eq29ClearedK3Rows_PQ0_P0_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_PQ0_P0_coeff_zero_of_ne sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_PQ0pp] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_PQ0pp k0)
        (eq29ClearedK3Rows_PQ0pp_P0pp_coeff_one sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_PQ0pp_P0pp_coeff_zero_of_ne sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetP,
      eq29ClearedK3_PQ1] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_PQ1 k0)
        (eq29ClearedK3Rows_PQ1_P1_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_PQ1_P1_coeff_zero_of_ne sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)

/--
The dual action of `eq29ClearedK3Map` at a `Q`-copy target coordinate
returns the same source frequency as at the `P` copy.  This is the coefficient-map form of the
paper's `p+q` rows: the last three `K₃` rows have coefficient `1` on both
their `P` and `Q` live coordinates.
-/
theorem dualFrequencyAction_eq29ClearedK3Map_targetQ
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (k0 :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1) :
    dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T
        (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k0) =
      T k0 := by
  rcases k0 with (((k0 | k0) | k0) | k0) | ((k0 | k0) | k0)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_A1] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A1 k0)
        (eq29ClearedK3Rows_A1_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A1_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_A2] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A2 k0)
        (eq29ClearedK3Rows_A2_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A2_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_A3] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A3 k0)
        (eq29ClearedK3Rows_A3_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A3_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_A4] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_A4 k0)
        (eq29ClearedK3Rows_A4_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_A4_coeff_zero_of_ne sigma1 sigma2
          sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_PQ0] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_PQ0 k0)
        (eq29ClearedK3Rows_PQ0_Q0_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_PQ0_Q0_coeff_zero_of_ne sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_PQ0pp] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_PQ0pp k0)
        (eq29ClearedK3Rows_PQ0pp_Q0pp_coeff_one sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_PQ0pp_Q0pp_coeff_zero_of_ne sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)
  · simpa [eq29ClearedK3Map, eq29ClearedK3TargetQ,
      eq29ClearedK3_PQ1] using
      dualFrequencyAction_frequencyCombination_eq_of_row_coeffs
        (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T _ (eq29ClearedK3_PQ1 k0)
        (eq29ClearedK3Rows_PQ1_Q1_coeff_one sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k0)
        (fun k hk => eq29ClearedK3Rows_PQ1_Q1_coeff_zero_of_ne sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 k0 k hk)

/--
The `K₃` coefficient map `eq29ClearedK3Map` has identical dual-frequency readouts at
the matched `P`-copy and `Q`-copy targets of every source block.  The corresponding statement
for the form-(18) coefficient map is `Basis26.NormalForm.reprCoeffMapFun_two_matchedPQCopies`.
-/
theorem dualFrequencyAction_eq29ClearedK3Map_targetP_eq_targetQ
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (k0 :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1) :
    dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T
        (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k0) =
      dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T
        (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k0) := by
  rw [dualFrequencyAction_eq29ClearedK3Map_targetP,
    dualFrequencyAction_eq29ClearedK3Map_targetQ]

/--
**The matched `P`/`Q` copies of `M₃` in equation (26).**

The third-row coefficient map `reprCoeffMapFun 2` agrees on the
matched `P`-copy and `Q`-copy live coordinates of the three `(p+q)` `K₃` blocks.
This is the row content of equation (26):

`M₃ = ..., p_{Δ₀'} + q_{Δ₀'}, p_{Δ₀''} + q_{Δ₀''}, p_{Δ₁} + q_{Δ₁}, ...`,

i.e. the two coordinates are the same linear coefficient of the single diagonal `(p+q)` row,
not merely both allowed to be nonzero.

The proof unfolds `reprCoeffMapFun`, `eq29ClearedK3TargetP` and `eq29ClearedK3TargetQ` in the
field `m3MatchedPQCopies` of `Basis26.NormalForm`, which the construction obtains from
`Basis26.RoutingData.matchedPQRoutes` and `Basis26.thirdRow_repr_matchedPQ_of_routes`. -/
theorem Basis26.NormalForm.reprCoeffMapFun_two_matchedPQCopies
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (T : Fin i → F2) :
    (∀ j : Fin data.HN.carriers.psi7a,
      data.reprCoeffMapFun 2 T
          (data.blockSplitEquiv.symm
            (Sum.inr
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inl j))))))
        =
      data.reprCoeffMapFun 2 T
          (data.blockSplitEquiv.symm
            (Sum.inr
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inl j))))))) ∧
    (∀ j : Fin data.HN.carriers.d0Right,
      data.reprCoeffMapFun 2 T
          (data.blockSplitEquiv.symm
            (Sum.inr
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inr j))))))
        =
      data.reprCoeffMapFun 2 T
          (data.blockSplitEquiv.symm
            (Sum.inr
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inr j))))))) ∧
    (∀ j : Fin data.HN.carriers.delta1,
      data.reprCoeffMapFun 2 T
          (data.blockSplitEquiv.symm
            (Sum.inr
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr j)))))
        =
      data.reprCoeffMapFun 2 T
          (data.blockSplitEquiv.symm
            (Sum.inr
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr j)))))) := by
  rcases data.m3MatchedPQCopies T with ⟨hP0Q0, hP0ppQ0pp, hP1Q1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simpa [Basis26.NormalForm.reprCoeffMapFun,
      Basis26.NormalForm.reprCoeffMap,
      eq29ClearedK3TargetP, eq29ClearedK3TargetQ] using
      hP0Q0 j
  · intro j
    simpa [Basis26.NormalForm.reprCoeffMapFun,
      Basis26.NormalForm.reprCoeffMap,
      eq29ClearedK3TargetP, eq29ClearedK3TargetQ] using
      hP0ppQ0pp j
  · intro j
    simpa [Basis26.NormalForm.reprCoeffMapFun,
      Basis26.NormalForm.reprCoeffMap,
      eq29ClearedK3TargetP, eq29ClearedK3TargetQ] using
      hP1Q1 j

/--
The third-factor equation (29) coefficient map is injective on its seven
`P`-copy source blocks.  The source value is recovered by reading the dual
action at the corresponding `eq29ClearedK3TargetP` coordinate.
-/
theorem dualFrequencyAction_eq29ClearedK3Map_injective
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) (V := V)) := by
  intro T1 T2 h
  funext k0
  have hk := congrFun h
    (eq29ClearedK3TargetP (phi5 := phi5) (phi6 := phi6) k0)
  rw [dualFrequencyAction_eq29ClearedK3Map_targetP,
    dualFrequencyAction_eq29ClearedK3Map_targetP] at hk
  exact hk

/--
**The `K₃` source read-off map (`P`-copy convention).**  Projects `reprCoeffMapFun 2`
onto the seven `K₃` source blocks (`A1, A2, A3, A4, (p+q)_{Δ₀'}, (p+q)_{Δ₀''}, (p+q)_{Δ₁}`)
by reading the form-(18) repr at the `P`-copy live coordinate named by
`eq29ClearedK3TargetP`.  Mirrors `m1K1SourceMap`. -/
noncomputable def Basis26.NormalForm.m3K3SourceMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun k => data.blockSplitEquiv.symm (Sum.inr
      (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)))).comp
    (data.reprCoeffMapFun 2)

/--
**The `M₃` live-coordinate coefficient map.**  The live projection of the
repr coefficient map `reprCoeffMapFun 2`.  Mirrors `m1LiveCoeffMap`. -/
noncomputable def Basis26.NormalForm.m3LiveCoeffMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun live => data.blockSplitEquiv.symm (Sum.inr live))).comp
    (data.reprCoeffMapFun 2)

/-- The dual-frequency action of `m3LiveCoeffMap` on a source tuple `T` reads
the dual action of `reprCoeffMapFun 2` at the named live ambient coordinate.
Mirrors `dualFrequencyAction_m1LiveCoeffMap_apply`. -/
theorem Basis26.NormalForm.dualFrequencyAction_m3LiveCoeffMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (live : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    dualFrequencyAction data.m3LiveCoeffMap T live =
      dualFrequencyAction (data.reprCoeffMapFun 2) T
        (data.blockSplitEquiv.symm (Sum.inr live)) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.m3LiveCoeffMap,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]

open Boolean
/-- The cleared `K₃` map vanishes outside its four `A` blocks and three matched `P`/`Q` pairs. -/
theorem eq29ClearedK3Map_eq_zero_of_not_liveIsM3
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (w : Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 → F2)
    (c : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1)
    (hnot : ¬ Eq29.liveIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 c) :
    eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 w c = 0 := by
  rw [← dualFrequencyAction_eq_linearMap_apply]
  apply dualFrequencyAction_frequencyCombination_eq_zero_of_row_coeffs
  intro k
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  all_goals
    simp only [eq29ClearedK3Rows, Pi.single_apply, Pi.add_apply]
  · have hne : c ≠ Sum.inl (cleanKAYZ_A1Index k) := by
      intro h
      exact hnot (Or.inl ⟨k, h⟩)
    simp [hne]
  · have hne : c ≠ Sum.inl (cleanKAYZ_A2Index k) := by
      intro h
      exact hnot (Or.inr (Or.inl ⟨k, h⟩))
    simp [hne]
  · have hne : c ≠ Sum.inl (cleanKAYZ_A3Index k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inl ⟨k, h⟩)))
    simp [hne]
  · have hne : c ≠ Sum.inl (cleanKAYZ_A4Index k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h⟩))))
    simp [hne]
  · have hp : c ≠ Sum.inr (cleanKPQ_P0Index k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h⟩)))))
    have hq : c ≠ Sum.inr (cleanKPQ_Q0Index k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h⟩))))))
    simp [hp, hq]
  · have hp : c ≠ Sum.inr (cleanKPQ_P0ppIndex k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨k, h⟩)))))))
    have hq : c ≠ Sum.inr (cleanKPQ_Q0ppIndex k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨k, h⟩))))))))
    simp [hp, hq]
  · have hp : c ≠ Sum.inr (cleanKPQ_P1Index k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨k, h⟩)))))))))
    have hq : c ≠ Sum.inr (cleanKPQ_Q1Index k) := by
      intro h
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨k, h⟩)))))))))
    simp [hp, hq]

open Fourier.NormalForm in
/-- If `data.ReadsM3Block` holds, the `M₃` live coefficient map factors as
`eq29ClearedK3Map ∘ m3K3SourceMap`, through the seven diagonal `K₃` source rows. -/
theorem m3LiveCoeffMap_eq_K3Map_comp
    (data : Basis26.NormalForm A)
    (hM3 : data.ReadsM3Block) :
    data.m3LiveCoeffMap =
      (eq29ClearedK3Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).comp data.m3K3SourceMap := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  let K3 := eq29ClearedK3Map data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1
  have honP : ∀ w k,
      K3 w
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) = w k := by
    intro w k
    dsimp only [K3]
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK3Map_targetP]
  have honQ : ∀ w k,
      K3 w
          (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) = w k := by
    intro w k
    dsimp only [K3]
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK3Map_targetQ]
  refine LinearMap.ext fun v => funext fun c => ?_
  rw [LinearMap.comp_apply]
  change data.m3LiveCoeffMap v c = K3 (data.m3K3SourceMap v) c
  by_cases hc : Eq29.liveIsM3 data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 c
  · rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ |
      ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_A1 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_A1 k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_A2 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_A2 k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_A3 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_A3 k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_A4 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_A4 k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_PQ0 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_PQ0 k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetQ (eq29ClearedK3_PQ0 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetQ (eq29ClearedK3_PQ0 k))
      rw [honQ]
      exact (data.reprCoeffMapFun_two_matchedPQCopies v).1 k |>.symm
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_PQ0pp k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_PQ0pp k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetQ (eq29ClearedK3_PQ0pp k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetQ (eq29ClearedK3_PQ0pp k))
      rw [honQ]
      exact (data.reprCoeffMapFun_two_matchedPQCopies v).2.1 k |>.symm
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetP (eq29ClearedK3_PQ1 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetP (eq29ClearedK3_PQ1 k))
      rw [honP]
      rfl
    · change data.m3LiveCoeffMap v
          (eq29ClearedK3TargetQ (eq29ClearedK3_PQ1 k)) =
        K3 (data.m3K3SourceMap v)
          (eq29ClearedK3TargetQ (eq29ClearedK3_PQ1 k))
      rw [honQ]
      exact (data.reprCoeffMapFun_two_matchedPQCopies v).2.2 k |>.symm
  · rw [eq29ClearedK3Map_eq_zero_of_not_liveIsM3 _ c hc]
    have hnotM3 : data.blockSplitEquiv.symm (Sum.inr c) ∉ data.M3Block := by
      intro hM3
      exact hc (data.m3LiveSupport c hM3)
    have hsupp := hM3 v
    have hrepr :
        data.form18Basis.repr (data.HN.coeffMap 2 v)
          (data.blockSplitEquiv.symm (Sum.inr c)) = 0 := by
      by_contra hne
      exact hnotM3 (hsupp (Finsupp.mem_support_iff.mpr hne))
    have hzero :
        data.reprCoeffMapFun 2 v (data.blockSplitEquiv.symm (Sum.inr c)) = 0 := by
      simpa [Basis26.NormalForm.reprCoeffMapFun,
        Basis26.NormalForm.reprCoeffMap] using hrepr
    simpa [Basis26.NormalForm.m3LiveCoeffMap,
      LinearMap.comp_apply, LinearMap.funLeft_apply] using hzero


end

end Grassmann.Pseudorandom
