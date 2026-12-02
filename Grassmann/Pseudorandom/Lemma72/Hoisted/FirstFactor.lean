import Grassmann.Pseudorandom.Lemma72.Hoisted.TermOne

/-!
# The first-row factor with the `r13` block in the key

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. In the first term `Term₁` of equation (30), which pairs `λ₁` (matrix
`M₁`) with `λ₃` (matrix `M₃`), the first-row (`M₁`) factor averages over six private static
batches `r13, ΔTail, Ω₁, Ω₂, v, Γ̄`. Here the *static* coordinates are those of basis (26) held
fixed while the live variables `K₁, …, K₄` of §7 are Fourier-expanded; a static coordinate is
*private* to `M₁` when only that factor reads it; `r13` is the block count `|r(1) \ r(3)|` of
`NormalForm.Blocks`, `ΔTail` indexes `Δ₂ ∪ … ∪ Δ_m` and `Γ̄` the `u` variables outside the
`A₁₂` pivots. In the *hoisted* form treated here the `Fin r13` block `ρ` is moved out
of that average into the conditioning key `(common, ρ)`, and the factor averages over the
remaining five batches only. In the Lemma 3.20 chart `[prefix : s][Qt : t][roles : p + q]`
(`Qt` is the block of private batches, playing the `t`-block of Lemma 3.20, and the roles are the
frequency blocks of equation (29): the shared `(W, Y, D)` and the left `(Q, N, P, T)`) this moves
the `r13` source rows from the `Qt` block into the prefix. Since `r13` is the first block of the
six-batch `Qt`, the row order is unchanged and only the bracketing differs:

```text
six-batch:  [ s ][ r13 | deltaTail omega1 omega2 v gammaBar ][ p + q ]
hoisted:    [ s + r13 ][ deltaTail omega1 omega2 v gammaBar ][ p + q ]
```

Lemma 3.20 is uniform in the prefix, so it applies with the longer prefix and the shorter `Qt`.
The exponent loses the `r13` summand and becomes `FourWiseGeneral.termOneDim 0 …`, which is the
paper's `d₁`: the count `v` already contains the paper's `|r(1)\r(3)|`, so the six-batch
`termOneDim` counts `r13` in addition to the full `v`. The Lemma 7.4 dimension identity holds at
`r13 := 0, r3 := rRows` (`term_dims_add_rows_eq_two_ambient_hoisted`). Statements "under `hb`"
assume `hb : data.form18Basis = data.migratedForm18Basis`, i.e. that the form-(18) basis is basis
(26) indexed by the form-(18) variable names.

## Main results

* `MainTheorem.Eq30.m1HoistedPrivateChartPresentation`: at a fixed key `(common, ρ)` and shared
  frequency, the first-row coefficient square is the squared Lemma 3.20 prefix coefficient at a
  fixed prefix, with the `Qt` argument a fixed translate plus a bijective image `E` of the five
  private batches.
* `MainTheorem.Eq30.firstHoistedConditionalSquareMass_le_final`: the first-row conditional mass
  at every key is at most the Lemma 3.20 bound with exponent `d₁`.

The chart presentation rests on three facts, labelled in the section headers: (α) the readout
`D = m1FinalPrivateReadoutEquiv` of the private batches reads exactly `ρ` at the `r13` row;
(β) the five private `Qt` source rows form the hoisted `Qt` window, in order; (γ) `D` restricted
to the five private batches is a bijection `E = hoistedPrivateReadoutEquiv` onto the hoisted `Qt`
assignments. The proof of `m1HoistedChartFiber` proceeds in steps referred to below: (1) split the
static assignment into a key part and a private part; (2) write the first-row coefficient as a
restricted-row coefficient; (3) express the private static shift through `D`; (4) place the role
values and the shifts in the three windows; (5) identify the result with the Lemma 3.20 prefix
coefficient.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-! ## The Lemma-7.4 row count at the hoisted counts -/

/-- **The Lemma 7.4 row identity at the hoisted counts.** The four-wise identity
`FourWiseGeneral.term_dims_add_rows_eq_two_ambient` at `r13 := 0, r3 := rRows` (every removed-row
atom lies in the row space of `M₃`) and, for the second term, `r24 := 0, r2 := rRows`. -/
theorem FourWiseGeneral.term_dims_add_rows_eq_two_ambient_hoisted
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    (hpsi : psi7a = d0Left) :
    FourWiseGeneral.termOneDim 0 deltaTail omega1 omega2 v gammaBar sigma1
        sigma2 d0Right psi7a delta1 phi5 phi6 +
        FourWiseGeneral.thirdInputRows g rRows sigma1 sigma2 sigma3 sigma4
          d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w +
        FourWiseGeneral.termTwoDim 0 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
        FourWiseGeneral.secondInputRows g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
      2 *
        FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
          omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a psi7b :=
  FourWiseGeneral.term_dims_add_rows_eq_two_ambient
    (r13 := 0) (r3 := rRows) (r24 := 0) (r2 := rRows) (by omega) (by omega) hpsi

/-! ## The hoisted Lemma-3.20 chart lengths -/

/-- The hoisted `Qt` length: the sizes of the five `M₁`-private static batches
`Δtail, Ω₁, Ω₂, v, Γ̄`, i.e. the six-batch block with the hoisted `r13` batch removed. -/
abbrev termOneHoistedQtLength (data : Basis26.NormalForm A) : ℕ :=
  data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
    data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar

/-- The hoisted prefix length: the prefix length `termOneD1PrefixLength` plus the `r13` rows of
`ρ`. -/
abbrev termOneHoistedPrefixLength (data : Basis26.NormalForm A) : ℕ :=
  termOneD1PrefixLength data + data.HN.carriers.r13

/-- The hoisted lengths `prefix + (Qt + roles)` add up to the `idx.1` source rows. -/
theorem termOneHoistedPrefixRankLayout (data : Basis26.NormalForm A) :
    termOneHoistedPrefixLength data +
        (termOneHoistedQtLength data +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6))) = idx.1 := by
  have h := termOnePrefixRankLayout_data data
  dsimp only [termOneHoistedPrefixLength, termOneHoistedQtLength,
    termOneD1PrefixLength]
  omega

/-- The hoisted source level plus its zoom tail has the ambient length. -/
theorem termOneHoistedPrefixZoomLength (data : Basis26.NormalForm A) :
    (termOneHoistedPrefixLength data +
          (termOneHoistedQtLength data +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
        (l - idx.1) = l := by
  rw [termOneHoistedPrefixRankLayout data]
  omega

/-! ## Where the `Qt` source rows sit in the hoisted layout

The six-batch `Qt` window starts at `termOneD1PrefixLength data`, with `r13` as its first block.
Thus the `ρ` rows are the last `r13` rows of the hoisted prefix, and the remaining five private
blocks form the hoisted `Qt` window in the same row order.
-/

/-- The `Qt` source rows form the block-ordered window starting at
`termOneD1PrefixLength data`. -/
theorem m1FirstRowPhysicalQtSourceRow_val_prefix (data : Basis26.NormalForm A)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    (data.m1FirstRowPhysicalQtSourceRow q : ℕ) =
      termOneD1PrefixLength data + firstInputQtOffset q := by
  have hn2 := data.HN.carriers.r13_eq_n2
  rw [data.m1FirstRowPhysicalQtSourceRow_val q]
  dsimp only [termOneD1PrefixLength]
  omega

/-- The `ρ`-rows are the last `r13` rows of the hoisted prefix. -/
theorem m1FirstRowPhysicalQtSourceRow_r13_lt_hoistedPrefix
    (data : Basis26.NormalForm A) (i : Fin data.HN.carriers.n2) :
    (data.m1FirstRowPhysicalQtSourceRow
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) : ℕ) <
      termOneHoistedPrefixLength data := by
  have hn2 := data.HN.carriers.r13_eq_n2
  have hi := i.isLt
  rw [m1FirstRowPhysicalQtSourceRow_val_prefix]
  simp only [firstInputQtOffset]
  dsimp only [termOneHoistedPrefixLength]
  omega

/-- The five private `Qt` blocks land exactly in the hoisted `Qt`
window `[termOneHoistedPrefixLength, + termOneHoistedQtLength)`. -/
theorem m1FirstRowPhysicalQtSourceRow_nonR13_mem_hoistedQtWindow
    (data : Basis26.NormalForm A)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar)
    (hq : ∀ i : Fin data.HN.carriers.n2,
      q ≠ Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) :
    termOneHoistedPrefixLength data ≤
        (data.m1FirstRowPhysicalQtSourceRow q : ℕ) ∧
      (data.m1FirstRowPhysicalQtSourceRow q : ℕ) <
        termOneHoistedPrefixLength data + termOneHoistedQtLength data := by
  have hn2 := data.HN.carriers.r13_eq_n2
  rw [m1FirstRowPhysicalQtSourceRow_val_prefix]
  dsimp only [termOneHoistedPrefixLength, termOneHoistedQtLength]
  rcases q with ((((i | i) | i) | i) | i) | i
  · exact absurd rfl (hq i)
  · have hi := i.isLt
    simp only [firstInputQtOffset]
    omega
  · have hi := i.isLt
    simp only [firstInputQtOffset]
    omega
  · have hi := i.isLt
    simp only [firstInputQtOffset]
    omega
  · have hi := i.isLt
    simp only [firstInputQtOffset]
    omega
  · have hi := i.isLt
    simp only [firstInputQtOffset]
    omega

/-! ## (β), part 1: the five private `Qt` batches as a contiguous window

The six-batch `Qt` index type `FirstInputQtIndex r13 …` has the `r13` batch as its first summand.
Dropping it leaves the five private batches, which (by `firstInputQtOffset`) occupy the offsets
`[r13, r13 + termOneHoistedQtLength)` in order. The definitions below name this index type and
its contiguous order, so that the hoisted `Qt` window of the Lemma 3.20 chart is indexed by
`Fin (termOneHoistedQtLength data)`. -/

/-- The index type of the five private `Qt` batches: the six-batch first-row `Qt` index type
with the `r13` batch removed. -/
abbrev HoistedQtIndex (deltaTail omega1 omega2 v gammaBar : ℕ) :=
  ((((Fin deltaTail ⊕ Fin omega1) ⊕ Fin omega2) ⊕ Fin v) ⊕ Fin gammaBar)

/-- Offset of a hoisted `Qt` row inside its own contiguous window, in the same
paper order `Δtail, Ω₁, Ω₂, v, Γ̄` that `firstInputQtOffset` uses. -/
def hoistedQtOffset {deltaTail omega1 omega2 v gammaBar : ℕ} :
    HoistedQtIndex deltaTail omega1 omega2 v gammaBar → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => deltaTail + i
  | Sum.inl (Sum.inl (Sum.inr i)) => deltaTail + omega1 + i
  | Sum.inl (Sum.inr i) => deltaTail + omega1 + omega2 + i
  | Sum.inr i => deltaTail + omega1 + omega2 + v + i

theorem hoistedQtOffset_lt {deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : HoistedQtIndex deltaTail omega1 omega2 v gammaBar) :
    hoistedQtOffset q < deltaTail + omega1 + omega2 + v + gammaBar := by
  rcases q with (((i | i) | i) | i) | i <;>
    · have := i.isLt
      simp only [hoistedQtOffset]
      omega

theorem hoistedQtOffset_injective {deltaTail omega1 omega2 v gammaBar : ℕ} :
    Function.Injective
      (hoistedQtOffset (deltaTail := deltaTail) (omega1 := omega1)
        (omega2 := omega2) (v := v) (gammaBar := gammaBar)) := by
  intro a b h
  rcases a with (((i | i) | i) | i) | i <;>
    rcases b with (((j | j) | j) | j) | j <;>
      · have hi := i.isLt
        have hj := j.isLt
        simp only [hoistedQtOffset, Sum.inl.injEq, Sum.inr.injEq,
          Fin.ext_iff] at h ⊢
        omega

/-- The five private `Qt` batches in their contiguous window order. -/
noncomputable def hoistedQtEquiv {deltaTail omega1 omega2 v gammaBar : ℕ} :
    HoistedQtIndex deltaTail omega1 omega2 v gammaBar ≃
      Fin (deltaTail + omega1 + omega2 + v + gammaBar) := by
  refine Equiv.ofBijective
    (fun q => (⟨hoistedQtOffset q, hoistedQtOffset_lt q⟩ :
      Fin (deltaTail + omega1 + omega2 + v + gammaBar))) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => hoistedQtOffset_injective (Fin.mk.inj h), ?_⟩
  simp [HoistedQtIndex]

@[simp] theorem hoistedQtEquiv_apply {deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : HoistedQtIndex deltaTail omega1 omega2 v gammaBar) :
    (hoistedQtEquiv q : ℕ) = hoistedQtOffset q := by
  simp [hoistedQtEquiv]

/-- The inclusion of the five private batches into the six-batch `Qt` index type. -/
def hoistedQtInclusion {r13 deltaTail omega1 omega2 v gammaBar : ℕ} :
    HoistedQtIndex deltaTail omega1 omega2 v gammaBar →
      FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inl (Sum.inr i))
  | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr i)
  | Sum.inr i => Sum.inr i

/-- The inclusion shifts the contiguous offset by exactly the hoisted `r13`
block length: the five private batches are the window `[r13, r13 + t)`. -/
theorem firstInputQtOffset_hoistedQtInclusion
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : HoistedQtIndex deltaTail omega1 omega2 v gammaBar) :
    firstInputQtOffset
        (hoistedQtInclusion (r13 := r13) q) = r13 + hoistedQtOffset q := by
  rcases q with (((i | i) | i) | i) | i <;>
    simp only [hoistedQtInclusion, firstInputQtOffset, hoistedQtOffset] <;>
    omega

theorem hoistedQtInclusion_injective
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ} :
    Function.Injective
      (hoistedQtInclusion (r13 := r13) (deltaTail := deltaTail)
        (omega1 := omega1) (omega2 := omega2) (v := v)
        (gammaBar := gammaBar)) := by
  intro a b h
  apply hoistedQtOffset_injective
  have := congrArg (firstInputQtOffset (r13 := r13)) h
  rw [firstInputQtOffset_hoistedQtInclusion,
    firstInputQtOffset_hoistedQtInclusion] at this
  omega

/-- The included private batches never hit the hoisted `r13` batch. -/
theorem hoistedQtInclusion_ne_r13
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : HoistedQtIndex deltaTail omega1 omega2 v gammaBar)
    (i : Fin r13) :
    hoistedQtInclusion (r13 := r13) q ≠
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) := by
  rcases q with (((j | j) | j) | j) | j <;> simp [hoistedQtInclusion]

/-- **(β), row positions.** The five private `Qt` source rows are the hoisted `Qt` window
`[termOneHoistedPrefixLength, + t)`, in the window's own order. This refines
`m1FirstRowPhysicalQtSourceRow_nonR13_mem_hoistedQtWindow` from membership to the exact
position. -/
theorem m1FirstRowPhysicalQtSourceRow_hoistedQtInclusion
    (data : Basis26.NormalForm A)
    (q : HoistedQtIndex data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar) :
    (data.m1FirstRowPhysicalQtSourceRow
        (hoistedQtInclusion (r13 := data.HN.carriers.n2) q) : ℕ) =
      termOneHoistedPrefixLength data + hoistedQtOffset q := by
  have hn2 := data.HN.carriers.r13_eq_n2
  rw [m1FirstRowPhysicalQtSourceRow_val_prefix,
    firstInputQtOffset_hoistedQtInclusion]
  dsimp only [termOneHoistedPrefixLength]
  omega

/-- The six-batch `Qt` assignment space splits as the hoisted `ρ` block plus
the five private batches. -/
def firstInputQtSplitEquiv {r13 deltaTail omega1 omega2 v gammaBar : ℕ}
    (V : Type v) :
    (FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar → V) ≃
      ((Fin r13 → V) ×
        (HoistedQtIndex deltaTail omega1 omega2 v gammaBar → V)) where
  toFun f :=
    (fun i => f (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))),
      fun q => f (hoistedQtInclusion q))
  invFun p := fun q =>
    match q with
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) => p.1 i
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
        p.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
        p.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    | Sum.inl (Sum.inl (Sum.inr i)) => p.2 (Sum.inl (Sum.inl (Sum.inr i)))
    | Sum.inl (Sum.inr i) => p.2 (Sum.inl (Sum.inr i))
    | Sum.inr i => p.2 (Sum.inr i)
  left_inv f := by
    funext q
    rcases q with ((((i | i) | i) | i) | i) | i <;> rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext q
    rcases q with (((i | i) | i) | i) | i <;> rfl

/-! ## The hoisted prefix first factor -/

/-- The first-row factor of the first term at a hoisted prefix `a` (which includes the `ρ`
rows) and the five-batch `Qt`: the restricted Fourier mass `lemma320RestrictedFourierMass` of the
Lemma 3.20 prefix function at the shared frequency `(W, Y, D)`. -/
noncomputable def termOneHoistedPrefixFirstFactor
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneHoistedPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  lemma320RestrictedFourierMass B
    (lemma320PrefixFunction
      (s := termOneHoistedPrefixLength data)
      (t := termOneHoistedQtLength data)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
        data.HN.carriers.d0Right)
      (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
        data.HN.carriers.phi5 + data.HN.carriers.phi6)
      (n := l - idx.1)
      (recastTupleFunction (termOneHoistedPrefixZoomLength data) F) a)
    (Fin.append (Fin.append shared.W shared.Y) shared.D)

/-- The sum over left frequencies `(Q, N, P, T)` of the squared prefix Fourier coefficient, at a
fixed hoisted prefix, a fixed five-batch `Qt` value and a fixed shared frequency `(W, Y, D)`. -/
noncomputable def termOneHoistedPrefixTailFiberMass
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneHoistedPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (Qt : Fin (termOneHoistedQtLength data) → V) : ℝ :=
  ∑ left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
    (prefixFourierCoefficientFunction B
      (lemma320PrefixFunction
        (s := termOneHoistedPrefixLength data)
        (t := termOneHoistedQtLength data)
        (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right)
        (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)
        (n := l - idx.1)
        (recastTupleFunction (termOneHoistedPrefixZoomLength data) F) a)
      (Fin.append (termOneSharedTail shared) (termOneLeftTail left)) Qt) ^ 2

/-- The hoisted prefix first factor is the average of `termOneHoistedPrefixTailFiberMass` over
the five-batch `Qt` values; the same argument as
`termOneD1PrefixFirstFactor_eq_avg_prefixTailFiberMass`. -/
theorem termOneHoistedPrefixFirstFactor_eq_avg_prefixTailFiberMass
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneHoistedPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneHoistedPrefixFirstFactor data B F a shared =
      Probability.avg (termOneHoistedPrefixTailFiberMass data B F a shared) := by
  classical
  unfold termOneHoistedPrefixFirstFactor lemma320RestrictedFourierMass
  unfold termOneHoistedPrefixTailFiberMass
  apply Probability.avg_eq_of_const
  intro Qt
  exact (sum_termOneLeft_append_eq_sum data.HN.carriers.psi7a
    data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6
    (fun leftTail =>
      (prefixFourierCoefficientFunction B
        (lemma320PrefixFunction
          (recastTupleFunction (termOneHoistedPrefixZoomLength data) F) a)
        (Fin.append (termOneSharedTail shared) leftTail) Qt) ^ 2)).symm

/-- **Lemma 3.20 at the hoisted cut.** If `F` is `0/1`-valued, basis invariant and
`HPseudorandom F idx.1 eps`, `idx.1 < l` and `B` is orthogonal, then for every hoisted prefix the
hoisted prefix first factor is at most `lemma320FinalBound idx.1 (termOneDim 0 … * l) eps`. This
is `lemma320PrefixFunction_le_final` applied as in `termOneD1PrefixFirstFactor_le_final`, with
the longer prefix and the shorter `Qt`; the exponent is the paper's `d₁`. -/
theorem termOneHoistedPrefixFirstFactor_le_final
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) {eps : ℝ}
    (hpr : HPseudorandom F idx.1 eps) (hidx : idx.1 < l)
    (a : HVertex (Fin (termOneHoistedPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneHoistedPrefixFirstFactor data B F a shared ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim 0
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6 * l) eps := by
  let s := termOneHoistedPrefixLength data
  let t := termOneHoistedQtLength data
  let p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
    data.HN.carriers.d0Right
  let q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
    data.HN.carriers.phi5 + data.HN.carriers.phi6
  let n := l - idx.1
  have hs : s + (t + (p + q)) = idx.1 := termOneHoistedPrefixRankLayout data
  have hlen : (s + (t + (p + q))) + n = l := by
    dsimp only [n]
    rw [hs]
    omega
  have hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n := by omega
  have hF' : BasisInvariant (recastTupleFunction hlen F) :=
    recastTupleFunction_basisInvariant hlen hBasis
  have h01' :
      ∀ x, recastTupleFunction hlen F x = 0 ∨ recastTupleFunction hlen F x = 1 :=
    fun x => h01 _
  have hpr' : HPseudorandom (recastTupleFunction hlen F)
      (s + (t + (p + q))) eps :=
    (HPseudorandom.recastTupleFunction hlen hpr).mono_rank (le_of_eq hs)
  have hfinal := lemma320PrefixFunction_le_final hrn B hB hF' hpr' h01' a
    (Fin.append (Fin.append shared.W shared.Y) shared.D)
  have hdenom :
      lemma320PrefixDenom s t p q n =
        FourWiseGeneral.termOneDim 0
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5
            data.HN.carriers.phi6 * l := by
    have hl : (s + (t + (p + q))) + n = l := hlen
    unfold lemma320PrefixDenom
    rw [hl]
    congr 1
    dsimp only [t, p, q, termOneHoistedQtLength, FourWiseGeneral.termOneDim]
    omega
  change
    lemma320RestrictedFourierMass B
        (lemma320PrefixFunction (recastTupleFunction hlen F) a)
        (Fin.append (Fin.append shared.W shared.Y) shared.D) ≤ _
  have hbound :
      lemma320FinalBound (s + (t + (p + q)))
          (lemma320PrefixDenom s t p q n) eps =
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim 0
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5
            data.HN.carriers.phi6 * l) eps := by
    rw [hs, hdenom]
  exact hfinal.trans_eq hbound

/-! ## The hoisted M₁-private batch and its chart -/

/-- The private first-row batches without the `Fin r13` block (which is part of the key):
`TermOneFirstPrivateRestIndex` (`v ⊕ (Ω₁ ⊕ Ω₂)`), the private `Δ₂ ∪ … ∪ Δ_m` batch and the
final `Γ̄`. -/
abbrev MainTheorem.Eq30.FinalM1HoistedPrivateBatch
    (data : Basis26.NormalForm A) (V : Type v) :=
  ((MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) ×
      MainTheorem.Eq30.FinalStaticDelta data V) ×
    MainTheorem.Eq30.FinalStaticGammaBar data V

/-! ### (α): the `r13` column of the readout `D` is `ρ`

The chart needs the hoisted prefix to be a function of the key `(common, ρ)` alone. The `r13`
row is the first of the six `Qt` rows and lies in the hoisted prefix
(`m1FirstRowPhysicalQtSourceRow_r13_lt_hoistedPrefix`), so the readout
`D = m1FinalPrivateReadoutEquiv` must read `ρ` and nothing else at that row.

The theorem below proves this for every value of the five private batches. Under the hypothesis
`hb`, each selected non-`Γ̄` `Qt` row is a basis-(26) atom
`basis26 (Sum.inl (firstSelectedPrivateStaticIndex … q))`, so the readout at that row is the
coordinate of the static assignment at that atom
(`m1FinalPrivateSelectedReadout_nonGamma_gateOne`); this coordinate is the private `r13` block,
and the final `Γ̄` contributes `0` to every non-`Γ̄` output
(`m1FinalPrivateSelectedReadout_gammaBar_nonGamma`). -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_n2_recombine
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (rho : Fin data.HN.carriers.r13 → V)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (j : Fin data.HN.carriers.n2) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
        ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho values.1.1,
            values.1.2), values.2)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) =
      rho (Fin.cast data.HN.carriers.r13_eq_n2.symm j) := by
  classical
  have hzero :
      ((0 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V),
          (0 : MainTheorem.Eq30.FinalStaticDelta data V)) =
        (0 : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
          MainTheorem.Eq30.FinalStaticDelta data V) := rfl
  have hsplit :
      ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho values.1.1,
              values.1.2), values.2) =
        (((MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho values.1.1,
              values.1.2),
            (0 : MainTheorem.Eq30.FinalStaticGammaBar data V)) +
          ((0 : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
            MainTheorem.Eq30.FinalStaticDelta data V), values.2)) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit, MainTheorem.Eq30.m1FinalPrivateSelectedReadout_add, ← hzero,
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout_gammaBar_nonGamma
      data hnormal,
    add_zero,
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout_nonGamma_gateOne
      data hnormal hb,
    MainTheorem.Eq30.gateOneSelectedAssignmentEquiv_apply]
  rfl

/-- **(α) for the readout equivalence.** At the `r13` `Qt` row, `D` applied to the batch built
from `ρ` and the five private batches is `ρ`. -/
theorem MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_n2_recombine
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (rho : Fin data.HN.carriers.r13 → V)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (j : Fin data.HN.carriers.n2) :
    MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho values.1.1,
            values.1.2), values.2)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) =
      rho (Fin.cast data.HN.carriers.r13_eq_n2.symm j) := by
  rw [MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_apply]
  exact MainTheorem.Eq30.m1FinalPrivateSelectedReadout_n2_recombine
    data hnormal hb rho values j

/-! ### (γ): building `E` from `D` restricted to the five non-`r13` blocks

`D = m1FinalPrivateReadoutEquiv` is a bijection from the six private batches onto the six-block
`Qt` assignments, and by (α) its `r13` column is `ρ`. Reading both sides in the splits
`ρ × (five private batches)` and `r13 × (five Qt blocks)`, `D` is block triangular with a
bijective `ρ`-block, so its five-block part at `ρ = 0` is a bijection; that part is `E`. -/

/-- If a bijection of products has a first component that depends on the first
input alone, through an injective map, then its second component at any fixed
first input is a bijection. -/
theorem bijective_snd_of_prod_bijective
    {X Y X' Y' : Type*} (G : X × Y → X' × Y') (hG : Function.Bijective G)
    (a : X → X') (ha : Function.Injective a)
    (hfst : ∀ p : X × Y, (G p).1 = a p.1) (x0 : X) :
    Function.Bijective (fun y : Y => (G (x0, y)).2) := by
  constructor
  · intro y y' h
    have hfull : G (x0, y) = G (x0, y') :=
      Prod.ext (by rw [hfst, hfst]) h
    exact congrArg Prod.snd (hG.1 hfull)
  · intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := hG.2 (a x0, z)
    have hx : a x = a x0 := by
      have := hfst (x, y)
      rw [hxy] at this
      exact this.symm
    have hxx : x = x0 := ha hx
    subst hxx
    refine ⟨y, ?_⟩
    show (G (x, y)).2 = z
    rw [hxy]

/-- The private first-row batches written as the `ρ` block plus the five private batches; it
uses `termOneFirstPrivateRecombineEquiv` in the first slot. -/
def MainTheorem.Eq30.hoistedBatchSplitEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    ((Fin data.HN.carriers.r13 → V) ×
        MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) ≃
      MainTheorem.Eq30.FinalM1PrivateBatch data V where
  toFun p :=
    ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V p.1 p.2.1.1,
      p.2.1.2), p.2.2)
  invFun q :=
    (((MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).symm
        q.1.1).1,
      ((((MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).symm
          q.1.1).2, q.1.2), q.2))
  left_inv := by
    rintro ⟨rho, ⟨rest, dP⟩, gB⟩
    have h :
        (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).symm
            (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest) =
          (rho, rest) :=
      (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).symm_apply_apply
        (rho, rest)
    simp only [h]
  right_inv := by
    rintro ⟨⟨x, dP⟩, gB⟩
    have h :
        MainTheorem.Eq30.termOneFirstPrivateRecombine data V
            ((MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).symm
              x).1
            ((MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).symm
              x).2 = x :=
      (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V).apply_symm_apply
        x
    simp only [h]

/-- The readout `D`, read in the two splits `ρ × (five private batches)` and
`r13 × (five Qt blocks)`. -/
noncomputable def MainTheorem.Eq30.hoistedReadoutSplit
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    ((Fin data.HN.carriers.r13 → V) ×
        MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) ≃
      ((Fin data.HN.carriers.n2 → V) ×
        (HoistedQtIndex data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar → V)) :=
  ((MainTheorem.Eq30.hoistedBatchSplitEquiv data V).trans
      (MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb).toEquiv).trans
    (firstInputQtSplitEquiv V)

/-- `hoistedBatchSplitEquiv` evaluated (true by `rfl`). -/
theorem MainTheorem.Eq30.hoistedBatchSplitEquiv_apply
    (data : Basis26.NormalForm A) (V : Type v)
    (p : (Fin data.HN.carriers.r13 → V) ×
      MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) :
    MainTheorem.Eq30.hoistedBatchSplitEquiv data V p =
      ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V p.1 p.2.1.1,
        p.2.1.2), p.2.2) :=
  rfl

/-- The `ρ` column of `hoistedReadoutSplit`. It is proved by `simp only` rather than `rfl`, so
that the `LinearEquiv.ofBijective` inside `m1FinalPrivateReadoutEquiv` is not unfolded by a
definitional-equality check. -/
theorem MainTheorem.Eq30.hoistedReadoutSplit_fst_apply
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (p : (Fin data.HN.carriers.r13 → V) ×
      MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (j : Fin data.HN.carriers.n2) :
    (MainTheorem.Eq30.hoistedReadoutSplit data hnormal hb p).1 j =
      MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        (MainTheorem.Eq30.hoistedBatchSplitEquiv data V p)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) := by
  simp only [MainTheorem.Eq30.hoistedReadoutSplit, Equiv.trans_apply,
    firstInputQtSplitEquiv, Equiv.coe_fn_mk, LinearEquiv.coe_toEquiv]

/-- The five-block column of `hoistedReadoutSplit`. -/
theorem MainTheorem.Eq30.hoistedReadoutSplit_snd_apply
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (p : (Fin data.HN.carriers.r13 → V) ×
      MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (q : HoistedQtIndex data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    (MainTheorem.Eq30.hoistedReadoutSplit data hnormal hb p).2 q =
      MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        (MainTheorem.Eq30.hoistedBatchSplitEquiv data V p)
        (hoistedQtInclusion (r13 := data.HN.carriers.n2) q) := by
  simp only [MainTheorem.Eq30.hoistedReadoutSplit, Equiv.trans_apply,
    firstInputQtSplitEquiv, Equiv.coe_fn_mk, LinearEquiv.coe_toEquiv]

/-- The `ρ` column of `hoistedReadoutSplit` is `ρ` (cast along `r13 = n2`): (α) in the form
used for bijectivity. -/
theorem MainTheorem.Eq30.hoistedReadoutSplit_fst
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (p : (Fin data.HN.carriers.r13 → V) ×
      MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) :
    (MainTheorem.Eq30.hoistedReadoutSplit data hnormal hb p).1 =
      fun j => p.1 (Fin.cast data.HN.carriers.r13_eq_n2.symm j) := by
  funext j
  rw [MainTheorem.Eq30.hoistedReadoutSplit_fst_apply,
    MainTheorem.Eq30.hoistedBatchSplitEquiv_apply]
  exact MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_n2_recombine
    data hnormal hb p.1 p.2 j

/-- **(γ): the hoisted readout `E`, as a function.** `D` applied to the five private batches
(with `ρ = 0`), read on the five non-`r13` `Qt` blocks. -/
noncomputable def MainTheorem.Eq30.hoistedQtReadout
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) :
    HoistedQtIndex data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar → V :=
  (MainTheorem.Eq30.hoistedReadoutSplit data hnormal hb (0, values)).2

theorem MainTheorem.Eq30.hoistedQtReadout_apply
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (q : HoistedQtIndex data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    MainTheorem.Eq30.hoistedQtReadout data hnormal hb values q =
      MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
          values.1.2), values.2)
        (hoistedQtInclusion (r13 := data.HN.carriers.n2) q) := by
  rw [MainTheorem.Eq30.hoistedQtReadout,
    MainTheorem.Eq30.hoistedReadoutSplit_snd_apply,
    MainTheorem.Eq30.hoistedBatchSplitEquiv_apply]

/-- **(γ): `E` is a bijection.** `D` is bijective and by (α) its `ρ` column is the injective
cast of `ρ`, so `bijective_snd_of_prod_bijective` applies. -/
theorem MainTheorem.Eq30.hoistedQtReadout_bijective
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    Function.Bijective
      (MainTheorem.Eq30.hoistedQtReadout data hnormal hb (V := V)) := by
  refine bijective_snd_of_prod_bijective
    (MainTheorem.Eq30.hoistedReadoutSplit data hnormal hb (V := V))
    (MainTheorem.Eq30.hoistedReadoutSplit data hnormal hb (V := V)).bijective
    (fun rho j => rho (Fin.cast data.HN.carriers.r13_eq_n2.symm j)) ?_
    (MainTheorem.Eq30.hoistedReadoutSplit_fst data hnormal hb) 0
  intro rho rho' h
  funext i
  have hi := congrFun h (Fin.cast data.HN.carriers.r13_eq_n2 i)
  simpa using hi

/-- **(γ): the hoisted readout equivalence `E`.** The bijection from the five private batches
onto the hoisted `Qt` assignments, in the window's contiguous order. -/
noncomputable def MainTheorem.Eq30.hoistedPrivateReadoutEquiv
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V ≃
      HVertex (Fin (termOneHoistedQtLength data)) V :=
  (Equiv.ofBijective _
      (MainTheorem.Eq30.hoistedQtReadout_bijective data hnormal hb
        (V := V))).trans
    (Equiv.arrowCongr hoistedQtEquiv (Equiv.refl V))

/-- `E` at a window position is the readout of `D` at the corresponding `Qt` block. -/
theorem MainTheorem.Eq30.hoistedPrivateReadoutEquiv_apply
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (i : Fin (termOneHoistedQtLength data)) :
    MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values i =
      MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
          values.1.2), values.2)
        (hoistedQtInclusion (r13 := data.HN.carriers.n2)
          (hoistedQtEquiv.symm i)) := by
  rw [MainTheorem.Eq30.hoistedPrivateReadoutEquiv, Equiv.trans_apply,
    Equiv.arrowCongr_apply]
  simp only [Equiv.coe_refl, Function.comp_apply, id_eq,
    Equiv.ofBijective_apply]
  rw [MainTheorem.Eq30.hoistedQtReadout_apply]

/-! ### (β), the shift half: the private shift sits in the hoisted `Qt` window -/

/-- A `funLeft` source action reads the tuple value at an injectively selected
row. -/
theorem tupleLinearMapAction_funLeft_apply_selected
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (e : κ → ι) (he : Function.Injective e) (y : κ → V) (q : κ) :
    tupleLinearMapAction (LinearMap.funLeft F2 F2 e) y (e q) = y q := by
  classical
  simp only [tupleLinearMapAction, LinearMap.funLeft_apply,
    frequencyCombination, Fintype.linearCombination_apply, Pi.single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro k _ hk
    rw [ite_eq_right_iff.mpr (fun h => absurd (he h) hk), zero_smul]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- A `funLeft` source action vanishes off the selected rows. -/
theorem tupleLinearMapAction_funLeft_apply_not_selected
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (e : κ → ι) (y : κ → V) (i : ι) (hi : i ∉ Set.range e) :
    tupleLinearMapAction (LinearMap.funLeft F2 F2 e) y i = 0 := by
  classical
  simp only [tupleLinearMapAction, LinearMap.funLeft_apply,
    frequencyCombination, Fintype.linearCombination_apply, Pi.single_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ite_eq_right_iff.mpr (fun h => absurd ⟨k, h⟩ hi), zero_smul]

/-- A `Qt` slot whose contiguous offset is below `r13` is an `r13` slot. -/
theorem firstInputQtOffset_lt_r13_iff
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar)
    (hq : firstInputQtOffset q < r13) :
    ∃ i : Fin r13, q = Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) := by
  rcases q with ((((i | i) | i) | i) | i) | i
  · exact ⟨i, rfl⟩
  all_goals
    · exfalso
      simp only [firstInputQtOffset] at hq
      omega

/-- **(β), the shift.** A private `Qt` shift whose `r13` component vanishes lies in the
hoisted `Qt` window, where it is read in the window's contiguous order. With (α), which gives the
hypothesis `hy` for the five private batches, this shows that passing to the hoisted layout moves
only the private shift. -/
theorem MainTheorem.Eq30.tupleLinearMapAction_m1PhysicalQtSourceMap_hoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (y : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar → V)
    (hy : ∀ i : Fin data.HN.carriers.n2,
      y (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) = 0) :
    (fun j : Fin (termOneHoistedPrefixLength data +
        (termOneHoistedQtLength data +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) =>
        tupleLinearMapAction data.m1PhysicalQtSourceMap y
          (Fin.cast (termOneHoistedPrefixRankLayout data) j)) =
      Fin.append (0 : Fin (termOneHoistedPrefixLength data) → V)
        (Fin.append
          (fun i : Fin (termOneHoistedQtLength data) =>
            y (hoistedQtInclusion (r13 := data.HN.carriers.n2)
              (hoistedQtEquiv.symm i)))
          (0 : Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)) → V)) := by
  classical
  have hn2 := data.HN.carriers.r13_eq_n2
  have hfunLeft := data.m1PhysicalQtSourceMap_eq_funLeft
  have hinj := m1FirstRowPhysicalQtSourceRow_injective data
  funext j
  refine Fin.addCases (m := termOneHoistedPrefixLength data) ?_ ?_ j
  · -- the hoisted prefix window: only `r13` rows land here, and `hy` makes them zero
    intro left
    rw [Fin.append_left]
    show tupleLinearMapAction data.m1PhysicalQtSourceMap y _ = (0 : Fin _ → V) left
    rw [Pi.zero_apply, hfunLeft]
    by_cases hmem :
        Fin.cast (termOneHoistedPrefixRankLayout data)
            (Fin.castAdd _ left) ∈
          Set.range data.m1FirstRowPhysicalQtSourceRow
    · obtain ⟨q, hq⟩ := hmem
      rw [← hq, tupleLinearMapAction_funLeft_apply_selected _ hinj]
      have hval : (data.m1FirstRowPhysicalQtSourceRow q : ℕ) =
          (left : ℕ) := by
        rw [hq]
        rfl
      rw [m1FirstRowPhysicalQtSourceRow_val_prefix] at hval
      have hlt := left.isLt
      have hoff : firstInputQtOffset q < data.HN.carriers.n2 := by
        dsimp only [termOneHoistedPrefixLength] at hlt
        omega
      obtain ⟨i, rfl⟩ := firstInputQtOffset_lt_r13_iff q hoff
      exact hy i
    · exact tupleLinearMapAction_funLeft_apply_not_selected _ y _ hmem
  · intro rest
    refine Fin.addCases (m := termOneHoistedQtLength data) ?_ ?_ rest
    · -- the hoisted `Qt` window: exactly the five private blocks, in order
      intro mid
      rw [Fin.append_right, Fin.append_left, hfunLeft]
      have hrow :
          Fin.cast (termOneHoistedPrefixRankLayout data)
              (Fin.natAdd (termOneHoistedPrefixLength data)
                (Fin.castAdd _ mid)) =
            data.m1FirstRowPhysicalQtSourceRow
              (hoistedQtInclusion (r13 := data.HN.carriers.n2)
                (hoistedQtEquiv.symm mid)) := by
        apply Fin.ext
        rw [m1FirstRowPhysicalQtSourceRow_hoistedQtInclusion]
        have hoff : hoistedQtOffset
            (hoistedQtEquiv.symm mid :
              HoistedQtIndex data.HN.carriers.deltaTail
                data.HN.carriers.omega1 data.HN.carriers.omega2
                data.HN.carriers.v data.HN.carriers.gammaBar) = (mid : ℕ) := by
          have := hoistedQtEquiv_apply
            (hoistedQtEquiv.symm mid :
              HoistedQtIndex data.HN.carriers.deltaTail
                data.HN.carriers.omega1 data.HN.carriers.omega2
                data.HN.carriers.v data.HN.carriers.gammaBar)
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        rw [hoff]
        rfl
      rw [hrow, tupleLinearMapAction_funLeft_apply_selected _ hinj]
    · -- the role window: no `Qt` row reaches it
      intro role
      rw [Fin.append_right, Fin.append_right, hfunLeft]
      show tupleLinearMapAction _ y _ = (0 : Fin _ → V) role
      rw [Pi.zero_apply]
      refine tupleLinearMapAction_funLeft_apply_not_selected _ y _ ?_
      rintro ⟨q, hq⟩
      have hval : (data.m1FirstRowPhysicalQtSourceRow q : ℕ) =
          termOneHoistedPrefixLength data +
            (termOneHoistedQtLength data + (role : ℕ)) := by
        rw [hq]
        rfl
      rw [m1FirstRowPhysicalQtSourceRow_val_prefix] at hval
      have hoff := firstInputQtOffset_lt q
      dsimp only [termOneHoistedPrefixLength, termOneHoistedQtLength] at hval
      omega

/-! ### Step 1: moving `ρ` onto the key side of the static split -/

/-- `termOneFirstPrivateRecombine ρ rest` is the sum of `termOneFirstPrivateRecombine ρ 0` and
`termOneFirstPrivateRecombine 0 rest`. -/
theorem MainTheorem.Eq30.termOneFirstPrivateRecombine_add_split
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V]
    (rho : Fin data.HN.carriers.r13 → V)
    (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) :
    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest =
      MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho 0 +
        MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 rest := by
  funext i
  rcases i with (i | i) | i <;>
    simp [MainTheorem.Eq30.termOneFirstPrivateRecombine]

/-- **The static assignment determined by the key `(common, ρ)`.** `ρ` enters through the
private first-row slot, as a block of the static assignment, with the rest of the private batch
set to zero, so this is a function of the key only. -/
noncomputable def MainTheorem.Eq30.m1HoistedKeyStatic
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V] [Module F2 V]
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  MainTheorem.Eq30.semanticStaticOfFinalBatches data V
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((common, 0), 0))
      0 0 0 0 +
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V
      ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho 0, 0), 0)

/-- **Step 1 at the hoisted key.** The static assignment of the first-row factor is the sum of
the key part `m1HoistedKeyStatic common ρ` and the private part, which depends only on the five
private batches. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_hoistedKey_add_private
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V] [Module F2 V]
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common,
            MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
              values.1.1), 0))
        values.2 0 values.1.2 0 =
      MainTheorem.Eq30.m1HoistedKeyStatic data V common rho +
        MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V
          ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
            values.1.2), values.2) := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_common_add_m1Private
    data V common
    (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho values.1.1)
    values.1.2 values.2]
  rw [MainTheorem.Eq30.m1HoistedKeyStatic, add_assoc]
  congr 1
  rw [← MainTheorem.Eq30.m1FinalPrivateSemanticStatic_add data V]
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact MainTheorem.Eq30.termOneFirstPrivateRecombine_add_split data V rho
      values.1.1
  · exact (zero_add values.1.2).symm
  · exact (zero_add values.2).symm

/-- **Step 3 for the readout equivalence.** The private static shift of the first row is the
`Qt` source action of `D = m1FinalPrivateReadoutEquiv` applied to the private batches. This is
`m1FinalPrivateStaticShift` (which quantifies over the readout) at this specific equivalence, the
one from which `E = hoistedPrivateReadoutEquiv` is built. -/
theorem MainTheorem.Eq30.m1FinalPrivateStaticShift_readoutEquiv
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0))
        (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values) =
      tupleLinearMapAction data.m1PhysicalQtSourceMap
        (MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb values) := by
  classical
  funext k
  show frequencyCombination
      (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values)
      ((data.paperStaticMap (data.paperRows hnormal 0)) (Pi.single k 1)) =
    frequencyCombination
      (MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb values)
      (data.m1PhysicalQtSourceMap (Pi.single k 1))
  rw [← frequencyCombination_tupleLinearMapAction
    (data.paperStaticMap (data.paperRows hnormal 0))
    (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values)
    (Pi.single k 1)]
  rw [frequencyCombination_comp_of_support
    data.m1FirstRowPhysicalQtSourceRow
    (m1FirstRowPhysicalQtSourceRow_injective data) _ (Pi.single k 1)
    (fun i hi => MainTheorem.Eq30.m1FinalPrivateSelectedReadout_support
      data hnormal hb values i hi)]
  have hD :
      (fun q => tupleLinearMapAction
          (data.paperStaticMap (data.paperRows hnormal 0))
          (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values)
          (data.m1FirstRowPhysicalQtSourceRow q)) =
        fun q =>
          MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
            values q := by
    funext q
    rw [MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_apply]
    rfl
  have hT :
      (fun q => (Pi.single k 1 : Fin idx.1 → F2)
          (data.m1FirstRowPhysicalQtSourceRow q)) =
        data.m1PhysicalQtSourceMap (Pi.single k 1) := by
    rw [data.m1PhysicalQtSourceMap_eq_funLeft]
    rfl
  rw [hD, hT]

/-- (α) at `ρ = 0`: on the five private batches the `r13` column of `D` vanishes. This is the
hypothesis `hy` of `tupleLinearMapAction_m1PhysicalQtSourceMap_hoisted`. -/
theorem MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_n2_zero
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (j : Fin data.HN.carriers.n2) :
    MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
          values.1.2), values.2)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) = 0 := by
  rw [MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_n2_recombine
    data hnormal hb 0 values j]
  rfl

/-- **(α) + (β) + (γ): the private static shift is `E` in the hoisted `Qt` window.**

In the hoisted layout `[prefix : s][Qt : t][roles : p+q]` of `termOneHoistedPrefixRankLayout`,
the first-row source shift induced by the five private batches is zero on the prefix window (by
(α): the only `Qt` row inside the prefix is the `r13` row, and `D` reads `ρ = 0` there), zero on
the role window (no `Qt` row reaches it), and on the `Qt` window it is the hoisted readout
`E = hoistedPrivateReadoutEquiv`, in the window's contiguous order (by (β)).

Step 4 of `m1HoistedChartFiber` combines this with
`theorem213ZoomLevelTable_finTupleCast_append_eq_lemma320PrefixFunction`. -/
theorem MainTheorem.Eq30.m1HoistedPrivateShift_eq_append
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V) :
    (fun j : Fin (termOneHoistedPrefixLength data +
        (termOneHoistedQtLength data +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) =>
        tupleLinearMapAction
          (data.paperStaticMap (data.paperRows hnormal 0))
          (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V
            ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0
              values.1.1, values.1.2), values.2))
          (Fin.cast (termOneHoistedPrefixRankLayout data) j)) =
      Fin.append (0 : Fin (termOneHoistedPrefixLength data) → V)
        (Fin.append
          (MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values)
          (0 : Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)) → V)) := by
  have hshift :=
    MainTheorem.Eq30.m1FinalPrivateStaticShift_readoutEquiv data hnormal hb
      ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
        values.1.2), values.2)
  have hbeta :=
    MainTheorem.Eq30.tupleLinearMapAction_m1PhysicalQtSourceMap_hoisted data
      (MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
        ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
          values.1.2), values.2))
      (MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_n2_zero data hnormal hb
        values)
  have hE :
      (fun i : Fin (termOneHoistedQtLength data) =>
          MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb
            ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0
              values.1.1, values.1.2), values.2)
            (hoistedQtInclusion (r13 := data.HN.carriers.n2)
              (hoistedQtEquiv.symm i))) =
        MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values := by
    funext i
    exact (MainTheorem.Eq30.hoistedPrivateReadoutEquiv_apply data hnormal hb
      values i).symm
  rw [← hE, ← hbeta, hshift]

/-! ### Steps 2, 4 and 5: the Fourier coefficient

The ingredients are

* the row-`0` live factorization through the source map
  (`paperLiveMap_paperRows_zero_factorization_sourceMap`), used with
  `paperSplitRowFourierCoeff_at_injectiveSource` (step 2);
* the placement of the seven `K₁` source rows in the last `p + q` rows of the hoisted layout
  (`tupleLinearMapAction_firstRowSourceMap_hoisted`) (step 4);
* `theorem213ZoomLevelTable_finTupleCast_append_eq_lemma320PrefixFunction` and the translation
  invariance of Fourier coefficients, which hold for all `(s, t, p, q)` and so apply at the
  hoisted cut (steps 4 and 5). -/

/-- Evaluate a `Fin.append` strictly below the cut. -/
theorem finAppend_apply_of_lt {m n : ℕ} {V : Type v}
    (u : Fin m → V) (w : Fin n → V) (j : Fin (m + n)) (hj : (j : ℕ) < m) :
    Fin.append u w j = u ⟨(j : ℕ), hj⟩ := by
  have hbase := Fin.append_left u w ⟨(j : ℕ), hj⟩
  rwa [show Fin.castAdd n ⟨(j : ℕ), hj⟩ = j from Fin.ext rfl] at hbase

/-- Evaluate a `Fin.append` at or above the cut. -/
theorem finAppend_apply_of_ge {m n : ℕ} {V : Type v}
    (u : Fin m → V) (w : Fin n → V) (j : Fin (m + n)) (hj : m ≤ (j : ℕ))
    (hlt : (j : ℕ) - m < n) :
    Fin.append u w j = w ⟨(j : ℕ) - m, hlt⟩ := by
  have hbase := Fin.append_right u w ⟨(j : ℕ) - m, hlt⟩
  rwa [show Fin.natAdd m ⟨(j : ℕ) - m, hlt⟩ = j from
    Fin.ext (by simp only [Fin.val_natAdd]; omega)] at hbase

/-- The seven `K₁` source block sizes (the counts `data.source…` used by
`Basis26.FirstRow.sourceMap`) add up to the `p + q` role rows (the counts `data.HN.carriers…`),
by `data.countsMatch`. -/
theorem MainTheorem.Eq30.hoistedK1RoleCount (data : Basis26.NormalForm A) :
    data.source.sharedA2.n1 + data.source.sharedA2.n2 +
        data.source.a7ComplementCount + data.source.a7Rank +
        data.source.delta1Count + data.source.sharedA2.n5 +
        data.source.sharedA2.n6 =
      (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6) := by
  have h1 : data.HN.carriers.sigma1 = data.source.sharedA2.n1 :=
    data.countsMatch.sigma1_eq
  have h2 : data.HN.carriers.sigma2 = data.source.sharedA2.n2 :=
    data.countsMatch.sigma2_eq
  have h5 : data.HN.carriers.phi5 = data.source.sharedA2.n5 :=
    data.countsMatch.phi5_eq
  have h6 : data.HN.carriers.phi6 = data.source.sharedA2.n6 :=
    data.countsMatch.phi6_eq
  have h7 : data.HN.carriers.psi7a = data.source.a7Rank :=
    data.countsMatch.psi7a_eq
  have hd : data.HN.carriers.d0Right = data.source.a7ComplementCount :=
    data.countsMatch.d0Right_eq
  have hde : data.HN.carriers.delta1 = data.source.delta1Count :=
    data.countsMatch.delta1_eq
  omega

/-- The base of the `K₁` source-row window: the seven blocks start exactly at
the end of the hoisted `Qt` window. -/
theorem MainTheorem.Eq30.hoistedK1SourceBase (data : Basis26.NormalForm A) :
    idx.1 -
        (data.source.sharedA2.n1 + data.source.sharedA2.n2 +
          data.source.a7ComplementCount + data.source.a7Rank +
          data.source.delta1Count + data.source.sharedA2.n5 +
          data.source.sharedA2.n6) =
      termOneHoistedPrefixLength data + termOneHoistedQtLength data := by
  have hR := MainTheorem.Eq30.hoistedK1RoleCount data
  have hlayout := termOneHoistedPrefixRankLayout data
  dsimp only [termOneHoistedPrefixLength, termOneHoistedQtLength,
    termOneD1PrefixLength] at hlayout ⊢
  omega

/-- **The seven `K₁` source slots in the role order of the first term**, at the counts used by
`Basis26.FirstRow.sourceMap`: `termOneFirstRowK1TailEquiv` followed by the cast along
`hoistedK1RoleCount`, so that each slot sits at its tail offset `termOneFirstRowK1TailOffset`. -/
noncomputable def MainTheorem.Eq30.hoistedK1RoleEquiv
    (data : Basis26.NormalForm A) :
    Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count ≃
      TermOneD1FirstRoleIndex data :=
  termOneFirstRowK1TailEquiv.trans
    (finCongr (MainTheorem.Eq30.hoistedK1RoleCount data))

/-- The role position of a `K₁` slot is its tail offset. -/
theorem MainTheorem.Eq30.hoistedK1RoleEquiv_val
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count) :
    ((MainTheorem.Eq30.hoistedK1RoleEquiv data k : TermOneD1FirstRoleIndex data) :
        ℕ) =
      termOneFirstRowK1TailOffset k :=
  rfl

/-- **Step 4, the source map at the hoisted cut.** The equation-(26) `K₁` source map
`Basis26.FirstRow.sourceMap` places the seven role values in the last `p + q` source rows and is
zero on the hoisted prefix and on the hoisted `Qt` window. The hoisted analogue of
`m1K1SourceAction_roleIndex`. -/
theorem MainTheorem.Eq30.tupleLinearMapAction_firstRowSourceMap_hoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (roleValues : TermOneD1FirstRoleIndex data → V) :
    (fun j : Fin (termOneHoistedPrefixLength data +
        (termOneHoistedQtLength data +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) =>
        tupleLinearMapAction (Basis26.FirstRow.sourceMap data)
          (fun k => roleValues (MainTheorem.Eq30.hoistedK1RoleEquiv data k))
          (Fin.cast (termOneHoistedPrefixRankLayout data) j)) =
      Fin.append (0 : Fin (termOneHoistedPrefixLength data) → V)
        (Fin.append (0 : Fin (termOneHoistedQtLength data) → V) roleValues) := by
  classical
  have hRi := Basis26.FirstRow.sourceRows_le_rank data
  have hbase := MainTheorem.Eq30.hoistedK1SourceBase data
  have hinj := termOneFirstRowK1SourceRow_injective hRi
  have hmap : Basis26.FirstRow.sourceMap data =
      LinearMap.funLeft F2 F2 (termOneFirstRowK1SourceRow hRi) := rfl
  funext j
  refine Fin.addCases (m := termOneHoistedPrefixLength data) ?_ ?_ j
  · intro left
    rw [Fin.append_left, hmap]
    show tupleLinearMapAction _ _ _ = (0 : Fin _ → V) left
    rw [Pi.zero_apply]
    refine tupleLinearMapAction_funLeft_apply_not_selected _ _ _ ?_
    rintro ⟨k, hk⟩
    have hval : (termOneFirstRowK1SourceRow hRi k : ℕ) = (left : ℕ) := by
      rw [hk]; rfl
    rw [termOneFirstRowK1SourceRow_val, hbase] at hval
    have hleft := left.isLt
    omega
  · intro rest
    refine Fin.addCases (m := termOneHoistedQtLength data) ?_ ?_ rest
    · intro mid
      rw [Fin.append_right, Fin.append_left, hmap]
      show tupleLinearMapAction _ _ _ = (0 : Fin _ → V) mid
      rw [Pi.zero_apply]
      refine tupleLinearMapAction_funLeft_apply_not_selected _ _ _ ?_
      rintro ⟨k, hk⟩
      have hval : (termOneFirstRowK1SourceRow hRi k : ℕ) =
          termOneHoistedPrefixLength data + (mid : ℕ) := by
        rw [hk]; rfl
      rw [termOneFirstRowK1SourceRow_val, hbase] at hval
      have hmid := mid.isLt
      omega
    · intro role
      rw [Fin.append_right, Fin.append_right, hmap]
      have hoff : termOneFirstRowK1TailOffset
          ((MainTheorem.Eq30.hoistedK1RoleEquiv data).symm role) = (role : ℕ) := by
        have hv := MainTheorem.Eq30.hoistedK1RoleEquiv_val data
          ((MainTheorem.Eq30.hoistedK1RoleEquiv data).symm role)
        rw [Equiv.apply_symm_apply] at hv
        exact hv.symm
      have hrow :
          Fin.cast (termOneHoistedPrefixRankLayout data)
              (Fin.natAdd (termOneHoistedPrefixLength data)
                (Fin.natAdd (termOneHoistedQtLength data) role)) =
            termOneFirstRowK1SourceRow hRi
              ((MainTheorem.Eq30.hoistedK1RoleEquiv data).symm role) := by
        apply Fin.ext
        rw [termOneFirstRowK1SourceRow_val, hoff, hbase]
        show termOneHoistedPrefixLength data +
            (termOneHoistedQtLength data + (role : ℕ)) = _
        omega
      rw [hrow, tupleLinearMapAction_funLeft_apply_selected _ hinj,
        Equiv.apply_symm_apply]

/-- **Step 4, the frequency.** The `K₁` role source tuple, read at a `K₁` slot, is the
role tail `[W Y D][Q N P T]` of the first term read at that slot's tail offset
`termOneFirstRowK1TailOffset`. This holds for every residual: the `S`/`X` translates in
`eq29PaperK1SourceOf` cancel over `F₂`. -/
theorem MainTheorem.Eq30.paperTermOneK1SourceOfRoles_eq_roleTail
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1)
    (j : Fin ((sigma1 + sigma2 + d0Right) +
      (psi7a + delta1 + phi5 + phi6)))
    (hj : (j : ℕ) = termOneFirstRowK1TailOffset k) :
    Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual k =
      Fin.append (termOneSharedTail shared) (termOneLeftTail left) j := by
  rcases k with (((i | i) | i) | i) | ((i | i) | i)
  · have hidx : j = Fin.castAdd (psi7a + delta1 + phi5 + phi6)
        (Fin.castAdd d0Right (Fin.castAdd sigma2 i)) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [Fin.val_castAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail]
  · have hidx : j = Fin.castAdd (psi7a + delta1 + phi5 + phi6)
        (Fin.castAdd d0Right (Fin.natAdd sigma1 i)) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail]
  · have hidx : j = Fin.natAdd (sigma1 + sigma2 + d0Right)
        (Fin.castAdd phi6 (Fin.natAdd (psi7a + delta1) i)) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail]
  · have hidx : j = Fin.natAdd (sigma1 + sigma2 + d0Right)
        (Fin.natAdd (psi7a + delta1 + phi5) i) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [ Fin.val_natAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail]
  · have hidx : j = Fin.natAdd (sigma1 + sigma2 + d0Right)
        (Fin.castAdd phi6 (Fin.castAdd phi5 (Fin.castAdd delta1 i))) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail,
      ← add_assoc, add_self_eq_zero_of_f2]
  · have hidx : j = Fin.castAdd (psi7a + delta1 + phi5 + phi6)
        (Fin.natAdd (sigma1 + sigma2) i) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail]
  · have hidx : j = Fin.natAdd (sigma1 + sigma2 + d0Right)
        (Fin.castAdd phi6 (Fin.castAdd phi5 (Fin.natAdd psi7a i))) :=
      by
        apply Fin.ext
        simp only [termOneFirstRowK1TailOffset] at hj
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
    rw [hidx]
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
      Eq29.PaperFrequency.ofProduct, termOneSharedTail, termOneLeftTail,
      ← add_assoc, add_self_eq_zero_of_f2]

/-! ### Count transport for the role tail of the first term

`Basis26.FirstRow.k1Map` and the role frequency of equation (29) use the counts `data.source…`,
the hoisted layout uses the counts `data.HN.carriers…`. These are equal by `data.countsMatch`, so
the two `TermOneShared`/`TermOneLeft` types differ by a `cast`. The lemmas below evaluate that
`cast`. -/

/-- Casting a shared `(W,Y,D)` record along an equality of its three counts
does not change its tail readout. -/
theorem termOneSharedTail_cast {V : Type v} {a b c a' b' c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (h : Eq29.ClearedFrequency.TermOneShared V a b c =
      Eq29.ClearedFrequency.TermOneShared V a' b' c')
    (s : Eq29.ClearedFrequency.TermOneShared V a b c)
    (j : Fin (a' + b' + c')) (j' : Fin (a + b + c))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termOneSharedTail (cast h s) j = termOneSharedTail s j' := by
  subst ha; subst hb; subst hc
  have hs : cast h s = s := rfl
  rw [hs]
  exact congrArg (termOneSharedTail s) (Fin.ext hjj)

/-- Casting a private-left `(Q,N,P,T)` record along an equality of its four
counts does not change its tail readout. -/
theorem termOneLeftTail_cast {V : Type v} {a b c d a' b' c' d' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (h : Eq29.ClearedFrequency.TermOneLeft V a b c d =
      Eq29.ClearedFrequency.TermOneLeft V a' b' c' d')
    (s : Eq29.ClearedFrequency.TermOneLeft V a b c d)
    (j : Fin (a' + b' + c' + d')) (j' : Fin (a + b + c + d))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termOneLeftTail (cast h s) j = termOneLeftTail s j' := by
  subst ha; subst hb; subst hc; subst hd
  have hs : cast h s = s := rfl
  rw [hs]
  exact congrArg (termOneLeftTail s) (Fin.ext hjj)

/-- The shared tail is insensitive to `sharedCountEquiv`. -/
theorem MainTheorem.Eq30.termOneSharedTail_sharedCountEquiv_symm
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (j : Fin (data.source.sharedA2.n1 + data.source.sharedA2.n2 +
      data.source.a7ComplementCount))
    (j' : Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
      data.HN.carriers.d0Right))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termOneSharedTail
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared) j =
      termOneSharedTail shared j' := by
  have hcast : (MainTheorem.Eq30.sharedCountEquiv data V).symm shared =
      cast (by rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma2_eq,
        data.countsMatch.d0Right_eq]) shared := rfl
  rw [hcast]
  exact termOneSharedTail_cast data.countsMatch.sigma1_eq
    data.countsMatch.sigma2_eq data.countsMatch.d0Right_eq _ shared j j' hjj

/-- The private-left tail is insensitive to `leftCountEquiv`. -/
theorem MainTheorem.Eq30.termOneLeftTail_leftCountEquiv_symm
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (j : Fin (data.source.a7Rank + data.source.delta1Count +
      data.source.sharedA2.n5 + data.source.sharedA2.n6))
    (j' : Fin (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
      data.HN.carriers.phi5 + data.HN.carriers.phi6))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termOneLeftTail ((MainTheorem.Eq30.leftCountEquiv data V).symm left) j =
      termOneLeftTail left j' := by
  have hcast : (MainTheorem.Eq30.leftCountEquiv data V).symm left =
      cast (by rw [data.countsMatch.psi7a_eq, data.countsMatch.delta1_eq,
        data.countsMatch.phi5_eq, data.countsMatch.phi6_eq]) left := rfl
  rw [hcast]
  exact termOneLeftTail_cast data.countsMatch.psi7a_eq
    data.countsMatch.delta1_eq data.countsMatch.phi5_eq
    data.countsMatch.phi6_eq _ left j j' hjj

/-- The complete role tail of the first term is unchanged by the count transport. -/
theorem MainTheorem.Eq30.roleTail_countEquiv_symm
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (j : Fin ((data.source.sharedA2.n1 + data.source.sharedA2.n2 +
        data.source.a7ComplementCount) +
      (data.source.a7Rank + data.source.delta1Count +
        data.source.sharedA2.n5 + data.source.sharedA2.n6)))
    (j' : TermOneD1FirstRoleIndex data)
    (hjj : (j : ℕ) = (j' : ℕ)) :
    Fin.append
        (termOneSharedTail
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared))
        (termOneLeftTail
          ((MainTheorem.Eq30.leftCountEquiv data V).symm left)) j =
      Fin.append (termOneSharedTail shared) (termOneLeftTail left) j' := by
  have h1 : data.HN.carriers.sigma1 = data.source.sharedA2.n1 :=
    data.countsMatch.sigma1_eq
  have h2 : data.HN.carriers.sigma2 = data.source.sharedA2.n2 :=
    data.countsMatch.sigma2_eq
  have h5 : data.HN.carriers.phi5 = data.source.sharedA2.n5 :=
    data.countsMatch.phi5_eq
  have h6 : data.HN.carriers.phi6 = data.source.sharedA2.n6 :=
    data.countsMatch.phi6_eq
  have h7 : data.HN.carriers.psi7a = data.source.a7Rank :=
    data.countsMatch.psi7a_eq
  have hd : data.HN.carriers.d0Right = data.source.a7ComplementCount :=
    data.countsMatch.d0Right_eq
  have hde : data.HN.carriers.delta1 = data.source.delta1Count :=
    data.countsMatch.delta1_eq
  by_cases hlt : (j : ℕ) < data.source.sharedA2.n1 + data.source.sharedA2.n2 +
      data.source.a7ComplementCount
  · rw [finAppend_apply_of_lt _ _ j hlt,
      finAppend_apply_of_lt _ _ j' (by omega)]
    exact MainTheorem.Eq30.termOneSharedTail_sharedCountEquiv_symm
      data shared _ _ hjj
  · have hjlt := j.isLt
    have hjlt' := j'.isLt
    rw [finAppend_apply_of_ge _ _ j (by omega) (by omega),
      finAppend_apply_of_ge _ _ j' (by omega) (by omega)]
    exact MainTheorem.Eq30.termOneLeftTail_leftCountEquiv_symm
      data left _ _ (by simp only []; omega)

/-! ### The key-only shift and its three windows -/

/-- The static shift induced by the key `(common, ρ)` alone, read in the hoisted layout
`[prefix][Qt][roles]`. -/
noncomputable def MainTheorem.Eq30.m1HoistedKeyShift
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    Fin (termOneHoistedPrefixLength data +
      (termOneHoistedQtLength data +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V :=
  fun j =>
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0))
      (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho)
      (Fin.cast (termOneHoistedPrefixRankLayout data) j)

/-- The prefix of the chart: the hoisted-prefix window of the key-only shift. It contains the
`ρ` rows. -/
noncomputable def MainTheorem.Eq30.m1HoistedKeyPrefix
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    HVertex (Fin (termOneHoistedPrefixLength data)) V :=
  fun i =>
    MainTheorem.Eq30.m1HoistedKeyShift data hnormal common rho
      (Fin.castAdd _ i)

/-- The `Qt` translate of the chart: the hoisted-`Qt` window of the key-only shift. -/
noncomputable def MainTheorem.Eq30.m1HoistedKeyQtTranslate
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    HVertex (Fin (termOneHoistedQtLength data)) V :=
  fun i =>
    MainTheorem.Eq30.m1HoistedKeyShift data hnormal common rho
      (Fin.natAdd (termOneHoistedPrefixLength data) (Fin.castAdd _ i))

/-- The role window of the key-only shift. It need not vanish; it contributes an
`hCharacter` sign, which disappears in the coefficient square. -/
noncomputable def MainTheorem.Eq30.m1HoistedKeyRoleShift
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    TermOneD1FirstRoleIndex data → V :=
  fun i =>
    MainTheorem.Eq30.m1HoistedKeyShift data hnormal common rho
      (Fin.natAdd (termOneHoistedPrefixLength data)
        (Fin.natAdd (termOneHoistedQtLength data) i))

/-- The key-only shift is the `Fin.append` of its three windows. -/
theorem MainTheorem.Eq30.m1HoistedKeyShift_eq_append
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V) :
    MainTheorem.Eq30.m1HoistedKeyShift data hnormal common rho =
      Fin.append
        (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
        (Fin.append
          (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho)
          (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho)) := by
  funext j
  refine Fin.addCases (m := termOneHoistedPrefixLength data) ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    rfl
  · intro rest
    rw [Fin.append_right]
    refine Fin.addCases (m := termOneHoistedQtLength data) ?_ ?_ rest
    · intro i
      rw [Fin.append_left]
      rfl
    · intro i
      rw [Fin.append_right]
      rfl

/-- Addition of two `Fin.append`s splits blockwise, stated with `Pi` addition (the pointwise
form is `finAppend_add`). -/
theorem finAppend_pi_add {m n : ℕ} {V : Type v} [AddCommGroup V]
    (a c : Fin m → V) (b d : Fin n → V) :
    Fin.append a b + Fin.append c d = Fin.append (a + c) (b + d) := by
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

/-- The static shift of a static assignment, read in the hoisted layout
`[prefix][Qt][roles]`. -/
noncomputable def MainTheorem.Eq30.m1HoistedLayoutShift
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (statik : HVertex (data.source.simultaneousStaticIndex A) V) :
    Fin (termOneHoistedPrefixLength data +
      (termOneHoistedQtLength data +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V :=
  fun j =>
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0)) statik
      (Fin.cast (termOneHoistedPrefixRankLayout data) j)

/-- The layout shift is additive in the static assignment. -/
theorem MainTheorem.Eq30.m1HoistedLayoutShift_add
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.m1HoistedLayoutShift data hnormal (first + second) =
      MainTheorem.Eq30.m1HoistedLayoutShift data hnormal first +
        MainTheorem.Eq30.m1HoistedLayoutShift data hnormal second := by
  classical
  funext j
  simp only [MainTheorem.Eq30.m1HoistedLayoutShift, Pi.add_apply,
    tupleLinearMapAction_add]

/-- At a fixed key `(common, ρ)`, fixed values of the five private batches and a fixed left
frequency, the first-row coefficient square equals the squared Lemma 3.20 prefix coefficient at
the hoisted cut, with prefix `m1HoistedKeyPrefix` and `Qt` argument
`m1HoistedKeyQtTranslate + hoistedPrivateReadoutEquiv values` (under the hypothesis `hb`).

The key-only role shift `m1HoistedKeyRoleShift` may be nonzero; it contributes an `hCharacter`
sign, which disappears by `hCharacter_sq`. -/
theorem MainTheorem.Eq30.m1HoistedChartFiber
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6) :
    MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
        data hnormal B F shared left
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common,
              MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                values.1.1), 0))
        values.2 values.1.2 =
      (prefixFourierCoefficientFunction B
        (lemma320PrefixFunction
          (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
          (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho))
        (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
        (fun i =>
          MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho i +
            MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb
              values i)) ^ 2 := by
  classical
  -- the private static assignment of the five private batches
  set priv : HVertex (data.source.simultaneousStaticIndex A) V :=
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V
      ((MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 values.1.1,
        values.1.2), values.2)
  set roleValues : TermOneD1FirstRoleIndex data → V :=
    Fin.append (termOneSharedTail shared) (termOneLeftTail left)
  -- Step 1: `ρ` on the key side
  unfold MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_hoistedKey_add_private
    data V common rho values]
  -- Step 2: the first-row coefficient is a restricted-row coefficient
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F (data.paperRows hnormal) 0 (Basis26.FirstRow.sourceMap data)
    (Basis26.FirstRow.k1Map data)
    (MainTheorem.Eq30.paperLiveMap_paperRows_zero_factorization_sourceMap
      data hnormal hb)
    (Basis26.FirstRow.k1Map_injective data)]
  -- Step 4, frequency: the role source is the role tail
  have hfreq :
      Eq29.PaperFrequency.termOneK1SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
          ({ Z := 0, B := 0, S := 0, X := 0 } :
            Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count) =
        fun k => roleValues (MainTheorem.Eq30.hoistedK1RoleEquiv data k) := by
    funext k
    have hoff := termOneFirstRowK1TailOffset_lt_total k
    rw [MainTheorem.Eq30.paperTermOneK1SourceOfRoles_eq_roleTail _ _ _ k
      (⟨termOneFirstRowK1TailOffset k, by omega⟩ :
        Fin ((data.source.sharedA2.n1 + data.source.sharedA2.n2 +
            data.source.a7ComplementCount) +
          (data.source.a7Rank + data.source.delta1Count +
            data.source.sharedA2.n5 + data.source.sharedA2.n6))) rfl]
    exact MainTheorem.Eq30.roleTail_countEquiv_symm data shared left _ _
      (MainTheorem.Eq30.hoistedK1RoleEquiv_val data k).symm
  rw [hfreq]
  -- Steps 3 and 4, shift: the zoom argument is a three-block append
  have hchart : ∀ w : TermOneD1FirstRoleIndex data → V,
      MainTheorem.Eq30.restrictedPaperRowFactor data F
          (data.paperRows hnormal 0) (Basis26.FirstRow.sourceMap data)
          (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho + priv)
          (fun k => w (MainTheorem.Eq30.hoistedK1RoleEquiv data k)) =
        lemma320PrefixFunction
          (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
          (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
          (Fin.append
            (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho +
              MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values)
            (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho +
              w)) := by
    intro w
    have hpriv :
        MainTheorem.Eq30.m1HoistedLayoutShift data hnormal priv =
          Fin.append (0 : Fin (termOneHoistedPrefixLength data) → V)
            (Fin.append
              (MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb
                values)
              (0 : TermOneD1FirstRoleIndex data → V)) :=
      MainTheorem.Eq30.m1HoistedPrivateShift_eq_append data hnormal hb values
    have hsrc :
        (fun j : Fin (termOneHoistedPrefixLength data +
            (termOneHoistedQtLength data +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                  data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                  data.HN.carriers.phi5 + data.HN.carriers.phi6)))) =>
            tupleLinearMapAction (Basis26.FirstRow.sourceMap data)
              (fun k => w (MainTheorem.Eq30.hoistedK1RoleEquiv data k))
              (Fin.cast (termOneHoistedPrefixRankLayout data) j)) =
          Fin.append (0 : Fin (termOneHoistedPrefixLength data) → V)
            (Fin.append (0 : Fin (termOneHoistedQtLength data) → V) w) :=
      MainTheorem.Eq30.tupleLinearMapAction_firstRowSourceMap_hoisted data w
    have htotal :
        MainTheorem.Eq30.m1HoistedLayoutShift data hnormal
              (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho + priv) +
            (fun j => tupleLinearMapAction (Basis26.FirstRow.sourceMap data)
              (fun k => w (MainTheorem.Eq30.hoistedK1RoleEquiv data k))
              (Fin.cast (termOneHoistedPrefixRankLayout data) j)) =
          Fin.append
            (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
            (Fin.append
              (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho +
                MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb
                  values)
              (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho +
                w)) := by
      rw [MainTheorem.Eq30.m1HoistedLayoutShift_add, hpriv, hsrc]
      rw [show MainTheorem.Eq30.m1HoistedLayoutShift data hnormal
            (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho) =
          MainTheorem.Eq30.m1HoistedKeyShift data hnormal common rho from rfl]
      rw [MainTheorem.Eq30.m1HoistedKeyShift_eq_append data hnormal common rho]
      rw [finAppend_pi_add, finAppend_pi_add, finAppend_pi_add,
        finAppend_pi_add]
      simp only [add_zero]
    have harg :
        (fun k : Fin idx.1 =>
            tupleLinearMapAction
                (data.paperStaticMap (data.paperRows hnormal 0))
                (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho + priv)
                k +
              tupleLinearMapAction (Basis26.FirstRow.sourceMap data)
                (fun k' => w (MainTheorem.Eq30.hoistedK1RoleEquiv data k'))
                k) =
          finTupleCast (termOneHoistedPrefixRankLayout data)
            (Fin.append
              (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
              (Fin.append
                (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common
                    rho +
                  MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb
                    values)
                (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common
                    rho +
                  w))) := by
      funext k
      exact congrFun htotal
        (Fin.cast (termOneHoistedPrefixRankLayout data).symm k)
    unfold MainTheorem.Eq30.restrictedPaperRowFactor
    rw [harg]
    exact theorem213ZoomLevelTable_finTupleCast_append_eq_lemma320PrefixFunction
      F (termOneHoistedPrefixRankLayout data)
      (termOneHoistedPrefixZoomLength data) _ _
  rw [← fourierCoeff_comp_indexEquiv B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (data.paperRows hnormal 0) (Basis26.FirstRow.sourceMap data)
      (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho + priv))
    (MainTheorem.Eq30.hoistedK1RoleEquiv data) roleValues]
  rw [show (fun w : TermOneD1FirstRoleIndex data → V =>
        MainTheorem.Eq30.restrictedPaperRowFactor data F
          (data.paperRows hnormal 0) (Basis26.FirstRow.sourceMap data)
          (MainTheorem.Eq30.m1HoistedKeyStatic data V common rho + priv)
          (fun k => w (MainTheorem.Eq30.hoistedK1RoleEquiv data k))) =
      fun w => lemma320PrefixFunction
        (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
        (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
        (Fin.append
          (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho +
            MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values)
          (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho + w))
      from funext hchart]
  rw [show (fun w : TermOneD1FirstRoleIndex data → V =>
        lemma320PrefixFunction
          (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
          (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
          (Fin.append
            (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho +
              MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values)
            (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho +
              w))) =
      fun w : TermOneD1FirstRoleIndex data → V =>
        (fun y : TermOneD1FirstRoleIndex data → V =>
          lemma320PrefixFunction
            (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
            (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
            (Fin.append
              (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho +
                MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb
                  values) y))
          (fun i =>
            MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho i +
              w i)
      from rfl]
  rw [fourierCoeff_tuple_add_left B
    (fun y : TermOneD1FirstRoleIndex data → V =>
      lemma320PrefixFunction
        (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
        (MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho)
        (Fin.append
          (MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho +
            MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb values)
          y))
    roleValues
    (MainTheorem.Eq30.m1HoistedKeyRoleShift data hnormal common rho)]
  rw [mul_pow, hCharacter_sq, one_mul]
  rfl

/-- **The first-row chart at the hoisted key.** At a fixed key `(common, ρ)` and shared
frequency there exist a prefix `pref`, a translate `transl` and a bijection `E` from the five
private batches onto the hoisted `Qt` assignments such that, for all private batches and left
frequencies, the first-row coefficient square is the squared Lemma 3.20 prefix coefficient at
`pref` with `Qt` argument `transl + E values`.

The witnesses are `m1HoistedKeyPrefix`, `m1HoistedKeyQtTranslate` and
`hoistedPrivateReadoutEquiv`, and the identity is `m1HoistedChartFiber`. Its proof uses three
facts: the static assignment splits into a key part and a private part, with `ρ` in the key part;
the `K₁` source map of the first row rewrites the coefficient at the selected live frequency; and
the private static shift reads exactly the five private `Qt` source-row blocks, which the hoisted
layout places in the `Qt` window. The six-batch form `MainTheorem.Eq30.m1PrivateChartPresentation`
is deduced from this one using `Basis26.NormalForm.r13_eq_zero`, a consequence of the field `hn2`
of `Basis26.NormalForm`. -/
theorem MainTheorem.Eq30.m1HoistedPrivateChartPresentation
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    ∃ (pref : HVertex (Fin (termOneHoistedPrefixLength data)) V)
      (transl : HVertex (Fin (termOneHoistedQtLength data)) V)
      (E : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V ≃
        HVertex (Fin (termOneHoistedQtLength data)) V),
      ∀ (values : MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V)
        (left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6),
        MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
            data hnormal B F shared left
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    values.1.1), 0))
            values.2 values.1.2 =
          (prefixFourierCoefficientFunction B
            (lemma320PrefixFunction
              (recastTupleFunction (termOneHoistedPrefixZoomLength data) F)
              pref)
            (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
            (fun i => transl i + E values i)) ^ 2 :=
  ⟨MainTheorem.Eq30.m1HoistedKeyPrefix data hnormal common rho,
    MainTheorem.Eq30.m1HoistedKeyQtTranslate data hnormal common rho,
    MainTheorem.Eq30.hoistedPrivateReadoutEquiv data hnormal hb,
    fun values left =>
      MainTheorem.Eq30.m1HoistedChartFiber data hnormal hb B F common rho
        shared values left⟩

/-- At each key `(common, ρ)` and shared frequency, the first-row conditional mass
`firstHoistedConditionalSquareMass` equals the hoisted prefix first factor at some prefix. -/
theorem MainTheorem.Eq30.firstHoistedConditionalSquareMass_eq_somePrefixFirstFactor
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    ∃ pref : HVertex (Fin (termOneHoistedPrefixLength data)) V,
      MainTheorem.Eq30.firstHoistedConditionalSquareMass
          data hnormal B F common rho shared =
        termOneHoistedPrefixFirstFactor data B F pref shared := by
  classical
  obtain ⟨pref, transl, E, hE⟩ :=
    MainTheorem.Eq30.m1HoistedPrivateChartPresentation
      data hnormal hb B F common rho shared
  refine ⟨pref, ?_⟩
  rw [termOneHoistedPrefixFirstFactor_eq_avg_prefixTailFiberMass]
  have hA : MainTheorem.Eq30.firstHoistedConditionalSquareMass
        data hnormal B F common rho shared =
      Probability.avg (fun rest :
          MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            termOneHoistedPrefixTailFiberMass data B F pref shared
              (fun i => transl i + E ((rest, deltaP), gammaBar) i)))) := by
    unfold MainTheorem.Eq30.firstHoistedConditionalSquareMass
      termOneHoistedPrefixTailFiberMass
    refine congrArg Probability.avg (funext fun rest => ?_)
    refine congrArg Probability.avg (funext fun deltaP => ?_)
    refine congrArg Probability.avg (funext fun gammaBar => ?_)
    exact Finset.sum_congr rfl fun left _ =>
      hE ((rest, deltaP), gammaBar) left
  have hB2 :
      Probability.avg (fun rest :
          MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            termOneHoistedPrefixTailFiberMass data B F pref shared
              (fun i => transl i + E ((rest, deltaP), gammaBar) i)))) =
        Probability.avg (fun values :
            MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V =>
          termOneHoistedPrefixTailFiberMass data B F pref shared
            (fun i => transl i + E values i)) := by
    rw [← Probability.avg_prod_eq_avg_avg, ← Probability.avg_prod_eq_avg_avg]
  have hC :
      Probability.avg (fun values :
          MainTheorem.Eq30.FinalM1HoistedPrivateBatch data V =>
          termOneHoistedPrefixTailFiberMass data B F pref shared
            (fun i => transl i + E values i)) =
        Probability.avg (fun Qt : HVertex (Fin (termOneHoistedQtLength data)) V =>
          termOneHoistedPrefixTailFiberMass data B F pref shared
            (fun i => transl i + Qt i)) :=
    avg_comp_equiv E
      (fun Qt => termOneHoistedPrefixTailFiberMass data B F pref shared
        (fun i => transl i + Qt i))
  have hD :
      Probability.avg (fun Qt : HVertex (Fin (termOneHoistedQtLength data)) V =>
        termOneHoistedPrefixTailFiberMass data B F pref shared
          (fun i => transl i + Qt i)) =
        Probability.avg (termOneHoistedPrefixTailFiberMass data B F pref shared) :=
    avg_tuple_add_left transl
      (termOneHoistedPrefixTailFiberMass data B F pref shared)
  rw [hA, hB2, hC, hD]

/-- **The first-row bound at the hoisted key.** If `F` is `0/1`-valued, basis invariant and
`HPseudorandom F idx.1 eps`, `idx.1 < l` and `B` is orthogonal, then at every key `(common, ρ)` and
shared frequency the first-row conditional mass is at most
`lemma320FinalBound idx.1 (termOneDim 0 … * l) eps`, with the paper's exponent `d₁`. -/
theorem MainTheorem.Eq30.firstHoistedConditionalSquareMass_le_final
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (hpr : HPseudorandom F idx.1 eps) (hidxlt : idx.1 < l)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.firstHoistedConditionalSquareMass
        data hnormal B F common rho shared ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim 0
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6 * l) eps := by
  obtain ⟨pref, hpref⟩ :=
    MainTheorem.Eq30.firstHoistedConditionalSquareMass_eq_somePrefixFirstFactor
      data hnormal hb B F common rho shared
  rw [hpref]
  exact termOneHoistedPrefixFirstFactor_le_final
    data B hB F hBasis h01 hpr hidxlt pref shared

end Grassmann.Pseudorandom
