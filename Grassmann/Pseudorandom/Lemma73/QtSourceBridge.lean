import Grassmann.Pseudorandom.Lemma73.K4SourceBridge

/-!
# Lemma 7.3 of Khot–Minzer–Safra: the fourth-row `Qt` static source map

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). This is the static counterpart of
`Grassmann.Pseudorandom.Lemma73.K4SourceBridge`, and the fourth-row counterpart of
`Grassmann.Pseudorandom.Basis26.QuotientRows` (which unpacks the first-row display field
`m1FirstRowPhysicalQtSourceRowDisplay`).

The field `Basis26.NormalForm.fourthRowBasis26QtDisplay` states, at the block counts
`data.HN.carriers` of the normal form, that the basis-(26) static readout of the fourth matrix
reads off six single ambient source rows `ρ q : Fin i`, placed in the `t`-window immediately
before the eight `K₄` role rows. This file turns that field into:

* `Basis26.NormalForm.m4PhysicalQtSourceMap`, the static `Qt` source map;
* `Basis26.NormalForm.m4FourthRowPhysicalQtSourceRow`, the choice of source rows, with its
  position `m4FourthRowPhysicalQtSourceRow_val` and the description
  `m4PhysicalQtSourceMap_eq_funLeft` of the source map as a `funLeft`;
* the Kronecker-delta readout `basis26Repr_fourthSelected_single` on the five atomic
  `t`-block slots, and `tupleLinearMapAction_m4PhysicalQtSourceMap_hoisted`, which places the
  `Qt` shift in the `t`-window of the Term 2 layout.

The field quantifies over the six count equations rather than using `data.countsMatch`
directly: where the normal form is built, `countsMatch` is stated at counts that are only
definitionally equal to those in `HN.carriers`. Since `Basis26.CountsMatch` is `Prop`-valued,
instantiating the equations with `data.countsMatch.*_eq` gives the same statement by proof
irrelevance.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The fourth-row `Qt` static readout of the normal form on the six `t`-block slots:
`Basis26.fourthQtCarrierReadout` at the block counts `data.HN.carriers`, with the six count
equations supplied by `data.countsMatch`. -/
noncomputable def Basis26.NormalForm.m4QtCarrierReadout
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      ((FourthInputQtStaticIndex data.HN.carriers.n1 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.psi7b ⊕
        Fin data.HN.carriers.gamma) → F2) :=
  Basis26.fourthQtCarrierReadout A data.hnormal data.hUsup
    (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
    (n3 := data.HN.carriers.n3)
    data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
    data.countsMatch.omega1_eq data.countsMatch.omega2_eq
    data.countsMatch.psi7b_eq data.countsMatch.gamma_eq

/-- The fourth-row `Qt` static source map: the basis-(26) static readout of the fourth
matrix, as a map on source frequencies. The first-row analogue is
`Basis26.NormalForm.m1PhysicalQtSourceMap`. -/
noncomputable def Basis26.NormalForm.m4PhysicalQtSourceMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      ((FourthInputQtStaticIndex data.HN.carriers.n1 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.psi7b ⊕
        Fin data.HN.carriers.gamma) → F2) :=
  data.m4QtCarrierReadout.comp (data.HN.coeffMap 3)

/-- The fourth-row display field, unpacked: there is a choice of six blocks of consecutive
source rows, placed in the `t`-window in the paper's order `r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ7b`,
along which the fourth-row `Qt` static source map is a `funLeft`.

The first-row analogue is `Basis26.NormalForm.m1FirstRowPhysicalQtSourceRowExists`. -/
theorem Basis26.NormalForm.m4FourthRowPhysicalQtSourceRowExists
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    ∃ ρ : (FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) → Fin i,
      data.m4PhysicalQtSourceMap = LinearMap.funLeft F2 F2 ρ ∧
      ∀ q, (ρ q : ℕ) =
        (i - ((data.HN.carriers.n1 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.source.sharedA2.n1 + data.source.sharedA2.n3 +
                data.source.sharedA2.n5 + data.source.a7Rank) +
              (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
                data.source.sharedA2.n6 + data.source.delta1Count)))) +
          Basis26.fourthQtCarrierWindowOffset q := by
  obtain ⟨ρ, hpos, hlaw⟩ :=
    data.fourthRowBasis26QtDisplay
      data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
      data.countsMatch.omega1_eq data.countsMatch.omega2_eq
      data.countsMatch.psi7b_eq data.countsMatch.gamma_eq
  exact ⟨ρ, hlaw, hpos⟩

/-- The source rows read by the fourth-row basis-(26) `Qt` static family, chosen from
`m4FourthRowPhysicalQtSourceRowExists`. The first-row analogue is
`m1FirstRowPhysicalQtSourceRow`. -/
noncomputable def Basis26.NormalForm.m4FourthRowPhysicalQtSourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (FourthInputQtStaticIndex data.HN.carriers.n1 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2
        data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) → Fin i :=
  data.m4FourthRowPhysicalQtSourceRowExists.choose

theorem Basis26.NormalForm.m4PhysicalQtSourceMap_eq_funLeft
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.m4PhysicalQtSourceMap =
      LinearMap.funLeft F2 F2 data.m4FourthRowPhysicalQtSourceRow :=
  data.m4FourthRowPhysicalQtSourceRowExists.choose_spec.1

theorem Basis26.NormalForm.m4FourthRowPhysicalQtSourceRow_val
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) :
    (data.m4FourthRowPhysicalQtSourceRow q : ℕ) =
      (i - ((data.HN.carriers.n1 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.source.sharedA2.n1 + data.source.sharedA2.n3 +
              data.source.sharedA2.n5 + data.source.a7Rank) +
            (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
              data.source.sharedA2.n6 + data.source.delta1Count)))) +
        Basis26.fourthQtCarrierWindowOffset q :=
  data.m4FourthRowPhysicalQtSourceRowExists.choose_spec.2 q

/-- The six row-4 `Qt` static source rows are distinct: the window offsets are
injective and the whole window fits below `i`. -/
theorem Basis26.fourthQtCarrierWindowOffset_injective
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ} :
    Function.Injective
      (Basis26.fourthQtCarrierWindowOffset
        (r24 := r24) (deltaTail := deltaTail) (omega1 := omega1)
        (omega2 := omega2) (gamma := gamma) (psi7b := psi7b)) := by
  rintro (((((a | a) | a) | a) | a) | a) (((((b | b) | b) | b) | b) | b) hab <;>
    simp only [Basis26.fourthQtCarrierWindowOffset] at hab <;>
    have ha := a.isLt <;> have hb := b.isLt <;>
    first
      | (have hEq : a = b := Fin.ext (by omega); subst hEq; rfl)
      | (exact absurd hab (by omega))

/-- Every row-4 `Qt` static role lands inside the `t`-window. -/
theorem Basis26.fourthQtCarrierWindowOffset_lt
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (q : FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
      Fin gamma) :
    Basis26.fourthQtCarrierWindowOffset q <
      r24 + deltaTail + omega1 + omega2 + gamma + psi7b := by
  rcases q with (((((a | a) | a) | a) | a) | a) <;>
    simp only [Basis26.fourthQtCarrierWindowOffset] <;>
    have ha := a.isLt <;> omega

/-- The six `t`-block slots have exactly as many elements as the `t`-window. -/
theorem Basis26.fourthQtCarrier_card
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ} :
    Fintype.card (FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
        Fin gamma) =
      r24 + deltaTail + omega1 + omega2 + gamma + psi7b := by
  simp only [FourthInputQtStaticIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The six `t`-block slots listed in the paper's `t`-window order
`r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ7b`. This is the fourth-row counterpart of `hoistedQtEquiv`; unlike
row 1, no block is moved out of the window (the `r24` block, empty for a normal form, stays
inside), so the window is the plain sum of the six blocks. -/
noncomputable def Basis26.fourthQtWindowEquiv
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ} :
    (FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
        Fin gamma) ≃
      Fin (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) :=
  Equiv.ofBijective
    (fun q => ⟨Basis26.fourthQtCarrierWindowOffset q,
      Basis26.fourthQtCarrierWindowOffset_lt q⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ hab =>
        Basis26.fourthQtCarrierWindowOffset_injective (congrArg Fin.val hab),
        by rw [Basis26.fourthQtCarrier_card, Fintype.card_fin]⟩)

@[simp] theorem Basis26.fourthQtWindowEquiv_val
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (q : FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
      Fin gamma) :
    ((Basis26.fourthQtWindowEquiv
        (r24 := r24) (deltaTail := deltaTail) (omega1 := omega1)
        (omega2 := omega2) (gamma := gamma) (psi7b := psi7b) q : Fin _) : ℕ) =
      Basis26.fourthQtCarrierWindowOffset q :=
  rfl

/-- The six row-4 `Qt` static source rows are distinct. The first-row analogue is
`m1FirstRowPhysicalQtSourceRow_injective`. -/
theorem Basis26.NormalForm.m4FourthRowPhysicalQtSourceRow_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective data.m4FourthRowPhysicalQtSourceRow := by
  intro a b hab
  apply Basis26.fourthQtCarrierWindowOffset_injective
  have hva := data.m4FourthRowPhysicalQtSourceRow_val a
  have hvb := data.m4FourthRowPhysicalQtSourceRow_val b
  have hv : (data.m4FourthRowPhysicalQtSourceRow a : ℕ) =
      (data.m4FourthRowPhysicalQtSourceRow b : ℕ) := congrArg Fin.val hab
  omega

/-! ## The row-4 Kronecker collapse on the five atomic `t`-block slots -/

/-- The basis-(26) coordinate of `HN.coeffMap 3 z` at the selected static atom of an atomic
`t`-block slot `q` is the `q`-th component of the `Qt` static source map applied to `z`.

The first-row analogue is `MainTheorem.Eq30.basis26Repr_firstSelectedPrivateStaticIndex`
(module `Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation`), which needs a basis
hypothesis `hb` (the identification with `migratedForm18Basis`) and a
`form18ToBasis26Index` rewrite. At row 4 the statement holds by `rfl`: the field
`fourthRowBasis26QtDisplay` states the readout at the level of maps, and its atomic part is
`Finsupp.lapply (fourthQtCarrierSelectedIndex q)` composed with the basis-(26) `repr`, which is
what `basis26Basis` unfolds to. So no `hb` hypothesis is needed, as in
`m4HoistedPrivateShift_exists_append`. -/
theorem MainTheorem.Eq30.basis26Repr_fourthSelectedPrivateStaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (z : Fin idx.1 → F2)
    (q : FourthInputQtStaticIndex data.HN.carriers.n1
      data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.psi7b) :
    (data.basis26Basis hnormal).repr (data.HN.coeffMap 3 z)
        (Sum.inl (Basis26.fourthSelectedPrivateStaticIndex
          (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
          (n3 := data.HN.carriers.n3)
          data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          data.countsMatch.psi7b_eq q)) =
      data.m4PhysicalQtSourceMap z (Sum.inl q) := rfl

/-- The five atomic `t`-block slots read a Kronecker delta off the `Qt` source
rows: the basis-(26) coordinate of the `q'`-th selected source row at the `q`-th
selected static atom is `1` exactly when `q = q'`. -/
theorem MainTheorem.Eq30.basis26Repr_fourthSelected_single
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (q : FourthInputQtStaticIndex data.HN.carriers.n1
      data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.psi7b)
    (q' : FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) :
    (data.basis26Basis hnormal).repr
        (data.HN.coeffMap 3
          (Pi.single (data.m4FourthRowPhysicalQtSourceRow q') 1))
        (Sum.inl (Basis26.fourthSelectedPrivateStaticIndex
          (n0 := data.HN.carriers.n0) (n2 := data.HN.carriers.n2)
          (n3 := data.HN.carriers.n3)
          data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          data.countsMatch.psi7b_eq q)) =
      if Sum.inl q = q' then 1 else 0 := by
  classical
  rw [MainTheorem.Eq30.basis26Repr_fourthSelectedPrivateStaticIndex
    data hnormal _ q, data.m4PhysicalQtSourceMap_eq_funLeft,
    LinearMap.funLeft_apply, Pi.single_apply]
  by_cases h : Sum.inl q = q'
  · rw [ite_eq_left h, ite_eq_left (congrArg data.m4FourthRowPhysicalQtSourceRow h)]
  · rw [ite_eq_right h, ite_eq_right (fun hEq =>
      h (data.m4FourthRowPhysicalQtSourceRow_injective hEq))]

/-! ## The `t`-window at the block counts of the normal form -/

/-- The fourth-row `t`-window ordering at the `r24` count of the normal form.

`Basis26.fourthQtWindowEquiv` is stated at the `n1` count that the display field uses;
`NormalForm.Blocks.r24_eq_n1` transports it to the `r24` count that the Term 2 layout
`termTwoPrefixRankLayout_data` uses. -/
noncomputable def Basis26.NormalForm.m4QtWindowEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (FourthInputQtStaticIndex data.HN.carriers.n1 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2
        data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) ≃
      Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) :=
  Basis26.fourthQtWindowEquiv.trans
    (finCongr (by rw [data.HN.carriers.r24_eq_n1]))

theorem Basis26.NormalForm.m4QtWindowEquiv_val
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) :
    ((data.m4QtWindowEquiv q : Fin _) : ℕ) =
      Basis26.fourthQtCarrierWindowOffset q :=
  rfl

/-- The position of the fourth-row `Qt` source rows, restated with the counts in
`HN.carriers` used by `termTwoPrefixRankLayout_data`. Same content as
`m4FourthRowPhysicalQtSourceRow_val`; the two forms of the counts are definitionally but not
syntactically equal, and `omega` compares atoms syntactically. -/
theorem MainTheorem.Eq30.m4QtSourceRow_val_layout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) :
    (data.m4FourthRowPhysicalQtSourceRow q : ℕ) =
      (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
        Basis26.fourthQtCarrierWindowOffset q := by
  have hbase := data.m4FourthRowPhysicalQtSourceRow_val q
  have hr24 : data.HN.carriers.r24 = data.HN.carriers.n1 :=
    data.HN.carriers.r24_eq_n1
  have h1 : data.HN.carriers.sigma1 = data.source.sharedA2.n1 :=
    data.countsMatch.sigma1_eq
  have h2 : data.HN.carriers.sigma2 = data.source.sharedA2.n2 :=
    data.countsMatch.sigma2_eq
  have h3 : data.HN.carriers.sigma3 = data.source.sharedA2.n3 :=
    data.countsMatch.sigma3_eq
  have h4 : data.HN.carriers.sigma4 = data.source.sharedA2.n4 :=
    data.countsMatch.sigma4_eq
  have h5 : data.HN.carriers.phi5 = data.source.sharedA2.n5 :=
    data.countsMatch.phi5_eq
  have h6 : data.HN.carriers.phi6 = data.source.sharedA2.n6 :=
    data.countsMatch.phi6_eq
  have h7 : data.HN.carriers.psi7a = data.source.a7Rank :=
    data.countsMatch.psi7a_eq
  have hde : data.HN.carriers.delta1 = data.source.delta1Count :=
    data.countsMatch.delta1_eq
  omega

/-! ## The row-4 `Qt` shift sits exactly in the `t`-window -/

/-- Acting by the fourth-row `Qt` static source map places the six `t`-block values in the
`t`-window of the Term 2 layout `[prefix][Qt][roles]`, in the window's order, and vanishes on
the prefix and on the role window.

The first-row analogue is `MainTheorem.Eq30.tupleLinearMapAction_m1PhysicalQtSourceMap_hoisted`.
Unlike row 1 there is no hypothesis `hy`: row 1 moves its empty `r13` block out of the window
and so must know the shift vanishes there, whereas here the `r24` block stays inside the
window. -/
theorem MainTheorem.Eq30.tupleLinearMapAction_m4PhysicalQtSourceMap_hoisted
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (y : (FourthInputQtStaticIndex data.HN.carriers.n1
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
      Fin data.HN.carriers.gamma) → V) :
    (fun j : Fin ((idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)))) =>
        tupleLinearMapAction data.m4PhysicalQtSourceMap y
          (Fin.cast (termTwoPrefixRankLayout_data data) j)) =
      Fin.append
        (0 : Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V)
        (Fin.append
          (fun i : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) =>
            y (data.m4QtWindowEquiv.symm i))
          (0 : Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V)) := by
  classical
  have hmap := data.m4PhysicalQtSourceMap_eq_funLeft
  have hinj := data.m4FourthRowPhysicalQtSourceRow_injective
  funext j
  refine Fin.addCases ?_ ?_ j
  · -- the prefix: no `Qt` row reaches it
    intro left
    rw [Fin.append_left, hmap]
    show tupleLinearMapAction _ y _ = (0 : Fin _ → V) left
    rw [Pi.zero_apply]
    refine tupleLinearMapAction_funLeft_apply_not_selected _ y _ ?_
    rintro ⟨q, hq⟩
    have hval : (data.m4FourthRowPhysicalQtSourceRow q : ℕ) = (left : ℕ) := by
      rw [hq]; rfl
    rw [MainTheorem.Eq30.m4QtSourceRow_val_layout data q] at hval
    have hleft := left.isLt
    omega
  · intro rest
    refine Fin.addCases ?_ ?_ rest
    · -- the `t`-window: exactly the six static blocks, in window order
      intro mid
      rw [Fin.append_right, Fin.append_left, hmap]
      have hrow :
          Fin.cast (termTwoPrefixRankLayout_data data)
              (Fin.natAdd _ (Fin.castAdd _ mid)) =
            data.m4FourthRowPhysicalQtSourceRow
              (data.m4QtWindowEquiv.symm mid) := by
        apply Fin.ext
        rw [MainTheorem.Eq30.m4QtSourceRow_val_layout data
          (data.m4QtWindowEquiv.symm mid)]
        have hoff :
            Basis26.fourthQtCarrierWindowOffset
                (data.m4QtWindowEquiv.symm mid) = (mid : ℕ) := by
          have hv := data.m4QtWindowEquiv_val (data.m4QtWindowEquiv.symm mid)
          rw [Equiv.apply_symm_apply] at hv
          exact hv.symm
        rw [hoff]
        rfl
      rw [hrow, tupleLinearMapAction_funLeft_apply_selected _ hinj]
    · -- the role window: no `Qt` row reaches it
      intro role
      rw [Fin.append_right, Fin.append_right, hmap]
      show tupleLinearMapAction _ y _ = (0 : Fin _ → V) role
      rw [Pi.zero_apply]
      refine tupleLinearMapAction_funLeft_apply_not_selected _ y _ ?_
      rintro ⟨q, hq⟩
      have hval : (data.m4FourthRowPhysicalQtSourceRow q : ℕ) =
          (idx.1 -
              ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                    data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                  (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                    data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              (role : ℕ)) := by
        rw [hq]; rfl
      rw [MainTheorem.Eq30.m4QtSourceRow_val_layout data q] at hval
      have hoff := Basis26.fourthQtCarrierWindowOffset_lt q
      have hr24 : data.HN.carriers.r24 = data.HN.carriers.n1 :=
        data.HN.carriers.r24_eq_n1
      omega

end Grassmann.Pseudorandom
