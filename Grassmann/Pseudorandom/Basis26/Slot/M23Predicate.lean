import Grassmann.Pseudorandom.Basis26.Slot.M1Predicate

/-!
# The equation-(26) `M₂` and `M₃` slot predicates on the clean-`K` index

The `M₂` and `M₃` counterparts of `cleanKSplitIsM1`: the sets `cleanKSplitIsM2` and
`cleanKSplitIsM3` of equation-(26) slots of the clean-`K` split index `CleanKAmbientSplitIndex`,
at arbitrary counts. Equation (26), at the start of §7 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006), displays the basis built in §5.
The clean-`K` split index is the basis-(26) index split into *static* coordinates (the `J`
column below, held fixed) and *live* coordinates (the `K` column, Fourier-expanded, with the
`σ(·)` shifts cleared); a *slot* is one of its positions, and an `M₂` (`M₃`) slot is one that
`M₂` (`M₃`) reads in (26).

## The block data from the paper

Equation (26) and the `J`/`K` split table below it:

```text
M₁x = g, r(1), v, p, u, y
M₂x = g, r(2), v, q, w, z
M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w

        J                                            K
M₁ :  {g, r(1), v, p_{Δ[2:m]}, u_Γ, u_Γ̄}          {p_{Δ₀∪Δ₁}, y_Φ₁, y_Φ₂, y_Φ₅, y_Φ₆}
M₂ :  {g, r(2), v, q_{Δ[2:m]}, w, z_{Ψ₇b}}         {q_{Δ₀∪Δ₁}, z_Ψ₁, z_Ψ₃, z_Ψ₅, z_Ψ₇a}
M₃ :  {g, r(3), (p+q)_{Δ[2:m]}, u_Γ, u_Γ̄, w}      {a, (p+q)_{Δ₀∪Δ₁}}
```

so, in the ambient form-(18) variables (`NormalForm.FirstThree.coreTailFullVariableIsSecondRow`
and its third-row analogue), `M₂ = {v, q, w, z}` and `M₃ = {a, p, q, u, w}`.

## The `M₃` `(p+q)` rows

Six of the fifteen equation-(26) `M₃` row blocks are `(p+q)` sums, so an `M₃` row has no single
clean-`K` coordinate. This does not matter: the index containment
`σ '' (blockTransport MⱼBlock) ⊆ e '' MⱼBlock` concerns a set of coordinates and never mentions
a row index, and for `M₁` the row display enters only through `Set.range data.m1CleanKTarget`,
which `cleanKSplitIsM1_subset_range_firstInputRowCleanKTarget` replaces by the slot predicate.
A row `(p+q)_j` is a sum of two ambient basis vectors and occupies only the coordinates
`{p_j, q_j}`, so the `M₃` slot set is an ordinary subset of the clean-`K` index that contains
both the `P` and the `Q` copy of every `Δ`/`Ω` block.

Hence no row display is defined for `M₂` or `M₃`; the slot predicate is used directly (see
`Basis26.NormalForm.sourceCleanKIsM2_subset_image`). For `M₁` the display is used because
`Eq29.FirstRowRouting.eq29AmbientRenaming_semanticFirstRow_isM1` is stated row by row.

## The tables

Clean-`K` static index
`((((((((Fin g ⊕ Fin rRows) ⊕ Fin v) ⊕ TwiceIndex deltaTail) ⊕ TwiceIndex omega1)
   ⊕ TwiceIndex omega2) ⊕ Fin gamma) ⊕ Fin gammaBar) ⊕ Fin w) ⊕ Fin psi7b`,
each `TwiceIndex` being the `(P, Q)` pair:

| slot | `g` | `r` | `v` | `Δtail` | `Ω₁` | `Ω₂` | `u_Γ` | `u_Γ̄` | `w` | `z_Ψ₇b` |
|------|-----|-----|-----|---------|------|------|-------|--------|-----|---------|
| `M₁` |  ✓  |  ✓  |  ✓  | `P`     | `P`  | `P`  |  ✓    |  ✓     |  ✗  |   ✗     |
| `M₂` |  ✓  |  ✓  |  ✓  | `Q`     | `Q`  | `Q`  |  ✗    |  ✗     |  ✓  |   ✓     |
| `M₃` |  ✓  |  ✓  |  ✗  | `P,Q`   | `P,Q`| `P,Q`|  ✓    |  ✓     |  ✓  |   ✗     |

Clean-`K` `A,Y,Z` index (`Σ₁` has three copies `a₁,y₁,z₁`; `Σ₂ = (a₂,y₂)`, `Σ₃ = (a₃,z₃)`,
`Σ₄ = a₄`, `Φ₅ = (y₅,z₅)`, `Φ₆ = y₆`):

| slot | `a₁` | `y₁` | `z₁` | `a₂` | `y₂` | `a₃` | `z₃` | `a₄` | `y₅` | `z₅` | `y₆` |
|------|------|------|------|------|------|------|------|------|------|------|------|
| `M₁` |  ✗   |  ✓   |  ✗   |  ✗   |  ✓   |  ✗   |  ✗   |  ✗   |  ✓   |  ✗   |  ✓   |
| `M₂` |  ✗   |  ✗   |  ✓   |  ✗   |  ✗   |  ✗   |  ✓   |  ✗   |  ✗   |  ✓   |  ✗   |
| `M₃` |  ✓   |  ✗   |  ✗   |  ✓   |  ✗   |  ✓   |  ✗   |  ✓   |  ✗   |  ✗   |  ✗   |

Clean-`K` `P,Q` index (`Δ₀' = Ψ₇a` has three copies `P₀,Q₀,Z₀`; `Δ₀'' = (P₀'',Q₀'')`,
`Δ₁ = (P₁,Q₁)`):

| slot | `P₀` | `Q₀` | `Z₀` | `P₀''` | `Q₀''` | `P₁` | `Q₁` |
|------|------|------|------|--------|--------|------|------|
| `M₁` |  ✓   |  ✗   |  ✗   |  ✓     |  ✗     |  ✓   |  ✗   |
| `M₂` |  ✗   |  ✓   |  ✓   |  ✗     |  ✓     |  ✗   |  ✓   |
| `M₃` |  ✓   |  ✓   |  ✗   |  ✓     |  ✓     |  ✓   |  ✓   |

The three predicates are pairwise incomparable and none is the complement of another: `g` and
the `r` rows are in all three, and `v` (`M₁`,`M₂`), `u` (`M₁`,`M₃`), `w` (`M₂`,`M₃`), `p`
(`M₁`,`M₃`) and `q` (`M₂`,`M₃`) are shared, as in equation (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

/-! ### `M₂` -/

/-- The equation-(26) `M₂` slots of the clean-`K` static index: `g`, `r(2)`, `v`, the `Q` halves
of `Δtail`/`Ω₁`/`Ω₂`, the pure-right `w` and the `z_{Ψ₇b}` block. Excluded: the `P` halves and
the pure-left pair `Γ ⊕ Γ̄`. -/
def cleanKStaticIsM2 (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    Set (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (Sum.elim (fun _ => True) (fun _ => True))
                (Sum.elim (fun _ => False) (fun _ => True)))
              (Sum.elim (fun _ => False) (fun _ => True)))
            (Sum.elim (fun _ => False) (fun _ => True)))
          (fun _ => False))
        (fun _ => False))
      (fun _ => True))
    (fun _ => True)

/-- The equation-(26) `M₂` slots of the clean-`K` `A,Y,Z` block: the `Z` copies
`Z₁, Z₃, Z₅`.  Excluded: every `A` copy and every `Y` copy. -/
def cleanKAYZIsM2 (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Set (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim (Sum.elim (fun _ => False) (fun _ => False))
              (fun _ => True))
            (Sum.elim (fun _ => False) (fun _ => False)))
          (Sum.elim (fun _ => False) (fun _ => True)))
        (fun _ => False))
      (Sum.elim (fun _ => False) (fun _ => True)))
    (fun _ => False)

/-- The equation-(26) `M₂` slots of the clean-`K` `P,Q` block: `Q₀`, `Z₀`
(`= z_{Ψ₇a}`), `Q₀''`, `Q₁`.  Excluded: `P₀`, `P₀''`, `P₁`. -/
def cleanKPQIsM2 (psi7a d0Right delta1 : ℕ) :
    Set (CleanKPQIndex psi7a d0Right delta1) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim (Sum.elim (fun _ => False) (fun _ => True)) (fun _ => True))
      (Sum.elim (fun _ => False) (fun _ => True)))
    (Sum.elim (fun _ => False) (fun _ => True))

/-- The equation-(26) `M₂` slots of the clean-`K` live index: `cleanKAYZIsM2` on the `A,Y,Z`
block and `cleanKPQIsM2` on the `P,Q` block. -/
def cleanKLiveIsM2
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Set (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1) :=
  Set.ofPred <| Sum.elim (· ∈ cleanKAYZIsM2 sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (· ∈ cleanKPQIsM2 psi7a d0Right delta1)

/-- The equation-(26) `M₂` slots of the clean-`K` split index: `cleanKStaticIsM2` on the static
part and `cleanKLiveIsM2` on the live part. -/
def cleanKSplitIsM2
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Set (CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :=
  Set.ofPred <| Sum.elim
    (· ∈ cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b)
    (· ∈ cleanKLiveIsM2 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)

/-! ### `M₃` -/

/-- The equation-(26) `M₃` slots of the clean-`K` static index: `g`, `r(3)`, both halves of
`Δtail`/`Ω₁`/`Ω₂` (the coordinates of the `(p+q)` sums), the pure-left pair `Γ ⊕ Γ̄` and the
pure-right `w`. Excluded: the interactive core `v` and the `z_{Ψ₇b}` block. -/
def cleanKStaticIsM3 (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    Set (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (Sum.elim (fun _ => True) (fun _ => False))
                (fun _ => True))
              (fun _ => True))
            (fun _ => True))
          (fun _ => True))
        (fun _ => True))
      (fun _ => True))
    (fun _ => False)

/-- The equation-(26) `M₃` slots of the clean-`K` `A,Y,Z` block: the `A` copies
`A₁, A₂, A₃, A₄`.  Excluded: every `Y` copy and every `Z` copy. -/
def cleanKAYZIsM3 (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Set (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim (Sum.elim (fun _ => True) (fun _ => False))
              (fun _ => False))
            (Sum.elim (fun _ => True) (fun _ => False)))
          (Sum.elim (fun _ => True) (fun _ => False)))
        (fun _ => True))
      (fun _ => False))
    (fun _ => False)

/-- The equation-(26) `M₃` slots of the clean-`K` `P,Q` block: both copies of
`Δ₀'`, `Δ₀''` and `Δ₁`; this is where the `(p+q)` sums of eq. (26) live.
Excluded: `Z₀` (`= z_{Ψ₇a}`). -/
def cleanKPQIsM3 (psi7a d0Right delta1 : ℕ) :
    Set (CleanKPQIndex psi7a d0Right delta1) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim (Sum.elim (fun _ => True) (fun _ => True)) (fun _ => False))
      (Sum.elim (fun _ => True) (fun _ => True)))
    (Sum.elim (fun _ => True) (fun _ => True))

/-- The equation-(26) `M₃` slots of the clean-`K` live index: `cleanKAYZIsM3` on the `A,Y,Z`
block and `cleanKPQIsM3` on the `P,Q` block. -/
def cleanKLiveIsM3
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Set (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1) :=
  Set.ofPred <| Sum.elim (· ∈ cleanKAYZIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (· ∈ cleanKPQIsM3 psi7a d0Right delta1)

/-- The equation-(26) `M₃` slots of the clean-`K` split index: `cleanKStaticIsM3` on the static
part and `cleanKLiveIsM3` on the live part. -/
def cleanKSplitIsM3
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Set (CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :=
  Set.ofPred <| Sum.elim
    (· ∈ cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b)
    (· ∈ cleanKLiveIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)

/-! ### Sample values of the three predicates

These values hold by definition (the proofs are `trivial` and `id`) and confirm entries of the
tables above; a misplaced `Sum.elim` nesting would change one of them. -/

/-- `p_{Δtail}` (the `P` half) is `M₁` and `M₃` but not `M₂`. -/
example (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (k : Fin deltaTail) :
    (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b k ∈
      cleanKStaticIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) ∧
    ¬ (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b k ∈
      cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) ∧
    (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b k ∈
      cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) :=
  ⟨trivial, id, trivial⟩

/-- `u_Γ` is `M₁` and `M₃` but not `M₂`; `u_Γ̄` likewise. -/
example (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (k : Fin gamma) (k' : Fin gammaBar) :
    (cleanKStaticGammaIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b k ∈
      cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) ∧
    ¬ (cleanKStaticGammaBarIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b k' ∈
      cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) :=
  ⟨trivial, id⟩

/-- The interactive core `v` is `M₁` and `M₂` but not `M₃`. -/
example (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (k : Fin v) :
    (cleanKStaticVIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b k ∈
      cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) ∧
    ¬ (cleanKStaticVIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b k ∈
      cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b) :=
  ⟨trivial, id⟩

/-- The `P,Q` live block: `P₀` is `M₁`/`M₃`, `Q₀` is `M₂`/`M₃`, `Z₀` is `M₂`
only. -/
example (psi7a d0Right delta1 : ℕ) (k : Fin psi7a) :
    (cleanKPQ_P0Index (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
        k ∈ cleanKPQIsM3 psi7a d0Right delta1) ∧
    (cleanKPQ_Q0Index (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
        k ∈ cleanKPQIsM2 psi7a d0Right delta1) ∧
    (cleanKPQ_Z0Index (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
        k ∈ cleanKPQIsM2 psi7a d0Right delta1) ∧
    ¬ (cleanKPQ_Z0Index (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
        k ∈ cleanKPQIsM3 psi7a d0Right delta1) :=
  ⟨trivial, trivial, trivial, id⟩

end Grassmann.Pseudorandom
