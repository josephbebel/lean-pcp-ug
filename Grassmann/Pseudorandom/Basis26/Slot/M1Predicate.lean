import Grassmann.Pseudorandom.Eq29.FirstRow.Coordinates

/-!
# The equation-(26) `M₁` slot predicate on the clean-`K` index

Part of the construction of basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The clean-`K` split index
`CleanKAmbientSplitIndex` is the basis-(26) index split into *static* coordinates (held fixed in
§7) and *live* coordinates (the variables of the `K₁ … K₄` expansion with the `σ(·)` shifts
cleared); a *slot* is one of its positions, and an `M₁` slot is one that `M₁` reads in (26). The
`M₁` index containment of
`Basis26.NormalForm.m1_indexContainment_of` needs the coordinate statement

```text
σ '' (data.blockTransport data.M1Block) ⊆ data.m1SourceSlots
```

Here `data.m1SourceSlots` is the `splitIndexTransport`-image of `Set.range data.m1CleanKTarget`,
and `splitIndexTransport` ends in an `Equiv.cast` over count equalities that cannot be
`subst`ed at the record's projections. This file therefore defines the `M₁` slot set directly,
as a `Sum.elim` predicate `cleanKSplitIsM1` on the clean-`K` split index
`CleanKAmbientSplitIndex` at arbitrary counts, and proves that every slot it admits is a row of
the equation-(26) first-row display `firstInputRowCleanKTarget`
(`cleanKSplitIsM1_subset_range_firstInputRowCleanKTarget`). The containment can then be proved
against the predicate, where the counts are variables and every `Equiv.cast` reduces, and
transported afterwards.

By eq. (26) the `M₁` row block is
`g, r(1), v, p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, p_{Δtail}, p_{Ω₁}, p_{Ω₂}, u_Γ, u_Γ̄,
y_{Σ₁}, y_{Σ₂}, y_{Φ₅}, y_{Φ₆}`, which in the clean-`K` split index is:

* static: `g`, the `r` rows, `v`, the `P` halves of `Δtail`, `Ω₁`, `Ω₂`, and the pure-left pair
  `Γ`, `Γ̄`;
* live: the `Y` copies `Y₁, Y₂, Y₅, Y₆` of the `A,Y,Z` block and the `P` copies `P₀, P₀'', P₁`
  of the `P,Q` block.

Everything else (the `Q` halves, `w`, `Ψ₇b`, the `A` and `Z` copies, `Q₀`, `Q₀''`, `Q₁`, `Z₀`)
is excluded.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

/-- The equation-(26) `M₁` slots of the clean-`K` static index: `g`, `r(1)`, `v`, the `P` halves
of `Δtail`/`Ω₁`/`Ω₂`, and the pure-left pair `Γ ⊕ Γ̄`. Excluded: the `Q` halves, `w` and
`Ψ₇b`. -/
def cleanKStaticIsM1 (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    Set (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :=
  {i | (Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (Sum.elim (fun _ => True) (fun _ => True))
                (Sum.elim (fun _ => True) (fun _ => False)))
              (Sum.elim (fun _ => True) (fun _ => False)))
            (Sum.elim (fun _ => True) (fun _ => False)))
          (fun _ => True))
        (fun _ => True))
      (fun _ => False))
    (fun _ => False)) i}

/-- The equation-(26) `M₁` slots of the clean-`K` `A,Y,Z` block: the `Y` copies
`Y₁, Y₂, Y₅, Y₆`. Every other copy, in particular every `A` and `Z` copy, is excluded. -/
def cleanKAYZIsM1 (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Set (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :=
  {i | (Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim (Sum.elim (fun _ => False) (fun _ => True))
              (fun _ => False))
            (Sum.elim (fun _ => False) (fun _ => True)))
          (fun _ => False))
        (fun _ => False))
      (Sum.elim (fun _ => True) (fun _ => False)))
    (fun _ => True)) i}

/-- The equation-(26) `M₁` slots of the clean-`K` `P,Q` block: `P₀`, `P₀''`,
`P₁`.  Excluded: `Q₀`, `Z₀`, `Q₀''`, `Q₁`. -/
def cleanKPQIsM1 (psi7a d0Right delta1 : ℕ) :
    Set (CleanKPQIndex psi7a d0Right delta1) :=
  {i | (Sum.elim
    (Sum.elim
      (Sum.elim (Sum.elim (fun _ => True) (fun _ => False)) (fun _ => False))
      (Sum.elim (fun _ => True) (fun _ => False)))
    (Sum.elim (fun _ => True) (fun _ => False))) i}

/-- The equation-(26) `M₁` slots of the clean-`K` live index: `cleanKAYZIsM1` on the `A,Y,Z`
block and `cleanKPQIsM1` on the `P,Q` block. -/
def cleanKLiveIsM1
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Set (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1) :=
  {i | Sum.elim (· ∈ cleanKAYZIsM1 sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (· ∈ cleanKPQIsM1 psi7a d0Right delta1) i}

/-- The equation-(26) `M₁` slots of the clean-`K` split index: `cleanKStaticIsM1` on the static
part and `cleanKLiveIsM1` on the live part. -/
def cleanKSplitIsM1
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Set (CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :=
  {i | Sum.elim
    (· ∈ cleanKStaticIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b)
    (· ∈ cleanKLiveIsM1 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) i}

/-- Every slot admitted by `cleanKSplitIsM1` is a row of the equation-(26) first-row display
`firstInputRowCleanKTarget` (read at `d0Left := psi7a`, as `m1CleanKTarget` is). -/
theorem cleanKSplitIsM1_subset_range_firstInputRowCleanKTarget
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    cleanKSplitIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ⊆
      Set.range (firstInputRowCleanKTarget g rRows v psi7a d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3
        sigma4 phi5 phi6) := by
  rintro (st | lv) hs
  · rcases st with ((((((((gg | rr) | vv) | (dtP | dtQ)) | (o1P | o1Q)) |
        (o2P | o2Q)) | ga) | gb) | ww) | pp
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl gg))))))))))))), rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr rr))))))))))))), rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr vv)))))))))))),
        rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr dtP)))))))), rfl⟩
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr o1P))))))), rfl⟩
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr o2P)))))), rfl⟩
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ga))))), rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gb)))), rfl⟩
    · exact hs.elim
    · exact hs.elim
  · rcases lv with (((((((a1 | y1) | z1) | (a2 | y2)) | (a3 | z3)) | a4) |
      (y5 | z5)) | y6) | (((p0 | q0) | z0) | (p0pp | q0pp)) | (p1 | q1)
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr y1))), rfl⟩
    · exact hs.elim
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inr y2)), rfl⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inr y5), rfl⟩
    · exact hs.elim
    · exact ⟨Sum.inr y6, rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr p0))))))))))), rfl⟩
    · exact hs.elim
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr p0pp)))))))))), rfl⟩
    · exact hs.elim
    · exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr p1))))))))), rfl⟩
    · exact hs.elim

end Grassmann.Pseudorandom
