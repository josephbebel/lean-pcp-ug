import Grassmann.Pseudorandom.Eq29.Carriers

/-!
# The explicit residual atom equivalence of eq. (29)

The residual part of the ambient renaming into the static/live coordinates of §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), in explicit form: the refined residual index `Eq29.RoutedResidualSourceIndex` and the
bijection `Eq29.routedResidualAtomEquiv`, defined by pattern matching, from it onto
`CleanKAmbientStaticIndex ⊕ CleanKPQCopiesIndex` (the static coordinates, and the live `p`, `q`
coordinates on `Δ₀'`, `Δ₀''`, `Δ₁` together with `z_{Ψ₇a}`).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Fourier.NormalForm

noncomputable section

universe u

/-- The refined residual index of the eq. (29) ambient renaming.

It is the source type of `Eq29.residualAtomEquiv` with two blocks split further:

* each mixed block `Fin d1` (the matched `p`, resp. `q`, indices outside `Δ₀`) is split as
  `(((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)`, the Lemma A.3 sub-blocks
  `Δ₁`, `Δ_{[2:m]} = Δ₂ ∪ … ∪ Δ_m`, `Ω₁`, `Ω₂` (in the shape of `delta1Equiv`);
* the pure-left block `Fin cPureL` (the `u` variables) is split as `Fin gamma ⊕ Fin gammaBar`,
  i.e. `u_Γ` and `u_Γ̄`.

The block order is that of `Eq29.residualAtomEquiv`:
`(((v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) ⊕ (Ψ₇a ⊕ Ψ₇b)) ⊕ (r ⊕ g))`, where `p` and `q` are split as
`Δ₀' ⊕ Δ₀''` followed by the sub-blocks above. -/
abbrev Eq29.RoutedResidualSourceIndex
    (g rRows v gamma gammaBar w psi7b psi7a d0Right
      delta1 deltaTail omega1 omega2 : ℕ) : Type :=
  (((Fin v ⊕
        ((((Fin psi7a ⊕ Fin d0Right) ⊕
                (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)) ⊕
              (Fin gamma ⊕ Fin gammaBar)) ⊕
            (((Fin psi7a ⊕ Fin d0Right) ⊕
                (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)) ⊕
              Fin w))) ⊕
      (Fin psi7a ⊕ Fin psi7b)) ⊕
    (Fin rRows ⊕ Fin g))

/-- An explicit bijection from the refined residual index onto
`CleanKAmbientStaticIndex ⊕ CleanKPQCopiesIndex`: the `Δ₀'`, `Δ₀''`, `Δ₁` atoms of the `p` and
`q` blocks and the `Ψ₇a` part of the `z_{Ψ₇}` block go to the `P, Q` copy slots
`cleanKPQ_*Index`, and every other atom to its static slot. `Eq29.residualAtomEquiv` only
asserts that some bijection exists (by a cardinality count); this one is defined by pattern
matching, so its values on individual atoms hold by `rfl`. -/
def Eq29.routedResidualAtomEquiv
    (g rRows v gamma gammaBar w psi7b psi7a d0Right
      delta1 deltaTail omega1 omega2 : ℕ) :
    Eq29.RoutedResidualSourceIndex
        g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2 ≃
      (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1 omega2
          gamma gammaBar w psi7b ⊕
        CleanKPQCopiesIndex psi7a d0Right delta1) where
  toFun := fun x =>
    match x with
    -- core intersection  v → static v slot  Sum.inl (inl⁷ (inr))
    | Sum.inl (Sum.inl (Sum.inl v)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr v))))))))
    -- P copy -----------------------------------------------------------------
    -- p0 : Δ₀' → cleanKPQ_P0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))) =>
        Sum.inr (cleanKPQ_P0Index i)
    -- p0'' : Δ₀'' → cleanKPQ_P0pp
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))) =>
        Sum.inr (cleanKPQ_P0ppIndex i)
    -- p1 : Δ₁ → cleanKPQ_P1
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))))))) =>
        Sum.inr (cleanKPQ_P1Index i)
    -- pdt : Δ_{[2:m]} → static deltaTail P slot  Sum.inl (inl⁶ (inr (inl)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))))))
    -- po1 : Ω₁ → static omega1 P slot  Sum.inl (inl⁵ (inr (inl)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr i))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))))
    -- po2 : Ω₂ → static omega2 P slot  Sum.inl (inl⁴ (inr (inl)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))))
    -- gamma : u_Γ → static gamma slot  Sum.inl (inl³ (inr))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl i))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    -- gammaBar : u_Γ̄ → static gammaBar slot  Sum.inl (inl² (inr))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr i))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
    -- Q copy -----------------------------------------------------------------
    -- q0 : Δ₀' → cleanKPQ_Q0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))))) =>
        Sum.inr (cleanKPQ_Q0Index i)
    -- q0'' : Δ₀'' → cleanKPQ_Q0pp
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))))) =>
        Sum.inr (cleanKPQ_Q0ppIndex i)
    -- q1 : Δ₁ → cleanKPQ_Q1
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))))))) =>
        Sum.inr (cleanKPQ_Q1Index i)
    -- qdt : Δ_{[2:m]} → static deltaTail Q slot  Sum.inl (inl⁶ (inr (inr)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))))))
    -- qo1 : Ω₁ → static omega1 Q slot  Sum.inl (inl⁵ (inr (inr)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr i))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))))
    -- qo2 : Ω₂ → static omega2 Q slot  Sum.inl (inl⁴ (inr (inr)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))))
    -- w : pure-right → static w slot  Sum.inl (inl (inr))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr i)))) =>
        Sum.inl (Sum.inl (Sum.inr i))
    -- z-tail & psi7b ---------------------------------------------------------
    -- z0 : Ψ₇a → cleanKPQ_Z0
    | Sum.inl (Sum.inr (Sum.inl i)) =>
        Sum.inr (cleanKPQ_Z0Index i)
    -- psi7b : Ψ₇b → static psi7b slot  Sum.inl (inr)
    | Sum.inl (Sum.inr (Sum.inr i)) =>
        Sum.inl (Sum.inr i)
    -- intersections ----------------------------------------------------------
    -- rRows : firstThree∩ → static rRows slot  Sum.inl (inl⁸ (inr))
    | Sum.inr (Sum.inl i) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))))
    -- g : fourwise∩ → static g slot  Sum.inl (inl⁸ (inl))
    | Sum.inr (Sum.inr i) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))))))
  invFun := fun y =>
    match y with
    -- static side ------------------------------------------------------------
    -- g
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))))) =>
        Sum.inr (Sum.inr i)
    -- rRows
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))))) =>
        Sum.inr (Sum.inl i)
    -- v
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))) =>
        Sum.inl (Sum.inl (Sum.inl i))
    -- deltaTail P
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i))))))))
    -- deltaTail Q
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr i))))))))
    -- omega1 P
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr i)))))))
    -- omega1 Q
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr i)))))))
    -- omega2 P
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))))
    -- omega2 Q
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr i))))))
    -- gamma
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))))
    -- gammaBar
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))))
    -- w
    | Sum.inl (Sum.inl (Sum.inr i)) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr i))))
    -- psi7b
    | Sum.inl (Sum.inr i) =>
        Sum.inl (Sum.inr (Sum.inr i))
    -- PQ side ----------------------------------------------------------------
    -- P0
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))
    -- Q0
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))))
    -- Z0
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr i))) =>
        Sum.inl (Sum.inr (Sum.inl i))
    -- P0''
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl i))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))
    -- Q0''
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr i))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i))))))
    -- P1
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))))))
    -- Q1
    | Sum.inr (Sum.inr (Sum.inr i)) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))))))
  left_inv := by
    rintro ((( _ |
        ( ( ( (_ | _) | (((_ | _) | _) | _) ) | (_ | _) ) |
          ( ( (_ | _) | (((_ | _) | _) | _) ) | _ ) ) ) |
      (_ | _)) | (_ | _)) <;> rfl
  right_inv := by
    rintro ( ( ( ( ( ( ( ( ( (_ | _) | _ ) | (_ | _) ) | (_ | _) ) | (_ | _) ) | _ ) | _ ) | _ ) | _ ) |
      ( ( ( (_ | _) | _ ) | (_ | _) ) | (_ | _) ) ) <;> rfl


end

end Grassmann.Pseudorandom
