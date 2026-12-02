import PCP.DHK.SubspaceAgreement.GoodViews

/-!
# Local affine distance for subspace-vs-point agreement

This file proves the finite-field distance estimate for local views in the soundness analysis of
the Hadamard linearity test of Dinur–Harsha–Kindler: if a local affine answer on a sampled affine
subspace is not the restriction of a global linear functional `g`, then it agrees with `g` on at
most a `1 / |K|` fraction of the subspace.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {K V View : Type*}

section LocalAffineDistance

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype View]

variable (S : AffineSubspaceSampler K V View)

/-- Restrict a global linear functional to the direction of one sampled affine subspace. -/
def globalLinearRestrictionToDirection
    (view : View) (g : V →ₗ[K] K) : S.direction view →ₗ[K] K where
  toFun w := g w.1
  map_add' x y := by
    simp [map_add]
  map_smul' c x := by
    simp [map_smul]

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype View] in
/--
The affine functional obtained by restricting a global linear map to a coset
evaluates to the global linear map on the ambient point.
-/
theorem affineFunctionalOnCoset_globalLinearRestriction_eq
    (view : View) (g : V →ₗ[K] K) (x : S.Fiber view) :
    affineFunctionalOnCoset
        (K := K) (V := V)
        (S.base view) (S.direction view)
        (g (S.base view)) (globalLinearRestrictionToDirection S view g) x =
      g x.1 := by
  unfold affineFunctionalOnCoset globalLinearRestrictionToDirection
  have hx : S.base view + (x.1 - S.base view) = x.1 := by
    abel
  calc
    g (S.base view) + g (x.1 - S.base view)
        = g (S.base view + (x.1 - S.base view)) := by
          rw [map_add]
    _ = g x.1 := by rw [hx]

variable (A : LocalAffineAnswers S)

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype View] in
/--
If the local affine data have the same constant and linear part as the global
restriction, then the local answer is exactly that global restriction on the
whole sampled affine subspace.
-/
theorem restrictsGlobalAtView_of_const_and_linear_eq
    {view : View} {g : V →ₗ[K] K}
    (hconst : A.const view = g (S.base view))
    (hlinear : A.linear view = globalLinearRestrictionToDirection S view g) :
    A.restrictsGlobalAtView S view g := by
  intro x
  unfold LocalAffineAnswers.value
  rw [hconst, hlinear]
  exact affineFunctionalOnCoset_globalLinearRestriction_eq S view g x

omit [Fintype K] [Fintype V] [Nonempty V] [Fintype View] in
/--
Failure to be a global restriction means either the affine constant or the
direction-linear part differs from the global restriction.
-/
theorem const_or_linear_ne_of_not_restrictsGlobalAtView
    {view : View} {g : V →ₗ[K] K}
    (hnot : ¬ A.restrictsGlobalAtView S view g) :
    A.const view ≠ g (S.base view) ∨
      A.linear view ≠ globalLinearRestrictionToDirection S view g := by
  by_cases hconst : A.const view = g (S.base view)
  · by_cases hlinear : A.linear view = globalLinearRestrictionToDirection S view g
    · exact False.elim (hnot
        (restrictsGlobalAtView_of_const_and_linear_eq S A hconst hlinear))
    · exact Or.inr hlinear
  · exact Or.inl hconst

omit [Nonempty V] [Fintype View] in
/--
If the local affine answer on `view` is not the restriction of the global linear functional `g`,
the two agree on at most a `1 / |K|` fraction of the sampled affine subspace. This is the local
analogue of the fact that distinct linear functionals over `K` agree on at most a `1 / |K|`
fraction of the points.
-/
theorem localCandidateAgreementMass_le_one_div_card_of_not_restrictsGlobalAtView
    {view : View} {g : V →ₗ[K] K}
    (hnot : ¬ A.restrictsGlobalAtView S view g) :
    localCandidateAgreementMass S A view g ≤ 1 / (Fintype.card K : ℝ) := by
  classical
  have hdiff := const_or_linear_ne_of_not_restrictsGlobalAtView S A hnot
  have hevent :
      (fun x : S.Fiber view => A.value ⟨view, x⟩ = g x.1) =
        (fun x : S.Fiber view =>
          affineFunctionalOnCoset
              (K := K) (V := V)
              (S.base view) (S.direction view)
              (A.const view) (A.linear view) x =
            affineFunctionalOnCoset
              (K := K) (V := V)
              (S.base view) (S.direction view)
              (g (S.base view)) (globalLinearRestrictionToDirection S view g) x) := by
    funext x
    apply propext
    constructor
    · intro hx
      rw [affineFunctionalOnCoset_globalLinearRestriction_eq S view g x]
      exact hx
    · intro hx
      rw [affineFunctionalOnCoset_globalLinearRestriction_eq S view g x] at hx
      exact hx
  rw [localCandidateAgreementMass, hevent]
  exact affineFunctionalOnCoset_agreement_eventProb_le
    (K := K) (V := V)
    (S.base view) (S.direction view)
    (c₁ := A.const view) (c₂ := g (S.base view))
    (ℓ₁ := A.linear view)
    (ℓ₂ := globalLinearRestrictionToDirection S view g)
    hdiff

omit [Nonempty V] [Fintype View] in
/--
Contrapositive form, used in the Moshkovitz–Raz stitching argument: if a local affine answer
agrees with a global linear functional on more than a `1 / |K|` fraction of its sampled affine
subspace, then it is that functional's restriction on the whole subspace.
-/
theorem restrictsGlobalAtView_of_one_div_card_lt_localCandidateAgreementMass
    {view : View} {g : V →ₗ[K] K}
    (hgt : 1 / (Fintype.card K : ℝ) < localCandidateAgreementMass S A view g) :
    A.restrictsGlobalAtView S view g := by
  by_contra hnot
  have hle := localCandidateAgreementMass_le_one_div_card_of_not_restrictsGlobalAtView
    (S := S) (A := A) hnot
  linarith

end LocalAffineDistance

end HadLintest

end

end PCP.DHK
