import Grassmann.Pseudorandom.NormalForm.CoordinateBases.GeneratedForm18

/-!
# Fourth-row A.2 projection

This file isolates the linear-algebraic content of Section 5.3 from the generated-coordinate
construction.  The first theorem proves the `a`-coordinate surjectivity used to form the
matched Appendix A.2 blocks.
-/

namespace Grassmann.Pseudorandom.NormalForm.FirstThree

noncomputable section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The coefficients of a row subspace in a form-(18) span basis. -/
noncomputable def rowCoefficients
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (a : Module.Basis α K U)
    (W : Submodule K E) :
    Submodule K (CoreTailFullVariableIndex A B C α →₀ K) :=
  let family := coreTailFullVariableFamily hC hABC a
  let independent := coreTailFullVariableFamily_linearIndependent hC hABC hdis a
  (W.comap (Submodule.span K (Set.range family)).subtype).map
    (linearIndependentSpanBasis family independent).repr.toLinearMap

/--
Every `a`-coordinate pattern is attained by the fourth row when the `a` complement lies in
the span of the first two rows and the fourth row.

This is the coefficient form of the Section 5.3 inclusion `A ⊆ Y ⊕ Z ⊕ W`: contributions
from the first two rows use only the non-`a` form-(18) variables, so subtracting them leaves a
fourth-row vector with the prescribed `a` coefficients.
-/
theorem aBlock_surjective
    {A B C U W : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (a : Module.Basis α K U)
    (hgeom : U ≤ (A ⊔ B) ⊔ W) (x : α →₀ K) :
    ∃ c ∈ rowCoefficients hC hABC hdis a W,
      ∀ index, c (Sum.inl index) = x index := by
  let family := coreTailFullVariableFamily hC hABC a
  have independent : LinearIndependent K family :=
    coreTailFullVariableFamily_linearIndependent hC hABC hdis a
  have hPairSpan :
      Submodule.span K (Set.range (family ∘ Sum.inr)) = A ⊔ B := by
    exact coreTailVariableFamily_span hC hABC
  have hblock : ∀ index : α,
      family (Sum.inl index) ∈
        Submodule.span K (Set.range (family ∘ Sum.inr)) ⊔ W := by
    intro index
    rw [hPairSpan]
    exact hgeom (a index).property
  obtain ⟨c, hc, hcoeff⟩ := linearIndependentSpanBasis_block_surjective
    family independent (Sum.inl : α → CoreTailFullVariableIndex A B C α)
    Sum.inl_injective W (Submodule.span K (Set.range (family ∘ Sum.inr)))
    (Submodule.span_mono (Set.range_comp_subset_range _ _))
    (fun p hp hpPair index =>
      linearIndependentSpanBasis_repr_block_eq_zero family independent Sum.inl Sum.inr
        (fun _ _ => Sum.inl_ne_inr) p hp hpPair index)
    hblock x
  refine ⟨c, ?_, hcoeff⟩
  exact hc

/-- The embedding of the form-(18) `y`-tail coordinates into the full variable index. -/
def yIndex (A B C : Submodule K E) (α : Type*) :
    FirstTailIndex A B C → CoreTailFullVariableIndex A B C α :=
  fun index ↦ Sum.inr (Sum.inr (Sum.inl index))

/-- The span of all form-(18) variables outside the `y`-tail block. -/
noncomputable def spanOffY
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Module.Basis α K U) :
    Submodule K E :=
  let family := coreTailFullVariableFamily hC hABC a
  Submodule.span K (family '' (Set.range (yIndex A B C α))ᶜ)

/-- The second row uses only form-(18) variables outside the `y`-tail block. -/
theorem secondRow_le_span_off_y
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (a : Module.Basis α K U) : B ≤ spanOffY hC hABC a := by
  let family := coreTailFullVariableFamily hC hABC a
  let y := yIndex A B C α
  change B ≤ Submodule.span K (family '' (Set.range y)ᶜ)
  refine le_trans (coreTailFullVariableFamily_isSecondRow_span_ge hC hABC a) ?_
  apply Submodule.span_mono
  rintro _ ⟨index, hindex, rfl⟩
  refine ⟨index, ?_, rfl⟩
  rintro ⟨tail, htail⟩
  subst index
  simp [y, yIndex, coreTailFullVariableIsSecondRow] at hindex

/-- The third row uses only form-(18) variables outside the `y`-tail block. -/
theorem thirdRow_le_span_off_y
    {A B C M3 U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUsup : C ⊔ U = M3) (a : Module.Basis α K U) :
    M3 ≤ spanOffY hC hABC a := by
  let family := coreTailFullVariableFamily hC hABC a
  let y := yIndex A B C α
  change M3 ≤ Submodule.span K (family '' (Set.range y)ᶜ)
  refine le_trans (coreTailFullVariableFamily_isThirdRow_span_ge hC hABC hUsup a) ?_
  apply Submodule.span_mono
  rintro _ ⟨index, hindex, rfl⟩
  refine ⟨index, ?_, rfl⟩
  rintro ⟨tail, htail⟩
  subst index
  simp [y, yIndex, coreTailFullVariableIsThirdRow] at hindex

/--
Every `y`-tail coordinate pattern is attained by the fourth row when the first row lies in
the span of the second and third rows and the fourth row.

This is the coefficient form of `Y ⊆ A ⊕ Z ⊕ W`.
-/
theorem yBlock_surjective
    {A B C M3 U W : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (hUsup : C ⊔ U = M3)
    (a : Module.Basis α K U) (hgeom : A ≤ (B ⊔ M3) ⊔ W)
    (x : FirstTailIndex A B C →₀ K) :
    ∃ c ∈ rowCoefficients hC hABC hdis a W,
      ∀ index, c (Sum.inr (Sum.inr (Sum.inl index))) = x index := by
  let family := coreTailFullVariableFamily hC hABC a
  let y := yIndex A B C α
  have independent : LinearIndependent K family :=
    coreTailFullVariableFamily_linearIndependent hC hABC hdis a
  have hComplementNamed : B ⊔ M3 ≤ spanOffY hC hABC a :=
    sup_le (secondRow_le_span_off_y hC hABC a)
      (thirdRow_le_span_off_y hC hABC hUsup a)
  have hComplement : B ⊔ M3 ≤
      Submodule.span K (family '' (Set.range y)ᶜ) :=
    hComplementNamed
  have hblock : ∀ index,
      family (y index) ∈ (B ⊔ M3) ⊔ W := by
    intro index
    apply hgeom
    exact (firstTailComplement_spec A B C).1
      (Module.Basis.ofVectorSpace K (firstTailComplement A B C) index).property
  have hComplementFull : B ⊔ M3 ≤ Submodule.span K (Set.range family) :=
    le_trans hComplement (Submodule.span_mono (Set.image_subset_range _ _))
  obtain ⟨c, hc, hcoeff⟩ := linearIndependentSpanBasis_block_surjective_of_span_image
    family independent y (fun _ _ h ↦ by simpa [y, yIndex] using h)
    W (B ⊔ M3) (Set.range y)ᶜ (fun index ↦ by simp)
    hComplementFull hComplement hblock x
  refine ⟨c, ?_, hcoeff⟩
  exact hc

/-- The embedding of the form-(18) `z`-tail coordinates into the full variable index. -/
def zIndex (A B C : Submodule K E) (α : Type*) :
    SecondTailIndex A B C → CoreTailFullVariableIndex A B C α :=
  fun index ↦ Sum.inr (Sum.inr (Sum.inr index))

/-- The span of all form-(18) variables outside the `z`-tail block. -/
noncomputable def spanOffZ
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Module.Basis α K U) :
    Submodule K E :=
  let family := coreTailFullVariableFamily hC hABC a
  Submodule.span K (family '' (Set.range (zIndex A B C α))ᶜ)

/-- The first row uses only form-(18) variables outside the `z`-tail block. -/
theorem firstRow_le_span_off_z
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (a : Module.Basis α K U) : A ≤ spanOffZ hC hABC a := by
  let family := coreTailFullVariableFamily hC hABC a
  let z := zIndex A B C α
  change A ≤ Submodule.span K (family '' (Set.range z)ᶜ)
  refine le_trans (le_of_eq (coreTailFullVariableFamily_image_isFirstRow_span
    hC hABC a).symm) ?_
  apply Submodule.span_mono
  rintro _ ⟨index, hindex, rfl⟩
  refine ⟨index, ?_, rfl⟩
  rintro ⟨tail, htail⟩
  subst index
  simp [z, zIndex, coreTailFullVariableIsFirstRow] at hindex

/-- The third row uses only form-(18) variables outside the `z`-tail block. -/
theorem thirdRow_le_span_off_z
    {A B C M3 U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUsup : C ⊔ U = M3) (a : Module.Basis α K U) :
    M3 ≤ spanOffZ hC hABC a := by
  let family := coreTailFullVariableFamily hC hABC a
  let z := zIndex A B C α
  change M3 ≤ Submodule.span K (family '' (Set.range z)ᶜ)
  refine le_trans (coreTailFullVariableFamily_isThirdRow_span_ge hC hABC hUsup a) ?_
  apply Submodule.span_mono
  rintro _ ⟨index, hindex, rfl⟩
  refine ⟨index, ?_, rfl⟩
  rintro ⟨tail, htail⟩
  subst index
  simp [z, zIndex, coreTailFullVariableIsThirdRow] at hindex

/--
Every `z`-tail coordinate pattern is attained by the fourth row when the second row lies in
the span of the first and third rows and the fourth row.  This is the coefficient form of
`Z ⊆ A ⊕ Y ⊕ W`.
-/
theorem zBlock_surjective
    {A B C M3 U W : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (hUsup : C ⊔ U = M3)
    (a : Module.Basis α K U) (hgeom : B ≤ (A ⊔ M3) ⊔ W)
    (x : SecondTailIndex A B C →₀ K) :
    ∃ c ∈ rowCoefficients hC hABC hdis a W,
      ∀ index, c (Sum.inr (Sum.inr (Sum.inr index))) = x index := by
  let family := coreTailFullVariableFamily hC hABC a
  let z := zIndex A B C α
  have independent : LinearIndependent K family :=
    coreTailFullVariableFamily_linearIndependent hC hABC hdis a
  have hComplementNamed : A ⊔ M3 ≤ spanOffZ hC hABC a :=
    sup_le (firstRow_le_span_off_z hC hABC a)
      (thirdRow_le_span_off_z hC hABC hUsup a)
  have hComplement : A ⊔ M3 ≤
      Submodule.span K (family '' (Set.range z)ᶜ) :=
    hComplementNamed
  have hblock : ∀ index,
      family (z index) ∈ (A ⊔ M3) ⊔ W := by
    intro index
    apply hgeom
    exact (secondTailComplement_spec A B C).1
      (Module.Basis.ofVectorSpace K (secondTailComplement A B C) index).property
  have hComplementFull : A ⊔ M3 ≤ Submodule.span K (Set.range family) :=
    le_trans hComplement (Submodule.span_mono (Set.image_subset_range _ _))
  obtain ⟨c, hc, hcoeff⟩ := linearIndependentSpanBasis_block_surjective_of_span_image
    family independent z (fun _ _ h ↦ by simpa [z, zIndex] using h)
    W (A ⊔ M3) (Set.range z)ᶜ (fun index ↦ by simp)
    hComplementFull hComplement hblock x
  refine ⟨c, ?_, hcoeff⟩
  exact hc

end

end Grassmann.Pseudorandom.NormalForm.FirstThree
