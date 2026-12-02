import Grassmann.DegreeOne.Polar.Complement
import Grassmann.DegreeOne.Polar.CoordinateClassification
import Grassmann.DegreeOne.Polar.ReducedSections
import Grassmann.DegreeOne.Polar.Reductions

/-!
# Classification of reduced functions on binary polar spaces
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
/-- In a submodule of dimension at least `k ≥ 1`, every vector lies in a
`k`-flat contained in that submodule. -/
lemma exists_flat_below_through_vector [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (U : Submodule (ZMod 2) V) (hU : k ≤ Module.finrank (ZMod 2) U)
    {x : V} (hx : x ∈ U) :
    ∃ S : LinFlat (ZMod 2) V k, x ∈ S.carrier ∧ S.carrier ≤ U := by
  let L := Submodule.span (ZMod 2) {x}
  let X : LinFlat (ZMod 2) V (Module.finrank (ZMod 2) L) := ⟨L, rfl⟩
  let Top : LinFlat (ZMod 2) V (k + (Module.finrank (ZMod 2) U - k)) :=
    ⟨U, by omega⟩
  have hX : X.carrier ≤ Top.carrier := (Submodule.span_singleton_le_iff_mem x U).mpr hx
  have hd : Module.finrank (ZMod 2) L ≤ 1 := by
    simpa [L] using (finrank_span_le_card (R := ZMod 2) ({x} : Set V))
  obtain ⟨S, hXS, hSU⟩ :=
    GrassmannGraph.exists_flat_between_of_le X Top hX (hd.trans hk)
  exact ⟨S, hXS (Submodule.mem_span_singleton_self x), hSU⟩

/-- A maximal section has positive orientation if its value on its
`k`-flats is containment in a submodule of codimension at most one. -/
def HasPositiveHyperplaneSection {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (A : MaximalIsotropic Q n) (f : IsotropicSpace Q k → ℝ) : Prop :=
  ∃ U : Submodule (ZMod 2) V, U ≤ A.1.carrier ∧ n - 1 ≤ Module.finrank (ZMod 2) U ∧
    ∀ S : IsotropicSpace Q k, S.1.carrier ≤ A.1.carrier →
      f S = if S.1.carrier ≤ U then 1 else 0

omit [FiniteDimensional (ZMod 2) V] in
/-- A reduced maximal section, or its complement, has positive orientation. -/
lemma polar_reduced_maximal_section_orientation [Fintype V]
    {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f)
    (hnegative : ¬polarNegativeSectionAvailable (n := n) f)
    (A : MaximalIsotropic Q n) :
    HasPositiveHyperplaneSection A f ∨
      HasPositiveHyperplaneSection A (fun S => 1 - f S) := by
  classical
  have hrestrict (g : IsotropicSpace Q k → ℝ) (S : IsotropicSpace Q k)
      (hS : S.1.carrier ≤ A.1.carrier) :
      restrictToMaximal A.1 A.2 g
        (LinFlat.belowEquivSubspace A.1 (t := k) ⟨S.1, hS⟩) = g S := by
    dsimp [restrictToMaximal, maximalFlatRestriction]
    apply congrArg g
    apply Subtype.ext
    let e := LinFlat.belowEquivSubspace A.1 (t := k)
    change (e.symm (e ⟨S.1, hS⟩)).1 = S.1
    exact congrArg (fun R : A.1.Below k => R.1) (e.symm_apply_apply ⟨S.1, hS⟩)
  have hconst (g : IsotropicSpace Q k → ℝ)
      (hg : restrictToMaximal A.1 A.2 g = (fun _ => (1 : ℝ))) :
      HasPositiveHyperplaneSection A g := by
    refine ⟨A.1.carrier, le_rfl, by rw [A.1.finrank_eq]; omega, ?_⟩
    intro S hS
    rw [ite_eq_left hS, ← hrestrict g S hS, hg]
  have hhyper (g : IsotropicSpace Q k → ℝ) (π : LinFlat (ZMod 2) A.1.carrier (n - 1))
      (hg : restrictToMaximal A.1 A.2 g = GrassmannGraph.hyperplaneIndicator π) :
      HasPositiveHyperplaneSection A g := by
    let W := (LinFlat.belowEquivSubspace A.1 (t := n - 1)).symm π
    refine ⟨W.1.carrier, W.2, W.1.finrank_eq.ge, ?_⟩
    intro S hS
    rw [← hrestrict g S hS, hg, belowHyperplaneIndicator π S.1 hS]
    rfl
  rcases polar_reduced_maximal_section_is_constant_or_hyperplane hClassify Q f hf
    hpositive hnegative A.1 A.2 with h | h | ⟨π, h | h⟩
  · exact Or.inl (hconst f h)
  · right
    apply hconst
    funext L
    change 1 - restrictToMaximal A.1 A.2 f L = 1
    rw [h, sub_zero]
  · exact Or.inl (hhyper f π h)
  · right
    apply hhyper _ π
    funext L
    change 1 - restrictToMaximal A.1 A.2 f L = GrassmannGraph.hyperplaneIndicator π L
    rw [h, sub_sub_cancel]

/-- The intersection of two submodules of codimension at most one
inside an `n`-flat has dimension at least `n - 2`. -/
lemma finrank_inf_ge_of_codim_one {n : ℕ} (A : LinFlat (ZMod 2) V n)
    (H : LinFlat (ZMod 2) V (n - 1)) (hH : H.carrier ≤ A.carrier)
    (U : Submodule (ZMod 2) V) (hU : U ≤ A.carrier)
    (hd : n - 1 ≤ Module.finrank (ZMod 2) U) :
    n - 2 ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊓ U) := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq H.carrier U
  have hs := Submodule.finrank_mono (sup_le hH hU)
  rw [H.finrank_eq] at hr
  rw [A.finrank_eq] at hs
  omega

/-- Two adjacent maximal sections cannot have opposite orientations. -/
lemma adjacent_maximal_sections_not_opposite [Fintype V]
    {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (A B : MaximalIsotropic Q n) (hAB : LinFlat.Adjacent A.1 B.1)
    (f : IsotropicSpace Q k → ℝ) (hA : HasPositiveHyperplaneSection A f)
    (hB : HasPositiveHyperplaneSection B (fun S => 1 - f S)) : False := by
  rcases hA with ⟨U, hUA, hUdim, hU⟩
  rcases hB with ⟨W, hWB, hWdim, hW⟩
  let H := LinFlat.infPredFlat A.1 B.1 hAB
  have hHA : H.carrier ≤ A.1.carrier := LinFlat.infPredFlat_le_left A.1 B.1 hAB
  have hHB : H.carrier ≤ B.1.carrier := LinFlat.infPredFlat_le_right A.1 B.1 hAB
  have hk' : k ≤ n - 2 := by omega
  have hWrank : k ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊓ W) :=
    hk'.trans (finrank_inf_ge_of_codim_one B.1 H hHB W hWB hWdim)
  have hUrank : k ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊓ U) :=
    hk'.trans (finrank_inf_ge_of_codim_one A.1 H hHA U hUA hUdim)
  have htest (S : LinFlat (ZMod 2) V k) (hSH : S.carrier ≤ H.carrier) :
      (S.carrier ≤ U) ↔ ¬S.carrier ≤ W := by
    let T : IsotropicSpace Q k := ⟨S, isIsotropicSubmodule_mono A.2 (hSH.trans hHA)⟩
    have hu := hU T (hSH.trans hHA)
    have hw := hW T (hSH.trans hHB)
    change f T = (if S.carrier ≤ U then 1 else 0) at hu
    change 1 - f T = (if S.carrier ≤ W then 1 else 0) at hw
    rw [hu] at hw
    by_cases hsu : S.carrier ≤ U <;> by_cases hsw : S.carrier ≤ W <;>
      norm_num [hsu, hsw] at hw <;> simp [hsu, hsw]
  by_cases hHU : H.carrier ≤ U
  · obtain ⟨S, _, hS⟩ := exists_flat_below_through_vector hk (H.carrier ⊓ W) hWrank (x := 0)
      (Submodule.zero_mem _)
    have hSH : S.carrier ≤ H.carrier := hS.trans inf_le_left
    exact (htest S hSH).mp (hSH.trans hHU) (hS.trans inf_le_right)
  by_cases hHW : H.carrier ≤ W
  · obtain ⟨S, _, hS⟩ := exists_flat_below_through_vector hk (H.carrier ⊓ U) hUrank (x := 0)
      (Submodule.zero_mem _)
    have hSH : S.carrier ≤ H.carrier := hS.trans inf_le_left
    exact (htest S hSH).mp (hS.trans inf_le_right) (hSH.trans hHW)
  obtain ⟨x, hxH, hxU, hxW⟩ := exists_vector_below_outside_two H U W hHU hHW
  obtain ⟨S, hxS, hSH⟩ := exists_flat_below_through_vector hk H.carrier
    (by rw [H.finrank_eq]; omega) hxH
  exact hxU ((htest S hSH).mpr (fun h => hxW (h hxS)) hxS)

/-- The orientations chosen on maximal flats agree throughout the polar
space when each section admits a constant or hyperplane description. -/
theorem all_maximal_sections_positive_or_compl [Fintype V]
    {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (f : IsotropicSpace Q k → ℝ)
    (hlocal : ∀ A : MaximalIsotropic Q n, HasPositiveHyperplaneSection A f ∨
      HasPositiveHyperplaneSection A (fun S => 1 - f S)) :
    (∀ A : MaximalIsotropic Q n, HasPositiveHyperplaneSection A f) ∨
      (∀ A : MaximalIsotropic Q n, HasPositiveHyperplaneSection A (fun S => 1 - f S)) := by
  have hprop (g : IsotropicSpace Q k → ℝ)
      (hg : ∀ A : MaximalIsotropic Q n, HasPositiveHyperplaneSection A g ∨
        HasPositiveHyperplaneSection A (fun S => 1 - g S))
      {A B : MaximalIsotropic Q n}
      (w : FiniteGraph.Walk
        (fun X Y : MaximalIsotropic Q n => LinFlat.Adjacent X.1 Y.1) A B) :
      HasPositiveHyperplaneSection A g → HasPositiveHyperplaneSection B g := by
    induction w with
    | nil => exact id
    | @cons X Y Z hadj _ ih =>
      intro hX
      apply ih
      rcases hg Y with hY | hY
      · exact hY
      · exact (adjacent_maximal_sections_not_opposite hk hkn X Y hadj g hX hY).elim
  obtain ⟨A, hA⟩ := hQ.2
  let A₀ : MaximalIsotropic Q n := ⟨A, hA⟩
  have hw (B : MaximalIsotropic Q n) := maximal_isotropic_subtype_walk_connected hV Q hQ
    (show 1 ≤ n by omega) A₀ B
  rcases hlocal A₀ with hp | hm
  · exact Or.inl (fun B => hprop f hlocal (hw B) hp)
  · right
    intro B
    refine hprop (fun S => 1 - f S) ?_ (hw B) hm
    intro C
    simpa only [sub_sub_cancel] using (hlocal C).symm

/-- Positively oriented sections determine the same kernel membership on
the intersection of adjacent maximal flats. -/
lemma adjacent_maximal_sections_agree_on_kernel [Fintype V]
    {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (A B : MaximalIsotropic Q n) (hAB : LinFlat.Adjacent A.1 B.1)
    (f : IsotropicSpace Q k → ℝ)
    {U W : Submodule (ZMod 2) V}
    (hUA : U ≤ A.1.carrier) (hWB : W ≤ B.1.carrier)
    (hUdim : n - 1 ≤ Module.finrank (ZMod 2) U)
    (hWdim : n - 1 ≤ Module.finrank (ZMod 2) W)
    (hU : ∀ S : IsotropicSpace Q k, S.1.carrier ≤ A.1.carrier →
      f S = if S.1.carrier ≤ U then 1 else 0)
    (hW : ∀ S : IsotropicSpace Q k, S.1.carrier ≤ B.1.carrier →
      f S = if S.1.carrier ≤ W then 1 else 0)
    {x : V} (hxA : x ∈ A.1.carrier) (hxB : x ∈ B.1.carrier) :
    x ∈ U ↔ x ∈ W := by
  let H := LinFlat.infPredFlat A.1 B.1 hAB
  have hxH : x ∈ H.carrier := ⟨hxA, hxB⟩
  have hHA : H.carrier ≤ A.1.carrier := LinFlat.infPredFlat_le_left A.1 B.1 hAB
  have hHB : H.carrier ≤ B.1.carrier := LinFlat.infPredFlat_le_right A.1 B.1 hAB
  have htest (S : LinFlat (ZMod 2) V k) (hSH : S.carrier ≤ H.carrier) :
      S.carrier ≤ U ↔ S.carrier ≤ W := by
    let T : IsotropicSpace Q k := ⟨S, isIsotropicSubmodule_mono A.2 (hSH.trans hHA)⟩
    have he := (hU T (hSH.trans hHA)).symm.trans (hW T (hSH.trans hHB))
    change (if S.carrier ≤ U then (1 : ℝ) else 0) =
      (if S.carrier ≤ W then 1 else 0) at he
    by_cases hsu : S.carrier ≤ U <;> by_cases hsw : S.carrier ≤ W <;>
      norm_num [hsu, hsw] at he <;> simp [hsu, hsw]
  have extend (D : LinFlat (ZMod 2) V n) (hHD : H.carrier ≤ D.carrier)
      {M : Submodule (ZMod 2) V} (hMD : M ≤ D.carrier)
      (hMd : n - 1 ≤ Module.finrank (ZMod 2) M) (hxM : x ∈ M) :
      ∃ S : LinFlat (ZMod 2) V k, x ∈ S.carrier ∧ S.carrier ≤ H.carrier ⊓ M :=
    exists_flat_below_through_vector hk _ ((show k ≤ n - 2 by omega).trans
      (finrank_inf_ge_of_codim_one D H hHD M hMD hMd)) ⟨hxH, hxM⟩
  constructor
  · intro hxU
    obtain ⟨S, hxS, hS⟩ := extend A.1 hHA hUA hUdim hxU
    exact (htest S (hS.trans inf_le_left)).mp (hS.trans inf_le_right) hxS
  · intro hxW
    obtain ⟨S, hxS, hS⟩ := extend B.1 hHB hWB hWdim hxW
    exact (htest S (hS.trans inf_le_left)).mpr (hS.trans inf_le_right) hxS

/-- A submodule of codimension at most one is the kernel of a functional
on the containing flat. -/
lemma exists_linearMap_on_flat_with_kernel {n : ℕ}
    (A : LinFlat (ZMod 2) V n) (U : Submodule (ZMod 2) V)
    (hUA : U ≤ A.carrier) (hd : n - 1 ≤ Module.finrank (ZMod 2) U) :
    ∃ φ : A.carrier →ₗ[ZMod 2] ZMod 2, ∀ x : A.carrier, φ x = 0 ↔ (x : V) ∈ U := by
  by_cases h : U = A.carrier
  · subst U
    exact ⟨0, fun x => iff_of_true rfl x.2⟩
  let W := U.comap A.carrier.subtype
  have hdim := W.finrank_quotient_add_finrank
  have hW : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) U :=
    (Submodule.comapSubtypeEquivOfLe hUA).finrank_eq
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUA h)
  rw [A.finrank_eq] at hlt
  rw [hW, A.finrank_eq] at hdim
  let e : (A.carrier ⧸ W) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  refine ⟨e.toLinearMap.comp W.mkQ, fun x => ?_⟩
  change e (W.mkQ x) = 0 ↔ (x : V) ∈ U
  rw [e.map_eq_zero_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

/-- A consistent family of positively oriented maximal sections determines
a single ambient linear functional whose kernel describes the function. -/
theorem polar_positive_sections_eq_kernel_indicator [Fintype V]
    {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (f : IsotropicSpace Q k → ℝ)
    (h : ∀ A : MaximalIsotropic Q n, HasPositiveHyperplaneSection A f) :
    ∃ φ : V →ₗ[ZMod 2] ZMod 2, ∀ S : IsotropicSpace Q k,
      f S = if S.1.carrier ≤ LinearMap.ker φ then 1 else 0 := by
  classical
  choose U hUle hUdim hU using h
  have hagree (A B : MaximalIsotropic Q n) {x : V}
      (hxA : x ∈ A.1.carrier) (hxB : x ∈ B.1.carrier) : x ∈ U A ↔ x ∈ U B := by
    by_cases hx : x = 0
    · subst x
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    let p : LinFlat (ZMod 2) V 1 := ⟨Submodule.span (ZMod 2) {x}, finrank_span_singleton hx⟩
    let A' : MaximalIsotropicThroughPoint Q p n :=
      ⟨A.1, A.2, (Submodule.span_singleton_le_iff_mem x A.1.carrier).mpr hxA⟩
    let B' : MaximalIsotropicThroughPoint Q p n :=
      ⟨B.1, B.2, (Submodule.span_singleton_le_iff_mem x B.1.carrier).mpr hxB⟩
    let forget (D : MaximalIsotropicThroughPoint Q p n) : MaximalIsotropic Q n := ⟨D.1, D.2.1⟩
    have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p A' B'
    have walk_agree {C D : MaximalIsotropicThroughPoint Q p n}
        (w : FiniteGraph.Walk
          (fun X Y : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent X.1 Y.1) C D) :
        x ∈ U (forget C) ↔ x ∈ U (forget D) := by
      induction w with
      | nil => exact Iff.rfl
      | @cons X Y Z hadj _ ih =>
        have hxX : x ∈ X.1.carrier := X.2.2 (Submodule.mem_span_singleton_self x)
        have hxY : x ∈ Y.1.carrier := Y.2.2 (Submodule.mem_span_singleton_self x)
        have hXY := adjacent_maximal_sections_agree_on_kernel hk hkn (forget X) (forget Y)
          hadj f (hUle _) (hUle _) (hUdim _) (hUdim _) (hU _) (hU _) hxX hxY
        exact hXY.trans ih
    exact walk_agree hwalk
  let g (x : V) : ZMod 2 := if ∃ A, x ∈ U A then 0 else 1
  have hg (A : MaximalIsotropic Q n) (x : A.1.carrier) :
      g x = if (x : V) ∈ U A then 0 else 1 := by
    have he : (∃ B, (x : V) ∈ U B) ↔ (x : V) ∈ U A := by
      constructor
      · rintro ⟨B, hxB⟩
        exact (hagree B A (hUle B hxB) x.2).mp hxB
      · exact fun hx => ⟨A, hx⟩
    simp only [g, he]
  have hlocal (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier) :
      ∃ φ : A.carrier →ₗ[ZMod 2] ZMod 2, ∀ x : A.carrier, φ x = g x := by
    let B : MaximalIsotropic Q n := ⟨A, hA⟩
    obtain ⟨φ, hφ⟩ := exists_linearMap_on_flat_with_kernel A (U B) (hUle B) (hUdim B)
    refine ⟨φ, fun x => ?_⟩
    rw [hg B x, ← hφ x]
    generalize φ x = z
    have hz : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz with rfl | rfl <;> simp
  obtain ⟨φ, hφ⟩ := exists_linearMap_eq_on_singular_of_maximal hV Q hQ g hlocal
  refine ⟨φ, fun S => ?_⟩
  obtain ⟨A, hA, hSA⟩ := exists_maximal_isotropic_containing hV Q hQ S.1 S.2
  let B : MaximalIsotropic Q n := ⟨A, hA⟩
  have hker : S.1.carrier ≤ LinearMap.ker φ ↔ S.1.carrier ≤ U B := by
    have hmem (x : V) (hx : x ∈ S.1.carrier) : x ∈ LinearMap.ker φ ↔ x ∈ U B := by
      rw [LinearMap.mem_ker, hφ x (S.2 x hx), hg B ⟨x, hSA hx⟩]
      by_cases h : x ∈ U B <;> simp [h]
    exact ⟨fun h x hx => (hmem x hx).mp (h hx), fun h x hx => (hmem x hx).mpr (h hx)⟩
  rw [hU B S hSA, hker]

/-- With neither point reduction available, a Boolean degree-one function
on the binary polar space is constant or an ambient hyperplane indicator,
up to complementation. This is the reduced case of Theorem 5.2. -/
theorem polar_reduced_is_constant_or_hyperplane [Fintype V]
    {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f)
    (hnegative : ¬polarNegativeSectionAvailable (n := n) f) :
    (∀ S, f S = 1) ∨ (∀ S, f S = 0) ∨
      ∃ π : LinFlat (ZMod 2) V (2 * n - 1),
        (∀ S, f S = GrassmannGraph.hyperplaneIndicator π S.1) ∨
        (∀ S, f S = 1 - GrassmannGraph.hyperplaneIndicator π S.1) := by
  have hk' : 1 ≤ k := by omega
  have hkn' : k + 2 ≤ n := by omega
  have horient := all_maximal_sections_positive_or_compl hV hQ hk' hkn' f
    (polar_reduced_maximal_section_orientation (binaryGrassmannClassification_of_two_le hk hkn)
      f hf hpositive hnegative)
  have hclass (g : IsotropicSpace Q k → ℝ)
      (hg : ∀ A : MaximalIsotropic Q n, HasPositiveHyperplaneSection A g) :
      (∀ S, g S = 1) ∨ ∃ π : LinFlat (ZMod 2) V (2 * n - 1),
        ∀ S, g S = GrassmannGraph.hyperplaneIndicator π S.1 := by
    obtain ⟨φ, hφ⟩ := polar_positive_sections_eq_kernel_indicator hV hQ hk' hkn' g hg
    by_cases hz : φ = 0
    · left
      intro S
      simpa [hz] using hφ S
    · right
      have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hz
      let π : LinFlat (ZMod 2) V (2 * n - 1) :=
        ⟨LinearMap.ker φ, by rw [hV] at hd; omega⟩
      exact ⟨π, hφ⟩
  rcases horient with h | h
  · rcases hclass f h with h1 | ⟨π, hπ⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨π, Or.inl hπ⟩)
  · rcases hclass (fun S => 1 - f S) h with h1 | ⟨π, hπ⟩
    · right
      left
      intro S
      linarith [h1 S]
    · right
      right
      refine ⟨π, Or.inr (fun S => ?_)⟩
      linarith [hπ S]

/-- The two phases of point reduction reach a constant or an ambient
hyperplane indicator, up to complementation. -/
theorem exists_polar_reduction_to_constant_or_hyperplane [Fintype V]
    {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f) :
    ∃ f₁ g : IsotropicSpace Q k → ℝ,
      Relation.ReflTransGen (PositiveReduction (n := n)) f f₁ ∧
      ¬polarPositiveSectionAvailable (n := n) f₁ ∧
      Relation.ReflTransGen (NegativeReduction (n := n)) f₁ g ∧
      ((∀ S, g S = 1) ∨ (∀ S, g S = 0) ∨
        ∃ π : LinFlat (ZMod 2) V (2 * n - 1),
          (∀ S, g S = GrassmannGraph.hyperplaneIndicator π S.1) ∨
          (∀ S, g S = 1 - GrassmannGraph.hyperplaneIndicator π S.1)) := by
  obtain ⟨f₁, g, h₁, hstop, h₂, hg, hpos, hneg⟩ :=
    exists_polar_both_reduced (binaryGrassmannClassification_of_two_le hk hkn)
      hV hk hkn Q hQ f hf
  exact ⟨f₁, g, h₁, hstop, h₂,
    polar_reduced_is_constant_or_hyperplane hV hQ hk hkn g hg hpos hneg⟩

end

end Grassmann.DegreeOne.Polar
