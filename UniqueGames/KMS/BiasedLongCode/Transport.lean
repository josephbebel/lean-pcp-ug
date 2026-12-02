import UniqueGames.KMS.BiasedLongCode.Basic
import Boolean.PBiased.RussoMargulis
import UniqueGames.DKKMS.Applications.Square
import Mathlib.Tactic

/-!
# Transport of the two-to-one projection lemma to arbitrary fibre structures

In the appendix of Khot–Minzer–Safra (the reduction from 2-to-2 Games to Independent Set via
the Biased Long Code), the second auxiliary lemma of the soundness analysis says: if two families
have `μ_q`-weight greater than `1/2` for `q = 1 - 1/√2`, and `π, π'` are 2-to-1 maps to a common
set `Γ`, then some members `F, F'` have disjoint projections `π(F) ∩ π'(F') = ∅`.

`UniqueGames.KMS.BiasedLongCode.aux_2` proves this for the canonical representation, where every
fibre is enumerated as `T × Fin 2`. This file transports it to arbitrary finite two-to-one maps
(`aux_2_of_twoToOne`), and to the restricted maps obtained by deleting a union of whole fibres
(`aux_2_of_restricted_twoToOne`). The restricted form is what the appendix lemma on consistent
colours in extended juntas uses (in `UniqueGames.KMS.BiasedLongCode.ConstraintAssembly`).
The file also proves that the biased weight of a monotone family on an arbitrary finite set is
monotone in the bias (`monotoneOnGeneralFamilyWeight`).
-/

noncomputable section

namespace UniqueGames.KMS.BiasedLongCode
open Boolean

open scoped BigOperators
open Classical

/-! ### Finite fibre enumeration -/

/-- The sigma type of two-element fibres, rewritten as a product. -/
def sigmaFinTwoEquiv {T : Type*} :
    (Sigma fun _ : T => Fin 2) ≃ T × Fin 2 where
  toFun z := (z.1, z.2)
  invFun z := ⟨z.1, z.2⟩
  left_inv z := by
    cases z
    rfl
  right_inv z := by
    cases z
    rfl

/-- Enumerate every fibre of a finite two-to-one map by `Fin 2`. -/
def twoToOneEnumeration
    {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (π : S → T)
    (hπ : ∀ g, (Finset.univ.filter (fun s => π s = g)).card = 2) :
    S ≃ T × Fin 2 :=
  (DKKMS.TwoToOneSquare.fiberSigmaEquiv π).trans
    ((Equiv.sigmaCongrRight
      (fun g => DKKMS.TwoToOneSquare.fiberEquiv π hπ g)).trans
      sigmaFinTwoEquiv)

/-- The first coordinate of the enumeration is the original map value. -/
lemma twoToOneEnumeration_fst
    {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (π : S → T)
    (hπ : ∀ g, (Finset.univ.filter (fun s => π s = g)).card = 2)
    (s : S) :
    (twoToOneEnumeration π hπ s).1 = π s := by
  rfl

/-! ### Assignment and weight transport -/

/-- Reindex Boolean assignments along a fibre enumeration. -/
def assignmentEquiv
    {S T : Type*} (e : S ≃ T × Fin 2) :
    (S → Bool) ≃ (T → Fin 2 → Bool) :=
  (Equiv.arrowCongr e (Equiv.refl Bool)).trans
    (Equiv.curry T (Fin 2) Bool)

/-- The complete product weight is invariant under an assignment reindex. -/
lemma assignment_weight
    {S T : Type*} [Fintype S] [Fintype T]
    (e : S ≃ T × Fin 2) (q : ℝ) (f : S → Bool) :
    twoFiberWeight q (assignmentEquiv e f) =
      ∏ s, if f s then q else 1 - q := by
  unfold twoFiberWeight
  have hprod :
      (∏ g : T, ∏ i : Fin 2,
        if assignmentEquiv e f g i then q else 1 - q) =
      ∏ z : T × Fin 2,
        if assignmentEquiv e f z.1 z.2 then q else 1 - q := by
    exact (Fintype.prod_prod_type
      (fun z : T × Fin 2 =>
        if assignmentEquiv e f z.1 z.2 then q else 1 - q)).symm
  rw [hprod]
  have heq :
      (∏ z : T × Fin 2,
        if assignmentEquiv e f z.1 z.2 then q else 1 - q) =
      ∏ s : S, if f s then q else 1 - q := by
    exact (Fintype.prod_equiv e
      (fun s : S => if f s then q else 1 - q)
      (fun z : T × Fin 2 =>
        if assignmentEquiv e f z.1 z.2 then q else 1 - q) (by
        intro s
        simp [assignmentEquiv, Equiv.trans_apply,
          Equiv.arrowCongr_apply]))
      |>.symm
  exact heq

/-- The source-family biased mass before choosing a fibre enumeration. -/
def generalFamilyWeight {S : Type*} [Fintype S]
    (q : ℝ) (F : Finset (S → Bool)) : ℝ :=
  ∑ f ∈ F, ∏ s, if f s then q else 1 - q

/-! ### Residual families outside a fixed focus universe -/

/-- The assignment that agrees with the fixed assignment `b` on `D` and with the residual
assignment `f` on the complement of `D`. -/
def residualAssignment
    {S : Type*} [DecidableEq S]
    (D : Finset S) (b : S → Bool)
    (f : {s : S // s ∉ D} → Bool) : S → Bool :=
  fun s => if hs : s ∈ D then b s else f ⟨s, hs⟩

/-- The residual family `{f : S \ D | b ∪ f ∈ F}` of assignments on the complement of `D` whose
combination with `b` on `D` lies in `F`. -/
def residualFamily
    {S : Type*} [Fintype S] [DecidableEq S]
    (D : Finset S) (b : S → Bool) (F : Finset (S → Bool)) :
    Finset ({s : S // s ∉ D} → Bool) :=
  Finset.univ.filter (fun f => residualAssignment D b f ∈ F)

/-- Reindex assignments on the complement of `D` along an equivalence of that complement with
`T`. -/
def residualAssignmentEquiv
    {S T : Type*} [DecidableEq S]
    {D : Finset S} (e : {s : S // s ∉ D} ≃ T) :
    ({s : S // s ∉ D} → Bool) ≃ (T → Bool) :=
  Equiv.arrowCongr e (Equiv.refl Bool)

lemma generalFamilyWeight_residualFamily_eq
    {S : Type*} [Fintype S] [DecidableEq S]
    (q : ℝ) (D : Finset S) (b : S → Bool) (F : Finset (S → Bool)) :
    generalFamilyWeight q (residualFamily D b F) =
      ∑ f : {s : S // s ∉ D} → Bool,
        if residualAssignment D b f ∈ F then
          ∏ s, if f s then q else 1 - q
        else 0 := by
  unfold generalFamilyWeight residualFamily
  rw [Finset.sum_filter]

lemma generalFamilyWeight_residualFamily_eq_sum_of_equiv
    {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
    (q : ℝ) (D : Finset S) (b : S → Bool) (F : Finset (S → Bool))
    (e : {s : S // s ∉ D} ≃ T) :
    generalFamilyWeight q (residualFamily D b F) =
      ∑ g : T → Bool,
        if residualAssignment D b ((residualAssignmentEquiv e).symm g) ∈ F then
          ∏ t, if g t then q else 1 - q
        else 0 := by
  rw [generalFamilyWeight_residualFamily_eq]
  apply Fintype.sum_equiv (residualAssignmentEquiv e)
  intro f
  have hweight :
      (∏ s : {s : S // s ∉ D}, if f s then q else 1 - q) =
        ∏ t, if (residualAssignmentEquiv e f) t then q else 1 - q := by
    exact Fintype.prod_equiv e
      (fun s : {s : S // s ∉ D} => if f s then q else 1 - q)
      (fun t : T => if (residualAssignmentEquiv e f) t then q else 1 - q)
      (by
        intro s
        simp [residualAssignmentEquiv])
  simp only [residualAssignmentEquiv, Equiv.arrowCongr_apply,
    Equiv.symm_apply_apply]
  rw [hweight]
  split_ifs
  · apply Finset.prod_congr rfl
    intro t _
    simp [residualAssignmentEquiv, Function.comp_apply]
    rfl
  · rfl

lemma residualFamily_monotone
    {S : Type*} [Fintype S] [DecidableEq S]
    (D : Finset S) (b : S → Bool) (F : Finset (S → Bool))
    (hF : ∀ ⦃f g : S → Bool⦄, f ∈ F → f ≤ g → g ∈ F) :
    ∀ ⦃f g : {s : S // s ∉ D} → Bool⦄,
      f ∈ residualFamily D b F → f ≤ g → g ∈ residualFamily D b F := by
  intro f g hf hfg
  have hf' : residualAssignment D b f ∈ F :=
    (Finset.mem_filter.mp hf).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hF hf' ?_⟩
  intro s
  by_cases hs : s ∈ D
  · simp [residualAssignment, hs]
  · simp only [residualAssignment, dite_eq_right hs]
    exact hfg ⟨s, hs⟩

/-! ### Monotonicity of arbitrary finite source families -/

/-- Reindex source assignments onto the canonical Boolean cube. -/
def sourceCubeAssignmentEquiv {S : Type*} [Fintype S] :
    (S → Bool) ≃ (Fin (Fintype.card S) → Bool) :=
  Equiv.arrowCongr (Fintype.equivFin S) (Equiv.refl Bool)

/-- Transport a source family to the canonical Boolean cube. -/
def sourceCubeFamily {S : Type*} [Fintype S]
    (F : Finset (S → Bool)) : Finset (Fin (Fintype.card S) → Bool) :=
  F.map (sourceCubeAssignmentEquiv (S := S)).toEmbedding

lemma sourceCubeWeight
    {S : Type*} [Fintype S] (q : ℝ) (f : S → Bool) :
    Boolean.MultilinearPoly.cubeWeight (Fintype.card S) q
        (sourceCubeAssignmentEquiv f) =
      ∏ s, if f s then q else 1 - q := by
  unfold Boolean.MultilinearPoly.cubeWeight
  exact (Fintype.prod_equiv (Fintype.equivFin S)
    (fun s : S => if f s then q else 1 - q)
    (fun i : Fin (Fintype.card S) =>
      if sourceCubeAssignmentEquiv f i then q else 1 - q) (by
        intro s
        simp [sourceCubeAssignmentEquiv, Equiv.arrowCongr_apply])).symm

lemma biasedFamilyWeightEqSum
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n)) :
    RussoMargulis.biasedFamilyWeight n q F =
      ∑ f ∈ F, Boolean.MultilinearPoly.cubeWeight n q f := by
  unfold RussoMargulis.biasedFamilyWeight
  simp [RussoMargulis.familyIndicator]

lemma sourceFamilyWeightTransport
    {S : Type*} [Fintype S]
    (q : ℝ) (F : Finset (S → Bool)) :
    generalFamilyWeight q F =
      RussoMargulis.biasedFamilyWeight (Fintype.card S) q
        (sourceCubeFamily F) := by
  rw [biasedFamilyWeightEqSum]
  unfold generalFamilyWeight sourceCubeFamily
  apply Finset.sum_equiv (sourceCubeAssignmentEquiv (S := S))
  · intro f
    simp
  · intro f _
    exact (sourceCubeWeight q f).symm

lemma sourceCubeFamilyMonotone
    {S : Type*} [Fintype S] (F : Finset (S → Bool))
    (hmono : ∀ ⦃f g : S → Bool⦄, f ∈ F → f ≤ g → g ∈ F) :
    RussoMargulis.monotoneFamily (sourceCubeFamily F) := by
  intro f g hf hfg
  let e := sourceCubeAssignmentEquiv (S := S)
  have hf_map : f ∈ Finset.map e.toEmbedding F := by
    simpa [sourceCubeFamily, e] using hf
  have hf' : e.symm f ∈ F := by
    obtain ⟨f₀, hf₀, heq⟩ := Finset.mem_map.1 hf_map
    have heq' : e.symm f = f₀ := by
      rw [← heq]
      simp
    rw [heq']
    exact hf₀
  have hsource : e.symm f ≤ e.symm g := by
    intro s
    have hcoord := hfg (Fintype.equivFin S s)
    simpa [e, sourceCubeAssignmentEquiv, Equiv.arrowCongr_apply] using hcoord
  have hg' : e.symm g ∈ F := hmono hf' hsource
  have hmap : e.toEmbedding (e.symm g) = g := by simp
  exact Finset.mem_map.2 ⟨e.symm g, hg', hmap⟩

/-- The `q`-biased weight `generalFamilyWeight q F` of a monotone (upward-closed) family `F` of
assignments on a finite set is monotone in `q ∈ [0, 1]`. -/
theorem monotoneOnGeneralFamilyWeight
    {S : Type*} [Fintype S] (F : Finset (S → Bool))
    (hmono : ∀ ⦃f g : S → Bool⦄, f ∈ F → f ≤ g → g ∈ F) :
    MonotoneOn (fun q : ℝ => generalFamilyWeight q F) (Set.Icc 0 1) := by
  have hcanonical :=
    RussoMargulis.monotoneOn_biasedFamilyWeight
      (Fintype.card S) (sourceCubeFamily F)
      (sourceCubeFamilyMonotone F hmono)
  intro p hp q hq hpq
  change generalFamilyWeight p F ≤ generalFamilyWeight q F
  rw [sourceFamilyWeightTransport, sourceFamilyWeightTransport]
  exact hcanonical hp hq hpq

/-- Transport a source family to assignments on the enumerated fibres. -/
def transportFamily {S T : Type*} (e : S ≃ T × Fin 2)
    (F : Finset (S → Bool)) : Finset (T → Fin 2 → Bool) :=
  F.map (assignmentEquiv e).toEmbedding

/-- The complete source-family mass agrees with its transported canonical mass. -/
lemma family_weight_transport
    {S T : Type*} [Fintype S] [Fintype T]
    (e : S ≃ T × Fin 2) (q : ℝ) (F : Finset (S → Bool)) :
    generalFamilyWeight q F = familyWeight q (transportFamily e F) := by
  unfold generalFamilyWeight familyWeight
  apply Finset.sum_equiv (assignmentEquiv e)
  · intro f
    simp [transportFamily]
  · intro f _
    exact (assignment_weight e q f).symm

/-! ### Projection support transport -/

/-- A projected canonical bit is true exactly when one fibre coordinate is true. -/
lemma projectTwoFiber_eq_true_iff_exists
    {T : Type*} (h : T → Fin 2 → Bool) (g : T) :
    projectTwoFiber h g = true ↔ ∃ i : Fin 2, h g i = true := by
  constructor
  · intro hp
    by_cases h0 : h g 0 = true
    · exact ⟨0, h0⟩
    · have h1 : h g 1 = true := by
        simpa [projectTwoFiber, h0] using hp
      exact ⟨1, h1⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · have hi' : h g 0 = true := by
        simpa using hi
      simp [projectTwoFiber, hi']
    · have hi' : h g 1 = true := by
        simpa using hi
      simp [projectTwoFiber, hi']

/-- Canonical projection support is the original map support. -/
lemma support_transport_iff
    {S T : Type*} (e : S ≃ T × Fin 2) (π : S → T)
    (hmap : ∀ s, (e s).1 = π s)
    (f : S → Bool) (g : T) :
    projectTwoFiber (assignmentEquiv e f) g = true ↔
      ∃ s, π s = g ∧ f s = true := by
  rw [projectTwoFiber_eq_true_iff_exists]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨e.symm (g, i), ?_, ?_⟩
    · rw [← hmap]
      simp
    · simpa [assignmentEquiv] using hi
  · rintro ⟨s, hπ, hf⟩
    let i := (e s).2
    have hfirst : (e s).1 = g := (hmap s).trans hπ
    refine ⟨i, ?_⟩
    have hepair : e s = (g, i) := by
      apply Prod.ext
      · exact hfirst
      · rfl
    change f (e.symm (g, i)) = true
    rw [← hepair]
    simp [hf]

/-! ### Transport of the two-to-one projection lemma -/

/-- The two-to-one projection lemma (`aux_2`) for two families transported through explicit
fibre enumerations `e₁ : S ≃ T × Fin 2`, `e₂ : U ≃ T × Fin 2`: if both families have weight
`> 1/2` at bias `1 - 1/√2`, some members have disjoint projected supports. -/
theorem aux_2_of_enumerations
    {S U T : Type*} [Fintype S] [Fintype U] [Fintype T]
    (e₁ : S ≃ T × Fin 2) (e₂ : U ≃ T × Fin 2)
    (F₁ : Finset (S → Bool)) (F₂ : Finset (U → Bool))
    (hF₁ : (1 / 2 : ℝ) <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) F₁)
    (hF₂ : (1 / 2 : ℝ) <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) F₂) :
    ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂,
      ∀ g, projectTwoFiber (assignmentEquiv e₁ f₁) g = true →
        projectTwoFiber (assignmentEquiv e₂ f₂) g = false := by
  have hcanon₁ :
      (1 / 2 : ℝ) < familyWeight
          (1 - 1 / Real.sqrt 2) (transportFamily e₁ F₁) := by
    rw [← family_weight_transport e₁ (1 - 1 / Real.sqrt 2) F₁]
    exact hF₁
  have hcanon₂ :
      (1 / 2 : ℝ) < familyWeight
          (1 - 1 / Real.sqrt 2) (transportFamily e₂ F₂) := by
    rw [← family_weight_transport e₂ (1 - 1 / Real.sqrt 2) F₂]
    exact hF₂
  obtain ⟨f₁', hf₁', f₂', hf₂', hproj⟩ :=
    aux_2 (transportFamily e₁ F₁) (transportFamily e₂ F₂)
      hcanon₁ hcanon₂
  obtain ⟨f₁, hf₁, h₁⟩ := Finset.mem_map.1 hf₁'
  obtain ⟨f₂, hf₂, h₂⟩ := Finset.mem_map.1 hf₂'
  change assignmentEquiv e₁ f₁ = f₁' at h₁
  change assignmentEquiv e₂ f₂ = f₂' at h₂
  refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
  intro g hg
  have hg' : projectTwoFiber f₁' g = true := by
    rw [← h₁]
    exact hg
  have hbad := hproj g hg'
  rw [h₂]
  exact hbad

/-- The two-to-one projection lemma for arbitrary finite two-to-one maps `π₁ : S → T`,
`π₂ : U → T` (every fibre has exactly two points): if `F₁` and `F₂` have weight `> 1/2` at bias
`1 - 1/√2`, there are `f₁ ∈ F₁`, `f₂ ∈ F₂` such that `π₁(f₁)` and `π₂(f₂)` are disjoint. -/
theorem aux_2_of_twoToOne
    {S U T : Type*} [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] [DecidableEq U] [DecidableEq T]
    (π₁ : S → T) (π₂ : U → T)
    (hπ₁ : ∀ g, (Finset.univ.filter (fun s => π₁ s = g)).card = 2)
    (hπ₂ : ∀ g, (Finset.univ.filter (fun u => π₂ u = g)).card = 2)
    (F₁ : Finset (S → Bool)) (F₂ : Finset (U → Bool))
    (hF₁ : (1 / 2 : ℝ) <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) F₁)
    (hF₂ : (1 / 2 : ℝ) <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) F₂) :
    ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂,
      ∀ g, (∃ s, π₁ s = g ∧ f₁ s = true) →
        ¬ ∃ u, π₂ u = g ∧ f₂ u = true := by
  let e₁ := twoToOneEnumeration π₁ hπ₁
  let e₂ := twoToOneEnumeration π₂ hπ₂
  have hmap₁ : ∀ s, (e₁ s).1 = π₁ s := by
    intro s
    exact twoToOneEnumeration_fst π₁ hπ₁ s
  have hmap₂ : ∀ u, (e₂ u).1 = π₂ u := by
    intro u
    exact twoToOneEnumeration_fst π₂ hπ₂ u
  obtain ⟨f₁, hf₁, f₂, hf₂, hproj⟩ :=
    aux_2_of_enumerations e₁ e₂ F₁ F₂ hF₁ hF₂
  refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
  intro g hs ht
  have hc₁ :
      projectTwoFiber (assignmentEquiv e₁ f₁) g = true :=
    (support_transport_iff e₁ π₁ hmap₁ f₁ g).2 hs
  have hc₂ :
      projectTwoFiber (assignmentEquiv e₂ f₂) g = true :=
    (support_transport_iff e₂ π₂ hmap₂ f₂ g).2 ht
  have hfalse := hproj g hc₁
  rw [hfalse] at hc₂
  simp at hc₂

/-! ### Projected support of the enlarged focus sets -/

/-- The finite preimage of a target subset under a map. -/
def fiberPreimage
    {S T : Type*} [Fintype S] [DecidableEq T]
    (π : S → T) (H : Finset T) : Finset S :=
  Finset.univ.filter (fun s => π s ∈ H)

/-- Enlarge a focused source set by the other points in its projected fibres. -/
def focusEnlargement
    {S T : Type*} [Fintype S] [DecidableEq S] [DecidableEq T]
    (π : S → T) (J A : Finset S) : Finset S :=
  A ∪ ((fiberPreimage π (Finset.image π J)) \ J)

lemma image_focusEnlargement_subset
    {S T : Type*} [Fintype S] [DecidableEq S] [DecidableEq T]
    (π : S → T) (J A : Finset S) (hA : A ⊆ J) :
    Finset.image π (focusEnlargement π J A) ⊆
      Finset.image π J := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  have hs' : s ∈ A ∨ s ∈ (fiberPreimage π (Finset.image π J)) \ J := by
    simpa [focusEnlargement] using hs
  cases hs' with
  | inl hA' =>
      exact Finset.mem_image.mpr ⟨s, hA hA', rfl⟩
  | inr hdiff =>
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hdiff).1).2

/-- If the projection of `EJ₁ ⊇ J₁` is disjoint from the projection of `J₂` (the assumption,
made towards a contradiction, in the appendix lemma on consistent colours in extended juntas),
then the projections of the enlarged focus sets of `A₁ ⊆ J₁` and `A₂ ⊆ J₂` are disjoint. -/
theorem disjoint_image_focusEnlargements
    {S U T : Type*} [Fintype S] [Fintype U]
    [DecidableEq S] [DecidableEq U] [DecidableEq T]
    (π₁ : S → T) (π₂ : U → T)
    (J₁ A₁ : Finset S) (J₂ A₂ : Finset U) (EJ₁ : Finset S)
    (hA₁ : A₁ ⊆ J₁) (hA₂ : A₂ ⊆ J₂) (hJ₁ : J₁ ⊆ EJ₁)
    (hdisj : Disjoint (Finset.image π₁ EJ₁) (Finset.image π₂ J₂)) :
    Disjoint (Finset.image π₁ (focusEnlargement π₁ J₁ A₁))
      (Finset.image π₂ (focusEnlargement π₂ J₂ A₂)) := by
  apply Finset.disjoint_left.2
  intro t ht₁ ht₂
  apply Finset.disjoint_left.1 hdisj
  · exact (image_focusEnlargement_subset π₁ J₁ A₁ hA₁).trans
      (Finset.image_subset_image hJ₁) ht₁
  · exact (image_focusEnlargement_subset π₂ J₂ A₂ hA₂) ht₂

/-! ### Restricted maps in the consistent-colour argument -/

/-- Restrict a two-to-one map after deleting a saturated target preimage. -/
def restrictedTwoToOneMap
    {S T : Type*} [DecidableEq S] [DecidableEq T]
    (π : S → T) (D : Finset S) (H : Finset T)
    (hD : ∀ s, s ∈ D ↔ π s ∈ H) :
    {s : S // s ∉ D} → {t : T // t ∉ H} :=
  fun s =>
    ⟨π s, by
      intro ht
      exact s.property ((hD s).2 ht)⟩

/-- A saturated deletion preserves the exact cardinality of every surviving fibre. -/
lemma restrictedTwoToOne_fiber_card
    {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (π : S → T) (D : Finset S) (H : Finset T)
    (hD : ∀ s, s ∈ D ↔ π s ∈ H)
    (hπ : ∀ g, (Finset.univ.filter (fun s => π s = g)).card = 2)
    (g : {t : T // t ∉ H}) :
    (Finset.univ.filter
      (fun s : {s : S // s ∉ D} =>
        restrictedTwoToOneMap π D H hD s = g)).card = 2 := by
  let heq :
      {s : {s : S // s ∉ D} //
          restrictedTwoToOneMap π D H hD s = g} ≃
        {s : S // π s = (g : T)} :=
    { toFun := fun s => ⟨s.1.1,
        congrArg Subtype.val s.2⟩
      invFun := fun s => ⟨⟨s.1, by
        intro hs
        apply g.2
        rw [← s.2]
        exact (hD s.1).1 hs⟩, by
          apply Subtype.ext
          exact s.2⟩
      left_inv := by
        intro s
        apply Subtype.ext
        rfl
      right_inv := by
        intro s
        apply Subtype.ext
        rfl }
  calc
    (Finset.univ.filter
        (fun s : {s : S // s ∉ D} =>
          restrictedTwoToOneMap π D H hD s = g)).card =
        Fintype.card {s : {s : S // s ∉ D} //
          restrictedTwoToOneMap π D H hD s = g} := by
            rw [Fintype.card_subtype]
    _ = Fintype.card {s : S // π s = (g : T)} :=
      Fintype.card_congr heq
    _ = (Finset.univ.filter (fun s : S => π s = (g : T))).card := by
      rw [Fintype.card_subtype]
    _ = 2 := hπ g.1

/-- The two-to-one projection lemma for families on the complements of `D₁` and `D₂`, where
`D₁ = π₁⁻¹(H)` and `D₂ = π₂⁻¹(H)` are full preimages of the same target set `H`; the
projections are the restricted maps `restrictedTwoToOneMap`. -/
theorem aux_2_of_restricted_twoToOne
    {S U T : Type*} [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] [DecidableEq U] [DecidableEq T]
    (π₁ : S → T) (π₂ : U → T)
    (hπ₁ : ∀ g, (Finset.univ.filter (fun s => π₁ s = g)).card = 2)
    (hπ₂ : ∀ g, (Finset.univ.filter (fun u => π₂ u = g)).card = 2)
    (D₁ : Finset S) (D₂ : Finset U) (H : Finset T)
    (hD₁ : ∀ s, s ∈ D₁ ↔ π₁ s ∈ H)
    (hD₂ : ∀ u, u ∈ D₂ ↔ π₂ u ∈ H)
    (F₁ : Finset ({s : S // s ∉ D₁} → Bool))
    (F₂ : Finset ({u : U // u ∉ D₂} → Bool))
    (hF₁ : (1 / 2 : ℝ) <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) F₁)
    (hF₂ : (1 / 2 : ℝ) <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) F₂) :
    ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂,
      ∀ g : {t : T // t ∉ H},
        (∃ s, restrictedTwoToOneMap π₁ D₁ H hD₁ s = g ∧ f₁ s = true) →
          ¬ ∃ u, restrictedTwoToOneMap π₂ D₂ H hD₂ u = g ∧ f₂ u = true := by
  have hπ₁' : ∀ g : {t : T // t ∉ H},
      (Finset.univ.filter
        (fun s : {s : S // s ∉ D₁} =>
          restrictedTwoToOneMap π₁ D₁ H hD₁ s = g)).card = 2 := by
    intro g
    exact restrictedTwoToOne_fiber_card π₁ D₁ H hD₁ hπ₁ g
  have hπ₂' : ∀ g : {t : T // t ∉ H},
      (Finset.univ.filter
        (fun u : {u : U // u ∉ D₂} =>
          restrictedTwoToOneMap π₂ D₂ H hD₂ u = g)).card = 2 := by
    intro g
    exact restrictedTwoToOne_fiber_card π₂ D₂ H hD₂ hπ₂ g
  exact aux_2_of_twoToOne
    (restrictedTwoToOneMap π₁ D₁ H hD₁)
    (restrictedTwoToOneMap π₂ D₂ H hD₂)
    hπ₁' hπ₂' F₁ F₂ hF₁ hF₂

end UniqueGames.KMS.BiasedLongCode
