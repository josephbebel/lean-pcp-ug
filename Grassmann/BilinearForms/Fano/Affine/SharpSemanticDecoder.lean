import Grassmann.BilinearForms.Fano.Affine.LineIncidence
import Grassmann.BilinearForms.Fano.Affine.SemanticConflict

/-!
# Sharp semantic decoder on the affine Fano plane

This file applies the seven-line incidence inequality on the cube `F₂³`
(`exists_four_mul_fanoExplicitLineMissCount_le_orderedDisjointLineCount`) to the seven semantic
plane patterns. Each pattern is the support of a linear functional on its plane, which has
exactly two ambient extensions; these form an affine line in `F₂³` directed by the plane normal.
Two such extension lines are disjoint exactly when the two patterns conflict at the common Fano
point, and an ambient functional missing a line makes exactly two plane-point disagreements on
that plane. The main result,
`decodedActivePatternDisagreementRate_le_three_halves_mul_conflictRate`, bounds the
active-pattern disagreement of the decoded row normal by `3 / 2` times the semantic conflict
rate.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

local instance instFactNatPrimeTwo_fanoSemanticDecoder : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fanoSemanticDecoder : NeZero 2 :=
  ⟨by decide⟩

local instance instF2Module_fanoSemanticDecoder : Module F2 F2 :=
  Semiring.toModule

local instance instFin3Module_fanoSemanticDecoder : Module F2 (Fin 3 → F2) :=
  @Pi.Function.module (Fin 3) F2 F2 (inferInstance) (inferInstance) (inferInstance)

local instance instFin3Group_fanoSemanticDecoder : AddCommGroup (Fin 3 → F2) :=
  @Module.addCommMonoidToAddCommGroup F2 (Fin 3 → F2)
    (inferInstance) Pi.addCommMonoid instFin3Module_fanoSemanticDecoder

/-- The binary linear functional on one Fano plane whose support is the
semantic active pattern. -/
def fanoSemanticPlaneFunctional
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : fanoPlane n →ₗ[F2] F2 :=
  match (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
  | none => 0
  | some u =>
      (dotFunctional u.1).comp (fanoPlaneCoordinateEquiv n).symm.toLinearMap

/-- The semantic plane functional evaluates to one exactly at the active
incidences of that plane. -/
theorem fanoSemanticPlaneFunctional_eq_one_iff_mem
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    fanoSemanticPlaneFunctional g localCross n ⟨x.1.1, x.2⟩ = 1 ↔
      x ∈ fanoAffineJointSemanticActivePoints g localCross n := by
  cases hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
  | none =>
      rw [fanoAffineJointSemanticActivePoints_eq_empty_of_rowDirection_eq_none
        g localCross n hrow]
      simp [fanoSemanticPlaneFunctional, hrow]
  | some u =>
      rw [fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
        g localCross n u hrow]
      rw [Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      simp only [fanoSemanticPlaneFunctional, hrow, LinearMap.comp_apply,
        LinearEquiv.coe_coe, dotFunctional_apply]
      change dotProduct u.1 (fanoPlanePointCoordinate n x).1 = 1 ↔
        x ≠ fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)
      rw [dotProduct_eq_one_iff_ne_perpendicularTwoVector]
      constructor
      · intro hne heq
        apply hne
        calc
          fanoPlanePointCoordinate n x =
              fanoPlanePointCoordinate n
                (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) :=
            congrArg (fanoPlanePointCoordinate n) heq
          _ = perpendicularTwoVector u :=
            (fanoPlanePointCoordinateEquiv n).left_inv _
      · intro hne heq
        apply hne
        calc
          x = fanoPlanePointCoordinateEquiv n
              (fanoPlanePointCoordinate n x) :=
            ((fanoPlanePointCoordinateEquiv n).right_inv x).symm
          _ = fanoPlanePointCoordinateEquiv n
              (perpendicularTwoVector u) := congrArg _ heq

/-- Every semantic plane functional extends to an ambient binary dot-product
functional. -/
theorem exists_fanoSemanticAmbientBase
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    ∃ b : Fin 3 → F2, ∀ z : fanoPlane n,
      dotProduct b z.1 = fanoSemanticPlaneFunctional g localCross n z := by
  obtain ⟨ell, hell⟩ := @LinearMap.exists_extend F2 (Fin 3 → F2) F2
    (inferInstance : DivisionRing F2)
    (inferInstance : AddCommGroup (Fin 3 → F2))
    (inferInstance : AddCommGroup F2)
    (inferInstance : Module F2 (Fin 3 → F2))
    (inferInstance : Module F2 F2)
    (p := fanoPlane n)
    (fanoSemanticPlaneFunctional g localCross n)
  obtain ⟨b, hb⟩ := dotFunctional_surjective ell
  refine ⟨b, ?_⟩
  intro z
  have hrestrict := congrArg (fun f : fanoPlane n →ₗ[F2] F2 => f z) hell
  have hdot := congrArg (fun f : (Fin 3 → F2) →ₗ[F2] F2 => f z.1) hb
  change ell.toFun z.1 = fanoSemanticPlaneFunctional g localCross n z at hrestrict
  change dotProduct b z.1 = ell.toFun z.1 at hdot
  exact hdot.trans hrestrict

/-- A chosen ambient extension of the semantic pattern on plane `n`. -/
def fanoSemanticAmbientBase
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Fin 3 → F2 :=
  Classical.choose (exists_fanoSemanticAmbientBase g localCross n)

/-- The chosen ambient extension restricts to the semantic plane
functional. -/
theorem fanoSemanticAmbientBase_restrict
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (z : fanoPlane n) :
    dotProduct (fanoSemanticAmbientBase g localCross n) z.1 =
      fanoSemanticPlaneFunctional g localCross n z :=
  Classical.choose_spec (exists_fanoSemanticAmbientBase g localCross n) z

/-- The ambient extensions of one semantic plane pattern are precisely the
two endpoints of the affine line directed by the plane normal. -/
theorem ambient_restricts_to_fanoSemanticPlaneFunctional_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (a : Fin 3 → F2) :
    (∀ z : fanoPlane n,
        dotProduct a z.1 = fanoSemanticPlaneFunctional g localCross n z) ↔
      a = fanoSemanticAmbientBase g localCross n ∨
        a = fanoSemanticAmbientBase g localCross n + n.1 := by
  let b := fanoSemanticAmbientBase g localCross n
  constructor
  · intro hrestrict
    have hker : LinearMap.ker (dotFunctional n.1) ≤
        LinearMap.ker (dotFunctional (a + b)) := by
      intro z hz
      have hn : dotProduct n.1 z = 0 := hz
      have ha := hrestrict ⟨z, hn⟩
      have hb := fanoSemanticAmbientBase_restrict g localCross n ⟨z, hn⟩
      change dotProduct (a + b) z = 0
      rw [dotProduct_comm, dotProduct_add, dotProduct_comm z a,
        dotProduct_comm z b, ha, hb, f2_add_self]
    rcases @Grassmann.linearMap_to_f2_eq_zero_or_eq_of_ker_le
        (Fin 3 → F2) (inferInstance : AddCommGroup (Fin 3 → F2))
        (inferInstance : Module F2 (Fin 3 → F2))
        (dotFunctional n.1) (dotFunctional (a + b))
        (dotFunctional_ne_zero n.2) hker with hzero | heq
    · left
      have hab : a + b = 0 := by
        apply dotFunctional_injective
        rw [hzero]
        ext z
        change (0 : F2) = dotProduct 0 (Pi.single z 1)
        simp [dotProduct]
      funext i
      exact (f2_add_eq_zero_iff_eq (a i) (b i)).mp (congrFun hab i)
    · right
      have habn : a + b = n.1 := dotFunctional_injective heq
      funext i
      have hi := congrFun habn i
      change a i + b i = n.1 i at hi
      change a i = b i + n.1 i
      calc
        a i = (a i + b i) + b i := by
          rw [add_assoc, f2_add_self, add_zero]
        _ = n.1 i + b i := by rw [hi]
        _ = b i + n.1 i := add_comm _ _
  · rintro (rfl | rfl)
    · exact fanoSemanticAmbientBase_restrict g localCross n
    · intro z
      have hn : dotProduct n.1 z.1 = 0 := z.2
      rw [dotProduct_comm, dotProduct_add,
        dotProduct_comm z.1 (fanoSemanticAmbientBase g localCross n),
        dotProduct_comm z.1 n.1, hn, add_zero]
      exact fanoSemanticAmbientBase_restrict g localCross n z

/-- Binary positional code of an ambient vector. -/
def fanoVectorCode (a : Fin 3 → F2) : Fin 8 :=
  ⟨(a 0).val + 2 * (a 1).val + 4 * (a 2).val, by
    have h0 := (a 0).val_lt
    have h1 := (a 1).val_lt
    have h2 := (a 2).val_lt
    omega⟩

/-- Decode the three binary digits of a cube point. -/
def fanoVectorDecode (k : Fin 8) : Fin 3 → F2 :=
  fun i ↦
    if i = 0 then if k.val % 2 = 0 then 0 else 1
    else if i = 1 then if k.val / 2 % 2 = 0 then 0 else 1
    else if k.val / 4 % 2 = 0 then 0 else 1

/-- Decoding the three binary digits of a positional cube code recovers the
original cube point. -/
theorem fanoVectorDecode_code (a : Fin 3 → F2) :
    fanoVectorDecode (fanoVectorCode a) = a := by
  funext i
  rcases f2_eq_zero_or_one (a 0) with h0 | h0 <;>
    rcases f2_eq_zero_or_one (a 1) with h1 | h1 <;>
    rcases f2_eq_zero_or_one (a 2) with h2 | h2 <;>
    fin_cases i <;>
    simp [fanoVectorCode, fanoVectorDecode, h0, h1, h2, ZMod.val_one]

/-- The binary positional code is an equivalence with the eight cube
points. -/
def fanoVectorEquivFinEight : (Fin 3 → F2) ≃ Fin 8 where
  toFun := fanoVectorCode
  invFun := fanoVectorDecode
  left_inv := fanoVectorDecode_code
  right_inv := Function.LeftInverse.rightInverse_of_card_le
    fanoVectorDecode_code (by decide)

/-- Binary vector addition is bitwise xor under the positional code. -/
theorem fanoVectorCode_add (a b : Fin 3 → F2) :
    (fanoVectorCode (a + b)).val =
      (fanoVectorCode a).val ^^^ (fanoVectorCode b).val := by
  decide +revert

/-- Index a nonzero binary direction by its nonzero cube code minus one. -/
def fanoDirectionIndex (n : NonzeroVector 3) : Fin 7 :=
  ⟨(fanoVectorCode n.1).val - 1, by
    have hpositive : 0 < (fanoVectorCode n.1).val := by
      by_contra h
      have hzero : (fanoVectorCode n.1).val = 0 := by omega
      apply n.2
      apply fanoVectorEquivFinEight.injective
      apply Fin.ext
      change (fanoVectorCode n.1).val = (fanoVectorCode 0).val
      rw [hzero]
      rfl
    have hlt := (fanoVectorCode n.1).isLt
    omega⟩

/-- Decode one of the seven nonzero direction indices. -/
def fanoDirectionOfIndex (d : Fin 7) : NonzeroVector 3 :=
  ⟨fanoVectorDecode ⟨d.val + 1, by omega⟩, by
    intro hzero
    have hcode := congrArg fanoVectorCode hzero
    have hinverse := fanoVectorEquivFinEight.right_inv ⟨d.val + 1, by omega⟩
    have hval := congrArg Fin.val (hcode.symm.trans hinverse)
    simp [fanoVectorCode] at hval⟩

/-- The seven nonzero direction indices are exactly the seven Fano plane
normals. -/
def fanoDirectionEquivFinSeven : NonzeroVector 3 ≃ Fin 7 where
  toFun := fanoDirectionIndex
  invFun := fanoDirectionOfIndex
  left_inv := by
    intro n
    apply Subtype.ext
    have hpositive : 0 < (fanoVectorCode n.1).val := by
      by_contra h
      have hzero : (fanoVectorCode n.1).val = 0 := by omega
      apply n.2
      apply fanoVectorEquivFinEight.injective
      apply Fin.ext
      change (fanoVectorCode n.1).val = (fanoVectorCode 0).val
      rw [hzero]
      rfl
    change fanoVectorDecode
      ⟨(fanoVectorCode n.1).val - 1 + 1, by
        have hlt := (fanoVectorCode n.1).isLt
        omega⟩ = n.1
    rw [show (⟨(fanoVectorCode n.1).val - 1 + 1, by
          have hlt := (fanoVectorCode n.1).isLt
          omega⟩ : Fin 8) = fanoVectorCode n.1 by
      apply Fin.ext
      change (fanoVectorCode n.1).val - 1 + 1 =
        (fanoVectorCode n.1).val
      omega]
    exact fanoVectorEquivFinEight.left_inv n.1
  right_inv := by
    intro d
    apply Fin.ext
    have hinverse := fanoVectorEquivFinEight.right_inv ⟨d.val + 1, by omega⟩
    have hvalue := congrArg Fin.val hinverse
    change (fanoVectorCode (fanoVectorDecode ⟨d.val + 1, _⟩)).val - 1 = d.val
    change (fanoVectorCode (fanoVectorDecode ⟨d.val + 1, _⟩)).val =
      d.val + 1 at hvalue
    omega

@[simp] theorem fanoVectorCode_directionOfIndex (d : Fin 7) :
    (fanoVectorCode (fanoDirectionOfIndex d).1).val = d.val + 1 := by
  have hinverse := fanoVectorEquivFinEight.right_inv ⟨d.val + 1, by omega⟩
  exact congrArg Fin.val hinverse

/-- The canonical representative of the affine line through cube point `b`
in direction `d + 1`, encoded as one of the four explicit line choices. -/
def fanoExplicitLineChoiceOfPoint (d : Fin 7) (b : Fin 8) : Fin 4 :=
  let base := min b.val (b.val ^^^ (d.val + 1))
  if hzero : d.val = 0 then
    ⟨base / 2, by decide +revert⟩
  else if honeTwo : d.val = 1 ∨ d.val = 2 then
    ⟨base % 2 + 2 * (base / 4), by decide +revert⟩
  else
    ⟨base, by decide +revert⟩

/-- The explicit choice associated with `b` selects exactly the two cube points `b` and
`b ^^^ (d + 1)`. -/
theorem fanoExplicitLineContains_choiceOfPoint_iff
    (config : Fin 7 → Fin 4) (d : Fin 7) (b a : Fin 8)
    (hchoice : config d = fanoExplicitLineChoiceOfPoint d b) :
    fanoExplicitLineContains config d a = true ↔
      a = b ∨ a.val = b.val ^^^ (d.val + 1) := by
  unfold fanoExplicitLineContains
  rw [hchoice]
  fin_cases d <;> fin_cases b <;> fin_cases a <;> decide

/-- The explicit seven-line configuration selected by the semantic plane
patterns. -/
def fanoSemanticLineConfig
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Fin 7 → Fin 4 :=
  fun d ↦ fanoExplicitLineChoiceOfPoint d
    (fanoVectorCode
      (fanoSemanticAmbientBase g localCross (fanoDirectionOfIndex d)))

/-- Membership of an ambient cube point in the selected explicit line is
exactly agreement of its functional with the semantic pattern on the
corresponding Fano plane. -/
theorem fanoSemanticLineContains_iff_restricts
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (d : Fin 7) (a : Fin 3 → F2) :
    fanoExplicitLineContains (fanoSemanticLineConfig g localCross) d
        (fanoVectorCode a) = true ↔
      ∀ z : fanoPlane (fanoDirectionOfIndex d),
        dotProduct a z.1 =
          fanoSemanticPlaneFunctional g localCross
            (fanoDirectionOfIndex d) z := by
  let n := fanoDirectionOfIndex d
  let b := fanoSemanticAmbientBase g localCross n
  have hcontains := fanoExplicitLineContains_choiceOfPoint_iff
    (fanoSemanticLineConfig g localCross) d (fanoVectorCode b)
      (fanoVectorCode a) rfl
  rw [hcontains]
  rw [ambient_restricts_to_fanoSemanticPlaneFunctional_iff]
  constructor
  · rintro (hcode | hcode)
    · left
      exact fanoVectorEquivFinEight.injective hcode
    · right
      apply fanoVectorEquivFinEight.injective
      apply Fin.ext
      change (fanoVectorCode a).val = (fanoVectorCode (b + n.1)).val
      rw [fanoVectorCode_add, fanoVectorCode_directionOfIndex]
      exact hcode
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [fanoVectorCode_add, fanoVectorCode_directionOfIndex]

/-- A nonzero binary linear functional on a Fano plane is one on exactly two
of the plane's three nonzero points. -/
theorem card_fanoPlanePoint_filter_linearMap_eq_one
    (n : NonzeroVector 3) (ell : fanoPlane n →ₗ[F2] F2) (hell : ell ≠ 0) :
    ((Finset.univ : Finset (FanoPlanePoint n)).filter
      (fun x ↦ ell ⟨x.1.1, x.2⟩ = 1)).card = 2 := by
  let localEll : (Fin 2 → F2) →ₗ[F2] F2 :=
    ell.comp (fanoPlaneCoordinateEquiv n).toLinearMap
  obtain ⟨u, hu⟩ := dotFunctional_surjective localEll
  have huNonzero : u ≠ 0 := by
    intro hzero
    apply hell
    ext z
    let d := (fanoPlaneCoordinateEquiv n).symm z
    have hd := LinearMap.congr_fun hu d
    change dotProduct u d = ell (fanoPlaneCoordinateEquiv n d) at hd
    rw [hzero] at hd
    have hcoordinate : fanoPlaneCoordinateEquiv n d = z := by
      exact (fanoPlaneCoordinateEquiv n).apply_symm_apply z
    rw [hcoordinate] at hd
    simpa [dotProduct] using hd.symm
  let u' : NonzeroVector 2 := ⟨u, huNonzero⟩
  have hcardLocal :
      ((Finset.univ : Finset (NonzeroVector 2)).filter
        (fun d ↦ dotProduct u d.1 = 1)).card = 2 := by
    rcases twoRow_nonzeroVector_classification u' with hfirst | hsecond | hdiagonal
    · have huValue := congrArg Subtype.val hfirst
      change u = twoRowFirst.1 at huValue
      rw [huValue]
      decide
    · have huValue := congrArg Subtype.val hsecond
      change u = twoRowSecond.1 at huValue
      rw [huValue]
      decide
    · have huValue := congrArg Subtype.val hdiagonal
      change u = twoRowDiagonal.1 at huValue
      rw [huValue]
      decide
  suffices hcard :
      ((Finset.univ : Finset (FanoPlanePoint n)).filter
        (fun x ↦ ell ⟨x.1.1, x.2⟩ = 1)).card =
        ((Finset.univ : Finset (NonzeroVector 2)).filter
          (fun d ↦ dotProduct u d.1 = 1)).card by
    exact hcard.trans hcardLocal
  apply Finset.card_bij (fun x _ ↦ fanoPlanePointCoordinate n x)
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hvalue := LinearMap.congr_fun hu (fanoPlanePointCoordinate n x).1
    change dotProduct u (fanoPlanePointCoordinate n x).1 =
      ell (fanoPlaneCoordinateEquiv n (fanoPlanePointCoordinate n x).1) at hvalue
    have hlift :
        fanoPlaneCoordinateEquiv n (fanoPlanePointCoordinate n x).1 =
          ⟨x.1.1, x.2⟩ := by
      apply Subtype.ext
      change fanoPlaneCoordinateEmbedding n (fanoPlanePointCoordinate n x).1 =
        x.1.1
      rw [← twoRowVectorLift_fanoPlaneFrame]
      exact twoRowVectorLift_fanoPlanePointCoordinate n x
    rw [hlift] at hvalue
    exact hvalue.trans (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    exact (fanoPlanePointCoordinateEquiv n).symm.injective hxy
  · intro d hd
    refine ⟨fanoPlanePointCoordinateEquiv n d, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvalue := LinearMap.congr_fun hu d.1
      change dotProduct u d.1 = ell (fanoPlaneCoordinateEquiv n d.1) at hvalue
      change ell (fanoPlaneCoordinateEquiv n d.1) = 1
      exact hvalue.symm.trans (Finset.mem_filter.mp hd).2
    · exact (fanoPlanePointCoordinateEquiv n).left_inv d

/-- Number of semantic plane-point disagreements made by ambient functional
`a` on one plane. -/
def fanoSemanticPlaneDisagreementCount
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (a : Fin 3 → F2) : ℕ :=
  ((Finset.univ : Finset (FanoPlanePoint n)).filter (fun x ↦
    (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
      (dotProduct a x.1.1 = 1))).card

/-- A selected semantic extension line contributes zero disagreements when
hit and exactly two disagreements when missed. -/
theorem fanoSemanticPlaneDisagreementCount_eq_zero_or_two
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (d : Fin 7) (a : Fin 3 → F2) :
    fanoSemanticPlaneDisagreementCount g localCross
        (fanoDirectionOfIndex d) a =
      if fanoExplicitLineContains (fanoSemanticLineConfig g localCross) d
          (fanoVectorCode a) = true then 0 else 2 := by
  let n := fanoDirectionOfIndex d
  let localDifference : fanoPlane n →ₗ[F2] F2 :=
    (dotFunctional a).comp (fanoPlane n).subtype +
      fanoSemanticPlaneFunctional g localCross n
  have hpredicate : ∀ x : FanoPlanePoint n,
      ((x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
        (dotProduct a x.1.1 = 1)) ↔
          localDifference ⟨x.1.1, x.2⟩ = 1 := by
    intro x
    rw [← fanoSemanticPlaneFunctional_eq_one_iff_mem]
    change ((fanoSemanticPlaneFunctional g localCross n ⟨x.1.1, x.2⟩ = 1) ≠
        (dotProduct a x.1.1 = 1)) ↔
      dotProduct a x.1.1 +
        fanoSemanticPlaneFunctional g localCross n ⟨x.1.1, x.2⟩ = 1
    rcases f2_eq_zero_or_one (dotProduct a x.1.1) with ha | ha <;>
      rcases f2_eq_zero_or_one
        (fanoSemanticPlaneFunctional g localCross n ⟨x.1.1, x.2⟩) with
          hlocal | hlocal <;> simp [ha, hlocal]
  by_cases hcontains :
      fanoExplicitLineContains (fanoSemanticLineConfig g localCross) d
        (fanoVectorCode a) = true
  · rw [ite_eq_left hcontains]
    have hrestrict :=
      (fanoSemanticLineContains_iff_restricts g localCross d a).mp hcontains
    unfold fanoSemanticPlaneDisagreementCount
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro x _hx hxDisagree
    apply hxDisagree
    apply propext
    rw [← fanoSemanticPlaneFunctional_eq_one_iff_mem
      g localCross (fanoDirectionOfIndex d) x]
    rw [hrestrict ⟨x.1.1, x.2⟩]
  · rw [ite_eq_right hcontains]
    have hdifference : localDifference ≠ 0 := by
      intro hzero
      apply hcontains
      apply (fanoSemanticLineContains_iff_restricts g localCross d a).mpr
      intro z
      have hz := LinearMap.congr_fun hzero z
      change dotProduct a z.1 +
          fanoSemanticPlaneFunctional g localCross n z = 0 at hz
      exact (f2_add_eq_zero_iff_eq _ _).mp hz
    unfold fanoSemanticPlaneDisagreementCount
    rw [show (Finset.univ.filter fun x : FanoPlanePoint n ↦
        (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
          (dotProduct a x.1.1 = 1)) =
        Finset.univ.filter (fun x : FanoPlanePoint n ↦
          localDifference ⟨x.1.1, x.2⟩ = 1) by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpredicate x]
    exact card_fanoPlanePoint_filter_linearMap_eq_one n
      localDifference hdifference

/-- The global disagreement rate of an ambient normal is exactly `2 / 21`
times the number of selected semantic extension lines that it misses. -/
theorem fanoAffineJointActivePatternDisagreementRate_eq_missCount
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2) :
    fanoAffineJointActivePatternDisagreementRate g localCross a =
      2 * (fanoExplicitLineMissCount (fanoSemanticLineConfig g localCross)
        (fanoVectorCode a) : ℝ) / 21 := by
  let config := fanoSemanticLineConfig g localCross
  have hlocal : ∀ d : Fin 7,
      Probability.avg (fun x : FanoPlanePoint (fanoDirectionOfIndex d) ↦
        if (x ∈ fanoAffineJointSemanticActivePoints g localCross
              (fanoDirectionOfIndex d)) ≠
            (dotProduct a x.1.1 = 1) then 1 else 0) =
        (2 / 3 : ℝ) *
          if fanoExplicitLineContains config d (fanoVectorCode a) = false
          then 1 else 0 := by
    intro d
    unfold Probability.avg
    rw [card_fanoPlanePoint, Finset.sum_boole]
    change (fanoSemanticPlaneDisagreementCount g localCross
      (fanoDirectionOfIndex d) a : ℝ) / 3 = _
    rw [fanoSemanticPlaneDisagreementCount_eq_zero_or_two]
    dsimp [config]
    by_cases hcontains : fanoExplicitLineContains config d (fanoVectorCode a) = true
    · dsimp [config] at hcontains
      simp [hcontains]
    · have hfalse :
          fanoExplicitLineContains config d (fanoVectorCode a) = false := by
        cases hvalue : fanoExplicitLineContains config d (fanoVectorCode a)
        · rfl
        · exact False.elim (hcontains hvalue)
      dsimp [config] at hfalse
      simp [hfalse]
  unfold fanoAffineJointActivePatternDisagreementRate
  rw [← Probability.avg_equiv fanoDirectionEquivFinSeven.symm]
  calc
    Probability.avg (fun d : Fin 7 ↦
        Probability.avg (fun x : FanoPlanePoint (fanoDirectionOfIndex d) ↦
          if (x ∈ fanoAffineJointSemanticActivePoints g localCross
                (fanoDirectionOfIndex d)) ≠
              (dotProduct a x.1.1 = 1) then 1 else 0)) =
        Probability.avg (fun d : Fin 7 ↦ (2 / 3 : ℝ) *
          if fanoExplicitLineContains config d (fanoVectorCode a) = false
          then 1 else 0) := by
      apply Probability.avg_eq_of_const
      exact hlocal
    _ = (2 / 3 : ℝ) * Probability.avg (fun d : Fin 7 ↦
          if fanoExplicitLineContains config d (fanoVectorCode a) = false
          then 1 else 0) := by
      rw [Probability.avg_mul_left]
    _ = (2 / 3 : ℝ) *
        ((fanoExplicitLineMissCount config (fanoVectorCode a) : ℝ) / 7) := by
      unfold fanoExplicitLineMissCount
      rw [show Probability.avg (fun d : Fin 7 ↦
          if fanoExplicitLineContains config d (fanoVectorCode a) = false
          then 1 else 0) =
          Probability.avg (fun d : Fin 7 ↦
            if d ∈ (Finset.univ.filter (fun d ↦
              fanoExplicitLineContains config d (fanoVectorCode a) = false))
            then 1 else 0) by
        congr 1
        funext d
        simp]
      rw [Probability.avg_indicator_finset]
      simp
    _ = 2 * (fanoExplicitLineMissCount config (fanoVectorCode a) : ℝ) / 21 := by
      ring

/-- An arbitrary binary functional on one Fano plane extends to an ambient
dot-product functional. -/
theorem exists_ambient_dotProduct_extension
    (n : NonzeroVector 3) (phi : fanoPlane n →ₗ[F2] F2) :
    ∃ a : Fin 3 → F2, ∀ z : fanoPlane n, dotProduct a z.1 = phi z := by
  obtain ⟨ell, hell⟩ := @LinearMap.exists_extend F2 (Fin 3 → F2) F2
    (inferInstance : DivisionRing F2)
    (inferInstance : AddCommGroup (Fin 3 → F2))
    (inferInstance : AddCommGroup F2)
    (inferInstance : Module F2 (Fin 3 → F2))
    (inferInstance : Module F2 F2)
    (p := fanoPlane n) phi
  obtain ⟨a, ha⟩ := dotFunctional_surjective ell
  refine ⟨a, ?_⟩
  intro z
  have hdot := congrArg (fun f : (Fin 3 → F2) →ₗ[F2] F2 => f z.1) ha
  have hrestrict := congrArg (fun f : fanoPlane n →ₗ[F2] F2 => f z) hell
  change dotProduct a z.1 = ell.toFun z.1 at hdot
  change ell.toFun z.1 = phi z at hrestrict
  exact hdot.trans hrestrict

/-- Two functionals on distinct Fano planes have a common ambient extension
exactly when they agree on the unique nonzero intersection point. -/
theorem exists_ambient_extension_two_fanoPlanes_iff_commonPoint
    (n m : NonzeroVector 3) (hnm : n ≠ m)
    (phi : fanoPlane n →ₗ[F2] F2) (psi : fanoPlane m →ₗ[F2] F2) :
    (∃ a : Fin 3 → F2,
        (∀ z : fanoPlane n, dotProduct a z.1 = phi z) ∧
        ∀ z : fanoPlane m, dotProduct a z.1 = psi z) ↔
      phi ⟨(fanoPlaneCommonPoint n m hnm).1,
          fanoPlaneCommonPoint_mem_left n m hnm⟩ =
        psi ⟨(fanoPlaneCommonPoint n m hnm).1,
          fanoPlaneCommonPoint_mem_right n m hnm⟩ := by
  constructor
  · rintro ⟨a, ha, hb⟩
    calc
      phi ⟨(fanoPlaneCommonPoint n m hnm).1,
          fanoPlaneCommonPoint_mem_left n m hnm⟩ =
          dotProduct a (fanoPlaneCommonPoint n m hnm).1 :=
        (ha (⟨(fanoPlaneCommonPoint n m hnm).1,
          fanoPlaneCommonPoint_mem_left n m hnm⟩ : fanoPlane n)).symm
      _ = psi ⟨(fanoPlaneCommonPoint n m hnm).1,
          fanoPlaneCommonPoint_mem_right n m hnm⟩ :=
        hb (⟨(fanoPlaneCommonPoint n m hnm).1,
          fanoPlaneCommonPoint_mem_right n m hnm⟩ : fanoPlane m)
  · intro hcommon
    obtain ⟨b, hb⟩ := exists_ambient_dotProduct_extension n phi
    let rho : fanoPlane m →ₗ[F2] F2 :=
      (dotFunctional n.1).comp (fanoPlane m).subtype
    let delta : fanoPlane m →ₗ[F2] F2 :=
      (dotFunctional b).comp (fanoPlane m).subtype + psi
    have hrho : rho ≠ 0 := by
      obtain ⟨z, hz⟩ := fanoPairFunctional_surjective hnm (1, 0)
      intro hzero
      have hzValue := LinearMap.congr_fun hzero
        (⟨z, (mem_fanoPlane_iff m z).mpr (congrArg Prod.snd hz)⟩ : fanoPlane m)
      change dotProduct n.1 z = 0 at hzValue
      have hone : dotProduct n.1 z = 1 := congrArg Prod.fst hz
      exact one_ne_zero (hone.symm.trans hzValue)
    have hker : LinearMap.ker rho ≤ LinearMap.ker delta := by
      intro z hz
      have hzn : z.1 ∈ fanoPlane n := by
        exact (mem_fanoPlane_iff n z.1).mpr hz
      have hzrepr := eq_scalar_smul_fanoPlaneCommonPoint_of_mem
        n m hnm z.1 hzn z.2
      have hdeltaCommon : delta
          ⟨(fanoPlaneCommonPoint n m hnm).1,
            fanoPlaneCommonPoint_mem_right n m hnm⟩ = 0 := by
        change dotProduct b (fanoPlaneCommonPoint n m hnm).1 +
          psi ⟨(fanoPlaneCommonPoint n m hnm).1,
            fanoPlaneCommonPoint_mem_right n m hnm⟩ = 0
        calc
          dotProduct b (fanoPlaneCommonPoint n m hnm).1 +
              psi ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_right n m hnm⟩ =
              phi ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_left n m hnm⟩ +
                psi ⟨(fanoPlaneCommonPoint n m hnm).1,
                  fanoPlaneCommonPoint_mem_right n m hnm⟩ := by
            exact congrArg (fun value ↦ value +
              psi ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_right n m hnm⟩)
              (hb (⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_left n m hnm⟩ : fanoPlane n))
          _ = psi ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_right n m hnm⟩ +
              psi ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_right n m hnm⟩ := by rw [hcommon]
          _ = 0 := f2_add_self _
      change delta z = 0
      have hzSubtype : z =
          fanoPlanePairScalarCoordinate z.1 •
            (⟨(fanoPlaneCommonPoint n m hnm).1,
              fanoPlaneCommonPoint_mem_right n m hnm⟩ : fanoPlane m) := by
        apply Subtype.ext
        exact hzrepr
      rw [hzSubtype, map_smul, hdeltaCommon, smul_zero]
    rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le hrho hker with
        hdeltaZero | hdeltaRho
    · refine ⟨b, hb, ?_⟩
      intro z
      have hz := LinearMap.congr_fun hdeltaZero z
      change dotProduct b z.1 + psi z = 0 at hz
      exact (f2_add_eq_zero_iff_eq _ _).mp hz
    · refine ⟨b + n.1, ?_, ?_⟩
      · intro z
        have hn : dotProduct n.1 z.1 = 0 := z.2
        rw [dotProduct_comm, dotProduct_add, dotProduct_comm z.1 b,
          dotProduct_comm z.1 n.1, hn, add_zero]
        exact hb z
      · intro z
        have hz := LinearMap.congr_fun hdeltaRho z
        change dotProduct b z.1 + psi z = dotProduct n.1 z.1 at hz
        rw [dotProduct_comm, dotProduct_add, dotProduct_comm z.1 b,
          dotProduct_comm z.1 n.1]
        rw [← hz, ← add_assoc, f2_add_self, zero_add]

/-- Equality of binary values is determined by whether each value is one. -/
theorem f2_eq_iff_eq_one_iff (a b : F2) :
    a = b ↔ (a = 1 ↔ b = 1) := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Semantic conflict attached directly to an ordered pair of Fano plane
normals. Equal planes do not conflict; distinct planes are compared at their
unique common point. -/
def FanoSemanticNormalPairConflict
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n m : NonzeroVector 3) : Prop :=
  if hnm : n ≠ m then
    FanoAffineJointSemanticActiveConflict g localCross
      (fanoPlaneCommonPoint n m hnm)
      ⟨n, fanoPlaneCommonPoint_mem_left n m hnm⟩
      ⟨m, fanoPlaneCommonPoint_mem_right n m hnm⟩
  else False

/-- Two selected explicit semantic extension lines are disjoint exactly when
their plane patterns conflict at the unique common Fano point. -/
theorem fanoExplicitSemanticLines_disjoint_iff_normalPairConflict
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (d e : Fin 7) :
    ((Finset.univ : Finset (Fin 8)).filter (fun a ↦
      (fanoExplicitLineContains (fanoSemanticLineConfig g localCross) d a &&
        fanoExplicitLineContains (fanoSemanticLineConfig g localCross) e a) = true)).card = 0 ↔
      FanoSemanticNormalPairConflict g localCross
        (fanoDirectionOfIndex d) (fanoDirectionOfIndex e) := by
  let config := fanoSemanticLineConfig g localCross
  let n := fanoDirectionOfIndex d
  let m := fanoDirectionOfIndex e
  by_cases hde : d = e
  · subst e
    have hbase : fanoExplicitLineContains config d
        (fanoVectorCode (fanoSemanticAmbientBase g localCross n)) = true := by
      apply (fanoExplicitLineContains_choiceOfPoint_iff config d
        (fanoVectorCode (fanoSemanticAmbientBase g localCross n))
        (fanoVectorCode (fanoSemanticAmbientBase g localCross n)) rfl).mpr
      exact Or.inl rfl
    have hnonzero :
        ((Finset.univ : Finset (Fin 8)).filter (fun a ↦
          (fanoExplicitLineContains config d a &&
            fanoExplicitLineContains config d a) = true)).card ≠ 0 := by
      intro hzero
      have hempty := Finset.card_eq_zero.mp hzero
      have hmem : fanoVectorCode (fanoSemanticAmbientBase g localCross n) ∈
          (Finset.univ : Finset (Fin 8)).filter (fun a ↦
            (fanoExplicitLineContains config d a &&
              fanoExplicitLineContains config d a) = true) := by
        simp [hbase]
      rw [hempty] at hmem
      simp at hmem
    constructor
    · intro hzero
      exact False.elim (hnonzero hzero)
    · intro hconflict
      unfold FanoSemanticNormalPairConflict at hconflict
      simp at hconflict
  · have hnm : n ≠ m := by
      intro heq
      apply hde
      exact fanoDirectionEquivFinSeven.symm.injective heq
    have hcardZero :
        ((Finset.univ : Finset (Fin 8)).filter (fun a ↦
          (fanoExplicitLineContains config d a &&
            fanoExplicitLineContains config e a) = true)).card = 0 ↔
          ¬∃ a : Fin 8,
            fanoExplicitLineContains config d a = true ∧
              fanoExplicitLineContains config e a = true := by
      constructor
      · intro hzero ⟨a, had, hae⟩
        have hmem : a ∈ (Finset.univ : Finset (Fin 8)).filter (fun point ↦
            (fanoExplicitLineContains config d point &&
              fanoExplicitLineContains config e point) = true) := by
          simp [had, hae]
        rw [Finset.card_eq_zero.mp hzero] at hmem
        simp at hmem
      · intro hnone
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro a _ha hboth
        apply hnone
        refine ⟨a, ?_⟩
        simpa using hboth
    have hintersection :
        (∃ point : Fin 8,
            fanoExplicitLineContains config d point = true ∧
              fanoExplicitLineContains config e point = true) ↔
          ∃ a : Fin 3 → F2,
            (∀ z : fanoPlane n,
              dotProduct a z.1 = fanoSemanticPlaneFunctional g localCross n z) ∧
            ∀ z : fanoPlane m,
              dotProduct a z.1 = fanoSemanticPlaneFunctional g localCross m z := by
      constructor
      · rintro ⟨point, hd, he⟩
        dsimp [config] at hd he
        have hcode : fanoVectorCode (fanoVectorDecode point) = point :=
          fanoVectorEquivFinEight.right_inv point
        refine ⟨fanoVectorDecode point, ?_, ?_⟩
        · apply (fanoSemanticLineContains_iff_restricts g localCross d _).mp
          rw [hcode]
          exact hd
        · apply (fanoSemanticLineContains_iff_restricts g localCross e _).mp
          rw [hcode]
          exact he
      · rintro ⟨a, hd, he⟩
        refine ⟨fanoVectorCode a, ?_, ?_⟩
        · exact (fanoSemanticLineContains_iff_restricts
            g localCross d a).mpr hd
        · exact (fanoSemanticLineContains_iff_restricts
            g localCross e a).mpr he
    have hcommon :
        (∃ a : Fin 3 → F2,
            (∀ z : fanoPlane n,
              dotProduct a z.1 = fanoSemanticPlaneFunctional g localCross n z) ∧
            ∀ z : fanoPlane m,
              dotProduct a z.1 = fanoSemanticPlaneFunctional g localCross m z) ↔
          fanoSemanticPlaneFunctional g localCross n
              ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_left n m hnm⟩ =
            fanoSemanticPlaneFunctional g localCross m
              ⟨(fanoPlaneCommonPoint n m hnm).1,
                fanoPlaneCommonPoint_mem_right n m hnm⟩ :=
      exists_ambient_extension_two_fanoPlanes_iff_commonPoint n m hnm
        (fanoSemanticPlaneFunctional g localCross n)
        (fanoSemanticPlaneFunctional g localCross m)
    rw [hcardZero, hintersection, hcommon]
    unfold FanoSemanticNormalPairConflict
    rw [dite_eq_left hnm]
    unfold FanoAffineJointSemanticActiveConflict
    change ¬(fanoSemanticPlaneFunctional g localCross n
          ⟨(fanoPlaneCommonPoint n m hnm).1,
            fanoPlaneCommonPoint_mem_left n m hnm⟩ =
        fanoSemanticPlaneFunctional g localCross m
          ⟨(fanoPlaneCommonPoint n m hnm).1,
            fanoPlaneCommonPoint_mem_right n m hnm⟩) ↔
      ((⟨fanoPlaneCommonPoint n m hnm,
            fanoPlaneCommonPoint_mem_left n m hnm⟩ : FanoPlanePoint n) ∈
          fanoAffineJointSemanticActivePoints g localCross n) ≠
        ((⟨fanoPlaneCommonPoint n m hnm,
            fanoPlaneCommonPoint_mem_right n m hnm⟩ : FanoPlanePoint m) ∈
          fanoAffineJointSemanticActivePoints g localCross m)
    let leftPoint : FanoPlanePoint n :=
      ⟨fanoPlaneCommonPoint n m hnm,
        fanoPlaneCommonPoint_mem_left n m hnm⟩
    let rightPoint : FanoPlanePoint m :=
      ⟨fanoPlaneCommonPoint n m hnm,
        fanoPlaneCommonPoint_mem_right n m hnm⟩
    have hleft := fanoSemanticPlaneFunctional_eq_one_iff_mem
      g localCross n leftPoint
    have hright := fanoSemanticPlaneFunctional_eq_one_iff_mem
      g localCross m rightPoint
    constructor
    · intro hvalues hstatus
      apply hvalues
      apply (f2_eq_iff_eq_one_iff _ _).mpr
      exact hleft.trans hstatus.to_iff |>.trans hright.symm
    · intro hstatus hvalues
      apply hstatus
      apply propext
      exact hleft.symm.trans ((f2_eq_iff_eq_one_iff _ _).mp hvalues) |>.trans hright

/-- Ordered plane-normal pairs carrying a semantic conflict. -/
def FanoSemanticNormalConflictPairs
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :=
  {pair : NonzeroVector 3 × NonzeroVector 3 //
    FanoSemanticNormalPairConflict g localCross pair.1 pair.2}

/-- Point-first semantic conflict triples: a Fano point and an ordered pair
of incident planes whose statuses disagree there. -/
def FanoSemanticPointConflictTriples
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :=
  Σ x : NonzeroVector 3,
    {pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x //
      FanoAffineJointSemanticActiveConflict g localCross x pair.1 pair.2}

noncomputable instance
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Fintype (FanoSemanticNormalConflictPairs g localCross) := by
  classical
  exact Subtype.fintype _

noncomputable instance
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Fintype (FanoSemanticPointConflictTriples g localCross) := by
  classical
  dsimp [FanoSemanticPointConflictTriples]
  infer_instance

/-- A conflicting ordered pair of plane normals determines its unique shared
point and hence a point-first conflict triple. -/
def fanoNormalConflictPairToPointTriple
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    FanoSemanticNormalConflictPairs g localCross →
      FanoSemanticPointConflictTriples g localCross := by
  intro pair
  let n := pair.1.1
  let m := pair.1.2
  have hnm : n ≠ m := by
    intro heq
    have hconflict := pair.2
    unfold FanoSemanticNormalPairConflict at hconflict
    rw [dite_eq_right (not_ne_iff.mpr heq)] at hconflict
    exact hconflict
  let x := fanoPlaneCommonPoint n m hnm
  refine ⟨x, ⟨
    (⟨n, fanoPlaneCommonPoint_mem_left n m hnm⟩,
      ⟨m, fanoPlaneCommonPoint_mem_right n m hnm⟩), ?_⟩⟩
  have hconflict := pair.2
  unfold FanoSemanticNormalPairConflict at hconflict
  rw [dite_eq_left hnm] at hconflict
  exact hconflict

/-- A point-first conflict triple forgets its necessarily distinct common
point and retains the ordered pair of plane normals. -/
def fanoPointConflictTripleToNormalPair
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    FanoSemanticPointConflictTriples g localCross →
      FanoSemanticNormalConflictPairs g localCross := by
  rintro ⟨x, pair⟩
  let n := pair.1.1.1
  let m := pair.1.2.1
  have hnm : n ≠ m := by
    intro hsame
    apply pair.2
    have hpairs : pair.1.1 = pair.1.2 := by
      apply Subtype.ext
      exact hsame
    unfold FanoAffineJointSemanticActiveConflict
    rw [hpairs]
  refine ⟨(n, m), ?_⟩
  unfold FanoSemanticNormalPairConflict
  rw [dite_eq_left hnm]
  have hx : x = fanoPlaneCommonPoint n m hnm := by
    apply eq_fanoPlaneCommonPoint_of_mem n m x hnm
    · exact pair.1.1.2
    · exact pair.1.2.2
  let xLeft : FanoPlanePoint n := ⟨x, pair.1.1.2⟩
  let xRight : FanoPlanePoint m := ⟨x, pair.1.2.2⟩
  let commonLeft : FanoPlanePoint n :=
    ⟨fanoPlaneCommonPoint n m hnm,
      fanoPlaneCommonPoint_mem_left n m hnm⟩
  let commonRight : FanoPlanePoint m :=
    ⟨fanoPlaneCommonPoint n m hnm,
      fanoPlaneCommonPoint_mem_right n m hnm⟩
  have hleft : xLeft = commonLeft := by
    apply Subtype.ext
    exact hx
  have hright : xRight = commonRight := by
    apply Subtype.ext
    exact hx
  have hsource := pair.2
  unfold FanoAffineJointSemanticActiveConflict at hsource ⊢
  intro hcommon
  apply hsource
  change (xLeft ∈ fanoAffineJointSemanticActivePoints g localCross n) =
    (xRight ∈ fanoAffineJointSemanticActivePoints g localCross m)
  rw [hleft, hright]
  exact hcommon

/-- Sending an ordered conflicting normal pair to its unique point-first
conflict triple is injective. -/
theorem fanoNormalConflictPairToPointTriple_injective
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Function.Injective (fanoNormalConflictPairToPointTriple g localCross) := by
  intro first second hequal
  apply Subtype.ext
  have hnormals := congrArg (fun triple :
      FanoSemanticPointConflictTriples g localCross ↦
        (triple.2.1.1.1, triple.2.1.2.1)) hequal
  exact hnormals

/-- The explicit ordered-disjoint-line count is the cardinality of the
corresponding semantic normal-pair conflict type. -/
theorem fanoExplicitOrderedDisjointLineCount_eq_card_normalConflictPairs
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoExplicitOrderedDisjointLineCount (fanoSemanticLineConfig g localCross) =
      Fintype.card (FanoSemanticNormalConflictPairs g localCross) := by
  let directionPairEquiv : (Fin 7 × Fin 7) ≃
      (NonzeroVector 3 × NonzeroVector 3) :=
    Equiv.prodCongr fanoDirectionEquivFinSeven.symm
      fanoDirectionEquivFinSeven.symm
  let conflictEquiv :
      {pair : Fin 7 × Fin 7 //
        ((Finset.univ : Finset (Fin 8)).filter (fun a ↦
          (fanoExplicitLineContains (fanoSemanticLineConfig g localCross)
              pair.1 a &&
            fanoExplicitLineContains (fanoSemanticLineConfig g localCross)
              pair.2 a) = true)).card = 0} ≃
        FanoSemanticNormalConflictPairs g localCross :=
    Equiv.subtypeEquiv directionPairEquiv (fun pair ↦
      fanoExplicitSemanticLines_disjoint_iff_normalPairConflict
        g localCross pair.1 pair.2)
  calc
    fanoExplicitOrderedDisjointLineCount (fanoSemanticLineConfig g localCross) =
        Fintype.card {pair : Fin 7 × Fin 7 //
          ((Finset.univ : Finset (Fin 8)).filter (fun a ↦
            (fanoExplicitLineContains (fanoSemanticLineConfig g localCross)
                pair.1 a &&
              fanoExplicitLineContains (fanoSemanticLineConfig g localCross)
                pair.2 a) = true)).card = 0} := by
      rw [Fintype.card_subtype]
      unfold fanoExplicitOrderedDisjointLineCount
      congr 1
    _ = Fintype.card (FanoSemanticNormalConflictPairs g localCross) :=
      Fintype.card_congr conflictEquiv

/-- The conflict fiber above one Fano point has cardinality four exactly at
an inconsistent point, and cardinality zero otherwise. -/
theorem card_fanoSemanticPointConflictFiber
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    Fintype.card {pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x //
      FanoAffineJointSemanticActiveConflict g localCross x pair.1 pair.2} =
      if x ∈ fanoSemanticActiveConflictPoints g localCross then 4 else 0 := by
  have hcard :
      Fintype.card {pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x //
        FanoAffineJointSemanticActiveConflict g localCross x pair.1 pair.2} =
        (((Finset.univ : Finset (FanoPlanesThroughPoint x)) ×ˢ Finset.univ).filter
          (fun pair ↦ FanoAffineJointSemanticActiveConflict
            g localCross x pair.1 pair.2)).card := by
    rw [Fintype.card_subtype]
    congr 1
  have hrate : fanoPointSemanticActiveConflictRate g localCross x =
      (Fintype.card {pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x //
        FanoAffineJointSemanticActiveConflict g localCross x pair.1 pair.2} : ℝ) / 9 := by
    unfold fanoPointSemanticActiveConflictRate
    rw [← Probability.avg_prod_eq_avg_avg]
    rw [Probability.avg_indicator_eq_card_filter_div_card]
    rw [← Fintype.card_subtype]
    rw [Fintype.card_prod, card_fanoPlanesThroughPoint]
    norm_num
  by_cases hx : x ∈ fanoSemanticActiveConflictPoints g localCross
  · rw [ite_eq_left hx]
    have hxRate := (mem_fanoSemanticActiveConflictPoints_iff
      g localCross x).mp hx
    rcases card_fanoAffineJointSemanticActiveConflicts_eq_zero_or_four
        g localCross x with hzero | hfour
    · rw [hcard, hzero] at hrate
      norm_num at hrate
      linarith
    · exact hcard.trans hfour
  · rw [ite_eq_right hx]
    have hxRate : fanoPointSemanticActiveConflictRate g localCross x ≠
        (4 : ℝ) / 9 := by
      exact fun hfour ↦ hx ((mem_fanoSemanticActiveConflictPoints_iff
        g localCross x).mpr hfour)
    rcases card_fanoAffineJointSemanticActiveConflicts_eq_zero_or_four
        g localCross x with hzero | hfour
    · exact hcard.trans hzero
    · rw [hcard, hfour] at hrate
      norm_num at hrate
      exact False.elim (hxRate hrate)

/-- The number of point-first semantic conflict triples is four times the
number of inconsistent Fano points. -/
theorem card_fanoSemanticPointConflictTriples
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Fintype.card (FanoSemanticPointConflictTriples g localCross) =
      4 * (fanoSemanticActiveConflictPoints g localCross).card := by
  change Fintype.card (Σ x : NonzeroVector 3,
    {pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x //
      FanoAffineJointSemanticActiveConflict g localCross x pair.1 pair.2}) = _
  rw [Fintype.card_sigma]
  calc
    (∑ x : NonzeroVector 3,
        Fintype.card {pair : FanoPlanesThroughPoint x × FanoPlanesThroughPoint x //
          FanoAffineJointSemanticActiveConflict g localCross x pair.1 pair.2}) =
        ∑ x : NonzeroVector 3,
          if x ∈ fanoSemanticActiveConflictPoints g localCross then 4 else 0 := by
      apply Finset.sum_congr rfl
      intro x _hx
      exact card_fanoSemanticPointConflictFiber g localCross x
    _ = 4 * (fanoSemanticActiveConflictPoints g localCross).card := by
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]

/-- Ordered disjoint selected extension lines are bounded by the exact four
ordered conflict pairs contributed by every inconsistent point. -/
theorem fanoExplicitOrderedDisjointLineCount_le_four_mul_conflictPoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoExplicitOrderedDisjointLineCount (fanoSemanticLineConfig g localCross) ≤
      4 * (fanoSemanticActiveConflictPoints g localCross).card := by
  rw [fanoExplicitOrderedDisjointLineCount_eq_card_normalConflictPairs]
  rw [← card_fanoSemanticPointConflictTriples]
  exact Fintype.card_le_of_injective
    (fanoNormalConflictPairToPointTriple g localCross)
    (fanoNormalConflictPairToPointTriple_injective g localCross)

/-- Some ambient Fano row functional has semantic active-pattern error at
most `3 / 2` times the semantic conflict rate. -/
theorem exists_activePatternDisagreementRate_le_three_halves_mul_conflictRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ∃ a : Fin 3 → F2,
      fanoAffineJointActivePatternDisagreementRate g localCross a ≤
        (3 : ℝ) / 2 *
          fanoAffineJointSemanticActiveConflictRate g localCross := by
  let config := fanoSemanticLineConfig g localCross
  obtain ⟨point, hincidence⟩ :=
    exists_four_mul_fanoExplicitLineMissCount_le_orderedDisjointLineCount config
  let a := fanoVectorDecode point
  have hcode : fanoVectorCode a = point :=
    fanoVectorEquivFinEight.right_inv point
  have hdisjoint :=
    fanoExplicitOrderedDisjointLineCount_le_four_mul_conflictPoints
      g localCross
  have hmiss : fanoExplicitLineMissCount config (fanoVectorCode a) ≤
      (fanoSemanticActiveConflictPoints g localCross).card := by
    rw [hcode]
    dsimp [config] at hincidence ⊢
    omega
  have hmissReal :
      (fanoExplicitLineMissCount config (fanoVectorCode a) : ℝ) ≤
        ((fanoSemanticActiveConflictPoints g localCross).card : ℝ) := by
    exact_mod_cast hmiss
  refine ⟨a, ?_⟩
  rw [fanoAffineJointActivePatternDisagreementRate_eq_missCount]
  rw [semanticActiveConflictRate_eq_four_mul_card_conflictPoints_div_sixtyThree]
  dsimp [config] at hmissReal ⊢
  nlinarith

/-- Sharp semantic decoder bound for `p = 3`: the minimum-distance ambient row decoder
`fanoAffineJointDecodedRowNormal` has active-pattern disagreement rate at most `3 / 2` times
the semantic shared-point conflict rate. -/
theorem decodedActivePatternDisagreementRate_le_three_halves_mul_conflictRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) ≤
      (3 : ℝ) / 2 *
        fanoAffineJointSemanticActiveConflictRate g localCross := by
  obtain ⟨a, ha⟩ :=
    exists_activePatternDisagreementRate_le_three_halves_mul_conflictRate
      g localCross
  exact (fanoAffineJointDecodedRowNormal_minimizes g localCross a).trans ha

end
end Grassmann.BilinearForms
