import PCP.GoldreichSudan.Lemma56.WidthThree
import PCP.GoldreichSudan.Lemma56.ConstraintTable

/-!
# Goldreich–Sudan Lemma 5.6: the concrete padded width-three table

This file formalizes the padding step of the proof of Lemma 5.6 of Goldreich–Sudan: the `p`
original blocks and one auxiliary block are placed on distinct first-coordinate slices, their tails
are embedded into `H^m`, and all unused grid positions are padded by zero before the width-three
equations are tabulated.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

/-- The variables of the transformed system: the original `p*ell` coordinates followed by the
`(p*ell)^2` prefix-sum auxiliaries. -/
abbrev AlmssWidthThreeVar (p ell : ℕ) :=
  Fin (p * ell) ⊕ (Fin (p * ell) × Fin (p * ell))

omit [Field K] [DecidableEq K] in
/-- The three embeddings of the padding step of Lemma 5.6 exist under exactly the capacities used
there. In particular, the separate first-coordinate requirement `p+1 ≤ |H|` is not hidden in
either tail-grid bound. -/
theorem nonempty_almssWidthThreeEmbeddings {p ell m : ℕ} (H : Finset K)
    (htag : p + 1 ≤ H.card) (horig : ell ≤ H.card ^ m)
    (haux : (p * ell) ^ 2 ≤ H.card ^ m) :
    Nonempty ((Fin (p + 1) ↪ H) ×
      (Fin ell ↪ (Fin m → H)) ×
      ((Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))) := by
  have htagCard : p + 1 ≤ Fintype.card H := by simpa using htag
  let tag : Fin (p + 1) ↪ H :=
    (Fin.castLEEmb htagCard).trans (Fintype.equivFin H).symm.toEmbedding
  have horigCard : ell ≤ Fintype.card (Fin m → H) := by
    simpa [Fintype.card_fun] using horig
  let Eorig : Fin ell ↪ (Fin m → H) :=
    (Fin.castLEEmb horigCard).trans
      (Fintype.equivFin (Fin m → H)).symm.toEmbedding
  have hauxCard :
      Fintype.card (Fin (p * ell) × Fin (p * ell)) ≤
        Fintype.card (Fin m → H) := by
    simpa [Fintype.card_fun, pow_two] using haux
  let Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H) :=
    (Fintype.equivFin (Fin (p * ell) × Fin (p * ell))).toEmbedding |>.trans
      (Fin.castLEEmb hauxCard) |>.trans
        (Fintype.equivFin (Fin m → H)).symm.toEmbedding
  exact ⟨(tag, Eorig, Eaux)⟩

/-- The concrete interpolation set and all three width-three embeddings can be selected from the
five numeric capacity inequalities used in Lemma 5.6. Starting from `{0,1}` ensures that the
distinguished field elements required by Rule Zero belong to the interpolation grid. -/
theorem exists_almssWidthThreeGridData [Fintype K] {p ell h m : ℕ}
    (htwo : 2 ≤ h) (hfield : h ≤ Fintype.card K) (htag : p + 1 ≤ h)
    (horig : ell ≤ h ^ m) (haux : (p * ell) ^ 2 ≤ h ^ m) :
    ∃ H : Finset K, H.card = h ∧ (0 : K) ∈ H ∧ (1 : K) ∈ H ∧
      Nonempty ((Fin (p + 1) ↪ H) ×
        (Fin ell ↪ (Fin m → H)) ×
        ((Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))) := by
  have hpair : ({0, 1} : Finset K).card ≤ h := by
    rw [Finset.card_pair]
    · exact htwo
    · exact zero_ne_one
  obtain ⟨H, hsub, hHcard⟩ :=
    Finset.exists_superset_card_eq hpair hfield
  have htag' : p + 1 ≤ H.card := by simpa [hHcard] using htag
  have horig' : ell ≤ H.card ^ m := by simpa [hHcard] using horig
  have haux' : (p * ell) ^ 2 ≤ H.card ^ m := by simpa [hHcard] using haux
  exact ⟨H, hHcard, hsub (by simp), hsub (by simp),
    nonempty_almssWidthThreeEmbeddings H htag' horig' haux'⟩

/-- The placement, as in the paper, of the `p` original blocks and the auxiliary block in
`H^(m+1)`. The first coordinate selects one of the `p+1` blocks; the remaining coordinates use
the corresponding tail-grid embedding. -/
def almssWidthThreePosition {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H)) :
    AlmssWidthThreeVar p ell ↪ (Fin (m + 1) → H) where
  toFun v :=
    match v with
    | .inl j =>
        let bc := finProdFinEquiv.symm j
        Fin.cases (tag bc.1.castSucc) (Eorig bc.2)
    | .inr rj =>
        Fin.cases (tag (Fin.last p)) (Eaux rj)
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            have hbc : finProdFinEquiv.symm a = finProdFinEquiv.symm b := by
              apply Prod.ext
              · apply Fin.castSucc_injective
                apply tag.injective
                exact congrFun hab 0
              · apply Eorig.injective
                funext k
                exact congrFun hab k.succ
            exact congrArg Sum.inl (finProdFinEquiv.symm.injective hbc)
        | inr b =>
            exfalso
            let ac := finProdFinEquiv.symm a
            have htag : tag ac.1.castSucc = tag (Fin.last p) := congrFun hab 0
            exact Fin.castSucc_ne_last ac.1 (tag.injective htag)
    | inr a =>
        cases b with
        | inl b =>
            exfalso
            let bc := finProdFinEquiv.symm b
            have htag : tag (Fin.last p) = tag bc.1.castSucc := congrFun hab 0
            exact Fin.castSucc_ne_last bc.1 (tag.injective htag.symm)
        | inr b =>
            have hab' : a = b := by
              apply Eaux.injective
              funext k
              exact congrFun hab k.succ
            exact congrArg Sum.inr hab'

/-- The joint original/auxiliary assignment before embedding into the extension field. -/
def almssWidthThreeAssignment {p ell : ℕ} (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    AlmssWidthThreeVar p ell → ZMod 2
  | .inl j => x j
  | .inr rj => y rj.1 rj.2

/-- The concrete zero-padded grid word of the proof of Lemma 5.6. -/
def almssWidthThreePaddedWord [Algebra (ZMod 2) K] {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (Fin (m + 1) → H) → K :=
  Function.extend (almssWidthThreePosition tag Eorig Eaux)
    (fun v => algebraMap (ZMod 2) K (almssWidthThreeAssignment x y v)) (fun _ => 0)

omit [DecidableEq K] in
/-- The padded word recovers every original coordinate on its designated block slice. -/
theorem almssWidthThreePaddedWord_original [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (j : Fin (p * ell)) :
    almssWidthThreePaddedWord tag Eorig Eaux x y
        (almssWidthThreePosition tag Eorig Eaux (.inl j)) =
      algebraMap (ZMod 2) K (x j) := by
  unfold almssWidthThreePaddedWord
  simpa [almssWidthThreeAssignment] using
    (almssWidthThreePosition tag Eorig Eaux).injective.extend_apply
      (fun v => algebraMap (ZMod 2) K (almssWidthThreeAssignment x y v)) (fun _ => 0) (.inl j)

omit [DecidableEq K] in
/-- The padded word recovers every auxiliary prefix value on the auxiliary slice. -/
theorem almssWidthThreePaddedWord_aux [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (r j : Fin (p * ell)) :
    almssWidthThreePaddedWord tag Eorig Eaux x y
        (almssWidthThreePosition tag Eorig Eaux (.inr (r, j))) =
      algebraMap (ZMod 2) K (y r j) := by
  unfold almssWidthThreePaddedWord
  simpa [almssWidthThreeAssignment] using
    (almssWidthThreePosition tag Eorig Eaux).injective.extend_apply
      (fun v => algebraMap (ZMod 2) K (almssWidthThreeAssignment x y v)) (fun _ => 0)
      (.inr (r, j))

/-- The complete-grid interpolation polynomial used by the concrete Rule-Zero algebraic core.
Unlike the degree-`p` concatenation printed in the paper, this polynomial interpolates all of
`H^(m+1)`, including the zero-filled unused slices. -/
def almssWidthThreeLDEPolynomial [Algebra (ZMod 2) K] {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    MvPolynomial (Fin (m + 1)) K :=
  DHK.ReedMuller.LDE.gridInterpolation H
    (almssWidthThreePaddedWord tag Eorig Eaux x y)

/-- Evaluation of the complete-grid interpolation polynomial. It agrees with the padded
assignment and is Boolean on `H^(m+1)`, but its first-variable degree is generally `|H|-1`, not
the paper's claimed bound `p`; see `ERRATA.md` E40. -/
def almssWidthThreeLDE [Algebra (ZMod 2) K] {p ell m : ℕ} (H : Finset K)
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (Fin (m + 1) → K) → K :=
  fun z => MvPolynomial.eval z
    (almssWidthThreeLDEPolynomial H tag Eorig Eaux x y)

/-- The corrected individual-degree bound for the complete-grid interpolant (`ERRATA.md` E40):
every variable, including the block-tag variable, has degree at most `|H|-1`. -/
theorem almssWidthThreeLDEPolynomial_degreeOf_le [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K) (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (j : Fin (m + 1)) :
    (almssWidthThreeLDEPolynomial H tag Eorig Eaux x y).degreeOf j ≤ H.card - 1 := by
  exact DHK.ReedMuller.LDE.degreeOf_gridInterpolation_le_card_sub_one H _ j

/-- The corrected total-degree bound for the complete-grid interpolant (`ERRATA.md` E40): the total
degree is at most `(m+1)(|H|-1)`. -/
theorem almssWidthThreeLDEPolynomial_totalDegree_le [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K) (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (almssWidthThreeLDEPolynomial H tag Eorig Eaux x y).totalDegree ≤
      (m + 1) * (H.card - 1) := by
  exact DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H _

/-- The interpolated width-three word recovers the complete padded assignment at every grid
point. -/
theorem almssWidthThreeLDE_eval_grid [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K) (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (z : Fin (m + 1) → H) :
    almssWidthThreeLDE H tag Eorig Eaux x y (fun j => (z j : K)) =
      almssWidthThreePaddedWord tag Eorig Eaux x y z := by
  unfold almssWidthThreeLDE almssWidthThreeLDEPolynomial
  exact DHK.ReedMuller.LDE.eval_gridInterpolation H
    (almssWidthThreePaddedWord tag Eorig Eaux x y) z

/-- Every value of the concrete padded word is an `F₂` bit, including the off-image zero
padding. This is the Booleanity clause needed by Rule Zero. -/
theorem almssWidthThreePaddedWord_boolean [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (z : Fin (m + 1) → H) :
    almssWidthThreePaddedWord tag Eorig Eaux x y z ^ 2 -
        almssWidthThreePaddedWord tag Eorig Eaux x y z = 0 := by
  unfold almssWidthThreePaddedWord
  by_cases hz : ∃ v, almssWidthThreePosition tag Eorig Eaux v = z
  · rcases hz with ⟨v, rfl⟩
    rw [(almssWidthThreePosition tag Eorig Eaux).injective.extend_apply]
    have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hbit (almssWidthThreeAssignment x y v) with ha | ha <;> rw [ha] <;> simp
  · rw [Function.extend_apply' _ _ _ hz]
    simp

/-- Consequently the low-degree extension of the padded word is Boolean on every
interpolation-grid point. -/
theorem almssWidthThreeLDE_boolean_grid [Algebra (ZMod 2) K]
    {p ell m : ℕ} (H : Finset K) (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (z : Fin (m + 1) → H) :
    almssWidthThreeLDE H tag Eorig Eaux x y (fun j => (z j : K)) ^ 2 -
        almssWidthThreeLDE H tag Eorig Eaux x y (fun j => (z j : K)) = 0 := by
  rw [almssWidthThreeLDE_eval_grid]
  exact almssWidthThreePaddedWord_boolean tag Eorig Eaux x y z

/-- Embed an `F₂` coefficient into the interpolation grid, using the distinguished grid points
`0` and `1`. -/
def almssBitInGrid {H : Finset K} (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (c : ZMod 2) : H :=
  if c = 0 then ⟨0, hzero⟩ else ⟨1, hone⟩

omit [DecidableEq K] in
@[simp]
theorem coe_almssBitInGrid [Algebra (ZMod 2) K] {H : Finset K}
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (c : ZMod 2) :
    (almssBitInGrid hzero hone c : K) = algebraMap (ZMod 2) K c := by
  have hc : c = 0 ∨ c = 1 := by
    revert c
    decide
  rcases hc with rfl | rfl <;> simp [almssBitInGrid]

/-- Decode a field value as a bit. The value outside `{0,1}` is immaterial: Rule Zero's
Booleanity equation proves that every value decoded in the soundness argument lies in that set. -/
def almssDecodeBit (a : K) : ZMod 2 :=
  if a = 0 then 0 else 1

/-- A solution of the Rule-Zero Booleanity equation is exactly the field image of its decoded
bit. This is the pointwise extraction step used for an arbitrary accepted table. -/
theorem algebraMap_almssDecodeBit_eq [Algebra (ZMod 2) K] (a : K)
    (hbool : a ^ 2 - a = 0) :
    algebraMap (ZMod 2) K (almssDecodeBit a) = a := by
  have hfac : a * (a - 1) = 0 := by
    calc
      a * (a - 1) = a ^ 2 - a := by ring
      _ = 0 := hbool
  rcases mul_eq_zero.mp hfac with hzero | hone
  · simp [almssDecodeBit, hzero]
  · have ha : a = 1 := sub_eq_zero.mp hone
    simp [almssDecodeBit, ha]

/-- The width-one final-prefix equation `y[r,q-1]=0`, written in the paper's three-term table
format. -/
def almssWidthThreeFinalKey {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (r : Fin (p * ell)) :
    AlmssConstraintTableKey H m :=
  let pos := almssWidthThreePosition tag Eorig Eaux (.inr (r, almssFinLast hq))
  (![almssBitInGrid hzero hone 1, almssBitInGrid hzero hone 0,
      almssBitInGrid hzero hone 0],
    ![pos, pos, pos])

/-- The width-two initial-prefix equation `y[r,0]+L[r,0]x[0]=0`. -/
def almssWidthThreeInitialKey {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (L : LinearConditions (ZMod 2) (p * ell))
    (r : Fin (p * ell)) :
    AlmssConstraintTableKey H m :=
  let zero : Fin (p * ell) := ⟨0, hq⟩
  let ypos := almssWidthThreePosition tag Eorig Eaux (.inr (r, zero))
  let xpos := almssWidthThreePosition tag Eorig Eaux (.inl zero)
  (![almssBitInGrid hzero hone 1, almssBitInGrid hzero hone (L.matrix r zero),
      almssBitInGrid hzero hone 0],
    ![ypos, xpos, ypos])

/-- A width-three successor equation
`y[r,j+1]+y[r,j]+L[r,j+1]x[j+1]=0`. -/
def almssWidthThreeStepKey {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (L : LinearConditions (ZMod 2) (p * ell)) (r : Fin (p * ell))
    (j : Fin (p * ell - 1)) : AlmssConstraintTableKey H m :=
  let succ := almssFinSucc hq j
  let prev := almssFinCastSucc hq j
  let succPos := almssWidthThreePosition tag Eorig Eaux (.inr (r, succ))
  let prevPos := almssWidthThreePosition tag Eorig Eaux (.inr (r, prev))
  let xPos := almssWidthThreePosition tag Eorig Eaux (.inl succ)
  (![almssBitInGrid hzero hone 1, almssBitInGrid hzero hone 1,
      almssBitInGrid hzero hone (L.matrix r succ)],
    ![succPos, prevPos, xPos])

/-- The finite table of the width-one, width-two, and width-three prefix equations, before adding
the zero-padding rows. -/
def almssWidthThreeEquationTable {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (L : LinearConditions (ZMod 2) (p * ell)) :
    Finset (AlmssConstraintTableKey H m) :=
  Finset.univ.image (almssWidthThreeFinalKey tag Eorig Eaux hzero hone hq) ∪
    Finset.univ.image (almssWidthThreeInitialKey tag Eorig Eaux hzero hone hq L) ∪
      (Finset.univ ×ˢ Finset.univ).image
        (fun rj => almssWidthThreeStepKey tag Eorig Eaux hzero hone hq L rj.1 rj.2)

/-- Evaluation of the three-term equation named by a constraint-table key. -/
def almssConstraintSum {H : Finset K} {m : ℕ} (f : (Fin (m + 1) → H) → K)
    (key : AlmssConstraintTableKey H m) : K :=
  ∑ i : Fin 3, (key.1 i : K) * f (key.2 i)

omit [DecidableEq K] in
/-- A final-row key evaluates to the corresponding last auxiliary value. -/
theorem almssConstraintSum_finalKey [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (r : Fin (p * ell)) :
    almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y)
        (almssWidthThreeFinalKey tag Eorig Eaux hzero hone hq r) =
      algebraMap (ZMod 2) K (y r (almssFinLast hq)) := by
  simp [almssConstraintSum, almssWidthThreeFinalKey, Fin.sum_univ_succ,
    almssWidthThreePaddedWord_aux]

omit [DecidableEq K] in
/-- An initial-row key evaluates to the image of `y[r,0]+L[r,0]x[0]`. -/
theorem almssConstraintSum_initialKey [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (r : Fin (p * ell)) :
    almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y)
        (almssWidthThreeInitialKey tag Eorig Eaux hzero hone hq L r) =
      algebraMap (ZMod 2) K
        (y r ⟨0, hq⟩ + L.matrix r ⟨0, hq⟩ * x ⟨0, hq⟩) := by
  simp [almssConstraintSum, almssWidthThreeInitialKey, Fin.sum_univ_succ,
    almssWidthThreePaddedWord_original, almssWidthThreePaddedWord_aux, map_add, map_mul]

omit [DecidableEq K] in
/-- A successor key evaluates to the image of its width-three prefix equation. -/
theorem almssConstraintSum_stepKey [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) (r : Fin (p * ell))
    (j : Fin (p * ell - 1)) :
    almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y)
        (almssWidthThreeStepKey tag Eorig Eaux hzero hone hq L r j) =
      algebraMap (ZMod 2) K
        (y r (almssFinSucc hq j) + y r (almssFinCastSucc hq j) +
          L.matrix r (almssFinSucc hq j) * x (almssFinSucc hq j)) := by
  simp [almssConstraintSum, almssWidthThreeStepKey, Fin.sum_univ_succ,
    almssWidthThreePaddedWord_original, almssWidthThreePaddedWord_aux, map_add, map_mul]
  ring

omit [DecidableEq K] in
/-- Injectivity of the extension-field embedding, in the exact zero form used by table
satisfaction. -/
theorem algebraMap_zmodTwo_eq_zero_iff [Algebra (ZMod 2) K] (a : ZMod 2) :
    algebraMap (ZMod 2) K a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply (algebraMap (ZMod 2) K).injective
    simpa using h
  · rintro rfl
    simp

/-- In characteristic two, the width-two sum vanishes exactly when its two terms agree. -/
theorem zmodTwo_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b
  decide

/-- The width-three sum form of the prefix recurrence over `F₂`. -/
theorem zmodTwo_add_add_eq_zero_iff (a b c : ZMod 2) :
    a + b + c = 0 ↔ a = b + c := by
  revert a b c
  decide

/-- **The width-three equation table is exact**.

On the concrete padded assignment, every equation-table row vanishes if and only if the explicit
prefix system `AlmssWidthThreeSat` holds. This is the equation part of `L''`; zero-padding rows are
added in the next paper step. -/
theorem almssWidthThreeEquationTable_sat_iff [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (∀ key ∈ almssWidthThreeEquationTable tag Eorig Eaux hzero hone hq L,
        almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y) key = 0) ↔
      AlmssWidthThreeSat hq L x y := by
  constructor
  · intro htable
    refine ⟨?_, ?_, ?_⟩
    · intro r
      have h := htable (almssWidthThreeFinalKey tag Eorig Eaux hzero hone hq r) (by
        simp [almssWidthThreeEquationTable])
      rw [almssConstraintSum_finalKey] at h
      exact (algebraMap_zmodTwo_eq_zero_iff _).mp h
    · intro r
      have h := htable (almssWidthThreeInitialKey tag Eorig Eaux hzero hone hq L r) (by
        simp [almssWidthThreeEquationTable])
      rw [almssConstraintSum_initialKey] at h
      exact (zmodTwo_add_eq_zero_iff _ _).mp
        ((algebraMap_zmodTwo_eq_zero_iff _).mp h)
    · intro r j
      have h := htable (almssWidthThreeStepKey tag Eorig Eaux hzero hone hq L r j) (by
        simp [almssWidthThreeEquationTable])
      rw [almssConstraintSum_stepKey] at h
      exact (zmodTwo_add_add_eq_zero_iff _ _ _).mp
        ((algebraMap_zmodTwo_eq_zero_iff _).mp h)
  · rintro ⟨hfinal, hinitial, hstep⟩ key hkey
    rcases Finset.mem_union.mp hkey with hfirst | hstepKey
    · rcases Finset.mem_union.mp hfirst with hfinalKey | hinitialKey
      · rcases Finset.mem_image.mp hfinalKey with ⟨r, _, rfl⟩
        rw [almssConstraintSum_finalKey]
        simp [hfinal r]
      · rcases Finset.mem_image.mp hinitialKey with ⟨r, _, rfl⟩
        rw [almssConstraintSum_initialKey]
        rw [algebraMap_zmodTwo_eq_zero_iff, zmodTwo_add_eq_zero_iff]
        exact hinitial r
    · rcases Finset.mem_image.mp hstepKey with ⟨rj, _, rfl⟩
      rw [almssConstraintSum_stepKey]
      rw [algebraMap_zmodTwo_eq_zero_iff, zmodTwo_add_add_eq_zero_iff]
      exact hstep rj.1 rj.2

/-- A width-one table row enforcing that one padded grid position is zero. -/
def almssWidthThreeZeroKey {H : Finset K} {m : ℕ}
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (pos : Fin (m + 1) → H) :
    AlmssConstraintTableKey H m :=
  (![almssBitInGrid hzero hone 1, almssBitInGrid hzero hone 0,
      almssBitInGrid hzero hone 0],
    ![pos, pos, pos])

omit [DecidableEq K] in
/-- A zero-padding row evaluates to the value at its named grid position. -/
theorem almssConstraintSum_zeroKey [Algebra (ZMod 2) K]
    {H : Finset K} {m : ℕ} (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (f : (Fin (m + 1) → H) → K) (pos : Fin (m + 1) → H) :
    almssConstraintSum f (almssWidthThreeZeroKey hzero hone pos) = f pos := by
  simp [almssConstraintSum, almssWidthThreeZeroKey, Fin.sum_univ_succ]

/-- The zero-padding rows for unused tail positions in each of the `p` original blocks. -/
def almssWidthThreeOriginalPaddingTable {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) :
    Finset (AlmssConstraintTableKey H m) :=
  (Finset.univ ×ˢ Finset.univ.filter
      (fun z => z ∉ Finset.univ.image Eorig)).image
    (fun bz : Fin p × (Fin m → H) => almssWidthThreeZeroKey hzero hone
      (Fin.cases (tag bz.1.castSucc) bz.2))

/-- The zero-padding rows for unused tail positions in the auxiliary block. -/
def almssWidthThreeAuxPaddingTable {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H)
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) :
    Finset (AlmssConstraintTableKey H m) :=
  (Finset.univ.filter (fun z => z ∉ Finset.univ.image Eaux)).image
    (fun z => almssWidthThreeZeroKey hzero hone
      (Fin.cases (tag (Fin.last p)) z))

/-- The full padded width-three system `L''` of Lemma 5.6. -/
def almssWidthThreeConstraintTable {p ell m : ℕ} {H : Finset K}
    (tag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (L : LinearConditions (ZMod 2) (p * ell)) :
    Finset (AlmssConstraintTableKey H m) :=
  almssWidthThreeEquationTable tag Eorig Eaux hzero hone hq L ∪
    almssWidthThreeOriginalPaddingTable tag Eorig hzero hone ∪
      almssWidthThreeAuxPaddingTable tag Eaux hzero hone

/-- The concrete padded word is zero at every unused tail position of an original block. -/
theorem almssWidthThreePaddedWord_originalPadding [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (b : Fin p) (z : Fin m → H) (hz : z ∉ Finset.univ.image Eorig) :
    almssWidthThreePaddedWord tag Eorig Eaux x y
        (Fin.cases (tag b.castSucc) z) = 0 := by
  unfold almssWidthThreePaddedWord
  have hnot : ¬ ∃ v, almssWidthThreePosition tag Eorig Eaux v =
      Fin.cases (tag b.castSucc) z := by
    rintro ⟨v, hv⟩
    cases v with
    | inl j =>
        let bc := finProdFinEquiv.symm j
        apply hz
        refine Finset.mem_image.mpr ⟨bc.2, Finset.mem_univ _, ?_⟩
        funext k
        exact congrFun hv k.succ
    | inr rj =>
        have htag : tag (Fin.last p) = tag b.castSucc := congrFun hv 0
        exact Fin.castSucc_ne_last b (tag.injective htag).symm
  rw [Function.extend_apply' _ _ _ hnot]

/-- The concrete padded word is zero at every unused tail position of the auxiliary block. -/
theorem almssWidthThreePaddedWord_auxPadding [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (z : Fin m → H) (hz : z ∉ Finset.univ.image Eaux) :
    almssWidthThreePaddedWord tag Eorig Eaux x y
        (Fin.cases (tag (Fin.last p)) z) = 0 := by
  unfold almssWidthThreePaddedWord
  have hnot : ¬ ∃ v, almssWidthThreePosition tag Eorig Eaux v =
      Fin.cases (tag (Fin.last p)) z := by
    rintro ⟨v, hv⟩
    cases v with
    | inl j =>
        let bc := finProdFinEquiv.symm j
        have htag : tag bc.1.castSucc = tag (Fin.last p) := congrFun hv 0
        exact Fin.castSucc_ne_last bc.1 (tag.injective htag)
    | inr rj =>
        apply hz
        refine Finset.mem_image.mpr ⟨rj, Finset.mem_univ _, ?_⟩
        funext k
        exact congrFun hv k.succ
  rw [Function.extend_apply' _ _ _ hnot]

/-- **The concrete padded width-three table is exact**.

On the paper's padded grid word, every row of `L''` vanishes exactly when the original
width-three prefix system holds. The forward direction retains the equation rows; the reverse
direction uses the two disjoint block embeddings to discharge every padding row. -/
theorem almssWidthThreeConstraintTable_sat_iff [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2) :
    (∀ key ∈ almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L,
        almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y) key = 0) ↔
      AlmssWidthThreeSat hq L x y := by
  constructor
  · intro htable
    rw [← almssWidthThreeEquationTable_sat_iff tag Eorig Eaux hzero hone hq L x y]
    intro key hkey
    exact htable key (by simp [almssWidthThreeConstraintTable, hkey])
  · intro hsat key hkey
    have hequation :=
      (almssWidthThreeEquationTable_sat_iff tag Eorig Eaux hzero hone hq L x y).mpr hsat
    rcases Finset.mem_union.mp hkey with hfirst | haux
    · rcases Finset.mem_union.mp hfirst with heq | horig
      · exact hequation key heq
      · unfold almssWidthThreeOriginalPaddingTable at horig
        rcases Finset.mem_image.mp horig with ⟨bz, hbz, rfl⟩
        rw [almssConstraintSum_zeroKey]
        exact almssWidthThreePaddedWord_originalPadding tag Eorig Eaux x y bz.1 bz.2
          (Finset.mem_filter.mp (Finset.mem_product.mp hbz).2).2
    · unfold almssWidthThreeAuxPaddingTable at haux
      rcases Finset.mem_image.mp haux with ⟨z, hz, rfl⟩
      rw [almssConstraintSum_zeroKey]
      exact almssWidthThreePaddedWord_auxPadding tag Eorig Eaux x y z
        (Finset.mem_filter.mp hz).2

/-- **Arbitrary-table extraction for the modified soundness of Lemma 5.6.**

If an arbitrary field-valued table is Boolean at every grid point and satisfies the concrete
width-three constraint table, its values at the designated original and auxiliary positions
decode to an explicit `F₂` assignment satisfying the width-three prefix system. No claim is made
about unused first-coordinate slices: Rule Zero only forces those values to be Boolean. -/
theorem exists_almssWidthThreeSat_of_constraintTable [Algebra (ZMod 2) K]
    {p ell m : ℕ} {H : Finset K} (tag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (f : (Fin (m + 1) → H) → K)
    (htable : ∀ key ∈ almssWidthThreeConstraintTable tag Eorig Eaux hzero hone hq L,
      almssConstraintSum f key = 0)
    (hbool : ∀ z, f z ^ 2 - f z = 0) :
    ∃ (x : Fin (p * ell) → ZMod 2)
        (y : Fin (p * ell) → Fin (p * ell) → ZMod 2),
      AlmssWidthThreeSat hq L x y ∧
        (∀ j, algebraMap (ZMod 2) K (x j) =
          f (almssWidthThreePosition tag Eorig Eaux (.inl j))) ∧
        ∀ r j, algebraMap (ZMod 2) K (y r j) =
          f (almssWidthThreePosition tag Eorig Eaux (.inr (r, j))) := by
  let x : Fin (p * ell) → ZMod 2 := fun j =>
    almssDecodeBit (f (almssWidthThreePosition tag Eorig Eaux (.inl j)))
  let y : Fin (p * ell) → Fin (p * ell) → ZMod 2 := fun r j =>
    almssDecodeBit (f (almssWidthThreePosition tag Eorig Eaux (.inr (r, j))))
  have hx : ∀ j, algebraMap (ZMod 2) K (x j) =
      f (almssWidthThreePosition tag Eorig Eaux (.inl j)) := by
    intro j
    exact algebraMap_almssDecodeBit_eq _ (hbool _)
  have hy : ∀ r j, algebraMap (ZMod 2) K (y r j) =
      f (almssWidthThreePosition tag Eorig Eaux (.inr (r, j))) := by
    intro r j
    exact algebraMap_almssDecodeBit_eq _ (hbool _)
  have hpoint : ∀ v : AlmssWidthThreeVar p ell,
      almssWidthThreePaddedWord tag Eorig Eaux x y
          (almssWidthThreePosition tag Eorig Eaux v) =
        f (almssWidthThreePosition tag Eorig Eaux v) := by
    intro v
    cases v with
    | inl j => rw [almssWidthThreePaddedWord_original, hx]
    | inr rj => rw [almssWidthThreePaddedWord_aux, hy]
  have hequations : ∀ key ∈
      almssWidthThreeEquationTable tag Eorig Eaux hzero hone hq L,
      almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y) key = 0 := by
    intro key hkey
    have hf : almssConstraintSum f key = 0 :=
      htable key (by simp [almssWidthThreeConstraintTable, hkey])
    suffices almssConstraintSum (almssWidthThreePaddedWord tag Eorig Eaux x y) key =
        almssConstraintSum f key by simpa [hf]
    rcases Finset.mem_union.mp hkey with hfirst | hstep
    · rcases Finset.mem_union.mp hfirst with hfinal | hinitial
      · rcases Finset.mem_image.mp hfinal with ⟨r, _, rfl⟩
        simp [almssConstraintSum, almssWidthThreeFinalKey, Fin.sum_univ_succ, hpoint]
      · rcases Finset.mem_image.mp hinitial with ⟨r, _, rfl⟩
        simp [almssConstraintSum, almssWidthThreeInitialKey, Fin.sum_univ_succ, hpoint]
    · rcases Finset.mem_image.mp hstep with ⟨rj, _, rfl⟩
      simp [almssConstraintSum, almssWidthThreeStepKey, Fin.sum_univ_succ, hpoint]
  refine ⟨x, y,
    (almssWidthThreeEquationTable_sat_iff tag Eorig Eaux hzero hone hq L x y).mp
      hequations,
    hx, hy⟩

end

end
end PCP.GoldreichSudan
