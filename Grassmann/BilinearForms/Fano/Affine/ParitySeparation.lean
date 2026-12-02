import Grassmann.BilinearForms.Fano.Affine.JointPlaneCrossStructure

/-!
# Separation of affine Fano parity profiles

A nonconstant function of one parity `⟨z, v⟩` is `±` the Walsh character `z ↦ (-1)^⟨v, z⟩`.
Walsh characters of distinct nonzero directions are orthogonal, so two such sign functions with
distinct directions are at normalized Hamming distance exactly `1/2`, and so are a constant sign
function and a nonconstant parity function. Hence two nonconstant stored-column parity sketches
at distance less than `1/2` have the same column direction and are equal. Applied at a Fano point
inactive for two jointly selected plane crosses, this forces their stored column directions to
coincide (`fanoAffineJointStoredColumnDirections_eq_of_inactive_close`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A nonconstant sign function on `F₂` is its value at `0` times the character
`b ↦ (-1)^b`. -/
theorem coe_nonconstantF2Profile_eq_mul_f2Sign
    (profile : F2 → Sign) (hne : profile 0 ≠ profile 1) (b : F2) :
    ((profile b : Sign) : ℝ) =
      ((profile 0 : Sign) : ℝ) * Grassmann.f2Sign b := by
  rcases f2_eq_zero_or_one b with rfl | rfl
  · simp
  · rcases (profile 0).2 with hzeroNeg | hzeroPos <;>
      rcases (profile 1).2 with honeNeg | honePos
    · exfalso
      apply hne
      apply Subtype.ext
      exact (honeNeg.trans hzeroNeg.symm).symm
    · rw [hzeroNeg, honePos, Grassmann.f2Sign_one]
      norm_num
    · rw [hzeroPos, honeNeg, Grassmann.f2Sign_one]
      norm_num
    · exfalso
      apply hne
      apply Subtype.ext
      exact (honePos.trans hzeroPos.symm).symm

/-- A nonconstant function of the parity `⟨z, v⟩` is `profile 0` times the Walsh character
`z ↦ (-1)^⟨v, z⟩`. -/
theorem coe_columnParitySketch_eq_affineWalsh {q : ℕ}
    (f : FanoRowSketch q) (v : NonzeroVector q) (profile : F2 → Sign)
    (hprofile : ∀ z, f z = profile (dotProduct z v.1))
    (hne : profile 0 ≠ profile 1) :
    (fun z ↦ ((f z : Sign) : ℝ)) =
      fun z ↦ ((profile 0 : Sign) : ℝ) *
        Grassmann.f2Sign (dotProduct v.1 z) := by
  funext z
  rw [hprofile, dotProduct_comm]
  exact coe_nonconstantF2Profile_eq_mul_f2Sign profile hne _

/-- Two nonconstant Boolean parity profiles in distinct nonzero directions
have normalized Hamming distance exactly one half. -/
theorem hammingDistance_nonconstantColumnParity_of_ne {q : ℕ}
    (f h : FanoRowSketch q) (v w : NonzeroVector q) (hvw : v ≠ w)
    (profileV profileW : F2 → Sign)
    (hf : ∀ z, f z = profileV (dotProduct z v.1))
    (hh : ∀ z, h z = profileW (dotProduct z w.1))
    (hprofileV : profileV 0 ≠ profileV 1)
    (hprofileW : profileW 0 ≠ profileW 1) :
    hammingDistance f h = (1 : ℝ) / 2 := by
  let beta : ℝ := profileV 0
  let delta : ℝ := profileW 0
  have hbetaSq : beta ^ 2 = 1 := by
    rcases (profileV 0).2 with hneg | hpos
    · simp [beta, hneg]
    · simp [beta, hpos]
  have hdeltaSq : delta ^ 2 = 1 := by
    rcases (profileW 0).2 with hneg | hpos
    · simp [delta, hneg]
    · simp [delta, hpos]
  have hrealF := coe_columnParitySketch_eq_affineWalsh
    f v profileV hf hprofileV
  have hrealH := coe_columnParitySketch_eq_affineWalsh
    h w profileW hh hprofileW
  have hdistance := realL2DistanceSq_affineWalsh_of_ne
    v w hvw 0 beta 0 delta
  rw [show (fun z : Fin q → F2 ↦
      0 + beta * Grassmann.f2Sign (dotProduct v.1 z)) =
      fun z ↦ ((f z : Sign) : ℝ) by
        funext z
        simp only [zero_add]
        exact (congrFun hrealF z).symm] at hdistance
  rw [show (fun z : Fin q → F2 ↦
      0 + delta * Grassmann.f2Sign (dotProduct w.1 z)) =
      fun z ↦ ((h z : Sign) : ℝ) by
        funext z
        simp only [zero_add]
        exact (congrFun hrealH z).symm] at hdistance
  unfold realL2DistanceSq at hdistance
  rw [avg_sq_sub_sign_eq_four_mul_hammingDistance] at hdistance
  rw [hbetaSq, hdeltaSq] at hdistance
  linarith

/-- A constant Boolean sketch and a nonconstant parity sketch have normalized
Hamming distance exactly one half. -/
theorem hammingDistance_const_nonconstantColumnParity {q : ℕ}
    (value : Sign) (h : FanoRowSketch q) (v : NonzeroVector q)
    (profile : F2 → Sign)
    (hh : ∀ z, h z = profile (dotProduct z v.1))
    (hprofile : profile 0 ≠ profile 1) :
    hammingDistance (fun _z : Fin q → F2 ↦ value) h = (1 : ℝ) / 2 := by
  let a : ℝ := value
  let beta : ℝ := profile 0
  have haSq : a ^ 2 = 1 := by
    rcases value.2 with hneg | hpos
    · simp [a, hneg]
    · simp [a, hpos]
  have hbetaSq : beta ^ 2 = 1 := by
    rcases (profile 0).2 with hneg | hpos
    · simp [beta, hneg]
    · simp [beta, hpos]
  have hrealH := coe_columnParitySketch_eq_affineWalsh
    h v profile hh hprofile
  have haverage :
      Probability.avg (fun z : Fin q → F2 ↦
        (a - beta * Grassmann.f2Sign (dotProduct v.1 z)) ^ 2) = 2 := by
    calc
      Probability.avg (fun z : Fin q → F2 ↦
          (a - beta * Grassmann.f2Sign (dotProduct v.1 z)) ^ 2) =
          Probability.avg (fun z : Fin q → F2 ↦
            a ^ 2 + beta ^ 2 - 2 * a * beta *
              Grassmann.f2Sign (dotProduct v.1 z)) := by
        apply congrArg Probability.avg
        funext z
        nlinarith [Grassmann.f2Sign_sq (dotProduct v.1 z)]
      _ = 2 := by
        rw [Probability.avg_sub, Probability.avg_add, Probability.avg_const, Probability.avg_const]
        rw [Probability.avg_mul_left]
        rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2]
        rw [haSq, hbetaSq]
        ring
  have hsignDistance := avg_sq_sub_sign_eq_four_mul_hammingDistance
    (fun _z : Fin q → F2 ↦ value) h
  rw [show (fun z : Fin q → F2 ↦
      ((((fun _z : Fin q → F2 ↦ value) z : Sign) : ℝ) -
        ((h z : Sign) : ℝ)) ^ 2) =
      fun z ↦ (a - beta *
        Grassmann.f2Sign (dotProduct v.1 z)) ^ 2 by
      funext z
      change (a - ((h z : Sign) : ℝ)) ^ 2 = _
      rw [congrFun hrealH z]] at hsignDistance
  rw [haverage] at hsignDistance
  linarith

/-- Two nonconstant stored-column parity sketches at Hamming distance less than `1/2` come from
crosses with the same column direction. -/
theorem storedColumnDirections_eq_of_nonconstantParity_distance_lt_half
    {p r q : ℕ} (G : Cross p q) (H : Cross r q)
    (f h : FanoRowSketch q)
    (hG : G.IsStoredColumnParityRowSketch f)
    (hH : H.IsStoredColumnParityRowSketch h)
    (hfNonconstant : ¬IsConstantRowSketch f)
    (hhNonconstant : ¬IsConstantRowSketch h)
    (hclose : hammingDistance f h < (1 : ℝ) / 2) :
    ∃ v : NonzeroVector q,
      G.columnDirection? = some v ∧ H.columnDirection? = some v := by
  obtain ⟨v, hvDirection, profileV, hprofileV⟩ := hG
  obtain ⟨w, hwDirection, profileW, hprofileW⟩ := hH
  have hprofileVNe : profileV 0 ≠ profileV 1 := by
    intro heq
    apply hfNonconstant
    refine ⟨profileV 0, ?_⟩
    intro z
    rw [hprofileV]
    rcases f2_eq_zero_or_one (dotProduct z v.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  have hprofileWNe : profileW 0 ≠ profileW 1 := by
    intro heq
    apply hhNonconstant
    refine ⟨profileW 0, ?_⟩
    intro z
    rw [hprofileW]
    rcases f2_eq_zero_or_one (dotProduct z w.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  by_cases hvw : v = w
  · subst w
    exact ⟨v, hvDirection, hwDirection⟩
  · have hfar := hammingDistance_nonconstantColumnParity_of_ne
      f h v w hvw profileV profileW hprofileV hprofileW
        hprofileVNe hprofileWNe
    linarith

/-- Two nonconstant stored-column parity sketches at Hamming distance less than `1/2` are equal. -/
theorem storedColumnParityRowSketch_eq_of_distance_lt_half
    {p r q : ℕ} (G : Cross p q) (H : Cross r q)
    (f h : FanoRowSketch q)
    (hG : G.IsStoredColumnParityRowSketch f)
    (hH : H.IsStoredColumnParityRowSketch h)
    (hfNonconstant : ¬IsConstantRowSketch f)
    (hhNonconstant : ¬IsConstantRowSketch h)
    (hclose : hammingDistance f h < (1 : ℝ) / 2) :
    f = h := by
  obtain ⟨u, huG, huH⟩ :=
    storedColumnDirections_eq_of_nonconstantParity_distance_lt_half
      G H f h hG hH hfNonconstant hhNonconstant hclose
  obtain ⟨v, hvDirection, profileV, hprofileV⟩ := hG
  obtain ⟨w, hwDirection, profileW, hprofileW⟩ := hH
  have hprofileVNe : profileV 0 ≠ profileV 1 := by
    intro heq
    apply hfNonconstant
    refine ⟨profileV 0, ?_⟩
    intro z
    rw [hprofileV]
    rcases f2_eq_zero_or_one (dotProduct z v.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  have hprofileWNe : profileW 0 ≠ profileW 1 := by
    intro heq
    apply hhNonconstant
    refine ⟨profileW 0, ?_⟩
    intro z
    rw [hprofileW]
    rcases f2_eq_zero_or_one (dotProduct z w.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  have hvu : v = u := Option.some.inj (hvDirection.symm.trans huG)
  subst u
  have hwv : w = v := Option.some.inj (hwDirection.symm.trans huH)
  subst w
  have hrealF := coe_columnParitySketch_eq_affineWalsh
    f v profileV hprofileV hprofileVNe
  have hrealH := coe_columnParitySketch_eq_affineWalsh
    h v profileW hprofileW hprofileWNe
  by_cases hzero : profileV 0 = profileW 0
  · funext z
    apply Subtype.ext
    calc
      ((f z : Sign) : ℝ) = ((profileV 0 : Sign) : ℝ) *
          Grassmann.f2Sign (dotProduct v.1 z) := congrFun hrealF z
      _ = ((profileW 0 : Sign) : ℝ) *
          Grassmann.f2Sign (dotProduct v.1 z) := by rw [hzero]
      _ = ((h z : Sign) : ℝ) := (congrFun hrealH z).symm
  · have hpoint : ∀ z, f z ≠ h z := by
      intro z heq
      apply hzero
      apply Subtype.ext
      let character := Grassmann.f2Sign (dotProduct v.1 z)
      have hcharacterSq : character ^ 2 = 1 := by
        exact Grassmann.f2Sign_sq (dotProduct v.1 z)
      have hcharacterNe : character ≠ 0 := by
        nlinarith
      apply mul_right_cancel₀ hcharacterNe
      calc
        ((profileV 0 : Sign) : ℝ) * character = ((f z : Sign) : ℝ) := by
          exact (congrFun hrealF z).symm
        _ = ((h z : Sign) : ℝ) := by rw [heq]
        _ = ((profileW 0 : Sign) : ℝ) * character := congrFun hrealH z
    have hdistance : hammingDistance f h = 1 := by
      unfold hammingDistance
      rw [show (fun z ↦ if f z = h z then 0 else (1 : ℝ)) =
          fun _z ↦ (1 : ℝ) by
        funext z
        rw [ite_eq_right (hpoint z)]]
      exact Probability.avg_const 1
    linarith

/-- A constant sketch is at Hamming distance at least `1/2` from a nonconstant stored-column
parity sketch. -/
theorem not_hammingDistance_lt_half_of_constant_of_nonconstantParity
    {r q : ℕ} (f h : FanoRowSketch q) (H : Cross r q)
    (hf : IsConstantRowSketch f)
    (hH : H.IsStoredColumnParityRowSketch h)
    (hhNonconstant : ¬IsConstantRowSketch h) :
    ¬ hammingDistance f h < (1 : ℝ) / 2 := by
  obtain ⟨value, hvalue⟩ := hf
  obtain ⟨v, _hvDirection, profile, hprofile⟩ := hH
  have hprofileNe : profile 0 ≠ profile 1 := by
    intro heq
    apply hhNonconstant
    refine ⟨profile 0, ?_⟩
    intro z
    rw [hprofile]
    rcases f2_eq_zero_or_one (dotProduct z v.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  have hfEq : f = fun _z : Fin q → F2 ↦ value := by
    funext z
    exact hvalue z
  rw [hfEq]
  rw [hammingDistance_const_nonconstantColumnParity
    value h v profile hprofile hprofileNe]
  exact lt_irrefl _

/-- At a Fano point `x` inactive for the jointly selected crosses of two planes `n, m` through
`x`, if both overlap sketches are nonconstant and at distance less than `1/2`, then the two
crosses have the same column direction. -/
theorem fanoAffineJointStoredColumnDirections_eq_of_inactive_close
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hnInactive :
      ¬(fanoAffineJointSelectedPlaneCross g localCross n.1).AffineRowLineActive
        (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩))
    (hmInactive :
      ¬(fanoAffineJointSelectedPlaneCross g localCross m.1).AffineRowLineActive
        (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩))
    (hnNonconstant :
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩))
    (hmNonconstant :
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩))
    (hclose : hammingDistance
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩) <
      (1 : ℝ) / 2) :
    ∃ v : NonzeroVector q,
      (fanoAffineJointSelectedPlaneCross g localCross n.1).columnDirection? = some v ∧
        (fanoAffineJointSelectedPlaneCross g localCross m.1).columnDirection? = some v := by
  have hnClassification :=
    fanoAffineJointSelectedPlaneOverlap_inactiveClassification
      g localCross n.1 ⟨x, n.2⟩ hnInactive
  have hmClassification :=
    fanoAffineJointSelectedPlaneOverlap_inactiveClassification
      g localCross m.1 ⟨x, m.2⟩ hmInactive
  rcases hnClassification with hnConstant | hnParity
  · exact False.elim (hnNonconstant hnConstant)
  rcases hmClassification with hmConstant | hmParity
  · exact False.elim (hmNonconstant hmConstant)
  exact storedColumnDirections_eq_of_nonconstantParity_distance_lt_half
    (fanoAffineJointSelectedPlaneCross g localCross n.1)
    (fanoAffineJointSelectedPlaneCross g localCross m.1)
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
    hnParity hmParity hnNonconstant hmNonconstant hclose

end
end Grassmann.BilinearForms
