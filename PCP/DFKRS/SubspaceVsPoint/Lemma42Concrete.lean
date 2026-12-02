import PCP.DFKRS.SubspaceVsPoint.Claims47To416
import PCP.DFKRS.Reader
import PCP.RazSafra.PlaneSetPlanePoint

/-!
# Concrete DFKRS subspace-versus-point constructions

This module develops the samplers and decoder estimates used in Lemma 4.2. The available concrete reconstruction results use the dimension-three Raz–Safra estimates.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Nonempty plane-set sampler in the paper dimension regime -/

omit [Fintype F] [DecidableEq F] in
/-- The coordinate affine plane spanned by axes `0` and `1` in any ambient
dimension `d ≥ 3`. -/
def coordinateRS97PlaneOfThreeLe (d : ℕ) (hd : 3 ≤ d) : RazSafra.RS97Plane F d :=
  ⟨{ base := fun _ => 0
     dir1 := fun i => if (i : ℕ) = 0 then 1 else 0
     dir2 := fun i => if (i : ℕ) = 1 then 1 else 0 }, by
    intro a b h
    have hd0 : 0 < d := by omega
    have hd1 : 1 < d := by omega
    let i0 : Fin d := ⟨0, hd0⟩
    let i1 : Fin d := ⟨1, hd1⟩
    have h0 := h i0
    have h1 := h i1
    have ha : a = 0 := by
      simpa [i0] using h0
    have hb : b = 0 := by
      simpa [i1] using h1
    exact ⟨ha, hb⟩⟩

/-- The geometric point-set form of `coordinateRS97PlaneOfThreeLe`. -/
def coordinateRS97PlaneSetOfThreeLe (d : ℕ) (hd : 3 ≤ d) :
    RazSafra.RS97PlaneSet F d :=
  let p := coordinateRS97PlaneOfThreeLe (F := F) d hd
  ⟨(p : RazSafra.AffPlane F d).points, ⟨p, rfl⟩⟩

/-- The paper's ambient-dimension regime `d ≥ 3` gives a nonempty genuine
plane-set sampler. -/
theorem rs97PlaneSet_nonempty_of_three_le (d : ℕ) (hd : 3 ≤ d) :
    Nonempty (RazSafra.RS97PlaneSet F d) :=
  ⟨coordinateRS97PlaneSetOfThreeLe (F := F) d hd⟩

/-! ### The concrete SP domain (`param = univ`)

With `param = Finset.univ`, the domain's intrinsic
`matchingFraction`/`IsPermissible` coincides with the SP point-agreement fraction
`ldfPointAgreementFraction`. So "`ρ`-permissible over `spDomain`" ⟺ "`ρ`-point-permissible
w.r.t. the assignment of `F` over the full ambient `F^d`" — exactly the paper's notion. -/

/-- The concrete SP domain: dimension `d`, lower degree `s`, upper degree `r`, parameter set
the **full** ambient `Finset.univ : Finset (Fin d → F)`. -/
def spDomain (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d s r : ℕ) (hsr : s ≤ r) :
    Domain F where
  dim := d
  lowerDeg := s
  upperDeg := r
  param := Finset.univ
  lower_le_upper := hsr
  param_nonempty := Finset.univ_nonempty

@[simp] theorem spDomain_dim (d s r : ℕ) (hsr : s ≤ r) :
    (spDomain F d s r hsr).dim = d := rfl
@[simp] theorem spDomain_upperDeg (d s r : ℕ) (hsr : s ≤ r) :
    (spDomain F d s r hsr).upperDeg = r := rfl
@[simp] theorem spDomain_lowerDeg (d s r : ℕ) (hsr : s ≤ r) :
    (spDomain F d s r hsr).lowerDeg = s := rfl
@[simp] theorem spDomain_param (d s r : ℕ) (hsr : s ≤ r) :
    (spDomain F d s r hsr).param = Finset.univ := rfl

/-- **Domain alignment.** Over the `param = univ` SP domain, the intrinsic matching
fraction of a candidate LDF `f` with the assignment `a` is exactly the probability over a
uniform ambient point that `f.eval x = a x` — i.e. the SP point-agreement fraction. -/
theorem spDomain_matchingFraction_eq_eventProb (d s r : ℕ) (hsr : s ≤ r)
    (a : (spDomain F d s r hsr).Assignment) (f : LDF F d r) :
    (spDomain F d s r hsr).matchingFraction a f =
      Probability.eventProb (fun x : Fin d → F => f.eval x = a x) := by
  classical
  rw [DHK.eventProb_eq_card_filter_div (fun x : Fin d → F => f.eval x = a x)]
  unfold Domain.matchingFraction
  simp only [spDomain_param, spDomain_dim]
  congr 1
  congr 1
  apply congrArg Finset.card
  congr 1

/-- `ρ`-permissibility over the SP domain coincides with the SP point-agreement fraction
exceeding `ρ`. The orientation `a x = f.eval x` matches `ldfPointAgreementFraction a f`. -/
theorem spDomain_isPermissible_iff (d s r : ℕ) (hsr : s ≤ r)
    (ρ : ℝ) (a : (spDomain F d s r hsr).Assignment) (f : LDF F d r) :
    (spDomain F d s r hsr).IsPermissible ρ a f ↔
      ρ ≤ ldfPointAgreementFraction a f := by
  unfold Domain.IsPermissible
  rw [spDomain_matchingFraction_eq_eventProb]
  unfold ldfPointAgreementFraction
  constructor
  · intro h
    refine h.trans (le_of_eq ?_)
    congr 1; funext x; exact propext eq_comm
  · intro h
    refine h.trans (le_of_eq ?_)
    congr 1; funext x; exact propext eq_comm

/-! ### The SP plane and its plane-LDF -/

/-- The SP plane selected at randomness `ω`: the affine span of the three shared-`U`
points. -/
def spPlane {d m : ℕ} (C : CommonFlat F d m) (ω : SubSpThree F d m) : Plane F d :=
  planeOfThree (subSpThreePt C ω 0) (subSpThreePt C ω 1) (subSpThreePt C ω 2)

/-- The canonical `SubSp(R)` choice containing a raw affine plane `P`: use the first extra
direction for the offset from the common base to `P.base`, and the next two extra directions
for the two plane directions. This is the concrete version of the paper's choice of a
containing `U(P)` in the proof of Claim 4.16. -/
def subSpRandOfPlane {d m : ℕ} (C : CommonFlat F d m) (P : Plane F d) : SubSpRand F d :=
  { extraDirs := fun
      | 0 => fun x => P.base x - C.base x
      | 1 => P.dir1
      | 2 => P.dir2 }

/-- Extra-coordinate parameters that view the raw plane chart `(s,t)` inside the canonical
containing subspace `subSpRandOfPlane C P`. -/
def planeSubSpExtraParam (s t : F) : Fin 3 → F
  | 0 => 1
  | 1 => s
  | 2 => t

/-- Full SP chart parameters that view the raw plane chart `(s,t)` inside the canonical
containing subspace `subSpRandOfPlane C P`. The fixed common-flat coordinates are set to
zero, so the first extra direction supplies the offset to `P.base`. -/
def planeSubSpParam {m : ℕ} (s t : F) : SubSpParam F m :=
  ((0 : Fin m → F), planeSubSpExtraParam s t)

/-- Read an SP chart point from one combined parameter vector in `F^(m+3)`. -/
def subSpPointAtParam {d m : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d)
    (u : Fin (m + 3) → F) : Fin d → F :=
  subSpPoint C V ((Fin.appendEquiv m 3).symm u).1
    ((Fin.appendEquiv m 3).symm u).2

omit [Fintype F] [DecidableEq F] in
/-- Combined-parameter evaluation agrees with the split-parameter SP chart. -/
theorem subSpPointAtParam_append {d m : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d)
    (s : Fin m → F) (t : Fin 3 → F) :
    subSpPointAtParam C V (Fin.append s t) = subSpPoint C V s t := by
  unfold subSpPointAtParam
  simp

omit [Fintype F] [DecidableEq F] in
/-- The canonical containing-subspace chart evaluates exactly to the raw plane chart. -/
theorem subSpPoint_subSpRandOfPlane_planeSubSpExtraParam {d m : ℕ}
    (C : CommonFlat F d m) (P : Plane F d) (s t : F) :
    subSpPoint C (subSpRandOfPlane C P) (0 : Fin m → F) (planeSubSpExtraParam s t) =
      P.embed s t := by
  funext x
  simp [subSpPoint, subSpRandOfPlane, planeSubSpExtraParam, Plane.embed, Fin.sum_univ_three]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Parameter-pair form of `subSpPoint_subSpRandOfPlane_planeSubSpExtraParam`. -/
theorem subSpPoint_subSpRandOfPlane_planeSubSpParam {d m : ℕ}
    (C : CommonFlat F d m) (P : Plane F d) (s t : F) :
    subSpPoint C (subSpRandOfPlane C P) (planeSubSpParam (m := m) s t).1
        (planeSubSpParam (m := m) s t).2 =
      P.embed s t := by
  exact subSpPoint_subSpRandOfPlane_planeSubSpExtraParam C P s t

/-- The usual two-coordinate raw plane parameter `(s,t)`. -/
def planeCoordParam (s t : F) : Fin 2 → F :=
  fun i => if i = 0 then s else t

omit [Field F] [Fintype F] [DecidableEq F] in
/-- `planeCoordParam` is extensionally the same as an arbitrary two-coordinate point
with the same coordinate values. -/
theorem planeCoordParam_eta (u : Fin 2 → F) :
    planeCoordParam (u 0) (u 1) = u := by
  funext i
  fin_cases i <;> simp [planeCoordParam]

/-- Polynomial substitution from raw plane coordinates `(s,t)` into the canonical SP
coordinates `(0,…,0,1,s,t)`. -/
def planeSubSpParamPolyMap {m : ℕ} : Fin (m + 3) → MvPolynomial (Fin 2) F :=
  Fin.addCases (fun _ : Fin m => 0)
    (fun
      | 0 => MvPolynomial.C 1
      | 1 => MvPolynomial.X 0
      | 2 => MvPolynomial.X 1)

omit [Fintype F] [DecidableEq F] in
/-- Each coordinate of the raw-plane-to-SP parameter substitution is affine-linear. -/
theorem planeSubSpParamPolyMap_totalDegree_le {m : ℕ} (i : Fin (m + 3)) :
    (planeSubSpParamPolyMap (F := F) (m := m) i).totalDegree ≤ 1 := by
  unfold planeSubSpParamPolyMap
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · rw [Fin.addCases_right]
    fin_cases j <;> simp [MvPolynomial.totalDegree_X]

omit [Fintype F] [DecidableEq F] in
/-- Evaluating the raw-plane-to-SP parameter substitution gives `(0,…,0,1,s,t)`. -/
theorem planeSubSpParamPolyMap_eval {m : ℕ} (s t : F) :
    (fun i : Fin (m + 3) =>
      MvPolynomial.eval (planeCoordParam s t) (planeSubSpParamPolyMap (F := F) (m := m) i)) =
        Fin.append (planeSubSpParam (m := m) s t).1 (planeSubSpParam (m := m) s t).2 := by
  funext i
  unfold planeSubSpParamPolyMap planeSubSpParam planeSubSpExtraParam planeCoordParam
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, Fin.append_left]
    simp
  · rw [Fin.addCases_right, Fin.append_right]
    fin_cases j <;> simp

omit [Fintype F] [DecidableEq F] in
/-- Coordinate-free form of `planeSubSpParamPolyMap_eval`. -/
theorem planeSubSpParamPolyMap_eval_eta {m : ℕ} (u : Fin 2 → F) :
    (fun i : Fin (m + 3) =>
      MvPolynomial.eval u (planeSubSpParamPolyMap (F := F) (m := m) i)) =
        Fin.append (planeSubSpParam (m := m) (u 0) (u 1)).1
          (planeSubSpParam (m := m) (u 0) (u 1)).2 := by
  rw [← planeCoordParam_eta u]
  exact planeSubSpParamPolyMap_eval (m := m) (u 0) (u 1)

/-- A raw plane together with a containing SP subspace and a degree-`≤ 1`
two-parameter chart into that subspace. This is the data needed in §4.2 to
interpret `g^U|_P` as a plane LDF. -/
structure PlaneSubspaceChart {d m : ℕ} (C : CommonFlat F d m) (P : Plane F d) where
  /-- The chosen containing SP subspace. -/
  V : SubSpRand F d
  /-- Affine substitution from raw plane coordinates to the chosen SP chart coordinates. -/
  paramPolyMap : Fin (m + 3) → MvPolynomial (Fin 2) F
  /-- The substitution is affine-linear coordinatewise. -/
  param_totalDegree_le : ∀ i, (paramPolyMap i).totalDegree ≤ 1
  /-- The chosen SP chart represents the raw plane pointwise. -/
  point_eval :
    ∀ u : Fin 2 → F,
      subSpPointAtParam C V (fun i => MvPolynomial.eval u (paramPolyMap i)) =
        P.embed (u 0) (u 1)

/-- Evaluate the chart's affine substitution at a raw plane parameter. -/
def PlaneSubspaceChart.paramAt {d m : ℕ} {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) (u : Fin 2 → F) : Fin (m + 3) → F :=
  fun i => MvPolynomial.eval u (chart.paramPolyMap i)

omit [Fintype F] [DecidableEq F] in
/-- The chosen SP chart represents the raw plane pointwise. -/
theorem PlaneSubspaceChart.subSpPointAtParam_paramAt {d m : ℕ}
    {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) (u : Fin 2 → F) :
    subSpPointAtParam C chart.V (chart.paramAt u) = P.embed (u 0) (u 1) :=
  chart.point_eval u

/-- The active parameter corresponding to the base point of the raw plane. -/
def PlaneSubspaceChart.baseParam {d m : ℕ} {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) : Fin (m + 3) → F :=
  chart.paramAt (fun _ : Fin 2 => 0)

omit [Fintype F] [DecidableEq F] in
/-- The chart base parameter evaluates to the base point of the raw plane. -/
theorem PlaneSubspaceChart.subSpPointAtParam_baseParam {d m : ℕ}
    {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) :
    subSpPointAtParam C chart.V chart.baseParam = P.base := by
  have h := chart.subSpPointAtParam_paramAt (fun _ : Fin 2 => 0)
  rw [Plane.embed_zero] at h
  exact h

/-- The canonical containing-subspace chart for a raw plane. -/
def canonicalPlaneSubspaceChart {d m : ℕ} (C : CommonFlat F d m) (P : Plane F d) :
    PlaneSubspaceChart C P where
  V := subSpRandOfPlane C P
  paramPolyMap := planeSubSpParamPolyMap (F := F) (m := m)
  param_totalDegree_le := planeSubSpParamPolyMap_totalDegree_le (F := F)
  point_eval := by
    intro u
    rw [planeSubSpParamPolyMap_eval_eta]
    rw [subSpPointAtParam_append]
    exact subSpPoint_subSpRandOfPlane_planeSubSpParam C P (u 0) (u 1)

/-- Restrict an active `(m+3)`-variable SP chart LDF to the canonical raw plane chart
`(s,t) ↦ (0,…,0,1,s,t)`. -/
def planeRestrictChartLDF {m r : ℕ} (g : LDF F (m + 3) r) : LDF F 2 r :=
  (g.comp (planeSubSpParamPolyMap (F := F) (m := m))
    (planeSubSpParamPolyMap_totalDegree_le (F := F))).ofLE
      (by rw [Nat.mul_one])

omit [Fintype F] [DecidableEq F] in
/-- Evaluation law for `planeRestrictChartLDF`. -/
theorem planeRestrictChartLDF_eval {m r : ℕ} (g : LDF F (m + 3) r) (s t : F) :
    (planeRestrictChartLDF (m := m) g).eval (planeCoordParam s t) =
      g.eval (Fin.append (planeSubSpParam (m := m) s t).1
        (planeSubSpParam (m := m) s t).2) := by
  unfold planeRestrictChartLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  rw [planeSubSpParamPolyMap_eval]

/-- The raw plane prover induced by an active SP chart prover: for each raw plane `P`,
choose the canonical containing subspace `subSpRandOfPlane C P` and restrict that chart
to the raw plane coordinates. -/
def planeProverOfSubspaceCharts {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) : PlaneProver F d r :=
  fun P => planeRestrictChartLDF (m := m) (G (subSpRandOfPlane C P))

omit [Fintype F] [DecidableEq F] in
/-- Evaluation law for the plane prover induced from active SP charts. -/
theorem planeProverOfSubspaceCharts_eval {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (P : Plane F d) (s t : F) :
    (planeProverOfSubspaceCharts C G P).eval (planeCoordParam s t) =
      (G (subSpRandOfPlane C P)).eval
        (Fin.append (planeSubSpParam (m := m) s t).1
          (planeSubSpParam (m := m) s t).2) := by
  exact planeRestrictChartLDF_eval (G (subSpRandOfPlane C P)) s t

/-- Restrict an active chart LDF along an arbitrary raw-plane-in-subspace chart. -/
def planeSubspaceChartRestrictLDF {d m r : ℕ} {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) (g : LDF F (m + 3) r) : LDF F 2 r :=
  (g.comp chart.paramPolyMap chart.param_totalDegree_le).ofLE
    (by rw [Nat.mul_one])

omit [Fintype F] [DecidableEq F] in
/-- Evaluation law for restriction along an arbitrary raw-plane-in-subspace chart. -/
theorem planeSubspaceChartRestrictLDF_eval {d m r : ℕ}
    {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) (g : LDF F (m + 3) r) (u : Fin 2 → F) :
    (planeSubspaceChartRestrictLDF chart g).eval u =
      g.eval (chart.paramAt u) := by
  unfold planeSubspaceChartRestrictLDF
  unfold PlaneSubspaceChart.paramAt
  rw [LDF.ofLE_eval, LDF.comp_eval]

omit [Fintype F] [DecidableEq F] in
/-- Base-point evaluation law for restriction along a raw-plane-in-subspace chart. -/
theorem planeSubspaceChartRestrictLDF_eval_zero {d m r : ℕ}
    {C : CommonFlat F d m} {P : Plane F d}
    (chart : PlaneSubspaceChart C P) (g : LDF F (m + 3) r) :
    (planeSubspaceChartRestrictLDF chart g).eval (fun _ : Fin 2 => 0) =
      g.eval chart.baseParam := by
  exact planeSubspaceChartRestrictLDF_eval chart g (fun _ : Fin 2 => 0)

/-- The plane prover induced by a choice of containing chart for every raw plane. -/
def planeProverOfSubspaceChartChoice {d m r : ℕ} (C : CommonFlat F d m)
    (choice : ∀ P : Plane F d, PlaneSubspaceChart C P)
    (G : SubSpRand F d → LDF F (m + 3) r) : PlaneProver F d r :=
  fun P => planeSubspaceChartRestrictLDF (choice P) (G (choice P).V)

omit [Fintype F] [DecidableEq F] in
/-- Evaluation law for the plane prover induced by a containing-chart choice function. -/
theorem planeProverOfSubspaceChartChoice_eval {d m r : ℕ} (C : CommonFlat F d m)
    (choice : ∀ P : Plane F d, PlaneSubspaceChart C P)
    (G : SubSpRand F d → LDF F (m + 3) r) (P : Plane F d) (u : Fin 2 → F) :
    (planeProverOfSubspaceChartChoice C choice G P).eval u =
      (G (choice P).V).eval ((choice P).paramAt u) := by
  exact planeSubspaceChartRestrictLDF_eval (choice P) (G (choice P).V) u

omit [Fintype F] [DecidableEq F] in
/-- Base-point evaluation law for the plane prover induced by a containing-chart choice. -/
theorem planeProverOfSubspaceChartChoice_eval_zero {d m r : ℕ} (C : CommonFlat F d m)
    (choice : ∀ P : Plane F d, PlaneSubspaceChart C P)
    (G : SubSpRand F d → LDF F (m + 3) r) (P : Plane F d) :
    (planeProverOfSubspaceChartChoice C choice G P).eval (fun _ : Fin 2 => 0) =
      (G (choice P).V).eval ((choice P).baseParam) := by
  exact planeProverOfSubspaceChartChoice_eval C choice G P (fun _ : Fin 2 => 0)

omit [Fintype F] [DecidableEq F] in
/-- The canonical choice-function prover is extensionally the canonical prover already
defined by `planeProverOfSubspaceCharts`. -/
theorem planeProverOfSubspaceChartChoice_canonical {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) :
    planeProverOfSubspaceChartChoice C (canonicalPlaneSubspaceChart C) G =
      planeProverOfSubspaceCharts C G := by
  funext P
  rfl

/-- The reader's restriction-claim at randomness `ω`: the plane-LDF `g^P = prv (P ω)`
evaluated as a function on `F^2`-parameters. The local test compares this with the
assignment `a` at the SP point. -/
def spPlaneLDF {d m r : ℕ} (C : CommonFlat F d m) (prv : PlaneProver F d r)
    (ω : SubSpThree F d m) : LDF F 2 r := prv (spPlane C ω)

/-! ### The concrete error events

We phrase the "no permissible LDF restricts to `g^P` on `P₀`" condition via the
*plane-restriction matching* of a global LDF `f` with the prover's plane-LDF `prv P₀`: `f`
restricts to `prv P₀` on `P₀` iff `f.eval (P₀.embed s t) = (prv P₀).eval (s, t)` for all
`(s, t)`. This is the LDF-restriction equality `f|_{P₀} = g^{P₀}` of §4.2. -/

/-- `f` restricts to the prover's plane-LDF on `P₀`: `f|_{P₀} = g^{P₀}` (§4.2). -/
def restrictsToPlaneLDF {d r : ℕ} (f : LDF F d r) (prv : PlaneProver F d r)
    (P₀ : Plane F d) : Prop :=
  ∀ s t : F,
    f.eval (P₀.embed s t) = (prv P₀).eval (fun i : Fin 2 => if i = 0 then s else t)

omit [Fintype F] [DecidableEq F] in
/-- The DFKRS plane-restriction predicate is the same pointwise restriction relation as
Raz--Safra's faithful `restrictsToPlane`, after translating the plane chart. -/
theorem restrictsToPlaneLDF_iff_restrictsToPlane {d r : ℕ}
    (f : LDF F d r) (prv : PlaneProver F d r) (P₀ : Plane F d) :
    restrictsToPlaneLDF f prv P₀ ↔
      RazSafra.restrictsToPlane f.poly (planeEquivAffPlane F d P₀) (prv P₀).poly := by
  constructor
  · intro h st
    have hparam : (fun i : Fin 2 => if i = 0 then st 0 else st 1) = st :=
      fin2_eta st
    have heta : ![st 0, st 1] = st := by
      rw [← ite_eq_cons, hparam]
    have hpoint := embed_eq_pointAt P₀ (st 0) (st 1)
    calc
      MvPolynomial.eval ((planeEquivAffPlane F d P₀).pointAt st) f.poly
          = MvPolynomial.eval ((planeEquivAffPlane F d P₀).pointAt ![st 0, st 1])
              f.poly := by rw [heta]
      _ = MvPolynomial.eval (P₀.embed (st 0) (st 1)) f.poly := by rw [← hpoint]
      _ = (prv P₀).eval (fun i : Fin 2 => if i = 0 then st 0 else st 1) :=
        h (st 0) (st 1)
      _ = MvPolynomial.eval st (prv P₀).poly := by rw [hparam]; rfl
  · intro h s t
    have hparam : (fun i : Fin 2 => if i = 0 then s else t) = ![s, t] :=
      ite_eq_cons
    have hpoint := embed_eq_pointAt P₀ s t
    calc
      f.eval (P₀.embed s t)
          = MvPolynomial.eval ((planeEquivAffPlane F d P₀).pointAt ![s, t]) f.poly := by
            rw [← hpoint]
            rfl
      _ = MvPolynomial.eval ![s, t] (prv P₀).poly := h ![s, t]
      _ = (prv P₀).eval (fun i : Fin 2 => if i = 0 then s else t) := by
        rw [hparam]
        rfl

/-- Chart-level form for the Raz--Safra plane-set sampler. -/
theorem restrictsToPlaneLDF_chart_iff_rs97PlaneSet_restrictsTo {d r : ℕ}
    (f : LDF F d r) (prv : PlaneProver F d r) (P : RazSafra.RS97PlaneSet F d) :
    restrictsToPlaneLDF f prv ((planeEquivAffPlane F d).symm (P.chart : RazSafra.AffPlane F d)) ↔
      P.restrictsTo (proverPlaneSetTable prv) (ldfEquivEncoding F d r f) := by
  rw [restrictsToPlaneLDF_iff_restrictsToPlane]
  unfold RazSafra.RS97PlaneSet.restrictsTo proverPlaneSetTable ldfEquivEncoding
  simp [Equiv.apply_symm_apply]

/-- **`spErr1plane`** (Claim 4.16, `Err₁`): the prover's plane-LDF agrees with `a` at the
base point `P₀.base`, yet no `ρ`-point-permissible global LDF restricts to `prv P₀` on `P₀`. -/
def spErr1plane (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ)
    (P₀ : Plane F d) : Prop :=
  (prv P₀).eval (fun _ : Fin 2 => 0) = a P₀.base ∧
    ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToPlaneLDF f prv P₀

instance (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) :
    DecidablePred (spErr1plane d r a prv ρ) := fun _ => Classical.dec _

/-- **Random-point `Err₁` on a raw charted plane.** This is the literal Claim 4.12
plane-point event: the prover's plane-LDF agrees with `a` at a sampled point of `P₀`, but
no `ρ`-point-permissible global LDF restricts to the prover's plane-LDF on `P₀`.

The base-point event `spErr1plane` is the specialization at chart parameter `0`; the
paper's Claim 4.12 sampler is over this random-point version. -/
def spErr1planeAt (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ)
    (P₀ : Plane F d) (st : Fin 2 → F) : Prop :=
  (prv P₀).eval st = a (P₀.embed (st 0) (st 1)) ∧
    ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToPlaneLDF f prv P₀

instance (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) :
    DecidablePred (fun sample : Plane F d × (Fin 2 → F) =>
      spErr1planeAt d r a prv ρ sample.1 sample.2) := fun _ => Classical.dec _

omit [DecidableEq F] in
/-- The concrete base-point `Err₁` is the chart-parameter-zero specialization of the
paper's random-point `Err₁`. -/
theorem spErr1plane_iff_spErr1planeAt_zero {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) (P₀ : Plane F d) :
    spErr1plane d r a prv ρ P₀ ↔
      spErr1planeAt d r a prv ρ P₀ (0 : Fin 2 → F) := by
  have hzero : (fun _ : Fin 2 => (0 : F)) = (0 : Fin 2 → F) := by
    funext i
    rfl
  constructor
  · intro h
    rcases h with ⟨hacc, hno⟩
    refine ⟨?_, hno⟩
    rw [hzero] at hacc
    simpa [spErr1planeAt, Plane.embed_zero] using hacc
  · intro h
    rcases h with ⟨hacc, hno⟩
    refine ⟨?_, hno⟩
    rw [hzero]
    simpa [spErr1planeAt, Plane.embed_zero] using hacc

/-- The Raz--Safra plane-set form of the DFKRS Claim 4.12 `Err₁` event. -/
def rs97SpErr1PlanePoint (d r : ℕ) (a : (Fin d → F) → F)
    (prv : PlaneProver F d r) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  RazSafra.rs97PlaneSetPlanePointAccepts a (proverPlaneSetTable prv) sample ∧
    ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
      sample.1.restrictsTo (proverPlaneSetTable prv) (ldfEquivEncoding F d r f)

instance (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) :
    DecidablePred (rs97SpErr1PlanePoint d r a prv ρ) := fun _ => Classical.dec _

/-- Chart-by-chart equivalence between the genuine Raz--Safra Claim 4.12 `Err₁` event
and the raw DFKRS random-point event. This preserves the negative permissibility
conjunct; it is not the weaker plane-point acceptance comparison. -/
theorem rs97SpErr1PlanePoint_iff_spErr1planeAt {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    rs97SpErr1PlanePoint d r a prv ρ sample ↔
      spErr1planeAt d r a prv ρ
        ((planeEquivAffPlane F d).symm (sample.1.chart : RazSafra.AffPlane F d))
        sample.2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have haccept :=
        (rs97PlaneSetPlanePointAccepts_proverPlaneSetTable_iff a prv sample).1 h.1
      unfold planeAgreement at haccept
      rwa [fin2_eta sample.2] at haccept
    · intro hbad
      rcases hbad with ⟨f, hfρ, hfrest⟩
      exact h.2 ⟨f, hfρ,
        (restrictsToPlaneLDF_chart_iff_rs97PlaneSet_restrictsTo f prv sample.1).1 hfrest⟩
  · intro h
    refine ⟨?_, ?_⟩
    · exact (rs97PlaneSetPlanePointAccepts_proverPlaneSetTable_iff a prv sample).2 (by
        unfold planeAgreement
        rw [fin2_eta sample.2]
        exact h.1)
    · intro hbad
      rcases hbad with ⟨f, hfρ, hfrest⟩
      exact h.2 ⟨f, hfρ,
        (restrictsToPlaneLDF_chart_iff_rs97PlaneSet_restrictsTo f prv sample.1).2 hfrest⟩

/-- Probability-level form of `rs97SpErr1PlanePoint_iff_spErr1planeAt`, over the
genuine Raz--Safra plane-point sampler. -/
theorem rs97SpErr1PlanePoint_eventProb_eq_spErr1planeAt {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) :
    Probability.eventProb (rs97SpErr1PlanePoint d r a prv ρ) =
      Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          spErr1planeAt d r a prv ρ
            ((planeEquivAffPlane F d).symm (sample.1.chart : RazSafra.AffPlane F d))
            sample.2) := by
  classical
  refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact rs97SpErr1PlanePoint_iff_spErr1planeAt a prv ρ sample

/-- The genuine Claim 4.12 `Err₁` event is a subevent of Raz--Safra plane-point
acceptance. The discarded conjunct is precisely the "no permissible restriction"
condition. -/
theorem rs97SpErr1PlanePoint_eventProb_le_acceptProb {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) :
    Probability.eventProb (rs97SpErr1PlanePoint d r a prv ρ) ≤
      RazSafra.rs97PlaneSetPlanePointAcceptProb a (proverPlaneSetTable prv) := by
  unfold rs97SpErr1PlanePoint RazSafra.rs97PlaneSetPlanePointAcceptProb
  exact Probability.eventProb_mono (fun sample hsample => hsample.1)

/-! ### Raw-plane chart re-centering

The genuine Raz--Safra Claim 4.12 sampler is a plane-point sampler. The concrete SP
`Err₁` below is phrased at the raw plane's base point. For an arbitrary raw prover
`Plane F d → LDF F 2 r`, these are not equivalent: the prover may depend on the chosen
chart origin of the same geometric plane. Comparing them therefore needs a chart-invariance
theorem for the raw prover, plus the finite reindexing that turns a random chart point into
the base point of the re-centered raw plane. -/

/-- Re-center a raw parameterized plane at chart parameter `st`, keeping the same two
direction vectors. Its new base is the old point `P.embed (st 0) (st 1)`. -/
def Plane.recenter {d : ℕ} (P : Plane F d) (st : Fin 2 → F) : Plane F d :=
  { base := P.embed (st 0) (st 1)
    dir1 := P.dir1
    dir2 := P.dir2 }

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.recenter_base {d : ℕ} (P : Plane F d) (st : Fin 2 → F) :
    (P.recenter st).base = P.embed (st 0) (st 1) := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.recenter_dir1 {d : ℕ} (P : Plane F d) (st : Fin 2 → F) :
    (P.recenter st).dir1 = P.dir1 := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.recenter_dir2 {d : ℕ} (P : Plane F d) (st : Fin 2 → F) :
    (P.recenter st).dir2 = P.dir2 := rfl

omit [Fintype F] [DecidableEq F] in
theorem Plane.recenter_embed {d : ℕ} (P : Plane F d) (st uv : Fin 2 → F) :
    (P.recenter st).embed (uv 0) (uv 1) =
      P.embed (st 0 + uv 0) (st 1 + uv 1) := by
  funext j
  simp [Plane.recenter, Plane.embed]
  ring

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.recenter_zero {d : ℕ} (P : Plane F d) :
    P.recenter (0 : Fin 2 → F) = P := by
  ext j <;> simp [Plane.recenter, Plane.embed]

omit [Fintype F] [DecidableEq F] in
theorem Plane.recenter_recenter {d : ℕ} (P : Plane F d) (st uv : Fin 2 → F) :
    (P.recenter st).recenter uv = P.recenter (fun i => st i + uv i) := by
  ext j <;> simp [Plane.recenter, Plane.embed]
  ring

/-- A raw plane prover is chart-invariant if re-centering the same parameterized plane at
`st` just translates the input chart of the already assigned bivariate polynomial. This is
the hypothesis needed to compare the plane-point `Err₁` event with the base-point
`Err₁` event; it is false for arbitrary functions `Plane F d → LDF F 2 r`. -/
def PlaneProverChartInvariant {d r : ℕ} (prv : PlaneProver F d r) : Prop :=
  ∀ (P : Plane F d) (st uv : Fin 2 → F),
    (prv (P.recenter st)).eval uv = (prv P).eval (fun i => st i + uv i)

omit [Fintype F] [DecidableEq F] in
theorem PlaneProverChartInvariant.eval_zero {d r : ℕ}
    {prv : PlaneProver F d r} (hinv : PlaneProverChartInvariant prv)
    (P : Plane F d) (st : Fin 2 → F) :
    (prv (P.recenter st)).eval (0 : Fin 2 → F) = (prv P).eval st := by
  have h := hinv P st (0 : Fin 2 → F)
  have hcoord : (fun i : Fin 2 => st i + (0 : Fin 2 → F) i) = st := by
    funext i
    simp
  rwa [hcoord] at h

omit [Fintype F] [DecidableEq F] in
/-- Plane restriction is invariant under re-centering when the prover is chart-invariant.
The forward direction uses the inverse chart translation `(s, t) ↦ (s - st₀, t - st₁)`;
the reverse direction uses the direct translation. -/
theorem restrictsToPlaneLDF_recenter_iff_of_chartInvariant {d r : ℕ}
    {f : LDF F d r} {prv : PlaneProver F d r} (hinv : PlaneProverChartInvariant prv)
    (P : Plane F d) (st : Fin 2 → F) :
    restrictsToPlaneLDF f prv (P.recenter st) ↔ restrictsToPlaneLDF f prv P := by
  constructor
  · intro h s t
    let uv : Fin 2 → F := fun i => if i = 0 then s - st 0 else t - st 1
    have huv_eta : (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) = uv :=
      fin2_eta uv
    have hembed :
        (P.recenter st).embed (uv 0) (uv 1) = P.embed s t := by
      rw [Plane.recenter_embed]
      congr 1
      · simp [uv]
      · simp [uv]
    have hcoord :
        (fun i : Fin 2 => st i + uv i) =
          (fun i : Fin 2 => if i = 0 then s else t) := by
      funext i
      fin_cases i <;> simp [uv]
    calc
      f.eval (P.embed s t)
          = f.eval ((P.recenter st).embed (uv 0) (uv 1)) := by rw [hembed]
      _ = (prv (P.recenter st)).eval (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) :=
          h (uv 0) (uv 1)
      _ = (prv (P.recenter st)).eval uv := by rw [huv_eta]
      _ = (prv P).eval (fun i : Fin 2 => st i + uv i) := hinv P st uv
      _ = (prv P).eval (fun i : Fin 2 => if i = 0 then s else t) := by rw [hcoord]
  · intro h s t
    let uv : Fin 2 → F := fun i => if i = 0 then s else t
    have huv_eta : (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) = uv :=
      fin2_eta uv
    have hembed :
        (P.recenter st).embed s t = P.embed (st 0 + s) (st 1 + t) := by
      have hrec := Plane.recenter_embed P st uv
      simp [uv] at hrec
      exact hrec
    have hcoord :
        (fun i : Fin 2 => if i = 0 then st 0 + s else st 1 + t) =
          (fun i : Fin 2 => st i + uv i) := by
      funext i
      fin_cases i <;> simp [uv]
    calc
      f.eval ((P.recenter st).embed s t)
          = f.eval (P.embed (st 0 + s) (st 1 + t)) := by rw [hembed]
      _ = (prv P).eval (fun i : Fin 2 => if i = 0 then st 0 + s else st 1 + t) :=
          h (st 0 + s) (st 1 + t)
      _ = (prv P).eval (fun i : Fin 2 => st i + uv i) := by rw [hcoord]
      _ = (prv (P.recenter st)).eval uv := by rw [← hinv P st uv]
      _ = (prv (P.recenter st)).eval (fun i : Fin 2 => if i = 0 then s else t) := by
          simp [uv]

omit [DecidableEq F] in
/-- Under chart-invariance, the raw plane-point `Err₁` event at `(P, st)` is exactly the
base-point `Err₁` event for the re-centered plane. This keeps the no-permissible
restriction conjunct, using `restrictsToPlaneLDF_recenter_iff_of_chartInvariant`. -/
theorem spErr1planeAt_iff_spErr1plane_recenter_of_chartInvariant {d r : ℕ}
    (a : (Fin d → F) → F) {prv : PlaneProver F d r}
    (hinv : PlaneProverChartInvariant prv) (ρ : ℝ)
    (P : Plane F d) (st : Fin 2 → F) :
    spErr1planeAt d r a prv ρ P st ↔ spErr1plane d r a prv ρ (P.recenter st) := by
  constructor
  · intro h
    rcases h with ⟨hacc, hno⟩
    refine ⟨?_, ?_⟩
    · have hzero : (fun _ : Fin 2 => (0 : F)) = (0 : Fin 2 → F) := by
        funext i
        rfl
      rw [hzero, PlaneProverChartInvariant.eval_zero hinv P st, Plane.recenter_base]
      exact hacc
    · intro hbad
      rcases hbad with ⟨f, hfρ, hfrest⟩
      exact hno ⟨f, hfρ,
        (restrictsToPlaneLDF_recenter_iff_of_chartInvariant (f := f) hinv P st).1 hfrest⟩
  · intro h
    rcases h with ⟨hacc, hno⟩
    refine ⟨?_, ?_⟩
    · have hzero : (fun _ : Fin 2 => (0 : F)) = (0 : Fin 2 → F) := by
        funext i
        rfl
      rw [hzero, PlaneProverChartInvariant.eval_zero hinv P st, Plane.recenter_base] at hacc
      exact hacc
    · intro hbad
      rcases hbad with ⟨f, hfρ, hfrest⟩
      exact hno ⟨f, hfρ,
        (restrictsToPlaneLDF_recenter_iff_of_chartInvariant (f := f) hinv P st).2 hfrest⟩

/-- The finite sample-space equivalence that changes variables from a plane with a
sampled chart point to the same raw chart re-centered at that sampled point. -/
def planeRecenterSampleEquiv (d : ℕ) :
    (Plane F d × (Fin 2 → F)) ≃ (Plane F d × (Fin 2 → F)) where
  toFun sample := (sample.1.recenter sample.2, sample.2)
  invFun sample := (sample.1.recenter (fun i => -sample.2 i), sample.2)
  left_inv := by
    intro sample
    rcases sample with ⟨P, st⟩
    simp only
    have hzero : (fun i : Fin 2 => st i + -st i) = (0 : Fin 2 → F) := by
      funext i
      simp
    rw [Plane.recenter_recenter, hzero, Plane.recenter_zero]
  right_inv := by
    intro sample
    rcases sample with ⟨P, st⟩
    simp only
    have hzero : (fun i : Fin 2 => -st i + st i) = (0 : Fin 2 → F) := by
      funext i
      simp
    rw [Plane.recenter_recenter, hzero, Plane.recenter_zero]

omit [DecidableEq F] in
/-- Re-centering at a uniformly sampled chart point preserves the uniform raw-plane
marginal: any event depending only on the re-centered plane has the same probability as
that event on a uniformly sampled raw plane. -/
theorem planeRecenter_eventProb_eq {d : ℕ} (E : Plane F d → Prop) :
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) => E (sample.1.recenter sample.2)) =
      Probability.eventProb E := by
  classical
  rw [show (fun sample : Plane F d × (Fin 2 → F) => E (sample.1.recenter sample.2)) =
        (fun sample => (fun recentered : Plane F d × (Fin 2 → F) => E recentered.1)
          (planeRecenterSampleEquiv (F := F) d sample)) from rfl,
      DHK.eventProb_comp_equiv (planeRecenterSampleEquiv (F := F) d)
        (fun recentered : Plane F d × (Fin 2 → F) => E recentered.1)]
  exact DHK.eventProb_fst E

omit [DecidableEq F] in
/-- Probability-level base-point versus random-point comparison for raw planes. If the raw
prover is chart-invariant, then the Claim 4.12 plane-point `Err₁` mass equals the concrete
base-point `Err₁` mass. -/
theorem spErr1planeAt_eventProb_eq_spErr1plane_of_chartInvariant {d r : ℕ}
    (a : (Fin d → F) → F) {prv : PlaneProver F d r}
    (hinv : PlaneProverChartInvariant prv) (ρ : ℝ) :
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
      spErr1planeAt d r a prv ρ sample.1 sample.2) =
        Probability.eventProb (fun P : Plane F d => spErr1plane d r a prv ρ P) := by
  classical
  rw [show Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
        spErr1planeAt d r a prv ρ sample.1 sample.2) =
      Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
        spErr1plane d r a prv ρ (sample.1.recenter sample.2)) from by
        refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
        intro sample
        exact spErr1planeAt_iff_spErr1plane_recenter_of_chartInvariant a hinv ρ
          sample.1 sample.2]
  exact planeRecenter_eventProb_eq (F := F)
    (fun P : Plane F d => spErr1plane d r a prv ρ P)

/-- Direct comparison of the genuine Raz--Safra plane-point `Err₁` event to the concrete
base-point `Err₁` event on the sampled genuine plane's raw chart after re-centering at the
sampled point. This is the exact chart-invariance step before any comparison between the
geometric-plane sampler and the all-raw-plane sampler. -/
theorem rs97SpErr1PlanePoint_eventProb_eq_recenteredRawBase_of_chartInvariant {d r : ℕ}
    (a : (Fin d → F) → F) {prv : PlaneProver F d r}
    (hinv : PlaneProverChartInvariant prv) (ρ : ℝ) :
    Probability.eventProb (rs97SpErr1PlanePoint d r a prv ρ) =
      Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          spErr1plane d r a prv ρ
            (((planeEquivAffPlane F d).symm
              (sample.1.chart : RazSafra.AffPlane F d)).recenter sample.2)) := by
  classical
  rw [rs97SpErr1PlanePoint_eventProb_eq_spErr1planeAt a prv ρ]
  refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact spErr1planeAt_iff_spErr1plane_recenter_of_chartInvariant a hinv ρ
    ((planeEquivAffPlane F d).symm (sample.1.chart : RazSafra.AffPlane F d)) sample.2

/-- A raw `Plane` chart is independent exactly when the corresponding Raz--Safra
`AffPlane` chart is a genuine affine 2-plane. -/
def Plane.indep {d : ℕ} (P : Plane F d) : Prop :=
  (planeEquivAffPlane F d P).Indep

omit [Fintype F] [DecidableEq F] in
/-- Re-centering preserves raw chart nondegeneracy: it changes only the base point. -/
theorem Plane.recenter_indep_iff {d : ℕ} (P : Plane F d) (st : Fin 2 → F) :
    (P.recenter st).indep ↔ P.indep := by
  simp [Plane.indep, Plane.recenter, planeEquivAffPlane, RazSafra.AffPlane.Indep]

/-- Apply an invertible affine ambient coordinate change to a raw plane chart. The chart
parameters are unchanged; only the ambient base and direction vectors are transformed. -/
def Plane.affineImage {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) : Plane F d :=
  { base := φ P.base + v
    dir1 := φ P.dir1
    dir2 := φ P.dir2 }

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.affineImage_base {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    (P.affineImage φ v).base = φ P.base + v := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.affineImage_dir1 {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    (P.affineImage φ v).dir1 = φ P.dir1 := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem Plane.affineImage_dir2 {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    (P.affineImage φ v).dir2 = φ P.dir2 := rfl

omit [Fintype F] [DecidableEq F] in
theorem Plane.affineImage_affPlane {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    planeEquivAffPlane F d (P.affineImage φ v) =
      ((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v := rfl

omit [Fintype F] [DecidableEq F] in
theorem Plane.affineImage_embed {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) (st : Fin 2 → F) :
    (P.affineImage φ v).embed (st 0) (st 1) = φ (P.embed (st 0) (st 1)) + v := by
  have hpoint :
      P.embed (st 0) (st 1) = P.base + st 0 • P.dir1 + st 1 • P.dir2 := by
    ext i
    simp [Plane.embed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpoint]
  funext i
  simp [Plane.affineImage, Plane.embed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype F] [DecidableEq F] in
theorem Plane.affineImage_indep {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) (hP : P.indep) :
    (P.affineImage φ v).indep := by
  change (((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v).Indep
  exact RazSafra.AffPlane.translate_indep _ _
    (RazSafra.AffPlane.mapLinearEquiv_indep _ _ hP)

omit [Fintype F] [DecidableEq F] in
theorem Plane.affineImage_symm_apply {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    (P.affineImage φ v).affineImage φ.symm (-(φ.symm v)) = P := by
  ext i <;> simp [Plane.affineImage]

omit [Fintype F] [DecidableEq F] in
theorem Plane.affineImage_apply_symm {d : ℕ} (P : Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    (P.affineImage φ.symm (-(φ.symm v))).affineImage φ v = P := by
  ext i <;> simp [Plane.affineImage]

omit [Fintype F] [DecidableEq F] in
/-- Affine ambient automorphisms act as permutations of independent raw plane-point
presentations. -/
def rawIndepPlanePointAffineEquiv
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F) :
    {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} ≃
      {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} where
  toFun sample :=
    ⟨(sample.1.1.affineImage φ v, sample.1.2),
      Plane.affineImage_indep sample.1.1 φ v sample.2⟩
  invFun sample :=
    ⟨(sample.1.1.affineImage φ.symm (-(φ.symm v)), sample.1.2),
      Plane.affineImage_indep sample.1.1 φ.symm (-(φ.symm v)) sample.2⟩
  left_inv := by
    intro sample
    rcases sample with ⟨⟨P, st⟩, hP⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Plane.affineImage_symm_apply P φ v
    · rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨P, st⟩, hP⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Plane.affineImage_apply_symm P φ v
    · rfl

/-- The affine ambient image of a genuine geometric plane set. -/
noncomputable def rs97PlaneSetAffineImage
    (S : RazSafra.RS97PlaneSet F 3)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F) :
    RazSafra.RS97PlaneSet F 3 :=
  RazSafra.RS97PlaneSet.translate (RazSafra.RS97PlaneSet.mapLinearEquiv S φ) v

/-- An ambient point on a geometric plane maps to a point on the affine image plane. -/
theorem rs97PlaneSetAffineImage_point_mem
    (S : RazSafra.RS97PlaneSet F 3)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v x : Fin 3 → F)
    (hx : x ∈ S.1) :
    φ x + v ∈ (rs97PlaneSetAffineImage S φ v).1 := by
  have hmap : φ x ∈ (RazSafra.RS97PlaneSet.mapLinearEquiv S φ).1 :=
    (RazSafra.RS97PlaneSet.mem_mapLinearEquiv_iff S φ x).2 hx
  exact (RazSafra.RS97PlaneSet.mem_translate_add_iff
    (RazSafra.RS97PlaneSet.mapLinearEquiv S φ) v (φ x)).2 hmap

/-- The direction of a geometric plane after an affine ambient image is the linear
image of its original direction; the translation part does not affect the direction. -/
theorem rs97PlaneSetAffineImage_chart_dirSpan
    (S : RazSafra.RS97PlaneSet F 3)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F) :
    ((rs97PlaneSetAffineImage S φ v).chart : RazSafra.AffPlane F 3).dirSpan =
      Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
        (S.chart : RazSafra.AffPlane F 3).dirSpan := by
  have htranslate :
      ((rs97PlaneSetAffineImage S φ v).chart : RazSafra.AffPlane F 3).dirSpan =
        ((RazSafra.RS97PlaneSet.mapLinearEquiv S φ).chart :
          RazSafra.AffPlane F 3).dirSpan := by
    unfold rs97PlaneSetAffineImage
    rw [RazSafra.RS97PlaneSet.chart_dirSpan_eq_of_points
      (P := RazSafra.RS97PlaneSet.translate
        (RazSafra.RS97PlaneSet.mapLinearEquiv S φ) v)
      (p := RazSafra.RS97Plane.translate
        (RazSafra.RS97PlaneSet.mapLinearEquiv S φ).chart v) rfl]
    simp [RazSafra.RS97Plane.translate, RazSafra.AffPlane.dirSpan,
      RazSafra.AffPlane.translate]
  rw [htranslate, RazSafra.RS97PlaneSet.chart_dirSpan_mapLinearEquiv]

/-- The affine ambient image of a genuine plane-point sample, with the transformed point
read in the image plane's chosen chart. -/
noncomputable def rs97PlanePointAffineImage
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) :=
  let x : Fin 3 → F := (sample.1.chart : RazSafra.AffPlane F 3).pointAt sample.2
  let hx : x ∈ sample.1.1 := by
    rw [← RazSafra.RS97PlaneSet.chart_points sample.1, RazSafra.AffPlane.mem_points]
    exact ⟨sample.2, rfl⟩
  let S' : RazSafra.RS97PlaneSet F 3 := rs97PlaneSetAffineImage sample.1 φ v
  (S', RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v)
    (rs97PlaneSetAffineImage_point_mem sample.1 φ v x hx))

/-- Re-centering a raw chart does not change the underlying affine plane point set. -/
theorem Plane.recenter_affPlane_points_eq {d : ℕ} (P : Plane F d) (st : Fin 2 → F) :
    (planeEquivAffPlane F d (P.recenter st)).points =
      (planeEquivAffPlane F d P).points := by
  classical
  ext x
  rw [RazSafra.AffPlane.mem_points, RazSafra.AffPlane.mem_points]
  constructor
  · rintro ⟨uv, huv⟩
    refine ⟨fun i : Fin 2 => st i + uv i, ?_⟩
    rw [← huv]
    funext j
    simp [Plane.recenter, Plane.embed, planeEquivAffPlane, RazSafra.AffPlane.pointAt]
    ring
  · rintro ⟨uv, huv⟩
    refine ⟨fun i : Fin 2 => uv i - st i, ?_⟩
    rw [← huv]
    funext j
    simp [Plane.recenter, Plane.embed, planeEquivAffPlane, RazSafra.AffPlane.pointAt]
    ring

omit [Fintype F] [DecidableEq F] in
/-- An independent raw chart is a genuine Raz--Safra plane chart. -/
def Plane.toRS97Plane {d : ℕ} (P : Plane F d) (hP : P.indep) :
    RazSafra.RS97Plane F d :=
  ⟨planeEquivAffPlane F d P, hP⟩

/-- An independent raw chart determines the corresponding geometric Raz--Safra plane
set, quotienting away the chosen chart origin and basis. -/
def Plane.toRS97PlaneSetOfIndep {d : ℕ} (P : Plane F d) (hP : P.indep) :
    RazSafra.RS97PlaneSet F d :=
  ⟨(planeEquivAffPlane F d P).points, ⟨P.toRS97Plane hP, rfl⟩⟩

@[simp] theorem Plane.toRS97PlaneSetOfIndep_val {d : ℕ}
    (P : Plane F d) (hP : P.indep) :
    (P.toRS97PlaneSetOfIndep hP).1 = (planeEquivAffPlane F d P).points := rfl

/-- A raw chart point of an independent plane belongs to the corresponding
geometric plane set. -/
theorem Plane.embed_mem_toRS97PlaneSetOfIndep {d : ℕ}
    (P : Plane F d) (hP : P.indep) (st : Fin 2 → F) :
    P.embed (st 0) (st 1) ∈ (P.toRS97PlaneSetOfIndep hP).1 := by
  change P.embed (st 0) (st 1) ∈ (planeEquivAffPlane F d P).points
  rw [RazSafra.AffPlane.mem_points]
  refine ⟨st, ?_⟩
  have heta : ![st 0, st 1] = st := by
    rw [← ite_eq_cons, fin2_eta st]
  rw [← heta]
  exact (embed_eq_pointAt P (st 0) (st 1)).symm

/-- Affine-transforming an independent raw chart and then quotienting by its point set is
the same geometric plane set as quotienting first and applying the induced affine image
on `RS97PlaneSet`. -/
theorem Plane.toRS97PlaneSetOfIndep_affineImage_eq
    (P : Plane F 3) (hP : P.indep)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F) :
    (P.affineImage φ v).toRS97PlaneSetOfIndep
        (Plane.affineImage_indep P φ v hP) =
      rs97PlaneSetAffineImage (P.toRS97PlaneSetOfIndep hP) φ v := by
  classical
  apply Subtype.ext
  let p : RazSafra.AffPlane F 3 := planeEquivAffPlane F 3 P
  let p' : RazSafra.AffPlane F 3 := planeEquivAffPlane F 3 (P.affineImage φ v)
  let S : RazSafra.RS97PlaneSet F 3 := P.toRS97PlaneSetOfIndep hP
  change p'.points = (rs97PlaneSetAffineImage S φ v).1
  rw [← RazSafra.RS97PlaneSet.chart_points (rs97PlaneSetAffineImage S φ v)]
  have hp'_def : p' = (p.mapLinearEquiv φ).translate v := by
    simp [p', p, Plane.affineImage_affPlane]
  have hbaseS : P.base ∈ S.1 := by
    change P.base ∈ (planeEquivAffPlane F 3 P).points
    rw [RazSafra.AffPlane.mem_points]
    refine ⟨0, ?_⟩
    ext i
    simp [RazSafra.AffPlane.pointAt, planeEquivAffPlane]
  have hp_mem : p'.mem (φ P.base + v) := by
    rw [hp'_def]
    exact ((p.mapLinearEquiv φ).translate v).base_mem
  have hq_mem :
      ((rs97PlaneSetAffineImage S φ v).chart : RazSafra.AffPlane F 3).mem
        (φ P.base + v) := by
    rw [← RazSafra.AffPlane.mem_points,
      RazSafra.RS97PlaneSet.chart_points (rs97PlaneSetAffineImage S φ v)]
    exact rs97PlaneSetAffineImage_point_mem S φ v P.base hbaseS
  have hraw_chart_span :
      (S.chart : RazSafra.AffPlane F 3).dirSpan = p.dirSpan := by
    exact RazSafra.RS97PlaneSet.chart_dirSpan_eq_of_points
      (P := S) (p := P.toRS97Plane hP) rfl
  have himage_chart_span :
      ((rs97PlaneSetAffineImage S φ v).chart : RazSafra.AffPlane F 3).dirSpan =
        ((RazSafra.RS97PlaneSet.mapLinearEquiv S φ).chart :
          RazSafra.AffPlane F 3).dirSpan := by
    unfold rs97PlaneSetAffineImage
    rw [RazSafra.RS97PlaneSet.chart_dirSpan_eq_of_points
      (P := RazSafra.RS97PlaneSet.translate
        (RazSafra.RS97PlaneSet.mapLinearEquiv S φ) v)
      (p := RazSafra.RS97Plane.translate
        (RazSafra.RS97PlaneSet.mapLinearEquiv S φ).chart v) rfl]
    simp [RazSafra.RS97Plane.translate, RazSafra.AffPlane.dirSpan,
      RazSafra.AffPlane.translate]
  have hspan :
      p'.dirSpan =
        ((rs97PlaneSetAffineImage S φ v).chart : RazSafra.AffPlane F 3).dirSpan := by
    have htranslate_p :
        ((p.mapLinearEquiv φ).translate v).dirSpan = (p.mapLinearEquiv φ).dirSpan := by
      simp [RazSafra.AffPlane.dirSpan, RazSafra.AffPlane.translate]
    rw [hp'_def, htranslate_p, himage_chart_span,
      RazSafra.AffPlane.dirSpan_mapLinearEquiv,
      RazSafra.RS97PlaneSet.chart_dirSpan_mapLinearEquiv, hraw_chart_span]
  exact RazSafra.AffPlane.points_eq_of_dirSpan_eq_of_shared_point hp_mem hq_mem hspan

/-- Re-centering an independent raw chart presents the same geometric Raz--Safra plane.
This is the sampler fact needed for comparing DFKRS raw charts with the
paper's genuine `S₂` plane sampler. -/
theorem Plane.toRS97PlaneSetOfIndep_recenter_eq {d : ℕ}
    (P : Plane F d) (st : Fin 2 → F) (hP : P.indep) :
    (P.recenter st).toRS97PlaneSetOfIndep ((Plane.recenter_indep_iff P st).2 hP) =
      P.toRS97PlaneSetOfIndep hP := by
  apply Subtype.ext
  exact Plane.recenter_affPlane_points_eq P st

/-- A genuine `RS97PlaneSet` plane table induces a raw DFKRS plane prover by
re-charting each independent raw chart through the local Raz--Safra extension of the
underlying geometric plane. Degenerate raw charts are irrelevant to the paper sampler and
are assigned the zero LDF. -/
noncomputable def rs97PlaneSetRechartPlaneProver
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) : PlaneProver F 3 r :=
  fun P => by
    classical
    exact
      if hP : P.indep then
        { poly := RazSafra.rs97PlaneSetRechartTable T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) (planeEquivAffPlane F 3 P)
          total_degree_le := RazSafra.rs97PlaneSetRechartTable_totalDegree_le T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) (planeEquivAffPlane F 3 P) }
      else
        LDF.zero 2 r

/-- On an independent raw chart, the recharted prover evaluates the Raz--Safra local
extension at the corresponding ambient point. -/
theorem rs97PlaneSetRechartPlaneProver_eval_of_indep
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : Plane F 3) (hP : P.indep) (st : Fin 2 → F) :
    (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval st =
      MvPolynomial.eval ((planeEquivAffPlane F 3 P).pointAt st)
        ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg
          (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F 3 r) :
            MvPolynomial (Fin 3) F) := by
  classical
  unfold rs97PlaneSetRechartPlaneProver LDF.eval RazSafra.rs97PlaneSetRechartTable
  rw [dite_eq_left hP]
  exact RazSafra.eval_restrictToPlanePolynomial
    (((RazSafra.rs97PlaneSetLocalExtension T r hTdeg
      (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F 3 r) :
        MvPolynomial (Fin 3) F)) (planeEquivAffPlane F 3 P) st

omit [Fintype F] [DecidableEq F] in
/-- Re-centering a raw plane chart and then evaluating the associated `AffPlane` chart is
the same ambient point as evaluating the original chart at the translated parameter. -/
theorem Plane.recenter_affPlane_pointAt {d : ℕ}
    (P : Plane F d) (st uv : Fin 2 → F) :
    (planeEquivAffPlane F d (P.recenter st)).pointAt uv =
      (planeEquivAffPlane F d P).pointAt (fun i => st i + uv i) := by
  funext j
  simp [Plane.recenter, Plane.embed, planeEquivAffPlane, RazSafra.AffPlane.pointAt]
  ring

/-- The raw prover induced from an `RS97PlaneSet` table is chart-invariant. So the
re-centering hypothesis of the raw/random-point `Err₁` comparison holds for the
recharted prover; it is not assumed for an arbitrary raw prover. -/
theorem rs97PlaneSetRechartPlaneProver_chartInvariant
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) :
    PlaneProverChartInvariant (rs97PlaneSetRechartPlaneProver T r hTdeg) := by
  classical
  intro P st uv
  by_cases hP : P.indep
  · have hrec : (P.recenter st).indep := (Plane.recenter_indep_iff P st).2 hP
    rw [rs97PlaneSetRechartPlaneProver_eval_of_indep T r hTdeg (P.recenter st) hrec uv,
      rs97PlaneSetRechartPlaneProver_eval_of_indep T r hTdeg P hP (fun i => st i + uv i)]
    rw [Plane.toRS97PlaneSetOfIndep_recenter_eq P st hP,
      Plane.recenter_affPlane_pointAt P st uv]
  · have hrec : ¬ (P.recenter st).indep := by
      intro h
      exact hP ((Plane.recenter_indep_iff P st).1 h)
    unfold rs97PlaneSetRechartPlaneProver
    rw [dite_eq_right hrec, dite_eq_right hP]
    simp [LDF.zero_eval]

/-- The raw chart chosen by a genuine `RS97PlaneSet` is independent. -/
theorem Plane.indep_of_rs97PlaneSet_chart {d : ℕ}
    (P : RazSafra.RS97PlaneSet F d) :
    ((planeEquivAffPlane F d).symm (P.chart : RazSafra.AffPlane F d)).indep := by
  simpa [Plane.indep] using P.chart.property

/-- Converting a genuine `RS97PlaneSet`'s chosen chart to a raw independent chart and back
recovers the same geometric plane set. -/
theorem Plane.toRS97PlaneSetOfIndep_chart_eq {d : ℕ}
    (P : RazSafra.RS97PlaneSet F d) :
    (((planeEquivAffPlane F d).symm
      (P.chart : RazSafra.AffPlane F d)).toRS97PlaneSetOfIndep
        (Plane.indep_of_rs97PlaneSet_chart P)) = P := by
  apply Subtype.ext
  simp [Plane.toRS97PlaneSetOfIndep, planeEquivAffPlane,
    RazSafra.RS97PlaneSet.chart_points P]

/-- On the chosen chart of a genuine plane set, the recharted raw prover agrees pointwise
with the original `RS97PlaneSet` table. -/
theorem rs97PlaneSetRechartPlaneProver_eval_chart
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F 3) (st : Fin 2 → F) :
    (rs97PlaneSetRechartPlaneProver T r hTdeg
      ((planeEquivAffPlane F 3).symm (P.chart : RazSafra.AffPlane F 3))).eval st =
        MvPolynomial.eval st (T P) := by
  let Praw : Plane F 3 :=
    (planeEquivAffPlane F 3).symm (P.chart : RazSafra.AffPlane F 3)
  have hraw : Praw.indep := Plane.indep_of_rs97PlaneSet_chart P
  have hchart : planeEquivAffPlane F 3 Praw = (P.chart : RazSafra.AffPlane F 3) := by
    simp [Praw]
  have hset : Praw.toRS97PlaneSetOfIndep hraw = P := by
    simpa [Praw, hraw] using Plane.toRS97PlaneSetOfIndep_chart_eq P
  calc
    (rs97PlaneSetRechartPlaneProver T r hTdeg Praw).eval st
        = MvPolynomial.eval ((planeEquivAffPlane F 3 Praw).pointAt st)
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg
              (Praw.toRS97PlaneSetOfIndep hraw) : RazSafra.RS97Encoding F 3 r) :
                MvPolynomial (Fin 3) F) :=
          rs97PlaneSetRechartPlaneProver_eval_of_indep T r hTdeg Praw hraw st
    _ = MvPolynomial.eval ((P.chart : RazSafra.AffPlane F 3).pointAt st)
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg P :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
          rw [hchart, hset]
    _ = MvPolynomial.eval st (T P) :=
          (RazSafra.rs97PlaneSetLocalExtension_restrictsTo T r hTdeg P) st

/-- Restriction to the induced raw prover's genuine-plane table is equivalent to
restriction to the original `RS97PlaneSet` table. This preserves the negative
permissibility conjunct in Claim 4.12's `Err₁` event. -/
theorem rs97PlaneSet_restrictsTo_rechartPlaneProverTable_iff
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F 3) (g : RazSafra.RS97Encoding F 3 r) :
    P.restrictsTo (proverPlaneSetTable (rs97PlaneSetRechartPlaneProver T r hTdeg)) g ↔
      P.restrictsTo T g := by
  constructor
  · intro h st
    calc
      MvPolynomial.eval ((P.chart : RazSafra.AffPlane F 3).pointAt st)
          (g : MvPolynomial (Fin 3) F)
          = MvPolynomial.eval st
              (proverPlaneSetTable (rs97PlaneSetRechartPlaneProver T r hTdeg) P) :=
            h st
      _ = MvPolynomial.eval st (T P) := by
            exact rs97PlaneSetRechartPlaneProver_eval_chart T r hTdeg P st
  · intro h st
    calc
      MvPolynomial.eval ((P.chart : RazSafra.AffPlane F 3).pointAt st)
          (g : MvPolynomial (Fin 3) F)
          = MvPolynomial.eval st (T P) :=
            h st
      _ = MvPolynomial.eval st
            (proverPlaneSetTable (rs97PlaneSetRechartPlaneProver T r hTdeg) P) := by
            exact (rs97PlaneSetRechartPlaneProver_eval_chart T r hTdeg P st).symm

/-- On any independent raw chart, restriction to the induced raw prover is equivalent to
restriction to the original geometric `RS97PlaneSet` table. This is the basis-change
step behind the raw sampler: the raw chart may be any presentation of the plane, while
the table-side predicate is phrased on the quotient plane set. -/
theorem restrictsToPlaneLDF_rechartPlaneProver_iff_of_indep
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (f : LDF F 3 r) (P : Plane F 3) (hP : P.indep) :
    restrictsToPlaneLDF f (rs97PlaneSetRechartPlaneProver T r hTdeg) P ↔
      (P.toRS97PlaneSetOfIndep hP).restrictsTo T (ldfEquivEncoding F 3 r f) := by
  classical
  let S : RazSafra.RS97PlaneSet F 3 := P.toRS97PlaneSetOfIndep hP
  constructor
  · intro hraw st
    let x : Fin 3 → F := (S.chart : RazSafra.AffPlane F 3).pointAt st
    have hxS : x ∈ S.1 := by
      rw [← RazSafra.RS97PlaneSet.chart_points S, RazSafra.AffPlane.mem_points]
      exact ⟨st, rfl⟩
    have hxRaw : x ∈ (planeEquivAffPlane F 3 P).points := by
      simpa [S] using hxS
    rcases (RazSafra.AffPlane.mem_points (planeEquivAffPlane F 3 P) x).mp hxRaw with
      ⟨uv, huv⟩
    have hparam : (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) = uv :=
      fin2_eta uv
    have heta : ![uv 0, uv 1] = uv := by
      rw [← ite_eq_cons, hparam]
    have hembed : P.embed (uv 0) (uv 1) = x := by
      calc
        P.embed (uv 0) (uv 1)
            = (planeEquivAffPlane F 3 P).pointAt ![uv 0, uv 1] :=
              embed_eq_pointAt P (uv 0) (uv 1)
        _ = (planeEquivAffPlane F 3 P).pointAt uv := by rw [heta]
        _ = x := huv
    have hraw_eval :
        f.eval x = (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval uv := by
      calc
        f.eval x
            = f.eval (P.embed (uv 0) (uv 1)) := by rw [hembed]
        _ = (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval
              (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) :=
              hraw (uv 0) (uv 1)
        _ = (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval uv := by rw [hparam]
    have hprover_eval :
        (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval uv =
          MvPolynomial.eval x
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
      rw [rs97PlaneSetRechartPlaneProver_eval_of_indep T r hTdeg P hP uv]
      rw [huv]
    have hlocal :=
      (RazSafra.rs97PlaneSetLocalExtension_restrictsTo T r hTdeg S) st
    change MvPolynomial.eval ((S.chart : RazSafra.AffPlane F 3).pointAt st) f.poly =
      MvPolynomial.eval st (T S)
    calc
      MvPolynomial.eval ((S.chart : RazSafra.AffPlane F 3).pointAt st) f.poly
          = f.eval x := rfl
      _ = (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval uv := hraw_eval
      _ = MvPolynomial.eval x
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) :=
            hprover_eval
      _ = MvPolynomial.eval st (T S) := hlocal
  · intro hS s t
    let uv : Fin 2 → F := fun i => if i = 0 then s else t
    let x : Fin 3 → F := P.embed s t
    have hparam : (fun i : Fin 2 => if i = 0 then s else t) = uv := rfl
    have heta : ![s, t] = uv := by
      rw [← ite_eq_cons]
    have hraw_point : (planeEquivAffPlane F 3 P).pointAt uv = x := by
      calc
        (planeEquivAffPlane F 3 P).pointAt uv
            = (planeEquivAffPlane F 3 P).pointAt ![s, t] := by rw [heta]
        _ = P.embed s t := by rw [← embed_eq_pointAt P s t]
        _ = x := rfl
    have hxRaw : x ∈ (planeEquivAffPlane F 3 P).points := by
      rw [RazSafra.AffPlane.mem_points]
      exact ⟨uv, hraw_point⟩
    have hxS : x ∈ S.1 := by
      simpa [S] using hxRaw
    have hxChart : x ∈ (S.chart : RazSafra.AffPlane F 3).points := by
      simpa [RazSafra.RS97PlaneSet.chart_points S] using hxS
    rcases (RazSafra.AffPlane.mem_points (S.chart : RazSafra.AffPlane F 3) x).mp
        hxChart with ⟨st, hst⟩
    have hTable := hS st
    have hlocal :=
      (RazSafra.rs97PlaneSetLocalExtension_restrictsTo T r hTdeg S) st
    have hprover_eval :
        (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval uv =
          MvPolynomial.eval x
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
      rw [rs97PlaneSetRechartPlaneProver_eval_of_indep T r hTdeg P hP uv]
      rw [hraw_point]
    rw [hparam]
    calc
      f.eval x
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F 3).pointAt st) f.poly := by
            rw [hst]
            rfl
      _ = MvPolynomial.eval st (T S) := hTable
      _ = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F 3).pointAt st)
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
            rw [hlocal]
      _ = MvPolynomial.eval x
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
            rw [hst]
      _ = (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval uv := hprover_eval.symm

/-- Pointwise raw `Err₁` for the induced prover, expressed without referring to the raw
chart in the negative restriction conjunct. The acceptance check is the local ambient
extension evaluated at the sampled ambient point; the obstruction is the geometric
`RS97PlaneSet` restriction predicate. -/
theorem spErr1planeAt_rechartPlaneProver_iff_localExtension_of_indep
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) (P : Plane F 3) (hP : P.indep)
    (st : Fin 2 → F) :
    spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ P st ↔
      MvPolynomial.eval (P.embed (st 0) (st 1))
          ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F 3 r) :
              MvPolynomial (Fin 3) F) =
        a (P.embed (st 0) (st 1)) ∧
      ¬ ∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
        (P.toRS97PlaneSetOfIndep hP).restrictsTo T (ldfEquivEncoding F 3 r f) := by
  classical
  have heta : ![st 0, st 1] = st := by
    rw [← ite_eq_cons, fin2_eta st]
  have hpoint :
      (planeEquivAffPlane F 3 P).pointAt st = P.embed (st 0) (st 1) := by
    calc
      (planeEquivAffPlane F 3 P).pointAt st
          = (planeEquivAffPlane F 3 P).pointAt ![st 0, st 1] := by rw [heta]
      _ = P.embed (st 0) (st 1) := by rw [← embed_eq_pointAt P (st 0) (st 1)]
  have heval :
      (rs97PlaneSetRechartPlaneProver T r hTdeg P).eval st =
        MvPolynomial.eval (P.embed (st 0) (st 1))
          ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F 3 r) :
              MvPolynomial (Fin 3) F) := by
    rw [rs97PlaneSetRechartPlaneProver_eval_of_indep T r hTdeg P hP st]
    rw [hpoint]
  have hrestrict :
      (∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
          restrictsToPlaneLDF f (rs97PlaneSetRechartPlaneProver T r hTdeg) P) ↔
        ∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
          (P.toRS97PlaneSetOfIndep hP).restrictsTo T (ldfEquivEncoding F 3 r f) := by
    constructor
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (restrictsToPlaneLDF_rechartPlaneProver_iff_of_indep T r hTdeg f P hP).1
          hfrest⟩
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (restrictsToPlaneLDF_rechartPlaneProver_iff_of_indep T r hTdeg f P hP).2
          hfrest⟩
  unfold spErr1planeAt
  rw [heval, hrestrict]

/-- Raw-chart pullback of the table-level Claim 4.12 `Err₁` event. It is phrased
geometrically: a raw chart contributes only through a genuine plane set with the same point
set; the acceptance check uses that plane set's ambient local extension at the sampled raw
point, and the obstruction is the geometric restriction predicate. -/
def rawRechartSpErr1PlanePointTable (r : ℕ) (a : (Fin 3 → F) → F)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) (ρ : ℝ)
    (sample : Plane F 3 × (Fin 2 → F)) : Prop :=
  ∃ S : RazSafra.RS97PlaneSet F 3,
    (planeEquivAffPlane F 3 sample.1).points = S.1 ∧
      MvPolynomial.eval (sample.1.embed (sample.2 0) (sample.2 1))
          ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
            RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) =
        a (sample.1.embed (sample.2 0) (sample.2 1)) ∧
      ¬ ∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
        S.restrictsTo T (ldfEquivEncoding F 3 r f)

instance (r : ℕ) (a : (Fin 3 → F) → F)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) (ρ : ℝ) :
    DecidablePred (rawRechartSpErr1PlanePointTable r a T hTdeg ρ) := fun _ =>
  Classical.dec _

/-- On independent raw charts, the raw prover-induced `Err₁` event is exactly the
geometric pullback event above. This is the pointwise step used when the finite
sampler quotient compares raw independent charts with the uniform
`RS97PlaneSet` sampler. -/
theorem rawRechartSpErr1PlanePointTable_iff_spErr1planeAt_of_indep
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) (P : Plane F 3) (hP : P.indep)
    (st : Fin 2 → F) :
    rawRechartSpErr1PlanePointTable r a T hTdeg ρ (P, st) ↔
      spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ P st := by
  constructor
  · rintro ⟨S, hSpoints, hlocal⟩
    have hS : S = P.toRS97PlaneSetOfIndep hP := by
      apply Subtype.ext
      rw [Plane.toRS97PlaneSetOfIndep_val]
      exact hSpoints.symm
    subst S
    exact (spErr1planeAt_rechartPlaneProver_iff_localExtension_of_indep
      T r hTdeg a ρ P hP st).2 hlocal
  · intro hraw
    refine ⟨P.toRS97PlaneSetOfIndep hP, rfl, ?_⟩
    exact (spErr1planeAt_rechartPlaneProver_iff_localExtension_of_indep
      T r hTdeg a ρ P hP st).1 hraw

/-- Table-level version of the paper Claim 4.12 `Err₁` event over the genuine
`RS97PlaneSet` sampler. This avoids mentioning a raw plane prover at all. -/
def rs97SpErr1PlanePointTable (d r : ℕ) (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  RazSafra.rs97PlaneSetPlanePointAccepts a T sample ∧
    ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
      sample.1.restrictsTo T (ldfEquivEncoding F d r f)

instance (d r : ℕ) (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (ρ : ℝ) :
    DecidablePred (rs97SpErr1PlanePointTable d r a T ρ) := fun _ => Classical.dec _

/-- Plane-point acceptance for the induced raw prover is exactly plane-point acceptance for
the original genuine `RS97PlaneSet` table. -/
theorem rs97PlaneSetPlanePointAccepts_rechartPlaneProver_iff
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F)
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    RazSafra.rs97PlaneSetPlanePointAccepts a
        (proverPlaneSetTable (rs97PlaneSetRechartPlaneProver T r hTdeg)) sample ↔
      RazSafra.rs97PlaneSetPlanePointAccepts a T sample := by
  rcases sample with ⟨P, st⟩
  unfold RazSafra.rs97PlaneSetPlanePointAccepts proverPlaneSetTable
  change (rs97PlaneSetRechartPlaneProver T r hTdeg
      ((planeEquivAffPlane F 3).symm (P.chart : RazSafra.AffPlane F 3))).eval st =
        a ((P.chart : RazSafra.AffPlane F 3).pointAt st) ↔
      MvPolynomial.eval st (T P) = a ((P.chart : RazSafra.AffPlane F 3).pointAt st)
  rw [rs97PlaneSetRechartPlaneProver_eval_chart T r hTdeg P st]

/-- The full Claim 4.12 `Err₁` event for the induced raw prover is exactly the table-level
`RS97PlaneSet` event, including the negative restriction/permissibility conjunct. -/
theorem rs97SpErr1PlanePoint_rechartPlaneProver_iff_table
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    rs97SpErr1PlanePoint 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ sample ↔
      rs97SpErr1PlanePointTable 3 r a T ρ sample := by
  rcases sample with ⟨P, st⟩
  have haccept :
      RazSafra.rs97PlaneSetPlanePointAccepts a
          (proverPlaneSetTable (rs97PlaneSetRechartPlaneProver T r hTdeg)) (P, st) ↔
        RazSafra.rs97PlaneSetPlanePointAccepts a T (P, st) :=
    rs97PlaneSetPlanePointAccepts_rechartPlaneProver_iff T r hTdeg a (P, st)
  have hrestrict :
      (∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
          P.restrictsTo (proverPlaneSetTable
            (rs97PlaneSetRechartPlaneProver T r hTdeg)) (ldfEquivEncoding F 3 r f)) ↔
        ∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
          P.restrictsTo T (ldfEquivEncoding F 3 r f) := by
    constructor
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (rs97PlaneSet_restrictsTo_rechartPlaneProverTable_iff T r hTdeg P
          (ldfEquivEncoding F 3 r f)).1 hfrest⟩
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (rs97PlaneSet_restrictsTo_rechartPlaneProverTable_iff T r hTdeg P
          (ldfEquivEncoding F 3 r f)).2 hfrest⟩
  simp [rs97SpErr1PlanePoint, rs97SpErr1PlanePointTable, haccept, hrestrict]

/-- Probability-level form of the full table-level `Err₁` equivalence for the induced raw
prover. -/
theorem rs97SpErr1PlanePoint_eventProb_rechartPlaneProver_eq_table
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (rs97SpErr1PlanePoint 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ) =
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) := by
  refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact rs97SpErr1PlanePoint_rechartPlaneProver_iff_table T r hTdeg a ρ sample

/-! ### All-dimensional rechart prover

The dimension-`3` raw quotient/counting results above connect
DFKRS raw plane charts to the `RS97PlaneSet` sampler.  The
paper's §4.2 statement is all-dimensional (`d(F) ≥ k+2`), and its Claim 4.16
uses the induced plane assignment `g^P := g^U|P`.  The next facts lift the
`d = 3` restriction on that induced-prover side: an
`RS97PlaneSet F d` table can be recharted into a raw `PlaneProver F d r`, the
result is chart-invariant, and its geometric-plane `Err₁` event is exactly the
table-level `RS97PlaneSet` event in every ambient dimension.
-/

/-- Generic local extension of one plane-set table entry, in every ambient dimension.
`RazSafra.LowDegreeTest` has a dimension-`3` version used by the RS97 proof;
this all-dimensional chooser is the one used by DFKRS §4.2. -/
noncomputable def rs97PlaneSetLocalExtensionAllDim
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F d) : RazSafra.RS97Encoding F d r :=
  Classical.choose (RazSafra.RS97PlaneSet.exists_restrictsTo hTdeg P)

/-- The generic local extension restricts to the selected table entry. -/
theorem rs97PlaneSetLocalExtensionAllDim_restrictsTo
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F d) :
    P.restrictsTo T (rs97PlaneSetLocalExtensionAllDim T r hTdeg P) :=
  Classical.choose_spec (RazSafra.RS97PlaneSet.exists_restrictsTo hTdeg P)

/-- The generic local extension re-expressed in an arbitrary raw affine chart of
the same geometric plane set. -/
noncomputable def rs97PlaneSetRechartTableAllDim
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F d) (p : RazSafra.AffPlane F d) :
    MvPolynomial (Fin 2) F :=
  RazSafra.restrictToPlanePolynomial
    ((rs97PlaneSetLocalExtensionAllDim T r hTdeg P : RazSafra.RS97Encoding F d r) :
      MvPolynomial (Fin d) F) p

/-- The generic recharted table entry preserves the ambient degree bound. -/
theorem rs97PlaneSetRechartTableAllDim_totalDegree_le
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F d) (p : RazSafra.AffPlane F d) :
    (rs97PlaneSetRechartTableAllDim T r hTdeg P p).totalDegree ≤ r := by
  exact (RazSafra.restrictToPlanePolynomial_totalDegree_le
    ((rs97PlaneSetLocalExtensionAllDim T r hTdeg P : RazSafra.RS97Encoding F d r) :
      MvPolynomial (Fin d) F) p).trans
        (rs97PlaneSetLocalExtensionAllDim T r hTdeg P).property

/-- All-dimensional version of the recharted raw prover induced by a genuine
`RS97PlaneSet` table.  Degenerate raw charts receive the zero LDF; independent
charts are read through the table's local extension on the underlying geometric
plane set. -/
noncomputable def rs97PlaneSetRechartPlaneProverAllDim
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) : PlaneProver F d r :=
  fun P => by
    classical
    exact
      if hP : P.indep then
        { poly := rs97PlaneSetRechartTableAllDim T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) (planeEquivAffPlane F d P)
          total_degree_le := rs97PlaneSetRechartTableAllDim_totalDegree_le T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) (planeEquivAffPlane F d P) }
      else
        LDF.zero 2 r

/-- On an independent raw chart, the all-dimensional recharted prover evaluates
the Raz--Safra local extension at the corresponding ambient point. -/
theorem rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : Plane F d) (hP : P.indep) (st : Fin 2 → F) :
    (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval st =
      MvPolynomial.eval ((planeEquivAffPlane F d P).pointAt st)
        ((rs97PlaneSetLocalExtensionAllDim T r hTdeg
          (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F d r) :
            MvPolynomial (Fin d) F) := by
  classical
  unfold rs97PlaneSetRechartPlaneProverAllDim LDF.eval rs97PlaneSetRechartTableAllDim
  rw [dite_eq_left hP]
  exact RazSafra.eval_restrictToPlanePolynomial
    (((rs97PlaneSetLocalExtensionAllDim T r hTdeg
      (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F d r) :
        MvPolynomial (Fin d) F)) (planeEquivAffPlane F d P) st

/-- The all-dimensional recharted prover is chart-invariant. This is the
compatibility needed to re-center random plane-point samples. -/
theorem rs97PlaneSetRechartPlaneProverAllDim_chartInvariant
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) :
    PlaneProverChartInvariant (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) := by
  classical
  intro P st uv
  by_cases hP : P.indep
  · have hrec : (P.recenter st).indep := (Plane.recenter_indep_iff P st).2 hP
    rw [rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep T r hTdeg
        (P.recenter st) hrec uv,
      rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep T r hTdeg P hP
        (fun i => st i + uv i)]
    rw [Plane.toRS97PlaneSetOfIndep_recenter_eq P st hP,
      Plane.recenter_affPlane_pointAt P st uv]
  · have hrec : ¬ (P.recenter st).indep := by
      intro h
      exact hP ((Plane.recenter_indep_iff P st).1 h)
    unfold rs97PlaneSetRechartPlaneProverAllDim
    rw [dite_eq_right hrec, dite_eq_right hP]
    simp [LDF.zero_eval]

/-- On the chosen chart of a genuine plane set, the all-dimensional recharted
raw prover agrees pointwise with the original `RS97PlaneSet` table. -/
theorem rs97PlaneSetRechartPlaneProverAllDim_eval_chart
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F d) (st : Fin 2 → F) :
    (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg
      ((planeEquivAffPlane F d).symm (P.chart : RazSafra.AffPlane F d))).eval st =
        MvPolynomial.eval st (T P) := by
  let Praw : Plane F d :=
    (planeEquivAffPlane F d).symm (P.chart : RazSafra.AffPlane F d)
  have hraw : Praw.indep := Plane.indep_of_rs97PlaneSet_chart P
  have hchart : planeEquivAffPlane F d Praw = (P.chart : RazSafra.AffPlane F d) := by
    simp [Praw]
  have hset : Praw.toRS97PlaneSetOfIndep hraw = P := by
    simpa [Praw, hraw] using Plane.toRS97PlaneSetOfIndep_chart_eq P
  calc
    (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg Praw).eval st
        = MvPolynomial.eval ((planeEquivAffPlane F d Praw).pointAt st)
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg
              (Praw.toRS97PlaneSetOfIndep hraw) : RazSafra.RS97Encoding F d r) :
                MvPolynomial (Fin d) F) :=
          rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep T r hTdeg Praw hraw st
    _ = MvPolynomial.eval ((P.chart : RazSafra.AffPlane F d).pointAt st)
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg P :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
          rw [hchart, hset]
    _ = MvPolynomial.eval st (T P) :=
          (rs97PlaneSetLocalExtensionAllDim_restrictsTo T r hTdeg P) st

/-- Restriction to the all-dimensional induced raw prover's genuine-plane table
is equivalent to restriction to the original `RS97PlaneSet` table. -/
theorem rs97PlaneSet_restrictsTo_rechartPlaneProverAllDimTable_iff
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (P : RazSafra.RS97PlaneSet F d) (g : RazSafra.RS97Encoding F d r) :
    P.restrictsTo
        (proverPlaneSetTable (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg)) g ↔
      P.restrictsTo T g := by
  constructor
  · intro h st
    calc
      MvPolynomial.eval ((P.chart : RazSafra.AffPlane F d).pointAt st)
          (g : MvPolynomial (Fin d) F)
          = MvPolynomial.eval st
              (proverPlaneSetTable
                (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) P) :=
            h st
      _ = MvPolynomial.eval st (T P) := by
            exact rs97PlaneSetRechartPlaneProverAllDim_eval_chart T r hTdeg P st
  · intro h st
    calc
      MvPolynomial.eval ((P.chart : RazSafra.AffPlane F d).pointAt st)
          (g : MvPolynomial (Fin d) F)
          = MvPolynomial.eval st (T P) :=
            h st
      _ = MvPolynomial.eval st
            (proverPlaneSetTable
              (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) P) := by
            exact (rs97PlaneSetRechartPlaneProverAllDim_eval_chart T r hTdeg P st).symm

/-- Plane-point acceptance for the all-dimensional induced raw prover is exactly
plane-point acceptance for the original genuine `RS97PlaneSet` table. -/
theorem rs97PlaneSetPlanePointAccepts_rechartPlaneProverAllDim_iff
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    RazSafra.rs97PlaneSetPlanePointAccepts a
        (proverPlaneSetTable (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg)) sample ↔
      RazSafra.rs97PlaneSetPlanePointAccepts a T sample := by
  rcases sample with ⟨P, st⟩
  unfold RazSafra.rs97PlaneSetPlanePointAccepts proverPlaneSetTable
  change (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg
      ((planeEquivAffPlane F d).symm (P.chart : RazSafra.AffPlane F d))).eval st =
        a ((P.chart : RazSafra.AffPlane F d).pointAt st) ↔
      MvPolynomial.eval st (T P) = a ((P.chart : RazSafra.AffPlane F d).pointAt st)
  rw [rs97PlaneSetRechartPlaneProverAllDim_eval_chart T r hTdeg P st]

/-- The full Claim 4.12 `Err₁` event for the all-dimensional induced raw
prover is exactly the table-level `RS97PlaneSet` event, including the negative
restriction/permissibility conjunct. -/
theorem rs97SpErr1PlanePoint_rechartPlaneProverAllDim_iff_table
    {d : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    rs97SpErr1PlanePoint d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ sample ↔
      rs97SpErr1PlanePointTable d r a T ρ sample := by
  rcases sample with ⟨P, st⟩
  have haccept :
      RazSafra.rs97PlaneSetPlanePointAccepts a
          (proverPlaneSetTable (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg)) (P, st) ↔
        RazSafra.rs97PlaneSetPlanePointAccepts a T (P, st) :=
    rs97PlaneSetPlanePointAccepts_rechartPlaneProverAllDim_iff T r hTdeg a (P, st)
  have hrestrict :
      (∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          P.restrictsTo
            (proverPlaneSetTable (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg))
            (ldfEquivEncoding F d r f)) ↔
        ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          P.restrictsTo T (ldfEquivEncoding F d r f) := by
    constructor
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (rs97PlaneSet_restrictsTo_rechartPlaneProverAllDimTable_iff T r hTdeg P
          (ldfEquivEncoding F d r f)).1 hfrest⟩
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (rs97PlaneSet_restrictsTo_rechartPlaneProverAllDimTable_iff T r hTdeg P
          (ldfEquivEncoding F d r f)).2 hfrest⟩
  simp [rs97SpErr1PlanePoint, rs97SpErr1PlanePointTable, haccept, hrestrict]

/-- Probability-level form of the all-dimensional table-level `Err₁`
equivalence for the induced raw prover. -/
theorem rs97SpErr1PlanePoint_eventProb_rechartPlaneProverAllDim_eq_table
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (rs97SpErr1PlanePoint d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ) =
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) := by
  refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact rs97SpErr1PlanePoint_rechartPlaneProverAllDim_iff_table T r hTdeg a ρ sample

/-! #### All-dimensional raw-independent quotient

The raw-plane sampler comparison of the dimension-`3` section is proved here in
ambient dimension `k + 2`, as the paper's §4.2 argument needs.  The
affine-transitivity geometry of
`RS97PlaneSet × F²` samples is all-dimensional in
`RazSafra.PlaneSetPlanePoint`; the lemmas here connect it to the DFKRS raw
`Plane` charts.
-/

/-- Independent raw plane-point presentations in arbitrary ambient dimension. -/
abbrev RawIndepPlanePointSampleAllDim (d : ℕ) :=
  {sample : Plane F d × (Fin 2 → F) // sample.1.indep}

noncomputable instance instFintypeRawIndepPlanePointSampleAllDim (d : ℕ) :
    Fintype (RawIndepPlanePointSampleAllDim (F := F) d) := by
  classical
  infer_instance

/-- The quotient/readout map from an independent raw chart presentation to the
genuine `RS97PlaneSet × F²` sampler, in arbitrary ambient dimension. -/
noncomputable def rawIndepPlanePointToRS97AllDim {d : ℕ}
    (sample : RawIndepPlanePointSampleAllDim (F := F) d) :
    RazSafra.RS97PlaneSet F d × (Fin 2 → F) :=
  let P : Plane F d := sample.1.1
  let st : Fin 2 → F := sample.1.2
  let hP : P.indep := sample.2
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let x : Fin d → F := P.embed (st 0) (st 1)
  (S, RazSafra.RS97PlaneSet.coordOfPoint S x
    (Plane.embed_mem_toRS97PlaneSetOfIndep P hP st))

/-- Affine images of independent raw plane charts quotient to the affine image
of the underlying geometric plane set, in arbitrary ambient dimension. -/
theorem Plane.toRS97PlaneSetOfIndep_affineImage_eq_allDim {d : ℕ}
    (P : Plane F d) (hP : P.indep)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    (P.affineImage φ v).toRS97PlaneSetOfIndep
        (Plane.affineImage_indep P φ v hP) =
      RazSafra.RS97PlaneSet.affineImage (P.toRS97PlaneSetOfIndep hP) φ v := by
  classical
  apply Subtype.ext
  ext y
  let p : RazSafra.AffPlane F d := planeEquivAffPlane F d P
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  change y ∈ (planeEquivAffPlane F d (P.affineImage φ v)).points ↔
    y ∈ (RazSafra.RS97PlaneSet.affineImage S φ v).1
  rw [Plane.affineImage_affPlane]
  constructor
  · intro hy
    rcases (RazSafra.AffPlane.mem_points (((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v) y).mp
        hy with ⟨st, hst⟩
    let x : Fin d → F := (planeEquivAffPlane F d P).pointAt st
    have hxRaw : x ∈ (planeEquivAffPlane F d P).points := by
      rw [RazSafra.AffPlane.mem_points]
      exact ⟨st, rfl⟩
    have hxS : x ∈ S.1 := by
      simpa [S, Plane.toRS97PlaneSetOfIndep_val, x] using hxRaw
    have hpoint_aff :
        (((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v).pointAt st =
          φ ((planeEquivAffPlane F d P).pointAt st) + v := by
      calc
        (((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v).pointAt st
            = ((planeEquivAffPlane F d P).mapLinearEquiv φ).pointAt st + v := by
              ext i
              simp [RazSafra.AffPlane.translate, RazSafra.AffPlane.pointAt,
                Pi.add_apply]
              ring_nf
        _ = φ ((planeEquivAffPlane F d P).pointAt st) + v := by
              rw [RazSafra.AffPlane.pointAt_mapLinearEquiv]
    have hy_eq : y = φ x + v := by
      rw [← hst]
      simp [x, hpoint_aff]
    rw [hy_eq]
    exact RazSafra.RS97PlaneSet.affineImage_point_mem S φ v x hxS
  · intro hy
    have hpre_map : y - v ∈ (RazSafra.RS97PlaneSet.mapLinearEquiv S φ).1 := by
      have h := (RazSafra.RS97PlaneSet.mem_translate_add_iff
        (RazSafra.RS97PlaneSet.mapLinearEquiv S φ) v (y - v)).1
      have hy' : (y - v) + v ∈ (RazSafra.RS97PlaneSet.affineImage S φ v).1 := by
        simpa [RazSafra.RS97PlaneSet.affineImage, Pi.sub_apply] using hy
      exact h hy'
    let x : Fin d → F := φ.symm (y - v)
    have hxS : x ∈ S.1 := by
      have hmap := (RazSafra.RS97PlaneSet.mem_mapLinearEquiv_iff S φ x).1
      have hxmap : φ x ∈ (RazSafra.RS97PlaneSet.mapLinearEquiv S φ).1 := by
        simpa [x] using hpre_map
      exact hmap hxmap
    have hxRaw : x ∈ (planeEquivAffPlane F d P).points := by
      simpa [S, Plane.toRS97PlaneSetOfIndep_val, x] using hxS
    rcases (RazSafra.AffPlane.mem_points (planeEquivAffPlane F d P) x).mp hxRaw with
      ⟨st, hst⟩
    rw [RazSafra.AffPlane.mem_points]
    refine ⟨st, ?_⟩
    have hy_eq : y = φ x + v := by
      ext i
      simp [x, Pi.sub_apply]
    have hpoint_aff :
        (((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v).pointAt st =
          φ ((planeEquivAffPlane F d P).pointAt st) + v := by
      calc
        (((planeEquivAffPlane F d P).mapLinearEquiv φ).translate v).pointAt st
            = ((planeEquivAffPlane F d P).mapLinearEquiv φ).pointAt st + v := by
              ext i
              simp [RazSafra.AffPlane.translate, RazSafra.AffPlane.pointAt,
                Pi.add_apply]
              ring_nf
        _ = φ ((planeEquivAffPlane F d P).pointAt st) + v := by
              rw [RazSafra.AffPlane.pointAt_mapLinearEquiv]
    rw [hy_eq, ← hst]
    simp [hpoint_aff]

omit [Fintype F] [DecidableEq F] in
/-- Affine ambient automorphisms act as permutations of all-dimensional
independent raw plane-point presentations. -/
def rawIndepPlanePointAffineEquivAllDim {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    RawIndepPlanePointSampleAllDim (F := F) d ≃
      RawIndepPlanePointSampleAllDim (F := F) d where
  toFun sample :=
    ⟨(sample.1.1.affineImage φ v, sample.1.2),
      Plane.affineImage_indep sample.1.1 φ v sample.2⟩
  invFun sample :=
    ⟨(sample.1.1.affineImage φ.symm (-(φ.symm v)), sample.1.2),
      Plane.affineImage_indep sample.1.1 φ.symm (-(φ.symm v)) sample.2⟩
  left_inv := by
    intro sample
    rcases sample with ⟨⟨P, st⟩, hP⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Plane.affineImage_symm_apply P φ v
    · rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨P, st⟩, hP⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Plane.affineImage_apply_symm P φ v
    · rfl

/-- The all-dimensional raw quotient/readout map commutes with affine ambient
automorphisms and the generic Raz--Safra affine action on plane-point samples. -/
theorem rawIndepPlanePointToRS97AllDim_affineEquiv {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (sample : RawIndepPlanePointSampleAllDim (F := F) d) :
    rawIndepPlanePointToRS97AllDim
        (rawIndepPlanePointAffineEquivAllDim φ v sample) =
      RazSafra.RS97PlaneSet.planePointAffineImage φ v
        (rawIndepPlanePointToRS97AllDim sample) := by
  classical
  rcases sample with ⟨⟨P, st⟩, hP⟩
  let hP' : (P.affineImage φ v).indep := Plane.affineImage_indep P φ v hP
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let x : Fin d → F := P.embed (st 0) (st 1)
  let hx : x ∈ S.1 := Plane.embed_mem_toRS97PlaneSetOfIndep P hP st
  let S' : RazSafra.RS97PlaneSet F d := RazSafra.RS97PlaneSet.affineImage S φ v
  let hx' : φ x + v ∈ S'.1 := RazSafra.RS97PlaneSet.affineImage_point_mem S φ v x hx
  have hS' : (P.affineImage φ v).toRS97PlaneSetOfIndep hP' = S' :=
    Plane.toRS97PlaneSetOfIndep_affineImage_eq_allDim P hP φ v
  have hleft_coord :
      (rawIndepPlanePointToRS97AllDim ⟨(P.affineImage φ v, st), hP'⟩).2 =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx' := by
    have hpoint :
        (P.affineImage φ v).embed (st 0) (st 1) = φ x + v :=
      Plane.affineImage_embed P φ v st
    change
      RazSafra.RS97PlaneSet.coordOfPoint
          ((P.affineImage φ v).toRS97PlaneSetOfIndep hP')
          ((P.affineImage φ v).embed (st 0) (st 1))
          (Plane.embed_mem_toRS97PlaneSetOfIndep (P.affineImage φ v) hP' st) =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx'
    exact RazSafra.RS97PlaneSet.coordOfPoint_congr_point hS' hpoint
      (Plane.embed_mem_toRS97PlaneSetOfIndep (P.affineImage φ v) hP' st) hx'
  have hright_coord :
      (RazSafra.RS97PlaneSet.planePointAffineImage φ v
          (rawIndepPlanePointToRS97AllDim ⟨(P, st), hP⟩)).2 =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx' := by
    have hchart_mem :
        (S.chart : RazSafra.AffPlane F d).pointAt
            (RazSafra.RS97PlaneSet.coordOfPoint S x hx) ∈ S.1 := by
      rw [RazSafra.RS97PlaneSet.coordOfPoint_spec S x hx]
      exact hx
    have hpoint :
        φ ((S.chart : RazSafra.AffPlane F d).pointAt
            (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) + v = φ x + v := by
      rw [RazSafra.RS97PlaneSet.coordOfPoint_spec S x hx]
    change
      RazSafra.RS97PlaneSet.coordOfPoint S'
          (φ ((S.chart : RazSafra.AffPlane F d).pointAt
            (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) + v)
          (RazSafra.RS97PlaneSet.affineImage_point_mem S φ v
            ((S.chart : RazSafra.AffPlane F d).pointAt
              (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) hchart_mem) =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx'
    exact RazSafra.RS97PlaneSet.coordOfPoint_congr_point rfl hpoint
      (RazSafra.RS97PlaneSet.affineImage_point_mem S φ v
        ((S.chart : RazSafra.AffPlane F d).pointAt
          (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) hchart_mem) hx'
  apply Prod.ext
  · change (P.affineImage φ v).toRS97PlaneSetOfIndep hP' = S'
    exact hS'
  · change
      (rawIndepPlanePointToRS97AllDim ⟨(P.affineImage φ v, st), hP'⟩).2 =
        (RazSafra.RS97PlaneSet.planePointAffineImage φ v
          (rawIndepPlanePointToRS97AllDim ⟨(P, st), hP⟩)).2
    rw [hleft_coord, hright_coord]

/-- Canonical all-dimensional section of the independent raw quotient map. -/
noncomputable def rs97PlanePointCanonicalRawIndepAllDim {d : ℕ}
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    RawIndepPlanePointSampleAllDim (F := F) d :=
  ⟨(((planeEquivAffPlane F d).symm
      (sample.1.chart : RazSafra.AffPlane F d)), sample.2),
    Plane.indep_of_rs97PlaneSet_chart sample.1⟩

/-- The all-dimensional canonical section is a right inverse to the raw
independent quotient/readout map. -/
theorem rawIndepPlanePointToRS97AllDim_canonicalRawIndep {d : ℕ}
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    rawIndepPlanePointToRS97AllDim
        (rs97PlanePointCanonicalRawIndepAllDim sample) = sample := by
  classical
  rcases sample with ⟨S, st⟩
  apply Prod.ext
  · exact Plane.toRS97PlaneSetOfIndep_chart_eq S
  · let Praw : Plane F d :=
      (planeEquivAffPlane F d).symm (S.chart : RazSafra.AffPlane F d)
    have hraw : Praw.indep := Plane.indep_of_rs97PlaneSet_chart S
    have hset : Praw.toRS97PlaneSetOfIndep hraw = S := by
      simpa [Praw, hraw] using Plane.toRS97PlaneSetOfIndep_chart_eq S
    have hpoint :
        Praw.embed (st 0) (st 1) = (S.chart : RazSafra.AffPlane F d).pointAt st := by
      rw [embed_eq_pointAt Praw (st 0) (st 1)]
      have hchart :
          planeEquivAffPlane F d Praw = (S.chart : RazSafra.AffPlane F d) := by
        simp [Praw]
      have heta : ![st 0, st 1] = st := by
        rw [← ite_eq_cons, fin2_eta st]
      rw [hchart, heta]
    have hcoord :
        RazSafra.RS97PlaneSet.coordOfPoint
            (Praw.toRS97PlaneSetOfIndep hraw) (Praw.embed (st 0) (st 1))
            (Plane.embed_mem_toRS97PlaneSetOfIndep Praw hraw st) = st := by
      have hxS : Praw.embed (st 0) (st 1) ∈ S.1 := by
        rw [← hset]
        exact Plane.embed_mem_toRS97PlaneSetOfIndep Praw hraw st
      have hcoordS :
          RazSafra.RS97PlaneSet.coordOfPoint S (Praw.embed (st 0) (st 1)) hxS = st := by
        apply RazSafra.RS97Plane.pointAt_injective S.chart
        rw [RazSafra.RS97PlaneSet.coordOfPoint_spec S (Praw.embed (st 0) (st 1)) hxS,
          hpoint]
      exact (RazSafra.RS97PlaneSet.coordOfPoint_congr_point hset rfl
        (Plane.embed_mem_toRS97PlaneSetOfIndep Praw hraw st) hxS).trans hcoordS
    simpa [rawIndepPlanePointToRS97AllDim, rs97PlanePointCanonicalRawIndepAllDim, Praw]
      using hcoord

omit [Fintype F] [DecidableEq F] in
theorem rawIndepPlanePointAffineEquivAllDim_symm_apply {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (sample : RawIndepPlanePointSampleAllDim (F := F) d) :
    rawIndepPlanePointAffineEquivAllDim φ.symm (-(φ.symm v))
        (rawIndepPlanePointAffineEquivAllDim φ v sample) = sample := by
  rcases sample with ⟨⟨P, st⟩, hP⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Plane.affineImage_symm_apply P φ v
  · rfl

omit [Fintype F] [DecidableEq F] in
theorem rawIndepPlanePointAffineEquivAllDim_apply_symm {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (sample : RawIndepPlanePointSampleAllDim (F := F) d) :
    rawIndepPlanePointAffineEquivAllDim φ v
        (rawIndepPlanePointAffineEquivAllDim φ.symm (-(φ.symm v)) sample) = sample := by
  rcases sample with ⟨⟨P, st⟩, hP⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Plane.affineImage_apply_symm P φ v
  · rfl

/-- Inverse affine actions cancel on all-dimensional genuine plane-point
samples.  This is proved through the canonical raw section and the raw
commutation theorem, avoiding any chart-choice algebra. -/
theorem rs97PlanePointAffineImageAllDim_symm_apply {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v))
        (RazSafra.RS97PlaneSet.planePointAffineImage φ v sample) = sample := by
  classical
  let raw := rs97PlanePointCanonicalRawIndepAllDim sample
  have hcanon : rawIndepPlanePointToRS97AllDim raw = sample :=
    rawIndepPlanePointToRS97AllDim_canonicalRawIndep sample
  have hcomm :
      rawIndepPlanePointToRS97AllDim (rawIndepPlanePointAffineEquivAllDim φ v raw) =
        RazSafra.RS97PlaneSet.planePointAffineImage φ v sample := by
    rw [rawIndepPlanePointToRS97AllDim_affineEquiv φ v raw, hcanon]
  have hinv :
      rawIndepPlanePointToRS97AllDim
          (rawIndepPlanePointAffineEquivAllDim φ.symm (-(φ.symm v))
            (rawIndepPlanePointAffineEquivAllDim φ v raw)) =
        RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v))
          (rawIndepPlanePointToRS97AllDim (rawIndepPlanePointAffineEquivAllDim φ v raw)) :=
    rawIndepPlanePointToRS97AllDim_affineEquiv φ.symm (-(φ.symm v))
      (rawIndepPlanePointAffineEquivAllDim φ v raw)
  calc
    RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v))
        (RazSafra.RS97PlaneSet.planePointAffineImage φ v sample)
        = RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v))
            (rawIndepPlanePointToRS97AllDim (rawIndepPlanePointAffineEquivAllDim φ v raw)) := by
          rw [hcomm]
    _ = rawIndepPlanePointToRS97AllDim
            (rawIndepPlanePointAffineEquivAllDim φ.symm (-(φ.symm v))
              (rawIndepPlanePointAffineEquivAllDim φ v raw)) := hinv.symm
    _ = rawIndepPlanePointToRS97AllDim raw := by
          rw [rawIndepPlanePointAffineEquivAllDim_symm_apply]
    _ = sample := hcanon

/-- The all-dimensional independent raw quotient fibers. -/
abbrev RawIndepPlanePointFiberAllDim {d : ℕ}
    (target : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :=
  {raw : RawIndepPlanePointSampleAllDim (F := F) d //
    rawIndepPlanePointToRS97AllDim raw = target}

/-- Affine transport identifies all-dimensional raw independent fibers over
affine-related genuine plane-point samples. -/
noncomputable def rawIndepPlanePointFiberAffineEquivAllDim {d : ℕ}
    {source target : RazSafra.RS97PlaneSet F d × (Fin 2 → F)}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (hφv : RazSafra.RS97PlaneSet.planePointAffineImage φ v source = target) :
    RawIndepPlanePointFiberAllDim (F := F) source ≃
      RawIndepPlanePointFiberAllDim (F := F) target where
  toFun raw :=
    ⟨rawIndepPlanePointAffineEquivAllDim φ v raw.1, by
      calc
        rawIndepPlanePointToRS97AllDim
            (rawIndepPlanePointAffineEquivAllDim φ v raw.1)
            = RazSafra.RS97PlaneSet.planePointAffineImage φ v
                (rawIndepPlanePointToRS97AllDim raw.1) :=
              rawIndepPlanePointToRS97AllDim_affineEquiv φ v raw.1
        _ = RazSafra.RS97PlaneSet.planePointAffineImage φ v source := by
              rw [raw.2]
        _ = target := hφv⟩
  invFun raw :=
    ⟨rawIndepPlanePointAffineEquivAllDim φ.symm (-(φ.symm v)) raw.1, by
      have htarget_inv :
          RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v)) target =
            source := by
        rw [← hφv]
        exact rs97PlanePointAffineImageAllDim_symm_apply φ v source
      calc
        rawIndepPlanePointToRS97AllDim
            (rawIndepPlanePointAffineEquivAllDim φ.symm (-(φ.symm v)) raw.1)
            = RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v))
                (rawIndepPlanePointToRS97AllDim raw.1) :=
              rawIndepPlanePointToRS97AllDim_affineEquiv φ.symm (-(φ.symm v)) raw.1
        _ = RazSafra.RS97PlaneSet.planePointAffineImage φ.symm (-(φ.symm v)) target := by
              rw [raw.2]
        _ = source := htarget_inv⟩
  left_inv raw := by
    apply Subtype.ext
    exact rawIndepPlanePointAffineEquivAllDim_symm_apply φ v raw.1
  right_inv raw := by
    apply Subtype.ext
    exact rawIndepPlanePointAffineEquivAllDim_apply_symm φ v raw.1

/-- Every genuine all-dimensional plane-point sample has a nonempty fiber under
the independent raw quotient map. -/
theorem rawIndepPlanePointFiberAllDim_nonempty {d : ℕ}
    (target : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    Nonempty (RawIndepPlanePointFiberAllDim (F := F) target) :=
  ⟨⟨rs97PlanePointCanonicalRawIndepAllDim target,
    rawIndepPlanePointToRS97AllDim_canonicalRawIndep target⟩⟩

/-- The all-dimensional raw independent quotient fibers all have the same
cardinality. -/
theorem rawIndepPlanePointFiberAllDim_card_eq {d : ℕ}
    (source target : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    Fintype.card (RawIndepPlanePointFiberAllDim (F := F) source) =
      Fintype.card (RawIndepPlanePointFiberAllDim (F := F) target) := by
  rcases RazSafra.RS97PlaneSet.exists_planePointAffineImage_eq source target with
    ⟨φ, v, hφv⟩
  exact Fintype.card_congr (rawIndepPlanePointFiberAffineEquivAllDim φ v hφv)

/-- The all-dimensional independent raw chart quotient/readout map transports
uniform probability exactly to the genuine `RS97PlaneSet × F²` sampler. -/
theorem rawIndepPlanePointToRS97AllDim_eventProb_eq {d : ℕ}
    [Nonempty (RazSafra.RS97PlaneSet F d)]
    (E : RazSafra.RS97PlaneSet F d × (Fin 2 → F) → Prop) :
    Probability.eventProb
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          E (rawIndepPlanePointToRS97AllDim raw)) =
      Probability.eventProb E := by
  classical
  let Target := RazSafra.RS97PlaneSet F d × (Fin 2 → F)
  let γ₀ : Target := Classical.choice inferInstance
  let fiberCard : ℕ :=
    Fintype.card {raw : RawIndepPlanePointSampleAllDim (F := F) d //
      rawIndepPlanePointToRS97AllDim raw = γ₀}
  have hfiber_pos : 0 < fiberCard := by
    dsimp [fiberCard]
    exact Fintype.card_pos_iff.mpr
      (rawIndepPlanePointFiberAllDim_nonempty (F := F) γ₀)
  have hfiber :
      ∀ γ : Target,
        Fintype.card {raw : RawIndepPlanePointSampleAllDim (F := F) d //
          rawIndepPlanePointToRS97AllDim raw = γ} = fiberCard := by
    intro γ
    dsimp [fiberCard]
    exact rawIndepPlanePointFiberAllDim_card_eq (F := F) γ γ₀
  exact RazSafra.RS97PlaneSet.eventProb_comp_eq_of_fiber_card_const_pos
    (f := rawIndepPlanePointToRS97AllDim (F := F) (d := d)) E hfiber_pos hfiber

/-- On any independent raw chart, restriction to the all-dimensional induced raw
prover is equivalent to restriction to the original geometric `RS97PlaneSet`
table. -/
theorem restrictsToPlaneLDF_rechartPlaneProverAllDim_iff_of_indep
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (f : LDF F d r) (P : Plane F d) (hP : P.indep) :
    restrictsToPlaneLDF f (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) P ↔
      (P.toRS97PlaneSetOfIndep hP).restrictsTo T (ldfEquivEncoding F d r f) := by
  classical
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  constructor
  · intro hraw st
    let x : Fin d → F := (S.chart : RazSafra.AffPlane F d).pointAt st
    have hxS : x ∈ S.1 := by
      rw [← RazSafra.RS97PlaneSet.chart_points S, RazSafra.AffPlane.mem_points]
      exact ⟨st, rfl⟩
    have hxRaw : x ∈ (planeEquivAffPlane F d P).points := by
      simpa [S] using hxS
    rcases (RazSafra.AffPlane.mem_points (planeEquivAffPlane F d P) x).mp hxRaw with
      ⟨uv, huv⟩
    have hparam : (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) = uv :=
      fin2_eta uv
    have heta : ![uv 0, uv 1] = uv := by
      rw [← ite_eq_cons, hparam]
    have hembed : P.embed (uv 0) (uv 1) = x := by
      calc
        P.embed (uv 0) (uv 1)
            = (planeEquivAffPlane F d P).pointAt ![uv 0, uv 1] :=
              embed_eq_pointAt P (uv 0) (uv 1)
        _ = (planeEquivAffPlane F d P).pointAt uv := by rw [heta]
        _ = x := huv
    have hraw_eval :
        f.eval x = (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval uv := by
      calc
        f.eval x
            = f.eval (P.embed (uv 0) (uv 1)) := by rw [hembed]
        _ = (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval
              (fun i : Fin 2 => if i = 0 then uv 0 else uv 1) :=
              hraw (uv 0) (uv 1)
        _ = (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval uv := by
              rw [hparam]
    have hprover_eval :
        (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval uv =
          MvPolynomial.eval x
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
      rw [rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep T r hTdeg P hP uv]
      rw [huv]
    have hlocal :=
      (rs97PlaneSetLocalExtensionAllDim_restrictsTo T r hTdeg S) st
    change MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt st) f.poly =
      MvPolynomial.eval st (T S)
    calc
      MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt st) f.poly
          = f.eval x := rfl
      _ = (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval uv := hraw_eval
      _ = MvPolynomial.eval x
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) :=
            hprover_eval
      _ = MvPolynomial.eval st (T S) := hlocal
  · intro hS s t
    let uv : Fin 2 → F := fun i => if i = 0 then s else t
    let x : Fin d → F := P.embed s t
    have hparam : (fun i : Fin 2 => if i = 0 then s else t) = uv := rfl
    have heta : ![s, t] = uv := by
      rw [← ite_eq_cons]
    have hraw_point : (planeEquivAffPlane F d P).pointAt uv = x := by
      calc
        (planeEquivAffPlane F d P).pointAt uv
            = (planeEquivAffPlane F d P).pointAt ![s, t] := by rw [heta]
        _ = P.embed s t := by rw [← embed_eq_pointAt P s t]
        _ = x := rfl
    have hxRaw : x ∈ (planeEquivAffPlane F d P).points := by
      rw [RazSafra.AffPlane.mem_points]
      exact ⟨uv, hraw_point⟩
    have hxS : x ∈ S.1 := by
      simpa [S] using hxRaw
    have hxChart : x ∈ (S.chart : RazSafra.AffPlane F d).points := by
      simpa [RazSafra.RS97PlaneSet.chart_points S] using hxS
    rcases (RazSafra.AffPlane.mem_points (S.chart : RazSafra.AffPlane F d) x).mp
        hxChart with ⟨st, hst⟩
    have hTable := hS st
    have hlocal :=
      (rs97PlaneSetLocalExtensionAllDim_restrictsTo T r hTdeg S) st
    have hprover_eval :
        (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval uv =
          MvPolynomial.eval x
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
      rw [rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep T r hTdeg P hP uv]
      rw [hraw_point]
    rw [hparam]
    calc
      f.eval x
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt st) f.poly := by
            rw [hst]
            rfl
      _ = MvPolynomial.eval st (T S) := hTable
      _ = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt st)
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
            rw [hlocal]
      _ = MvPolynomial.eval x
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
            rw [hst]
      _ = (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval uv := hprover_eval.symm

/-- Pointwise raw `Err₁` for the all-dimensional induced prover, expressed
through the geometric quotient plane and the local ambient extension. -/
theorem spErr1planeAt_rechartPlaneProverAllDim_iff_localExtension_of_indep
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) (P : Plane F d) (hP : P.indep)
    (st : Fin 2 → F) :
    spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ P st ↔
      MvPolynomial.eval (P.embed (st 0) (st 1))
          ((rs97PlaneSetLocalExtensionAllDim T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F d r) :
              MvPolynomial (Fin d) F) =
        a (P.embed (st 0) (st 1)) ∧
      ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
        (P.toRS97PlaneSetOfIndep hP).restrictsTo T (ldfEquivEncoding F d r f) := by
  classical
  have heta : ![st 0, st 1] = st := by
    rw [← ite_eq_cons, fin2_eta st]
  have hpoint :
      (planeEquivAffPlane F d P).pointAt st = P.embed (st 0) (st 1) := by
    calc
      (planeEquivAffPlane F d P).pointAt st
          = (planeEquivAffPlane F d P).pointAt ![st 0, st 1] := by rw [heta]
      _ = P.embed (st 0) (st 1) := by rw [← embed_eq_pointAt P (st 0) (st 1)]
  have heval :
      (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg P).eval st =
        MvPolynomial.eval (P.embed (st 0) (st 1))
          ((rs97PlaneSetLocalExtensionAllDim T r hTdeg
            (P.toRS97PlaneSetOfIndep hP) : RazSafra.RS97Encoding F d r) :
              MvPolynomial (Fin d) F) := by
    rw [rs97PlaneSetRechartPlaneProverAllDim_eval_of_indep T r hTdeg P hP st]
    rw [hpoint]
  have hrestrict :
      (∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          restrictsToPlaneLDF f (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) P) ↔
        ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          (P.toRS97PlaneSetOfIndep hP).restrictsTo T (ldfEquivEncoding F d r f) := by
    constructor
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (restrictsToPlaneLDF_rechartPlaneProverAllDim_iff_of_indep T hTdeg f P hP).1
          hfrest⟩
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (restrictsToPlaneLDF_rechartPlaneProverAllDim_iff_of_indep T hTdeg f P hP).2
          hfrest⟩
  unfold spErr1planeAt
  rw [heval, hrestrict]

/-- All-dimensional raw-chart pullback of the table-level Claim 4.12 `Err₁`
event. -/
def rawRechartSpErr1PlanePointTableAllDim {d r : ℕ}
    (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) (ρ : ℝ)
    (sample : Plane F d × (Fin 2 → F)) : Prop :=
  ∃ S : RazSafra.RS97PlaneSet F d,
    (planeEquivAffPlane F d sample.1).points = S.1 ∧
      MvPolynomial.eval (sample.1.embed (sample.2 0) (sample.2 1))
          ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
            RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) =
        a (sample.1.embed (sample.2 0) (sample.2 1)) ∧
      ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
        S.restrictsTo T (ldfEquivEncoding F d r f)

instance {d r : ℕ} (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) (ρ : ℝ) :
    DecidablePred (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ) := fun _ =>
  Classical.dec _

/-- On independent raw charts, the all-dimensional raw pullback event is exactly
the `Err₁` event for the all-dimensional recharted prover. -/
theorem rawRechartSpErr1PlanePointTableAllDim_iff_spErr1planeAt_of_indep
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) (P : Plane F d) (hP : P.indep)
    (st : Fin 2 → F) :
    rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ (P, st) ↔
      spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ P st := by
  constructor
  · rintro ⟨S, hSpoints, hlocal⟩
    have hS : S = P.toRS97PlaneSetOfIndep hP := by
      apply Subtype.ext
      rw [Plane.toRS97PlaneSetOfIndep_val]
      exact hSpoints.symm
    subst S
    exact (spErr1planeAt_rechartPlaneProverAllDim_iff_localExtension_of_indep
      T hTdeg a ρ P hP st).2 hlocal
  · intro hraw
    refine ⟨P.toRS97PlaneSetOfIndep hP, rfl, ?_⟩
    exact (spErr1planeAt_rechartPlaneProverAllDim_iff_localExtension_of_indep
      T hTdeg a ρ P hP st).1 hraw

/-- The table `Err₁` event can be read at an ambient point of the sampled plane
using the all-dimensional canonical local extension. -/
theorem rs97SpErr1PlanePointTableAllDim_iff_localExtension_at
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) (S : RazSafra.RS97PlaneSet F d)
    (x : Fin d → F) (hx : x ∈ S.1) :
    rs97SpErr1PlanePointTable d r a T ρ
        (S, RazSafra.RS97PlaneSet.coordOfPoint S x hx) ↔
      MvPolynomial.eval x
          ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
            RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) =
        a x ∧
      ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
        S.restrictsTo T (ldfEquivEncoding F d r f) := by
  classical
  let st : Fin 2 → F := RazSafra.RS97PlaneSet.coordOfPoint S x hx
  have hpoint : (S.chart : RazSafra.AffPlane F d).pointAt st = x :=
    RazSafra.RS97PlaneSet.coordOfPoint_spec S x hx
  have hlocal := rs97PlaneSetLocalExtensionAllDim_restrictsTo T r hTdeg S st
  unfold rs97SpErr1PlanePointTable RazSafra.rs97PlaneSetPlanePointAccepts
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    calc
      MvPolynomial.eval x
          ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
            RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F)
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt st)
              ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
                RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
            rw [hpoint]
      _ = MvPolynomial.eval st (T S) := hlocal
      _ = a x := by
            rw [hpoint] at h
            exact h.1
  · intro h
    refine ⟨?_, h.2⟩
    calc
      MvPolynomial.eval st (T S)
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt st)
              ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
                RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := hlocal.symm
      _ = MvPolynomial.eval x
              ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
                RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) := by
            rw [hpoint]
      _ = a x := h.1
      _ = a ((S.chart : RazSafra.AffPlane F d).pointAt st) := by
            rw [hpoint]

/-- On an independent raw chart, the all-dimensional raw pullback event is the
geometric table event read at the same ambient point. -/
theorem rawRechartSpErr1PlanePointTableAllDim_iff_rs97SpErr1PlanePointTable_of_indep
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) (P : Plane F d) (hP : P.indep)
    (st : Fin 2 → F) :
    let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
    let x : Fin d → F := P.embed (st 0) (st 1)
    rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ (P, st) ↔
      rs97SpErr1PlanePointTable d r a T ρ
        (S, RazSafra.RS97PlaneSet.coordOfPoint S x
          (Plane.embed_mem_toRS97PlaneSetOfIndep P hP st)) := by
  classical
  dsimp only
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let x : Fin d → F := P.embed (st 0) (st 1)
  have hx : x ∈ S.1 := Plane.embed_mem_toRS97PlaneSetOfIndep P hP st
  have hraw_local :
      rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ (P, st) ↔
        MvPolynomial.eval x
            ((rs97PlaneSetLocalExtensionAllDim T r hTdeg S :
              RazSafra.RS97Encoding F d r) : MvPolynomial (Fin d) F) =
          a x ∧
        ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          S.restrictsTo T (ldfEquivEncoding F d r f) := by
    exact (rawRechartSpErr1PlanePointTableAllDim_iff_spErr1planeAt_of_indep
      T hTdeg a ρ P hP st).trans
        (spErr1planeAt_rechartPlaneProverAllDim_iff_localExtension_of_indep
          T hTdeg a ρ P hP st)
  exact hraw_local.trans
    (rs97SpErr1PlanePointTableAllDim_iff_localExtension_at T hTdeg a ρ S x hx).symm

/-- The all-dimensional raw pullback event is exactly the pullback of the
genuine `RS97PlaneSet × F²` table event along the independent raw quotient map. -/
theorem rawIndepPlanePointToRS97AllDim_rawRechart_iff_table
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (sample : RawIndepPlanePointSampleAllDim (F := F) d) :
    rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ sample.1 ↔
      rs97SpErr1PlanePointTable d r a T ρ
        (rawIndepPlanePointToRS97AllDim sample) := by
  rcases sample with ⟨⟨P, st⟩, hP⟩
  exact rawRechartSpErr1PlanePointTableAllDim_iff_rs97SpErr1PlanePointTable_of_indep
    T hTdeg a ρ P hP st

/-- Probability-level all-dimensional raw quotient/counting transport for the
`Err₁` table event. -/
theorem rawIndepPlanePointAllDim_rawRechart_eventProb_eq_table
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ raw.1) =
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) := by
  calc
    Probability.eventProb
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ raw.1)
        = Probability.eventProb
            (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
              rs97SpErr1PlanePointTable d r a T ρ
                (rawIndepPlanePointToRS97AllDim raw)) := by
          refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
          intro raw
          exact rawIndepPlanePointToRS97AllDim_rawRechart_iff_table T hTdeg a ρ raw
    _ = Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) :=
          rawIndepPlanePointToRS97AllDim_eventProb_eq
            (rs97SpErr1PlanePointTable d r a T ρ)

/-! ### All-dimensional raw-chart degeneracy loss -/

/-- Linear independence of an ordered pair of direction vectors in `F^d`. -/
def DirectionPairIndepAllDim {d : ℕ} (dirs : (Fin d → F) × (Fin d → F)) : Prop :=
  ∀ a b : F, (∀ i, a * dirs.1 i + b * dirs.2 i = 0) → a = 0 ∧ b = 0

/-- Parameters covering ordered dependent direction pairs in `F^d`. -/
abbrev DependentDirectionPairParamAllDim (F : Type*) [Zero F] (d : ℕ) :=
  (Fin d → F) ⊕ ((Fin d → F) × F)

/-- A dependent direction pair generated from `DependentDirectionPairParamAllDim`. -/
def dependentDirectionPairAllDim {d : ℕ} :
    DependentDirectionPairParamAllDim F d →
      {dirs : (Fin d → F) × (Fin d → F) // ¬ DirectionPairIndepAllDim (F := F) dirs}
  | Sum.inl w =>
      ⟨(0, w), by
        intro hindep
        have hcomb : ∀ i, (1 : F) * (0 : Fin d → F) i + 0 * w i = 0 := by
          intro i
          simp
        have h := hindep 1 0 hcomb
        exact one_ne_zero h.1⟩
  | Sum.inr data =>
      ⟨(data.1, fun i => data.2 * data.1 i), by
        intro hindep
        have hcomb :
            ∀ i, (-data.2) * data.1 i + 1 * (fun i => data.2 * data.1 i) i = 0 := by
          intro i
          ring
        have h := hindep (-data.2) 1 hcomb
        exact one_ne_zero h.2⟩

omit [Fintype F] in
/-- Every dependent ordered direction pair in `F^d` is generated by
`DependentDirectionPairParamAllDim`. -/
theorem dependentDirectionPairAllDim_surjective {d : ℕ} :
    Function.Surjective (dependentDirectionPairAllDim (F := F) (d := d)) := by
  classical
  intro dirs
  rcases dirs with ⟨dirs, hdep⟩
  rcases dirs with ⟨u, w⟩
  rw [DirectionPairIndepAllDim] at hdep
  push Not at hdep
  obtain ⟨a, b, hcomb, hnontriv⟩ := hdep
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha
      exact hnontriv ha hb
    have hu : u = 0 := by
      ext i
      have hi := hcomb i
      simp [hb, ha] at hi
      exact hi
    refine ⟨Sum.inl w, ?_⟩
    apply Subtype.ext
    simp [dependentDirectionPairAllDim, hu]
  · refine ⟨Sum.inr (u, -(b⁻¹ * a)), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext i
      have hi := hcomb i
      have hbwi : b * w i = -(a * u i) := by
        linear_combination hi
      calc
        (-(b⁻¹ * a)) * u i = b⁻¹ * (-(a * u i)) := by ring
        _ = b⁻¹ * (b * w i) := by rw [hbwi]
        _ = w i := by
          rw [← mul_assoc, inv_mul_cancel₀ hb]
          simp

omit [DecidableEq F] in
/-- The parameter space for dependent ordered direction pairs in `F^d` has size
`|F|^d + |F|^(d+1)`. -/
theorem card_dependentDirectionPairParamAllDim_eq (d : ℕ) :
    Fintype.card (DependentDirectionPairParamAllDim F d) =
      Fintype.card F ^ d + Fintype.card F ^ (d + 1) := by
  classical
  simp [DependentDirectionPairParamAllDim, Nat.pow_succ, Nat.mul_comm]

omit [DecidableEq F] in
/-- For `|F| ≥ 2` and `d ≥ 3`, `|F| + 1 ≤ |F|^(d-1)`. -/
theorem card_add_one_le_pow_pred_of_three_le (d : ℕ) (hd : 3 ≤ d) :
    Fintype.card F + 1 ≤ Fintype.card F ^ (d - 1) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq_one : 1 ≤ q := by omega
  have hpow_ge_sq : q ^ 2 ≤ q ^ (d - 1) :=
    Nat.pow_le_pow_right hq_one (by omega)
  have hq_add : q + 1 ≤ q ^ 2 := by
    nlinarith
  exact hq_add.trans hpow_ge_sq

/--
A random ordered pair of direction vectors in `F^d`, `d ≥ 3`, is dependent with
probability at most `1 / |F|`.
-/
theorem eventProb_directionPair_not_indep_le_inv_card_allDim {d : ℕ} (hd : 3 ≤ d) :
    Probability.eventProb (fun dirs : (Fin d → F) × (Fin d → F) =>
      ¬ DirectionPairIndepAllDim (F := F) dirs) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  have hsurj := dependentDirectionPairAllDim_surjective (F := F) (d := d)
  have hcard_sub :
      Fintype.card
        {dirs : (Fin d → F) × (Fin d → F) //
          ¬ DirectionPairIndepAllDim (F := F) dirs} ≤
        Fintype.card (DependentDirectionPairParamAllDim F d) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter :
      (Finset.univ.filter (fun dirs : (Fin d → F) × (Fin d → F) =>
        ¬ DirectionPairIndepAllDim (F := F) dirs)).card ≤
          Fintype.card (DependentDirectionPairParamAllDim F d) := by
    rw [← Fintype.card_subtype (fun dirs : (Fin d → F) × (Fin d → F) =>
      ¬ DirectionPairIndepAllDim (F := F) dirs)]
    exact hcard_sub
  rw [DHK.eventProb_eq_card_filter_div]
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le :
      ((Finset.univ.filter (fun dirs : (Fin d → F) × (Fin d → F) =>
        ¬ DirectionPairIndepAllDim (F := F) dirs)).card : ℝ) ≤
          (Fintype.card (DependentDirectionPairParamAllDim F d) : ℝ) := by
    exact_mod_cast hfilter
  have hparam_eq :
      (Fintype.card (DependentDirectionPairParamAllDim F d) : ℝ) =
        ((Fintype.card F ^ d + Fintype.card F ^ (d + 1) : ℕ) : ℝ) := by
    rw [card_dependentDirectionPairParamAllDim_eq (F := F) d]
  have hcard_dirs :
      Fintype.card ((Fin d → F) × (Fin d → F)) = Fintype.card F ^ (2 * d) := by
    simp
    rw [← pow_add]
    congr 1
    omega
  rw [hcard_dirs]
  have hfirst :
      ((Finset.univ.filter (fun dirs : (Fin d → F) × (Fin d → F) =>
        ¬ DirectionPairIndepAllDim (F := F) dirs)).card : ℝ) /
          ((Fintype.card F ^ (2 * d) : ℕ) : ℝ) ≤
        ((Fintype.card F ^ d + Fintype.card F ^ (d + 1) : ℕ) : ℝ) /
          ((Fintype.card F ^ (2 * d) : ℕ) : ℝ) := by
    rw [← hparam_eq]
    exact div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
  have hsecond :
      ((Fintype.card F ^ d + Fintype.card F ^ (d + 1) : ℕ) : ℝ) /
          ((Fintype.card F ^ (2 * d) : ℕ) : ℝ) ≤
        1 / (Fintype.card F : ℝ) := by
    let q := Fintype.card F
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hFpos_nat
    have hdpos : 0 < d := by omega
    have hpow_nonzero : (q : ℝ) ^ d ≠ 0 := by positivity
    have hq_nonzero : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hrewrite :
        (((q ^ d + q ^ (d + 1) : ℕ) : ℝ) /
            ((q ^ (2 * d) : ℕ) : ℝ)) =
          ((q : ℝ) + 1) / ((q : ℝ) ^ d) := by
      have hpow_succ : ((q ^ (d + 1) : ℕ) : ℝ) = (q : ℝ) ^ d * (q : ℝ) := by
        rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_pow]
      rw [Nat.cast_add, Nat.cast_pow, hpow_succ, Nat.cast_pow]
      have hden : (q : ℝ) ^ (2 * d) = ((q : ℝ) ^ d) * ((q : ℝ) ^ d) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hden]
      field_simp [hpow_nonzero]
      ring
    rw [hrewrite]
    have htarget_nat : q + 1 ≤ q ^ (d - 1) :=
      card_add_one_le_pow_pred_of_three_le (F := F) d hd
    have htarget_real : (q : ℝ) + 1 ≤ (q : ℝ) ^ (d - 1) := by
      exact_mod_cast htarget_nat
    have hpow_split : (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
      calc
        (q : ℝ) ^ d = (q : ℝ) ^ (d - 1 + 1) := by
          congr 1
          omega
        _ = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
          rw [pow_succ]
    rw [hpow_split]
    change ((q : ℝ) + 1) / ((q : ℝ) ^ (d - 1) * (q : ℝ)) ≤ 1 / (q : ℝ)
    have hden_pos : 0 < (q : ℝ) ^ (d - 1) * (q : ℝ) :=
      mul_pos (pow_pos hqpos _) hqpos
    rw [div_le_iff₀ hden_pos]
    have hmul :
        (1 / (q : ℝ)) * ((q : ℝ) ^ (d - 1) * (q : ℝ)) =
          (q : ℝ) ^ (d - 1) := by
      field_simp [hq_nonzero]
    rw [hmul]
    exact htarget_real
  exact hfirst.trans hsecond

/-- Parameters covering affine-plane charts in `F^d` with dependent directions. -/
abbrev NonindepAffPlaneParamAllDim (F : Type*) [Zero F] (d : ℕ) :=
  (Fin d → F) × DependentDirectionPairParamAllDim F d

/-- The affine plane generated from a base point and a dependent direction-pair parameter. -/
def nonindepAffPlaneParamAllDim {d : ℕ} :
    NonindepAffPlaneParamAllDim F d → {p : RazSafra.AffPlane F d // ¬ p.Indep}
  | data =>
      let dirs := dependentDirectionPairAllDim (F := F) (d := d) data.2
      ⟨{ base := data.1, dir1 := dirs.1.1, dir2 := dirs.1.2 }, by
        simpa [RazSafra.AffPlane.Indep, DirectionPairIndepAllDim] using dirs.2⟩

omit [Fintype F] in
/-- Every affine-plane chart in `F^d` with dependent directions is generated by
`NonindepAffPlaneParamAllDim`. -/
theorem nonindepAffPlaneParamAllDim_surjective {d : ℕ} :
    Function.Surjective (nonindepAffPlaneParamAllDim (F := F) (d := d)) := by
  intro p
  rcases p with ⟨p, hp⟩
  have hdep : ¬ DirectionPairIndepAllDim (F := F) (p.dir1, p.dir2) := by
    simpa [RazSafra.AffPlane.Indep, DirectionPairIndepAllDim] using hp
  obtain ⟨data, hdata⟩ :=
    dependentDirectionPairAllDim_surjective (F := F) (d := d) ⟨(p.dir1, p.dir2), hdep⟩
  refine ⟨(p.base, data), ?_⟩
  apply Subtype.ext
  apply (RazSafra.AffPlane.equivProd F d).injective
  simp [RazSafra.AffPlane.equivProd, nonindepAffPlaneParamAllDim]
  exact congrArg Subtype.val hdata

omit [DecidableEq F] in
/-- The all-dimensional parameter space for affine planes with dependent
directions has size `|F|^d * (|F|^d + |F|^(d+1))`. -/
theorem card_nonindepAffPlaneParamAllDim_eq (d : ℕ) :
    Fintype.card (NonindepAffPlaneParamAllDim F d) =
      Fintype.card F ^ d *
        (Fintype.card F ^ d + Fintype.card F ^ (d + 1)) := by
  classical
  simp [NonindepAffPlaneParamAllDim, card_dependentDirectionPairParamAllDim_eq (F := F) d]

/--
A random raw affine-plane chart in `F^d`, `d ≥ 3`, is degenerate with
probability at most `1 / |F|`.
-/
theorem eventProb_affPlane_not_indep_le_inv_card_allDim {d : ℕ} (hd : 3 ≤ d) :
    Probability.eventProb (fun p : RazSafra.AffPlane F d => ¬ p.Indep) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  have hsurj := nonindepAffPlaneParamAllDim_surjective (F := F) (d := d)
  have hcard_sub : Fintype.card {p : RazSafra.AffPlane F d // ¬ p.Indep} ≤
      Fintype.card (NonindepAffPlaneParamAllDim F d) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter : (Finset.univ.filter (fun p : RazSafra.AffPlane F d => ¬ p.Indep)).card ≤
      Fintype.card (NonindepAffPlaneParamAllDim F d) := by
    rw [← Fintype.card_subtype (fun p : RazSafra.AffPlane F d => ¬ p.Indep)]
    exact hcard_sub
  rw [DHK.eventProb_eq_card_filter_div]
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le : ((Finset.univ.filter
      (fun p : RazSafra.AffPlane F d => ¬ p.Indep)).card : ℝ) ≤
        (Fintype.card (NonindepAffPlaneParamAllDim F d) : ℝ) := by
    exact_mod_cast hfilter
  have hparam_eq :
      (Fintype.card (NonindepAffPlaneParamAllDim F d) : ℝ) =
        ((Fintype.card F ^ d *
          (Fintype.card F ^ d + Fintype.card F ^ (d + 1)) : ℕ) : ℝ) := by
    rw [card_nonindepAffPlaneParamAllDim_eq (F := F) d]
  have hcard_aff :
      Fintype.card (RazSafra.AffPlane F d) = Fintype.card F ^ (3 * d) := by
    rw [Fintype.card_congr (RazSafra.AffPlane.equivProd F d)]
    simp
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hcard_aff]
  have hfirst :
      ((Finset.univ.filter (fun p : RazSafra.AffPlane F d => ¬ p.Indep)).card : ℝ) /
          ((Fintype.card F ^ (3 * d) : ℕ) : ℝ) ≤
        ((Fintype.card F ^ d *
          (Fintype.card F ^ d + Fintype.card F ^ (d + 1)) : ℕ) : ℝ) /
          ((Fintype.card F ^ (3 * d) : ℕ) : ℝ) := by
    rw [← hparam_eq]
    exact div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
  have hsecond :
      ((Fintype.card F ^ d *
          (Fintype.card F ^ d + Fintype.card F ^ (d + 1)) : ℕ) : ℝ) /
          ((Fintype.card F ^ (3 * d) : ℕ) : ℝ) ≤
        1 / (Fintype.card F : ℝ) := by
    let q := Fintype.card F
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hFpos_nat
    have hdpos : 0 < d := by omega
    have hq_nonzero : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hpow_nonzero : (q : ℝ) ^ d ≠ 0 := by positivity
    have hrewrite :
        (((q ^ d * (q ^ d + q ^ (d + 1)) : ℕ) : ℝ) /
            ((q ^ (3 * d) : ℕ) : ℝ)) =
          ((q : ℝ) + 1) / ((q : ℝ) ^ d) := by
      have hpow_succ : ((q ^ (d + 1) : ℕ) : ℝ) = (q : ℝ) ^ d * (q : ℝ) := by
        rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_pow]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, hpow_succ, Nat.cast_pow]
      have hden : (q : ℝ) ^ (3 * d) =
          ((q : ℝ) ^ d) * (((q : ℝ) ^ d) * ((q : ℝ) ^ d)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hden]
      field_simp [hpow_nonzero]
      ring
    rw [hrewrite]
    have htarget_nat : q + 1 ≤ q ^ (d - 1) :=
      card_add_one_le_pow_pred_of_three_le (F := F) d hd
    have htarget_real : (q : ℝ) + 1 ≤ (q : ℝ) ^ (d - 1) := by
      exact_mod_cast htarget_nat
    have hpow_split : (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
      calc
        (q : ℝ) ^ d = (q : ℝ) ^ (d - 1 + 1) := by
          congr 1
          omega
        _ = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
          rw [pow_succ]
    rw [hpow_split]
    change ((q : ℝ) + 1) / ((q : ℝ) ^ (d - 1) * (q : ℝ)) ≤ 1 / (q : ℝ)
    have hden_pos : 0 < (q : ℝ) ^ (d - 1) * (q : ℝ) :=
      mul_pos (pow_pos hqpos _) hqpos
    rw [div_le_iff₀ hden_pos]
    have hmul :
        (1 / (q : ℝ)) * ((q : ℝ) ^ (d - 1) * (q : ℝ)) =
          (q : ℝ) ^ (d - 1) := by
      field_simp [hq_nonzero]
    rw [hmul]
    exact htarget_real
  exact hfirst.trans hsecond

/-- A uniformly sampled raw `Plane` chart in dimension `d ≥ 3` is non-genuine
with probability at most `1 / |F|`. -/
theorem plane_not_indep_eventProb_le_inv_card_allDim {d : ℕ} (hd : 3 ≤ d) :
    Probability.eventProb (fun P : Plane F d => ¬ P.indep) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  rw [show (fun P : Plane F d => ¬ P.indep) =
        (fun P => (fun p : RazSafra.AffPlane F d => ¬ p.Indep)
          (planeEquivAffPlane F d P)) from rfl,
      DHK.eventProb_comp_equiv (planeEquivAffPlane F d)
        (fun p : RazSafra.AffPlane F d => ¬ p.Indep)]
  exact eventProb_affPlane_not_indep_le_inv_card_allDim (F := F) hd

/-- The same all-dimensional degeneracy loss for the raw plane-point sampler. -/
theorem planePoint_not_indep_eventProb_le_inv_card_allDim {d : ℕ} (hd : 3 ≤ d) :
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) => ¬ sample.1.indep) ≤
      1 / (Fintype.card F : ℝ) := by
  rw [DHK.eventProb_fst (fun P : Plane F d => ¬ P.indep)]
  exact plane_not_indep_eventProb_le_inv_card_allDim (F := F) hd

/-- Any raw plane-point event in dimension `d ≥ 3` is bounded by its mass on
genuine raw charts plus the explicit non-genuine chart loss. -/
theorem planePoint_eventProb_le_indep_add_inv_card_allDim {d : ℕ} (hd : 3 ≤ d)
    (E : Plane F d × (Fin 2 → F) → Prop) :
    Probability.eventProb E ≤
      Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) => sample.1.indep ∧ E sample) +
        1 / (Fintype.card F : ℝ) := by
  classical
  have hsplit :
      Probability.eventProb E ≤
        Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          (sample.1.indep ∧ E sample) ∨ ¬ sample.1.indep) := by
    refine Probability.eventProb_mono ?_
    intro sample hsample
    by_cases hindep : sample.1.indep
    · exact Or.inl ⟨hindep, hsample⟩
    · exact Or.inr hindep
  calc
    Probability.eventProb E
        ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
            (sample.1.indep ∧ E sample) ∨ ¬ sample.1.indep) := hsplit
    _ ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
            sample.1.indep ∧ E sample) +
          Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) => ¬ sample.1.indep) :=
        DHK.eventProb_or_le
          (fun sample : Plane F d × (Fin 2 → F) => sample.1.indep ∧ E sample)
          (fun sample : Plane F d × (Fin 2 → F) => ¬ sample.1.indep)
    _ ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
            sample.1.indep ∧ E sample) +
          1 / (Fintype.card F : ℝ) := by
        have hbad := planePoint_not_indep_eventProb_le_inv_card_allDim (F := F) hd
        linarith

omit [DecidableEq F] in
/-- The unnormalized independent-chart part of the event has no more mass than the
corresponding uniform subtype sampler, in every ambient dimension. -/
theorem planePoint_indep_eventProb_le_rawIndep_eventProb_allDim {d : ℕ}
    (E : Plane F d × (Fin 2 → F) → Prop) :
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) => sample.1.indep ∧ E sample) ≤
      Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d => E raw.1) := by
  classical
  let space : Plane F d × (Fin 2 → F) → Prop := fun sample => sample.1.indep
  let event : Plane F d × (Fin 2 → F) → Prop := E
  by_cases hspace_zero : Probability.eventProb space = 0
  · have hmono :
        Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
            space sample ∧ event sample) ≤
          Probability.eventProb space :=
        Probability.eventProb_mono (fun _sample hsample => hsample.1)
    have hnonneg :
        0 ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          space sample ∧ event sample) :=
      Probability.eventProb_nonneg _
    have hzero :
        Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          space sample ∧ event sample) = 0 := by
      linarith
    rw [show (fun sample : Plane F d × (Fin 2 → F) => sample.1.indep ∧ E sample) =
        (fun sample : Plane F d × (Fin 2 → F) => space sample ∧ event sample) from rfl,
      hzero]
    exact Probability.eventProb_nonneg _
  · have hspace_nonneg : 0 ≤ Probability.eventProb space :=
      Probability.eventProb_nonneg _
    have hspace_pos : 0 < Probability.eventProb space :=
      lt_of_le_of_ne hspace_nonneg (Ne.symm hspace_zero)
    let P0 : Plane F d := { base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }
    let st0 : Fin 2 → F := 0
    let : Nonempty (Plane F d × (Fin 2 → F)) :=
      ⟨(P0, st0)⟩
    have hsubtype :
        Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d => E raw.1) =
          RazSafra.conditionalEventProb space event := by
      simpa [RawIndepPlanePointSampleAllDim, space, event] using
        (RazSafra.eventProb_subtype_eq_conditionalEventProb
          (Ω := Plane F d × (Fin 2 → F)) space event)
    have hcond :
        RazSafra.conditionalEventProb space event =
          Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
            space sample ∧ event sample) / Probability.eventProb space :=
      RazSafra.conditionalEventProb_eq_eventProb_div space event
    have hspace_le_one : Probability.eventProb space ≤ 1 :=
      Probability.eventProb_le_one space
    rw [show (fun sample : Plane F d × (Fin 2 → F) => sample.1.indep ∧ E sample) =
        (fun sample : Plane F d × (Fin 2 → F) => space sample ∧ event sample) from rfl,
      hsubtype, hcond]
    rw [le_div_iff₀ hspace_pos]
    have hevent_nonneg :
        0 ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          space sample ∧ event sample) :=
      Probability.eventProb_nonneg _
    nlinarith

/-- The full all-dimensional raw rechart event is bounded by the genuine table
event plus the non-independent raw-chart loss. -/
theorem rawRechartSpErr1PlanePointTableAllDim_eventProb_le_table_add_inv_card
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)] (hd : 3 ≤ d)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ) ≤
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let E : Plane F d × (Fin 2 → F) → Prop :=
    rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ
  have hsplit :=
    planePoint_eventProb_le_indep_add_inv_card_allDim (F := F) hd E
  have hindep :
      Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) ≤
        Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d => E raw.1) :=
    planePoint_indep_eventProb_le_rawIndep_eventProb_allDim (F := F) E
  have hquot :
      Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d => E raw.1) =
        Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) := by
    simpa [E] using
      rawIndepPlanePointAllDim_rawRechart_eventProb_eq_table T hTdeg a ρ
  calc
    Probability.eventProb (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ)
        = Probability.eventProb E := rfl
    _ ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) +
          1 / (Fintype.card F : ℝ) := hsplit
    _ ≤ Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d => E raw.1) +
          1 / (Fintype.card F : ℝ) :=
        add_le_add hindep le_rfl
    _ = Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) +
          1 / (Fintype.card F : ℝ) := by rw [hquot]

/-- All-dimensional raw plane-point `Err₁` for the recharted prover is bounded by
the geometric pullback event plus the explicit non-genuine-chart loss. -/
theorem rawPlanePoint_spErr1planeAt_rechartAllDim_eventProb_le_pullback_add_inv_card
    {d r : ℕ} (hd : 3 ≤ d)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
        spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ
          sample.1 sample.2) ≤
      Probability.eventProb (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let E : Plane F d × (Fin 2 → F) → Prop := fun sample =>
    spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ
      sample.1 sample.2
  have hsplit := planePoint_eventProb_le_indep_add_inv_card_allDim (F := F) hd E
  have hindep_le :
      Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) ≤
        Probability.eventProb (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ) := by
    refine Probability.eventProb_mono ?_
    intro sample hsample
    rcases sample with ⟨P, st⟩
    exact (rawRechartSpErr1PlanePointTableAllDim_iff_spErr1planeAt_of_indep
      T hTdeg a ρ P hsample.1 st).2 hsample.2
  calc
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
        spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ
          sample.1 sample.2)
        = Probability.eventProb E := rfl
    _ ≤ Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) + 1 / (Fintype.card F : ℝ) := hsplit
    _ ≤ Probability.eventProb (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ) +
          1 / (Fintype.card F : ℝ) := by
        linarith

/-- All-dimensional raw plane-point `Err₁` for the recharted prover is bounded
by the genuine table event plus the two explicit raw-chart losses. -/
theorem rawPlanePoint_spErr1planeAt_rechartAllDim_eventProb_le_table_add_two_inv_card
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)] (hd : 3 ≤ d)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
        spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ
          sample.1 sample.2) ≤
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) +
        2 / (Fintype.card F : ℝ) := by
  classical
  have hpull :=
    rawPlanePoint_spErr1planeAt_rechartAllDim_eventProb_le_pullback_add_inv_card
      (F := F) hd T hTdeg a ρ
  have htable :=
    rawRechartSpErr1PlanePointTableAllDim_eventProb_le_table_add_inv_card
      (F := F) hd T hTdeg a ρ
  calc
    Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
        spErr1planeAt d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ
          sample.1 sample.2)
        ≤ Probability.eventProb (rawRechartSpErr1PlanePointTableAllDim a T hTdeg ρ) +
          1 / (Fintype.card F : ℝ) := hpull
    _ ≤ (Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) +
          1 / (Fintype.card F : ℝ)) +
          1 / (Fintype.card F : ℝ) :=
        add_le_add htable le_rfl
    _ = Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) +
          2 / (Fintype.card F : ℝ) := by ring

/-- Base-point raw `Err₁` for the all-dimensional recharted prover has the same
bound as the raw plane-point event, by chart-invariant re-centering. -/
theorem rawPlane_spErr1plane_rechartAllDim_eventProb_le_table_add_two_inv_card
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)] (hd : 3 ≤ d)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun P : Plane F d =>
        spErr1plane d r a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) ρ P) ≤
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) +
        2 / (Fintype.card F : ℝ) := by
  classical
  have hinv :
      PlaneProverChartInvariant (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) :=
    rs97PlaneSetRechartPlaneProverAllDim_chartInvariant T r hTdeg
  rw [← spErr1planeAt_eventProb_eq_spErr1plane_of_chartInvariant a hinv ρ]
  exact rawPlanePoint_spErr1planeAt_rechartAllDim_eventProb_le_table_add_two_inv_card
    (F := F) hd T hTdeg a ρ

/-- The table-level Claim 4.12 `Err₁` event is a subevent of the RS97 plane-point
acceptance event. -/
theorem rs97SpErr1PlanePointTable_eventProb_le_acceptProb
    (d r : ℕ) (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F) (ρ : ℝ) :
    Probability.eventProb (rs97SpErr1PlanePointTable d r a T ρ) ≤
      RazSafra.rs97PlaneSetPlanePointAcceptProb a T := by
  unfold rs97SpErr1PlanePointTable RazSafra.rs97PlaneSetPlanePointAcceptProb
  exact Probability.eventProb_mono (fun sample hsample => hsample.1)

/--
The `Err₂` part of paper Claim 4.12 for one fixed `delta`-planewise
permissible encoding: the plane-point sample accepts, the sampled plane is
explained by this encoding, and this encoding is not `rho`-point-permissible.
-/
def rs97SpErr1PlanePointTableErr2ByEncoding {d r : ℕ}
    (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (rho : ℝ) (g : RazSafra.RS97Encoding F d r)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  RazSafra.pointAgreementFraction a g < rho ∧
    RazSafra.rs97PlaneSetPlanePointAccepts a T sample ∧
      sample.1.restrictsTo T g

instance {d r : ℕ} (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (rho : ℝ) (g : RazSafra.RS97Encoding F d r) :
    DecidablePred (rs97SpErr1PlanePointTableErr2ByEncoding a T rho g) := fun _ =>
  Classical.dec _

/-- A fixed non-`rho`-point-permissible encoding contributes at most `rho`
mass to the Claim 4.12 `Err₂` union. -/
theorem rs97SpErr1PlanePointTableErr2ByEncoding_eventProb_le {d r : ℕ}
    [Nonempty (RazSafra.RS97PlaneSet F d)]
    (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho : ℝ} (hrho_pos : 0 < rho) (g : RazSafra.RS97Encoding F d r) :
    Probability.eventProb (rs97SpErr1PlanePointTableErr2ByEncoding a T rho g) ≤ rho := by
  classical
  by_cases hgpoint : RazSafra.pointAgreementFraction a g < rho
  · have hmono :
        Probability.eventProb (rs97SpErr1PlanePointTableErr2ByEncoding a T rho g) ≤
          Probability.eventProb
            (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
              a ((sample.1.chart : RazSafra.AffPlane F d).pointAt sample.2) =
                MvPolynomial.eval
                  ((sample.1.chart : RazSafra.AffPlane F d).pointAt sample.2)
                  (g : MvPolynomial (Fin d) F)) := by
      refine Probability.eventProb_mono ?_
      intro sample hsample
      exact
        (RazSafra.rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo
          (sample := sample) hsample.2.2).mp hsample.2.1
    have hpoint :
        Probability.eventProb
            (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
              a ((sample.1.chart : RazSafra.AffPlane F d).pointAt sample.2) =
                MvPolynomial.eval
                  ((sample.1.chart : RazSafra.AffPlane F d).pointAt sample.2)
                  (g : MvPolynomial (Fin d) F)) =
          RazSafra.pointAgreementFraction a g :=
      RazSafra.rs97PlaneSetPlanePointAgreementSampleProb_eq_pointAgreementFraction
        a g
    rw [hpoint] at hmono
    exact hmono.trans (le_of_lt hgpoint)
  · have hfalse :
        (rs97SpErr1PlanePointTableErr2ByEncoding a T rho g) =
          fun _sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) => False := by
      funext sample
      apply propext
      constructor
      · intro hsample
        exact hgpoint hsample.1
      · intro hsample
        exact False.elim hsample
    rw [hfalse, Probability.eventProb_false]
    exact le_of_lt hrho_pos

/--
The `Err₂` union in paper Claim 4.12: among the `delta`-planewise-permissible
encodings, only those that are not `rho`-point-permissible can survive the
samplewise "no `rho`-permissible restriction" conjunct. Claim 4.11 / Plotkin
gives at most `2 / delta` such encodings, and each contributes at most `rho`.
-/
theorem rs97SpErr1PlanePointTable_err2_eventProb_le_two_rho_div_delta {d r : ℕ}
    [Nonempty (RazSafra.RS97PlaneSet F d)]
    (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ} (hrho_pos : 0 < rho) (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4) :
    Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          ∃ g : ↥(RazSafra.rs97PlaneSetPermissibleEncodingFinset
              (r := r) T delta),
            rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample) ≤
      2 * rho / delta := by
  classical
  let L := RazSafra.rs97PlaneSetPermissibleEncodingFinset (r := r) T delta
  have hcard_subtype : Fintype.card ↥L = L.card := Fintype.card_coe L
  have hcount :
      (Fintype.card ↥L : ℝ) ≤ 2 / delta := by
    rw [hcard_subtype]
    exact
      RazSafra.rs97PlaneSetPermissibleEncodingFinset_card_le_two_div_delta
        (r := r) T hdelta_pos hfield
  have hper :
      ∀ g : ↥L,
        Probability.eventProb (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample) ≤ rho := by
    intro g
    exact rs97SpErr1PlanePointTableErr2ByEncoding_eventProb_le a T hrho_pos g.1
  calc
    Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          ∃ g : ↥L,
            rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample)
        ≤ (Fintype.card ↥L : ℝ) * rho :=
          DHK.eventProb_exists_le_card_mul
            (fun g : ↥L => fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
              rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample) hper
    _ ≤ (2 / delta) * rho := mul_le_mul_of_nonneg_right hcount (le_of_lt hrho_pos)
    _ = 2 * rho / delta := by ring

/--
All-dimensional paper Claim 4.12 split before the geometric bad-event bound.
The table-level `Err₁` event is covered by:

* the bad plane-point accepting event, where the sampled plane is not explained
  by any `delta`-planewise-permissible global encoding; and
* the `Err₂` union over the short list of `delta`-permissible encodings that
  are not `rho`-point-permissible.

The second term is bounded by Claim 4.11/Plotkin plus the point-sampler
identity.  The first term is bounded separately, from Lemma 4.6 and Claim 4.8.
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_badAcceptProb_add_two_rho_div_delta
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ} (hrho_pos : 0 < rho) (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4) :
    Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho) ≤
      RazSafra.rs97PlaneSetPlanePointBadAcceptProb (r := r) a T delta +
        2 * rho / delta := by
  classical
  let Bad : RazSafra.RS97PlaneSet F d × (Fin 2 → F) → Prop :=
    RazSafra.rs97PlaneSetPlanePointBadAccepts (r := r) a T delta
  let L := RazSafra.rs97PlaneSetPermissibleEncodingFinset (r := r) T delta
  let Err2 : RazSafra.RS97PlaneSet F d × (Fin 2 → F) → Prop :=
    fun sample => ∃ g : ↥L,
      rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample
  have hcover :
      ∀ sample,
        rs97SpErr1PlanePointTable d r a T rho sample → Bad sample ∨ Err2 sample := by
    intro sample hsample
    rcases hsample with ⟨haccept, hno⟩
    by_cases hbad :
        ∃ g : RazSafra.RS97Encoding F d r,
          RazSafra.rs97PlaneSetTPermissible T delta g ∧ sample.1.restrictsTo T g
    · rcases hbad with ⟨g, hgperm, hgrest⟩
      have hgpoint_lt : RazSafra.pointAgreementFraction a g < rho := by
        refine not_le.mp ?_
        intro hgpoint
        let f : LDF F d r := (ldfEquivEncoding F d r).symm g
        have hfpoint : rho ≤ ldfPointAgreementFraction a f := by
          simpa [f, ldfPointAgreementFraction_eq] using hgpoint
        have hfrest : sample.1.restrictsTo T (ldfEquivEncoding F d r f) := by
          simpa [f] using hgrest
        exact hno ⟨f, hfpoint, hfrest⟩
      have hgmem : g ∈ L := by
        simpa [L, RazSafra.rs97PlaneSetPermissibleEncodingFinset] using hgperm
      exact Or.inr ⟨⟨g, hgmem⟩, hgpoint_lt, haccept, hgrest⟩
    · exact Or.inl ⟨haccept, hbad⟩
  have hsplit :
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho) ≤
        Probability.eventProb Bad + Probability.eventProb Err2 := by
    calc
      Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho)
          ≤ Probability.eventProb (fun sample => Bad sample ∨ Err2 sample) :=
            Probability.eventProb_mono hcover
      _ ≤ Probability.eventProb Bad + Probability.eventProb Err2 :=
            DHK.eventProb_or_le Bad Err2
  have herr2 :
      Probability.eventProb Err2 ≤ 2 * rho / delta := by
    simpa [Err2, L] using
      rs97SpErr1PlanePointTable_err2_eventProb_le_two_rho_div_delta
        (r := r) a T hrho_pos hdelta_pos hfield
  have hbad_eq :
      Probability.eventProb Bad =
        RazSafra.rs97PlaneSetPlanePointBadAcceptProb (r := r) a T delta := by
    rfl
  rw [hbad_eq] at hsplit
  linarith

/--
All-dimensional paper Claim 4.12 split in square-root form.  This is the
table-event version of the dimension-free Jensen step: `Err₁` is controlled
by the square root of the same-point double-bad mass plus the `Err₂` list
term `2*rho/delta`.
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_sqrt_samePointDoubleBadAcceptProb_add_two_rho_div_delta
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (a : (Fin d → F) → F)
    (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ} (hrho_pos : 0 < rho) (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4) :
    Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho) ≤
      Real.sqrt
          (RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
            (r := r) a T delta) +
        2 * rho / delta := by
  have hsplit :=
    rs97SpErr1PlanePointTable_eventProb_le_badAcceptProb_add_two_rho_div_delta
      (r := r) a T hrho_pos hdelta_pos hfield
  have hbad :
      RazSafra.rs97PlaneSetPlanePointBadAcceptProb (r := r) a T delta ≤
        Real.sqrt
          (RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
            (r := r) a T delta) :=
    RazSafra.rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_samePointDoubleBadAcceptProb
      (r := r) a T delta
  linarith

/--
Paper Claim 4.12, delta form, over the `RS97PlaneSet F 3` plane-point
sampler and without any global "no permissible LDF exists" hypothesis.

The event is split exactly as in the paper: the sampled plane is either not
`delta`-planewise-permissible, controlled by Claim 4.8/Lemma 4.6, or it is
`delta`-planewise-permissible but only through encodings that are not
`rho`-point-permissible, controlled by Claim 4.11 and the union bound.
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_from_lemma46_delta_paper :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        Claims.rsLemma46Threshold (F := F) 3 r C c delta →
        0 < rho →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho) ≤
          Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) +
            2 * rho / delta := by
  classical
  rcases Claims.razSafra_lemma46_pairError_dim3_strong (F := F) with ⟨C, c, hC, hc, h46⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho delta hTdeg hthreshold hrho_pos hdelta_pos hfield
  let Bad : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) → Prop :=
    RazSafra.rs97PlaneSetPlanePointBadAccepts (r := r) a T delta
  let L := RazSafra.rs97PlaneSetPermissibleEncodingFinset (r := r) T delta
  let Err2 : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) → Prop :=
    fun sample => ∃ g : ↥L,
      rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample
  have hcover :
      ∀ sample,
        rs97SpErr1PlanePointTable 3 r a T rho sample → Bad sample ∨ Err2 sample := by
    intro sample hsample
    rcases hsample with ⟨haccept, hno⟩
    by_cases hbad :
        ∃ g : RazSafra.RS97Encoding F 3 r,
          RazSafra.rs97PlaneSetTPermissible T delta g ∧ sample.1.restrictsTo T g
    · rcases hbad with ⟨g, hgperm, hgrest⟩
      have hgpoint_lt : RazSafra.pointAgreementFraction a g < rho := by
        refine not_le.mp ?_
        intro hgpoint
        let f : LDF F 3 r := (ldfEquivEncoding F 3 r).symm g
        have hfpoint : rho ≤ ldfPointAgreementFraction a f := by
          simpa [f, ldfPointAgreementFraction_eq] using hgpoint
        have hfrest : sample.1.restrictsTo T (ldfEquivEncoding F 3 r f) := by
          simpa [f] using hgrest
        exact hno ⟨f, hfpoint, hfrest⟩
      have hgmem : g ∈ L := by
        simpa [L, RazSafra.rs97PlaneSetPermissibleEncodingFinset] using hgperm
      exact Or.inr ⟨⟨g, hgmem⟩, hgpoint_lt, haccept, hgrest⟩
    · exact Or.inl ⟨haccept, hbad⟩
  have hsplit :
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho) ≤
        Probability.eventProb Bad + Probability.eventProb Err2 := by
    calc
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho)
          ≤ Probability.eventProb (fun sample => Bad sample ∨ Err2 sample) :=
            Probability.eventProb_mono hcover
      _ ≤ Probability.eventProb Bad + Probability.eventProb Err2 :=
            DHK.eventProb_or_le Bad Err2
  have himpermissible :
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
        C * delta :=
    h46 r T delta hTdeg hthreshold (le_of_lt hdelta_pos)
  have hbad :
      Probability.eventProb Bad ≤
        Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) := by
    have hbad0 :
        Probability.eventProb Bad ≤
          Real.sqrt
            (RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) T delta +
              RazSafra.alphaPlus (F := F) r) := by
      simpa [Bad, RazSafra.rs97PlaneSetPlanePointBadAcceptProb] using
        RazSafra.rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_impermissible_add_alphaPlus
          (r := r) a T delta hTdeg
    have hsqrt :
        Real.sqrt
            (RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) T delta +
              RazSafra.alphaPlus (F := F) r) ≤
          Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) :=
      Real.sqrt_le_sqrt (add_le_add himpermissible le_rfl)
    exact hbad0.trans hsqrt
  have herr2 :
      Probability.eventProb Err2 ≤ 2 * rho / delta := by
    simpa [Err2, L] using
      rs97SpErr1PlanePointTable_err2_eventProb_le_two_rho_div_delta
        (r := r) a T hrho_pos hdelta_pos hfield
  linarith

/--
Cubic-root paper Claim 4.12 over the `RS97PlaneSet F 3` plane-point
sampler, with the remaining RS sampler-loss budget stated explicitly.
-/
theorem rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaBudget_paper :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_eventProb_le_from_lemma46_delta_paper (F := F) with
    ⟨C0, c, hC0, hc, hdelta⟩
  let Cout := C0 + 2 + Real.sqrt (C0 + 1)
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 1) :=
      Real.sqrt_nonneg _
    linarith
  intro a T r rho hTdeg hrho_pos hfield hthreshold halpha
  have hC0_le_Cout : C0 ≤ Cout := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 1) :=
      Real.sqrt_nonneg _
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (rho ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hdelta_pos : 0 < rho ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hrho_pos _
  have hbound :=
    hdelta a T r rho (rho ^ ((2 : ℝ) / 3))
      hTdeg hthreshold0 hrho_pos hdelta_pos hfield
  have hterm :
      2 * rho / rho ^ ((2 : ℝ) / 3) = 2 * rho ^ ((1 : ℝ) / 3) := by
    calc
      2 * rho / rho ^ ((2 : ℝ) / 3)
          = (2 / rho ^ ((2 : ℝ) / 3)) * rho := by ring
      _ = 2 * rho ^ ((1 : ℝ) / 3) := Claims.rho_count_exp hrho_pos
  rw [hterm] at hbound
  have hinside_le :
      C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r ≤
        (C0 + 1) * rho ^ ((2 : ℝ) / 3) := by
    calc
      C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r
          ≤ C0 * rho ^ ((2 : ℝ) / 3) + rho ^ ((2 : ℝ) / 3) :=
            add_le_add le_rfl halpha
      _ = (C0 + 1) * rho ^ ((2 : ℝ) / 3) := by ring
  have hcoef_nonneg : 0 ≤ C0 + 1 := by
    linarith
  have hsqrt_rho :
      Real.sqrt (rho ^ ((2 : ℝ) / 3)) = rho ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt_le :
      Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r) ≤
        Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) := by
    calc
      Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r)
          ≤ Real.sqrt ((C0 + 1) * rho ^ ((2 : ℝ) / 3)) :=
            Real.sqrt_le_sqrt hinside_le
      _ = Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_mul hcoef_nonneg, hsqrt_rho]
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  calc
    Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho)
        ≤ Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r) +
            2 * rho ^ ((1 : ℝ) / 3) := hbound
    _ ≤ Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) +
          2 * rho ^ ((1 : ℝ) / 3) :=
        by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_right hsqrt_le (2 * rho ^ ((1 : ℝ) / 3))
    _ = (2 + Real.sqrt (C0 + 1)) * rho ^ ((1 : ℝ) / 3) := by ring
    _ ≤ Cout * rho ^ ((1 : ℝ) / 3) := by
      have hcoef :
          2 + Real.sqrt (C0 + 1) ≤ Cout := by
        dsimp [Cout]
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hrpow_nonneg

omit [Field F] [DecidableEq F] in
/--
The standard DFKRS small-field-error hypothesis
`alphaPlus ≤ rho^(4/3)/4`, with `0 < rho ≤ 1`, supplies both Claim 4.12
budgets: the Reed-Muller collision budget `r/|F| ≤ rho^(4/3)/4` and the
sampler-loss budget `alphaPlus ≤ rho^(2/3)`.
-/
theorem alphaPlus_small_four_thirds_to_claim412_budgets {r : ℕ} {rho : ℝ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4) :
    ((r : ℝ) / (Fintype.card F : ℝ) ≤
        (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4) ∧
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) := by
  have hfield_pow :
      (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) = rho ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (rho ^ ((2 : ℝ) / 3)) 2]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤
        (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 := by
    have halpha_le :
        RazSafra.alpha (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
      (RazSafra.alpha_le_alphaPlus (F := F) r).trans halphaSmall
    simpa [RazSafra.alpha, hfield_pow] using halpha_le
  have halpha :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) := by
    have hpow_le :
        rho ^ ((4 : ℝ) / 3) ≤ rho ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
    have hdiv_le : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((2 : ℝ) / 3) := by
      have hpow_nonneg : 0 ≤ rho ^ ((4 : ℝ) / 3) :=
        le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
      have hquarter : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((4 : ℝ) / 3) := by
        nlinarith
      exact hquarter.trans hpow_le
    exact halphaSmall.trans hdiv_le
  exact ⟨hfield, halpha⟩

omit [DecidableEq F] in
/--
The small-`alphaPlus` budget also controls the explicit `1 / |F|` losses in
the all-dimensional line-conditioned Claim 4.12 argument.
-/
theorem inv_card_le_rpow_two_thirds_of_alphaPlus_le_four_thirds_div_four
    {r : ℕ} {rho : ℝ}
    (hrho_pos : 0 < rho)
    (halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4) :
    1 / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) := by
  have hinv :
      1 / (Fintype.card F : ℝ) ≤
        Real.sqrt (RazSafra.alphaPlus (F := F) r) :=
    RazSafra.inv_card_le_sqrt_alphaPlus (F := F) r
  have hpow43_nonneg : 0 ≤ rho ^ ((4 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  have hsqrt_rho43 :
      Real.sqrt (rho ^ ((4 : ℝ) / 3)) = rho ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsqrt_alpha_le :
      Real.sqrt (RazSafra.alphaPlus (F := F) r) ≤
        rho ^ ((2 : ℝ) / 3) / 2 := by
    calc
      Real.sqrt (RazSafra.alphaPlus (F := F) r)
          ≤ Real.sqrt (rho ^ ((4 : ℝ) / 3) / 4) :=
            Real.sqrt_le_sqrt halphaSmall
      _ = Real.sqrt (rho ^ ((4 : ℝ) / 3)) / Real.sqrt (4 : ℝ) := by
        rw [Real.sqrt_div hpow43_nonneg]
      _ = rho ^ ((2 : ℝ) / 3) / 2 := by
        rw [hsqrt_rho43, hsqrt_four]
  have hpow23_nonneg : 0 ≤ rho ^ ((2 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  exact hinv.trans (hsqrt_alpha_le.trans (by nlinarith))

/--
Cubic-root paper Claim 4.12 over the `RS97PlaneSet F 3` plane-point
sampler, with both the `r/|F|` budget and the auxiliary `alphaPlus` budget
derived from the standard small-`alphaPlus` hypothesis.
-/
theorem rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaSmall_paper_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaBudget_paper (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold
  rcases alphaPlus_small_four_thirds_to_claim412_budgets
      (F := F) (r := r) hrho_pos hrho_le_one halphaSmall with
    ⟨hfield, halpha⟩
  exact hclaim a T r rho hTdeg hrho_pos hfield hthreshold halpha

/--
Cubic-root paper Claim 4.12 over the `RS97PlaneSet F 3` plane-point
sampler from the bare Lemma 4.6 threshold.

Compared with `rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaSmall_paper_dim3`,
the small-`alphaPlus` field budget is derived from the threshold itself,
after increasing the absolute constant by `1` so that it is at least `1`.
-/
theorem rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_paper_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaSmall_paper_dim3
      (F := F) with
    ⟨C0, c, hC0, hc, hclaim⟩
  let C := C0 + 1
  refine ⟨C, c, ?_, hc, ?_⟩
  · linarith
  intro a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  have hC0_le_C : C0 ≤ C := by
    dsimp [C]
    linarith
  have hC_one : 1 ≤ C := by
    dsimp [C]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold_C0_rho :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_C hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hrho_le_twothirds : rho ≤ rho ^ ((2 : ℝ) / 3) := by
    calc
      rho = rho ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ rho ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
  have hthreshold_C0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (rho ^ ((2 : ℝ) / 3)) :=
    lt_of_lt_of_le hthreshold_C0_rho hrho_le_twothirds
  have halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
    Claims.alphaPlus_le_four_thirds_div_four_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := rho) (C := C) (c := c)
      hC_one hc hrho_pos hrho_le_one hthreshold
  have hbound :=
    hclaim a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold_C0
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  exact hbound.trans (mul_le_mul_of_nonneg_right hC0_le_C hrpow_nonneg)

/--
Paper Claim 4.12 for a random, seed-dependent geometric plane assignment.  The
point assignment `a` is fixed, while the outer seed chooses the plane table.
Conditioning on the seed and applying the fixed-table Claim 4.12 bound gives
the same `O(rho^(1/3))` estimate for the joint seed/plane-point sampler.
-/
theorem rs97SpErr1PlanePointTable_randomTable_cubic_fromLemma46_alphaSmall_paper_dim3
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        Probability.eventProb
            (fun sample : Ξ × (RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) =>
              rs97SpErr1PlanePointTable 3 r a (T sample.1) rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaSmall_paper_dim3
      (F := F) with
    ⟨C, c, hC, hc, hfixed⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := RazSafra.RS97PlaneSet F 3 × (Fin 2 → F))
    (E := fun sample : Ξ × (RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) =>
      rs97SpErr1PlanePointTable 3 r a (T sample.1) rho sample.2) ?_
  intro ξ
  exact hfixed a (T ξ) r rho (hTdeg ξ) hrho_pos hrho_le_one
    halphaSmall hthreshold

/--
Random-plane-assignment version of the dimension-`3` table `Err₁` bound from
the bare Lemma 4.6 threshold.  This is the paper's "condition on the random
plane assignment" step with the field-error budget already discharged by
`rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_paper_dim3`.
-/
theorem rs97SpErr1PlanePointTable_randomTable_cubic_fromLemma46_threshold_paper_dim3
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb
            (fun sample : Ξ × (RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) =>
              rs97SpErr1PlanePointTable 3 r a (T sample.1) rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_paper_dim3
      (F := F) with
    ⟨C, c, hC, hc, hfixed⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := RazSafra.RS97PlaneSet F 3 × (Fin 2 → F))
    (E := fun sample : Ξ × (RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) =>
      rs97SpErr1PlanePointTable 3 r a (T sample.1) rho sample.2) ?_
  intro ξ
  exact hfixed a (T ξ) r rho (hTdeg ξ) hthreshold hrho_pos hrho_le_one

/--
Event-level geometric Claim 4.12 delta-form from Lemma 4.6.  The `Err₁`
table event is a subevent of the RS97 plane-point acceptance event, so it
inherits the direct Lemma 4.6 geometric chain proved in `Claims`.
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_from_lemma46_delta :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        Claims.rsLemma46Threshold (F := F) 3 r C c delta →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < ρ) →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) ≤
          2 * ρ / delta + Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) := by
  classical
  rcases Claims.claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r ρ delta hTdeg hthreshold hdelta_pos hfield hno
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb 3 r a T ρ).trans
    (hclaim a T r ρ delta hTdeg hthreshold hdelta_pos hfield hno)

/--
Event-level cubic geometric Claim 4.12 from Lemma 4.6, with
`delta = rho^(2/3)`.  This is the concrete `Err₁` table-event form of
`Claims.claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget`.
-/
theorem rs97SpErr1PlanePointTable_cubicContrapositive_fromLemma46_alphaBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < ρ →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (ρ ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (ρ ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < ρ) →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) ≤
          C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      Claims.claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget
        (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r ρ hTdeg hρ hfield hthreshold halpha hno
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb 3 r a T ρ).trans
    (hclaim a T r ρ hTdeg hρ hfield hthreshold halpha hno)

/--
Event-level cubic Claim 4.12 from Lemma 4.6 with the paper's standard
small-`alphaPlus` field budget.  This keeps the Claim 4.12 contrapositive
hypothesis explicit: no global degree-`≤ r` LDF has `rho` point agreement.
-/
theorem rs97SpErr1PlanePointTable_cubicContrapositive_fromLemma46_alphaSmall_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < rho) →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      Claims.claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaSmall
        (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb 3 r a T rho).trans
    (hclaim a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno)

/--
Claim 4.12 for a random, seed-dependent geometric plane assignment.  This is
the paper's "Claim 4.12 naturally extends to the case where the plane-assignment
is random as long as the assignment to `F` is not random" step: condition on the
outer seed and apply the fixed-table Claim 4.12 bound in each fiber.
-/
theorem rs97SpErr1PlanePointTable_randomTable_cubicContrapositive_fromLemma46_alphaSmall_dim3
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < rho) →
        Probability.eventProb
            (fun sample : Ξ × (RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) =>
              rs97SpErr1PlanePointTable 3 r a (T sample.1) rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubicContrapositive_fromLemma46_alphaSmall_dim3
      (F := F) with
    ⟨C, c, hC, hc, hfixed⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := RazSafra.RS97PlaneSet F 3 × (Fin 2 → F))
    (E := fun sample : Ξ × (RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) =>
      rs97SpErr1PlanePointTable 3 r a (T sample.1) rho sample.2) ?_
  intro ξ
  exact hfixed a (T ξ) r rho (hTdeg ξ) hrho_pos hrho_le_one
    halphaSmall hthreshold hno

/-- The geometric table `Err₁` event can be read at an ambient point of the
sampled plane using the canonical local extension. This is the chart-invariant
pointwise form needed for the raw independent-chart quotient comparison. -/
theorem rs97SpErr1PlanePointTable_iff_localExtension_at
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) (S : RazSafra.RS97PlaneSet F 3)
    (x : Fin 3 → F) (hx : x ∈ S.1) :
    rs97SpErr1PlanePointTable 3 r a T ρ
        (S, RazSafra.RS97PlaneSet.coordOfPoint S x hx) ↔
      MvPolynomial.eval x
          ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
            RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) =
        a x ∧
      ¬ ∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
        S.restrictsTo T (ldfEquivEncoding F 3 r f) := by
  classical
  let st : Fin 2 → F := RazSafra.RS97PlaneSet.coordOfPoint S x hx
  have hpoint : (S.chart : RazSafra.AffPlane F 3).pointAt st = x :=
    RazSafra.RS97PlaneSet.coordOfPoint_spec S x hx
  have hlocal := RazSafra.rs97PlaneSetLocalExtension_restrictsTo T r hTdeg S st
  unfold rs97SpErr1PlanePointTable RazSafra.rs97PlaneSetPlanePointAccepts
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    calc
      MvPolynomial.eval x
          ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
            RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F)
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F 3).pointAt st)
              ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
                RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
            rw [hpoint]
      _ = MvPolynomial.eval st (T S) := hlocal
      _ = a x := by
            rw [hpoint] at h
            exact h.1
  · intro h
    refine ⟨?_, h.2⟩
    calc
      MvPolynomial.eval st (T S)
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F 3).pointAt st)
              ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
                RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := hlocal.symm
      _ = MvPolynomial.eval x
              ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
                RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) := by
            rw [hpoint]
      _ = a x := h.1
      _ = a ((S.chart : RazSafra.AffPlane F 3).pointAt st) := by
            rw [hpoint]

/-- On an independent raw chart, the raw pullback `Err₁` event is exactly the
geometric `RS97PlaneSet` table event read at the same ambient point, expressed
in the geometric plane's chosen chart. -/
theorem rawRechartSpErr1PlanePointTable_iff_rs97SpErr1PlanePointTable_of_indep
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) (P : Plane F 3) (hP : P.indep)
    (st : Fin 2 → F) :
    let S : RazSafra.RS97PlaneSet F 3 := P.toRS97PlaneSetOfIndep hP
    let x : Fin 3 → F := P.embed (st 0) (st 1)
    rawRechartSpErr1PlanePointTable r a T hTdeg ρ (P, st) ↔
      rs97SpErr1PlanePointTable 3 r a T ρ
        (S, RazSafra.RS97PlaneSet.coordOfPoint S x
          (Plane.embed_mem_toRS97PlaneSetOfIndep P hP st)) := by
  classical
  dsimp only
  let S : RazSafra.RS97PlaneSet F 3 := P.toRS97PlaneSetOfIndep hP
  let x : Fin 3 → F := P.embed (st 0) (st 1)
  have hx : x ∈ S.1 := Plane.embed_mem_toRS97PlaneSetOfIndep P hP st
  have hraw_local :
      rawRechartSpErr1PlanePointTable r a T hTdeg ρ (P, st) ↔
        MvPolynomial.eval x
            ((RazSafra.rs97PlaneSetLocalExtension T r hTdeg S :
              RazSafra.RS97Encoding F 3 r) : MvPolynomial (Fin 3) F) =
          a x ∧
        ¬ ∃ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f ∧
          S.restrictsTo T (ldfEquivEncoding F 3 r f) := by
    exact (rawRechartSpErr1PlanePointTable_iff_spErr1planeAt_of_indep
      T r hTdeg a ρ P hP st).trans
        (spErr1planeAt_rechartPlaneProver_iff_localExtension_of_indep
          T r hTdeg a ρ P hP st)
  exact hraw_local.trans
    (rs97SpErr1PlanePointTable_iff_localExtension_at T r hTdeg a ρ S x hx).symm

/-- Chosen plane coordinates respect equality of geometric plane sets. The membership
proof is proof-irrelevant after the plane-set value is identified. -/
theorem rs97PlaneSet_coordOfPoint_congr
    {S S' : RazSafra.RS97PlaneSet F 3} (hSS' : S = S')
    {x : Fin 3 → F} (hx : x ∈ S.1) (hx' : x ∈ S'.1) :
    RazSafra.RS97PlaneSet.coordOfPoint S x hx =
      RazSafra.RS97PlaneSet.coordOfPoint S' x hx' := by
  subst S'
  simp

/-- Chosen plane coordinates respect equality of both the geometric plane set and the
ambient point. This is the dependent version needed when an affine transport rewrites
the queried point while also replacing the raw chart's quotient by the transported
geometric plane. -/
theorem rs97PlaneSet_coordOfPoint_congr_point
    {S S' : RazSafra.RS97PlaneSet F 3} (hSS' : S = S')
    {x x' : Fin 3 → F} (hxx' : x = x')
    (hx : x ∈ S.1) (hx' : x' ∈ S'.1) :
    RazSafra.RS97PlaneSet.coordOfPoint S x hx =
      RazSafra.RS97PlaneSet.coordOfPoint S' x' hx' := by
  subst S'
  subst x'
  simp

/-- Independent raw plane-point presentations. -/
abbrev RawIndepPlanePointSample :=
  {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep}

noncomputable instance instFintypeRawIndepPlanePointSample :
    Fintype (RawIndepPlanePointSample (F := F)) := by
  classical
  infer_instance

/-- The quotient/readout map from an independent raw chart presentation and its chart
coordinate to the genuine `RS97PlaneSet × F²` sample. The plane component quotients the
raw chart by its point set; the point component is re-read in the chosen chart of that
geometric plane set. -/
noncomputable def rawIndepPlanePointToRS97
    (sample : RawIndepPlanePointSample (F := F)) :
    RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) :=
  let P : Plane F 3 := sample.1.1
  let st : Fin 2 → F := sample.1.2
  let hP : P.indep := sample.2
  let S : RazSafra.RS97PlaneSet F 3 := P.toRS97PlaneSetOfIndep hP
  let x : Fin 3 → F := P.embed (st 0) (st 1)
  (S, RazSafra.RS97PlaneSet.coordOfPoint S x
    (Plane.embed_mem_toRS97PlaneSetOfIndep P hP st))

/-- The raw quotient/readout map commutes with affine ambient automorphisms. This is
the chart-transport step of the uniform-fiber comparison: applying an affine change to
an independent raw chart presentation and then quotienting gives the same genuine
`RS97PlaneSet × F²` sample as quotienting first and applying the induced affine action
on the geometric sampler. -/
theorem rawIndepPlanePointToRS97_affineEquiv
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (sample : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep}) :
    rawIndepPlanePointToRS97 (rawIndepPlanePointAffineEquiv φ v sample) =
      rs97PlanePointAffineImage φ v (rawIndepPlanePointToRS97 sample) := by
  classical
  rcases sample with ⟨⟨P, st⟩, hP⟩
  let hP' : (P.affineImage φ v).indep := Plane.affineImage_indep P φ v hP
  let S : RazSafra.RS97PlaneSet F 3 := P.toRS97PlaneSetOfIndep hP
  let x : Fin 3 → F := P.embed (st 0) (st 1)
  let hx : x ∈ S.1 := Plane.embed_mem_toRS97PlaneSetOfIndep P hP st
  let S' : RazSafra.RS97PlaneSet F 3 := rs97PlaneSetAffineImage S φ v
  let hx' : φ x + v ∈ S'.1 := rs97PlaneSetAffineImage_point_mem S φ v x hx
  have hS' : (P.affineImage φ v).toRS97PlaneSetOfIndep hP' = S' := by
    exact Plane.toRS97PlaneSetOfIndep_affineImage_eq P hP φ v
  have hleft_coord :
      (rawIndepPlanePointToRS97 ⟨(P.affineImage φ v, st), hP'⟩).2 =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx' := by
    have hpoint :
        (P.affineImage φ v).embed (st 0) (st 1) = φ x + v := by
      exact Plane.affineImage_embed P φ v st
    change
      RazSafra.RS97PlaneSet.coordOfPoint
          ((P.affineImage φ v).toRS97PlaneSetOfIndep hP')
          ((P.affineImage φ v).embed (st 0) (st 1))
          (Plane.embed_mem_toRS97PlaneSetOfIndep (P.affineImage φ v) hP' st) =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx'
    exact rs97PlaneSet_coordOfPoint_congr_point hS' hpoint
      (Plane.embed_mem_toRS97PlaneSetOfIndep (P.affineImage φ v) hP' st) hx'
  have hright_coord :
      (rs97PlanePointAffineImage φ v (rawIndepPlanePointToRS97 ⟨(P, st), hP⟩)).2 =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx' := by
    have hchart_mem :
        (S.chart : RazSafra.AffPlane F 3).pointAt
            (RazSafra.RS97PlaneSet.coordOfPoint S x hx) ∈ S.1 := by
      rw [RazSafra.RS97PlaneSet.coordOfPoint_spec S x hx]
      exact hx
    have hpoint :
        φ ((S.chart : RazSafra.AffPlane F 3).pointAt
            (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) + v = φ x + v := by
      rw [RazSafra.RS97PlaneSet.coordOfPoint_spec S x hx]
    change
      RazSafra.RS97PlaneSet.coordOfPoint S'
          (φ ((S.chart : RazSafra.AffPlane F 3).pointAt
            (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) + v)
          (rs97PlaneSetAffineImage_point_mem S φ v
            ((S.chart : RazSafra.AffPlane F 3).pointAt
              (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) hchart_mem) =
        RazSafra.RS97PlaneSet.coordOfPoint S' (φ x + v) hx'
    exact rs97PlaneSet_coordOfPoint_congr_point rfl hpoint
      (rs97PlaneSetAffineImage_point_mem S φ v
        ((S.chart : RazSafra.AffPlane F 3).pointAt
          (RazSafra.RS97PlaneSet.coordOfPoint S x hx)) hchart_mem) hx'
  apply Prod.ext
  · change (P.affineImage φ v).toRS97PlaneSetOfIndep hP' = S'
    exact hS'
  · change
      (rawIndepPlanePointToRS97 ⟨(P.affineImage φ v, st), hP'⟩).2 =
        (rs97PlanePointAffineImage φ v (rawIndepPlanePointToRS97 ⟨(P, st), hP⟩)).2
    rw [hleft_coord, hright_coord]

/-- Canonical section of the raw independent chart quotient: present a genuine
`RS97PlaneSet` sample by its chosen chart and the same chosen-chart coordinate. -/
noncomputable def rs97PlanePointCanonicalRawIndep
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} :=
  ⟨(((planeEquivAffPlane F 3).symm
      (sample.1.chart : RazSafra.AffPlane F 3)), sample.2),
    Plane.indep_of_rs97PlaneSet_chart sample.1⟩

/-- The canonical chosen-chart section is a right inverse to the raw independent
quotient/readout map. This proves that the quotient map really reaches the uniform
`RS97PlaneSet × F²` sampler, before the remaining constant-fiber counting step. -/
theorem rawIndepPlanePointToRS97_canonicalRawIndep
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    rawIndepPlanePointToRS97 (rs97PlanePointCanonicalRawIndep sample) = sample := by
  classical
  rcases sample with ⟨S, st⟩
  apply Prod.ext
  · exact Plane.toRS97PlaneSetOfIndep_chart_eq S
  · let Praw : Plane F 3 :=
      (planeEquivAffPlane F 3).symm (S.chart : RazSafra.AffPlane F 3)
    have hraw : Praw.indep := Plane.indep_of_rs97PlaneSet_chart S
    have hset : Praw.toRS97PlaneSetOfIndep hraw = S := by
      simpa [Praw, hraw] using Plane.toRS97PlaneSetOfIndep_chart_eq S
    have hpoint :
        Praw.embed (st 0) (st 1) = (S.chart : RazSafra.AffPlane F 3).pointAt st := by
      rw [embed_eq_pointAt Praw (st 0) (st 1)]
      have hchart :
          planeEquivAffPlane F 3 Praw = (S.chart : RazSafra.AffPlane F 3) := by
        simp [Praw]
      have heta : ![st 0, st 1] = st := by
        rw [← ite_eq_cons, fin2_eta st]
      rw [hchart, heta]
    have hcoord :
        RazSafra.RS97PlaneSet.coordOfPoint
            (Praw.toRS97PlaneSetOfIndep hraw) (Praw.embed (st 0) (st 1))
            (Plane.embed_mem_toRS97PlaneSetOfIndep Praw hraw st) = st := by
      have hxS : Praw.embed (st 0) (st 1) ∈ S.1 := by
        rw [← hset]
        exact Plane.embed_mem_toRS97PlaneSetOfIndep Praw hraw st
      have hcoordS :
          RazSafra.RS97PlaneSet.coordOfPoint S (Praw.embed (st 0) (st 1)) hxS = st := by
        apply RazSafra.RS97Plane.pointAt_injective S.chart
        rw [RazSafra.RS97PlaneSet.coordOfPoint_spec S (Praw.embed (st 0) (st 1)) hxS,
          hpoint]
      exact (rs97PlaneSet_coordOfPoint_congr hset
        (Plane.embed_mem_toRS97PlaneSetOfIndep Praw hraw st) hxS).trans hcoordS
    simpa [rawIndepPlanePointToRS97, rs97PlanePointCanonicalRawIndep, Praw] using hcoord

omit [Fintype F] [DecidableEq F] in
/-- The inverse affine raw action cancels the forward raw action on independent
plane-point presentations. -/
theorem rawIndepPlanePointAffineEquiv_symm_apply
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (sample : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep}) :
    rawIndepPlanePointAffineEquiv φ.symm (-(φ.symm v))
        (rawIndepPlanePointAffineEquiv φ v sample) = sample := by
  rcases sample with ⟨⟨P, st⟩, hP⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Plane.affineImage_symm_apply P φ v
  · rfl

omit [Fintype F] [DecidableEq F] in
/-- The forward affine raw action cancels the inverse raw action on independent
plane-point presentations. -/
theorem rawIndepPlanePointAffineEquiv_apply_symm
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (sample : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep}) :
    rawIndepPlanePointAffineEquiv φ v
        (rawIndepPlanePointAffineEquiv φ.symm (-(φ.symm v)) sample) = sample := by
  rcases sample with ⟨⟨P, st⟩, hP⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Plane.affineImage_apply_symm P φ v
  · rfl

/-- The inverse affine action cancels the forward affine action on the genuine
`RS97PlaneSet × F²` sampler. The proof factors through the canonical raw section and
the raw affine-commutation theorem, avoiding any additional chart-choice geometry. -/
theorem rs97PlanePointAffineImage_symm_apply
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    rs97PlanePointAffineImage φ.symm (-(φ.symm v))
        (rs97PlanePointAffineImage φ v sample) = sample := by
  classical
  let raw := rs97PlanePointCanonicalRawIndep sample
  have hcanon : rawIndepPlanePointToRS97 raw = sample :=
    rawIndepPlanePointToRS97_canonicalRawIndep sample
  have hcomm :
      rawIndepPlanePointToRS97 (rawIndepPlanePointAffineEquiv φ v raw) =
        rs97PlanePointAffineImage φ v sample := by
    rw [rawIndepPlanePointToRS97_affineEquiv φ v raw, hcanon]
  have hinv :
      rawIndepPlanePointToRS97
          (rawIndepPlanePointAffineEquiv φ.symm (-(φ.symm v))
            (rawIndepPlanePointAffineEquiv φ v raw)) =
        rs97PlanePointAffineImage φ.symm (-(φ.symm v))
          (rawIndepPlanePointToRS97 (rawIndepPlanePointAffineEquiv φ v raw)) :=
    rawIndepPlanePointToRS97_affineEquiv φ.symm (-(φ.symm v))
      (rawIndepPlanePointAffineEquiv φ v raw)
  calc
    rs97PlanePointAffineImage φ.symm (-(φ.symm v))
        (rs97PlanePointAffineImage φ v sample)
        = rs97PlanePointAffineImage φ.symm (-(φ.symm v))
            (rawIndepPlanePointToRS97 (rawIndepPlanePointAffineEquiv φ v raw)) := by
          rw [hcomm]
    _ = rawIndepPlanePointToRS97
            (rawIndepPlanePointAffineEquiv φ.symm (-(φ.symm v))
              (rawIndepPlanePointAffineEquiv φ v raw)) := hinv.symm
    _ = rawIndepPlanePointToRS97 raw := by
          rw [rawIndepPlanePointAffineEquiv_symm_apply]
    _ = sample := hcanon

/-- The forward affine action cancels the inverse affine action on the genuine
`RS97PlaneSet × F²` sampler. -/
theorem rs97PlanePointAffineImage_apply_symm
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    rs97PlanePointAffineImage φ v
        (rs97PlanePointAffineImage φ.symm (-(φ.symm v)) sample) = sample := by
  simpa using
    (rs97PlanePointAffineImage_symm_apply φ.symm (-(φ.symm v)) sample)

/-- Affine ambient automorphisms act transitively on genuine plane-point samples. -/
theorem exists_rs97PlanePointAffineImage_eq
    (source target : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    ∃ φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F), ∃ v : Fin 3 → F,
      rs97PlanePointAffineImage φ v source = target := by
  classical
  rcases source with ⟨S, st⟩
  rcases target with ⟨T, uv⟩
  let x : Fin 3 → F := (S.chart : RazSafra.AffPlane F 3).pointAt st
  let y : Fin 3 → F := (T.chart : RazSafra.AffPlane F 3).pointAt uv
  have hx : x ∈ S.1 := by
    rw [← RazSafra.RS97PlaneSet.chart_points S, RazSafra.AffPlane.mem_points]
    exact ⟨st, rfl⟩
  have hy : y ∈ T.1 := by
    rw [← RazSafra.RS97PlaneSet.chart_points T, RazSafra.AffPlane.mem_points]
    exact ⟨uv, rfl⟩
  have hfin :
      Module.finrank F (S.chart : RazSafra.AffPlane F 3).dirSpan =
        Module.finrank F (T.chart : RazSafra.AffPlane F 3).dirSpan := by
    rw [RazSafra.RS97Plane.dirSpan_finrank S.chart,
      RazSafra.RS97Plane.dirSpan_finrank T.chart]
  rcases RazSafra.exists_linearEquiv_map_eq_of_finrank_eq
      ((S.chart : RazSafra.AffPlane F 3).dirSpan)
      ((T.chart : RazSafra.AffPlane F 3).dirSpan) hfin with
    ⟨φ, hφ⟩
  let v : Fin 3 → F := y - φ x
  have hxy : φ x + v = y := by
    ext i
    simp [v, Pi.add_apply, Pi.sub_apply]
  let Simg : RazSafra.RS97PlaneSet F 3 := rs97PlaneSetAffineImage S φ v
  have hximg : φ x + v ∈ Simg.1 :=
    rs97PlaneSetAffineImage_point_mem S φ v x hx
  have hyimg : y ∈ Simg.1 := by
    rwa [hxy] at hximg
  have hSimg_mem : (Simg.chart : RazSafra.AffPlane F 3).mem y := by
    rw [← RazSafra.AffPlane.mem_points, RazSafra.RS97PlaneSet.chart_points Simg]
    exact hyimg
  have hT_mem : (T.chart : RazSafra.AffPlane F 3).mem y := by
    exact ⟨uv, rfl⟩
  have hspan :
      (Simg.chart : RazSafra.AffPlane F 3).dirSpan =
        (T.chart : RazSafra.AffPlane F 3).dirSpan := by
    rw [rs97PlaneSetAffineImage_chart_dirSpan S φ v, hφ]
  have hSimg : Simg = T :=
    RazSafra.RS97PlaneSet.ext_of_chart_points_eq
      (RazSafra.AffPlane.points_eq_of_dirSpan_eq_of_shared_point
        hSimg_mem hT_mem hspan)
  have hcoordT :
      RazSafra.RS97PlaneSet.coordOfPoint T y hy = uv := by
    apply RazSafra.RS97Plane.pointAt_injective T.chart
    rw [RazSafra.RS97PlaneSet.coordOfPoint_spec T y hy]
  have hcoord :
      RazSafra.RS97PlaneSet.coordOfPoint Simg (φ x + v) hximg = uv := by
    exact (rs97PlaneSet_coordOfPoint_congr_point hSimg hxy hximg hy).trans hcoordT
  refine ⟨φ, v, ?_⟩
  apply Prod.ext
  · change Simg = T
    exact hSimg
  · change RazSafra.RS97PlaneSet.coordOfPoint Simg (φ x + v) hximg = uv
    exact hcoord

/-- The raw pullback `Err₁` event is exactly the pullback of the genuine
`RS97PlaneSet × F²` table event along `rawIndepPlanePointToRS97`. This is the
pointwise, chart-invariant half of the raw quotient transport. -/
theorem rawIndepPlanePointToRS97_rawRechart_iff_table
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ)
    (sample : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep}) :
    rawRechartSpErr1PlanePointTable r a T hTdeg ρ sample.1 ↔
      rs97SpErr1PlanePointTable 3 r a T ρ
        (rawIndepPlanePointToRS97 sample) := by
  rcases sample with ⟨⟨P, st⟩, hP⟩
  exact rawRechartSpErr1PlanePointTable_iff_rs97SpErr1PlanePointTable_of_indep
    T r hTdeg a ρ P hP st

/-- Reindex a finite type by the fibers of a map. -/
noncomputable def finiteFiberSigmaEquiv
    {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (f : Ω → Γ) :
    Ω ≃ Σ γ : Γ, {ω : Ω // f ω = γ} where
  toFun ω := ⟨f ω, ⟨ω, rfl⟩⟩
  invFun sample := sample.2.1
  left_inv _ := rfl
  right_inv sample := by
    rcases sample with ⟨γ, ⟨ω, hω⟩⟩
    subst γ
    rfl

/-- Pulling a uniform event back along a finite surjection with constant-size fibers
preserves event probability. -/
theorem eventProb_comp_eq_of_fiber_card_const
    {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (f : Ω → Γ) (γ₀ : Γ)
    (hnonempty : ∀ γ : Γ, Nonempty {ω : Ω // f ω = γ})
    (hcard : ∀ γ : Γ,
      Fintype.card {ω : Ω // f ω = γ} =
        Fintype.card {ω : Ω // f ω = γ₀})
    (E : Γ → Prop) :
    Probability.eventProb (fun ω : Ω => E (f ω)) = Probability.eventProb E := by
  classical
  let : ∀ γ : Γ, Nonempty {ω : Ω // f ω = γ} := hnonempty
  have hreindex :
      Probability.eventProb (fun ω : Ω => E (f ω)) =
        Probability.eventProb (fun sample : Σ γ : Γ, {ω : Ω // f ω = γ} => E sample.1) := by
    refine Probability.eventProb_equiv (finiteFiberSigmaEquiv f)
      (fun ω : Ω => E (f ω))
      (fun sample : Σ γ : Γ, {ω : Ω // f ω = γ} => E sample.1) ?_
    intro ω
    rfl
  rw [hreindex]
  rw [RazSafra.eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
    (a₀ := γ₀) (β := fun γ : Γ => {ω : Ω // f ω = γ}) hcard
    (fun sample : Σ γ : Γ, {ω : Ω // f ω = γ} => E sample.1)]
  have hfiber :
      ∀ γ : Γ,
        Probability.eventProb (fun _ω : {ω : Ω // f ω = γ} => E γ) =
          (if E γ then (1 : ℝ) else 0) := by
    intro γ
    by_cases hE : E γ
    · have hcard_pos_nat : 0 < Fintype.card {ω : Ω // f ω = γ} :=
        Fintype.card_pos_iff.mpr inferInstance
      have hcard_ne : (Fintype.card {ω : Ω // f ω = γ} : ℝ) ≠ 0 := by
        exact_mod_cast hcard_pos_nat.ne'
      unfold Probability.eventProb Probability.avg
      simp [hE, Finset.sum_const, nsmul_eq_mul, hcard_ne]
    · simp [Probability.eventProb, Probability.avg, hE]
  calc
    Probability.avg (fun γ : Γ =>
        Probability.eventProb (fun _ω : {ω : Ω // f ω = γ} => E γ))
        = Probability.avg (fun γ : Γ => if E γ then (1 : ℝ) else 0) := by
          exact Probability.avg_eq_of_const hfiber
    _ = Probability.eventProb E := rfl

/-- Independent raw plane-point presentations over a fixed genuine
`RS97PlaneSet × F²` sample. -/
abbrev RawIndepPlanePointFiber
    (target : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :=
  {raw : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} //
    rawIndepPlanePointToRS97 raw = target}

/-- Affine transport identifies the raw independent fibers over affine-related genuine
plane-point samples. -/
noncomputable def rawIndepPlanePointFiberAffineEquiv
    {source target : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)}
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (v : Fin 3 → F)
    (hφv : rs97PlanePointAffineImage φ v source = target) :
    RawIndepPlanePointFiber source ≃ RawIndepPlanePointFiber target where
  toFun raw :=
    ⟨rawIndepPlanePointAffineEquiv φ v raw.1, by
      rw [rawIndepPlanePointToRS97_affineEquiv φ v raw.1, raw.2, hφv]⟩
  invFun raw :=
    ⟨rawIndepPlanePointAffineEquiv φ.symm (-(φ.symm v)) raw.1, by
      have htarget_inv :
          rs97PlanePointAffineImage φ.symm (-(φ.symm v)) target = source := by
        rw [← hφv]
        exact rs97PlanePointAffineImage_symm_apply φ v source
      rw [rawIndepPlanePointToRS97_affineEquiv φ.symm (-(φ.symm v)) raw.1,
        raw.2, htarget_inv]⟩
  left_inv raw := by
    apply Subtype.ext
    exact rawIndepPlanePointAffineEquiv_symm_apply φ v raw.1
  right_inv raw := by
    apply Subtype.ext
    exact rawIndepPlanePointAffineEquiv_apply_symm φ v raw.1

/-- Every genuine sample has a nonempty fiber under the independent raw quotient map. -/
theorem rawIndepPlanePointFiber_nonempty
    (target : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    Nonempty (RawIndepPlanePointFiber (F := F) target) :=
  ⟨⟨rs97PlanePointCanonicalRawIndep target,
    rawIndepPlanePointToRS97_canonicalRawIndep target⟩⟩

/-- The fibers of the independent raw quotient/readout map all have the same
cardinality. -/
theorem rawIndepPlanePointFiber_card_eq
    (source target : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    Fintype.card (RawIndepPlanePointFiber (F := F) source) =
      Fintype.card (RawIndepPlanePointFiber (F := F) target) := by
  rcases exists_rs97PlanePointAffineImage_eq source target with ⟨φ, v, hφv⟩
  exact Fintype.card_congr (rawIndepPlanePointFiberAffineEquiv φ v hφv)

/-- The raw independent chart quotient/readout map transports uniform probability
exactly to the genuine `RS97PlaneSet × F²` sampler. -/
theorem rawIndepPlanePointToRS97_eventProb_eq
    (E : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) → Prop) :
    Probability.eventProb
        (fun raw : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} =>
          E (rawIndepPlanePointToRS97 raw)) =
      Probability.eventProb E := by
  classical
  let Target := RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)
  let γ₀ : Target := Classical.choice inferInstance
  exact eventProb_comp_eq_of_fiber_card_const
    (f := rawIndepPlanePointToRS97 (F := F)) γ₀
    (fun γ => rawIndepPlanePointFiber_nonempty (F := F) γ)
    (fun γ => rawIndepPlanePointFiber_card_eq (F := F) γ γ₀)
    E

/-- Probability-level raw quotient/counting transport for the `Err₁` table event:
uniform independent raw chart presentations and the uniform genuine
`RS97PlaneSet × F²` sampler give the same mass. -/
theorem rawIndepPlanePoint_rawRechart_eventProb_eq_table
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (fun raw : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} =>
          rawRechartSpErr1PlanePointTable r a T hTdeg ρ raw.1) =
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) := by
  calc
    Probability.eventProb
        (fun raw : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} =>
          rawRechartSpErr1PlanePointTable r a T hTdeg ρ raw.1)
        = Probability.eventProb
            (fun raw : {sample : Plane F 3 × (Fin 2 → F) // sample.1.indep} =>
              rs97SpErr1PlanePointTable 3 r a T ρ (rawIndepPlanePointToRS97 raw)) := by
          refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
          intro raw
          exact rawIndepPlanePointToRS97_rawRechart_iff_table T r hTdeg a ρ raw
    _ = Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) :=
          rawIndepPlanePointToRS97_eventProb_eq
            (rs97SpErr1PlanePointTable 3 r a T ρ)

/-- Pulling the raw chart event back along the canonical chosen-chart section is exactly
the genuine `RS97PlaneSet × F²` table event. -/
theorem rs97PlanePointCanonicalRawIndep_rawRechart_iff_table
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F)) :
    rawRechartSpErr1PlanePointTable r a T hTdeg ρ
        (rs97PlanePointCanonicalRawIndep sample).1 ↔
      rs97SpErr1PlanePointTable 3 r a T ρ sample := by
  rw [rawIndepPlanePointToRS97_rawRechart_iff_table T r hTdeg a ρ
    (rs97PlanePointCanonicalRawIndep sample)]
  rw [rawIndepPlanePointToRS97_canonicalRawIndep sample]

/-- Probability-level form of `rs97PlanePointCanonicalRawIndep_rawRechart_iff_table`. -/
theorem rs97PlanePointCanonicalRawIndep_rawRechart_eventProb_eq_table
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) =>
        rawRechartSpErr1PlanePointTable r a T hTdeg ρ
          (rs97PlanePointCanonicalRawIndep sample).1) =
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) := by
  refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact rs97PlanePointCanonicalRawIndep_rawRechart_iff_table T r hTdeg a ρ sample

/--
**Dimension-`3` DFKRS Claim 4.12 from Lemma 4.6.**

For a geometric plane assignment `T` over the
`RS97PlaneSet F 3` sampler, the plane-point `Err₁` event has mass
`O(ρ^{1/3})`. The event itself carries the samplewise negative restriction
condition; no global "no permissible LDF exists" assumption belongs in this
statement.

The statement is restricted to `d = 3` because the square-root same-point reduction
(`RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb_le_impermissible_add_alphaPlus`) is
formalized in dimension `3`. The all-dimensional Claim 4.12 is obtained separately through
the line-conditioned Claim 4.8 argument
(`rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned`).
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_from_lemma46 :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        0 < ρ → ρ ≤ 1 →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  exact rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_paper_dim3 (F := F)

/-- Event-level `RS97PlaneSet` Claim 4.12 cubic bound. This is the geometric
plane-point acceptance bound applied to the exact `Err₁` table event, so the
"no `ρ`-permissible restriction" conjunct is retained. -/
theorem rs97SpErr1PlanePointTable_cubicContrapositive_alphaBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < ρ →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (ρ ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
          ρ ^ ((2 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < ρ) →
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) ≤
          C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases Claims.claim_4_12_rs97PlaneSet_cubicContrapositive_alphaBudget (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r ρ hTdeg hρ hfield hpow halpha hno
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb 3 r a T ρ).trans
    (hclaim a T r ρ hTdeg hρ hfield hpow halpha hno)

/-- Cubic Claim 4.12 bound transported to the induced raw prover over the
`RS97PlaneSet` plane-point sampler. -/
theorem rs97SpErr1PlanePoint_rechartPlaneProver_cubicContrapositive_alphaBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < ρ →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (ρ ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
          ρ ^ ((2 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < ρ) →
        Probability.eventProb
            (rs97SpErr1PlanePoint 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ) ≤
          C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubicContrapositive_alphaBudget (F := F) with
    ⟨C, c, hC, hc, htable⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r ρ hTdeg hρ hfield hpow halpha hno
  rw [rs97SpErr1PlanePoint_eventProb_rechartPlaneProver_eq_table T r hTdeg a ρ]
  exact htable a T r ρ hTdeg hρ hfield hpow halpha hno

/-- Cubic Claim 4.12 bound after the exact chart re-centering: the
`RS97PlaneSet` random point is expressed as the base point of the re-centered raw chart,
using the raw prover induced by the geometric table. -/
theorem recenteredRs97RawSpErr1plane_cubicContrapositive_alphaBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < ρ →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (ρ ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
          ρ ^ ((2 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction a g < ρ) →
        Probability.eventProb
            (fun sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) =>
              spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ
                (((planeEquivAffPlane F 3).symm
                  (sample.1.chart : RazSafra.AffPlane F 3)).recenter sample.2)) ≤
          C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubicContrapositive_alphaBudget (F := F) with
    ⟨C, c, hC, hc, htable⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r ρ hTdeg hρ hfield hpow halpha hno
  have hinv :
      PlaneProverChartInvariant (rs97PlaneSetRechartPlaneProver T r hTdeg) :=
    rs97PlaneSetRechartPlaneProver_chartInvariant T r hTdeg
  calc
    Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F 3 × (Fin 2 → F) =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ
            (((planeEquivAffPlane F 3).symm
              (sample.1.chart : RazSafra.AffPlane F 3)).recenter sample.2))
        = Probability.eventProb
            (rs97SpErr1PlanePoint 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ) := by
          rw [rs97SpErr1PlanePoint_eventProb_eq_recenteredRawBase_of_chartInvariant
            a hinv ρ]
    _ = Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) :=
        rs97SpErr1PlanePoint_eventProb_rechartPlaneProver_eq_table T r hTdeg a ρ
    _ ≤ C * ρ ^ ((1 : ℝ) / 3) :=
        htable a T r ρ hTdeg hρ hfield hpow halpha hno

omit [DecidableEq F] in
/-- In dimension three, a uniformly sampled raw plane chart is non-genuine with probability
at most `1 / |F|`. This transports the Raz--Safra raw-chart degeneracy count
through `Plane ≃ AffPlane`. -/
theorem plane_not_indep_eventProb_le_inv_card_dim3 :
    Probability.eventProb (fun P : Plane F 3 => ¬ P.indep) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  rw [show (fun P : Plane F 3 => ¬ P.indep) =
        (fun P => (fun p : RazSafra.AffPlane F 3 => ¬ p.Indep) (planeEquivAffPlane F 3 P))
        from rfl,
      DHK.eventProb_comp_equiv (planeEquivAffPlane F 3)
        (fun p : RazSafra.AffPlane F 3 => ¬ p.Indep)]
  exact RazSafra.eventProb_affPlane_not_indep_le_inv_card (F := F)

omit [DecidableEq F] in
/-- The same degeneracy loss for the raw plane-point sampler: adding an independent chart
parameter does not change the non-genuine plane marginal. -/
theorem planePoint_not_indep_eventProb_le_inv_card_dim3 :
    Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) => ¬ sample.1.indep) ≤
      1 / (Fintype.card F : ℝ) := by
  rw [DHK.eventProb_fst (fun P : Plane F 3 => ¬ P.indep)]
  exact plane_not_indep_eventProb_le_inv_card_dim3 (F := F)

omit [DecidableEq F] in
/-- Any raw plane-point event is bounded by its mass on independent raw charts plus the
dimension-three degenerate-chart loss. This is the sampler-side counterpart of the
chart-invariance results above; it keeps the degenerate raw charts as an explicit slack term
instead of identifying the raw sampler with the RS97 sampler. -/
theorem planePoint_eventProb_le_indep_add_inv_card_dim3
    (E : Plane F 3 × (Fin 2 → F) → Prop) :
    Probability.eventProb E ≤
      Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) => sample.1.indep ∧ E sample) +
        1 / (Fintype.card F : ℝ) := by
  classical
  have hsplit :
      Probability.eventProb E ≤
        Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          (sample.1.indep ∧ E sample) ∨ ¬ sample.1.indep) := by
    refine Probability.eventProb_mono ?_
    intro sample hsample
    by_cases hindep : sample.1.indep
    · exact Or.inl ⟨hindep, hsample⟩
    · exact Or.inr hindep
  calc
    Probability.eventProb E
        ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
            (sample.1.indep ∧ E sample) ∨ ¬ sample.1.indep) := hsplit
    _ ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
            sample.1.indep ∧ E sample) +
          Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) => ¬ sample.1.indep) :=
        DHK.eventProb_or_le
          (fun sample : Plane F 3 × (Fin 2 → F) => sample.1.indep ∧ E sample)
          (fun sample : Plane F 3 × (Fin 2 → F) => ¬ sample.1.indep)
    _ ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
            sample.1.indep ∧ E sample) +
          1 / (Fintype.card F : ℝ) := by
        have hbad := planePoint_not_indep_eventProb_le_inv_card_dim3 (F := F)
        linarith

/-- Raw plane-point `Err₁` for the induced prover is bounded by the geometric pullback
event on genuine raw charts plus the explicit non-genuine-chart loss.
`rawIndepPlanePoint_rawRechart_eventProb_eq_table` identifies the pullback mass
on uniform independent raw charts with the uniform `RS97PlaneSet` table-event mass. -/
theorem rawPlanePoint_spErr1planeAt_rechart_eventProb_le_pullback_add_inv_card_dim3
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
        spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ
          sample.1 sample.2) ≤
      Probability.eventProb (rawRechartSpErr1PlanePointTable r a T hTdeg ρ) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let E : Plane F 3 × (Fin 2 → F) → Prop := fun sample =>
    spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ sample.1 sample.2
  have hsplit := planePoint_eventProb_le_indep_add_inv_card_dim3 (F := F) E
  have hindep_le :
      Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) ≤
        Probability.eventProb (rawRechartSpErr1PlanePointTable r a T hTdeg ρ) := by
    refine Probability.eventProb_mono ?_
    intro sample hsample
    rcases sample with ⟨P, st⟩
    exact (rawRechartSpErr1PlanePointTable_iff_spErr1planeAt_of_indep
      T r hTdeg a ρ P hsample.1 st).2 hsample.2
  calc
    Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
        spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ
          sample.1 sample.2)
        = Probability.eventProb E := rfl
    _ ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) + 1 / (Fintype.card F : ℝ) := hsplit
    _ ≤ Probability.eventProb (rawRechartSpErr1PlanePointTable r a T hTdeg ρ) +
          1 / (Fintype.card F : ℝ) := by
        linarith

omit [DecidableEq F] in
/-- The unnormalized independent-chart part of the event has no more mass than the
corresponding uniform subtype sampler. -/
theorem planePoint_indep_eventProb_le_rawIndep_eventProb
    (E : Plane F 3 × (Fin 2 → F) → Prop) :
    Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) => sample.1.indep ∧ E sample) ≤
      Probability.eventProb (fun raw : RawIndepPlanePointSample (F := F) => E raw.1) := by
  classical
  let space : Plane F 3 × (Fin 2 → F) → Prop := fun sample => sample.1.indep
  let event : Plane F 3 × (Fin 2 → F) → Prop := E
  by_cases hspace_zero : Probability.eventProb space = 0
  · have hmono :
        Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
            space sample ∧ event sample) ≤
          Probability.eventProb space :=
        Probability.eventProb_mono (fun _sample hsample => hsample.1)
    have hnonneg :
        0 ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          space sample ∧ event sample) :=
      Probability.eventProb_nonneg _
    have hzero :
        Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          space sample ∧ event sample) = 0 := by
      linarith
    rw [show (fun sample : Plane F 3 × (Fin 2 → F) => sample.1.indep ∧ E sample) =
        (fun sample : Plane F 3 × (Fin 2 → F) => space sample ∧ event sample) from rfl,
      hzero]
    exact Probability.eventProb_nonneg _
  · have hspace_nonneg : 0 ≤ Probability.eventProb space :=
      Probability.eventProb_nonneg _
    have hspace_pos : 0 < Probability.eventProb space :=
      lt_of_le_of_ne hspace_nonneg (Ne.symm hspace_zero)
    let P0 : Plane F 3 := { base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }
    let st0 : Fin 2 → F := 0
    let : Nonempty (Plane F 3 × (Fin 2 → F)) :=
      ⟨(P0, st0)⟩
    have hsubtype :
        Probability.eventProb (fun raw : RawIndepPlanePointSample (F := F) => E raw.1) =
          RazSafra.conditionalEventProb space event := by
      simpa [RawIndepPlanePointSample, space, event] using
        (RazSafra.eventProb_subtype_eq_conditionalEventProb
          (Ω := Plane F 3 × (Fin 2 → F)) space event)
    have hcond :
        RazSafra.conditionalEventProb space event =
          Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
            space sample ∧ event sample) / Probability.eventProb space :=
      RazSafra.conditionalEventProb_eq_eventProb_div space event
    have hspace_le_one : Probability.eventProb space ≤ 1 :=
      Probability.eventProb_le_one space
    have hevent_nonneg :
        0 ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          space sample ∧ event sample) :=
      Probability.eventProb_nonneg _
    rw [show (fun sample : Plane F 3 × (Fin 2 → F) => sample.1.indep ∧ E sample) =
        (fun sample : Plane F 3 × (Fin 2 → F) => space sample ∧ event sample) from rfl,
      hsubtype, hcond]
    rw [le_div_iff₀ hspace_pos]
    nlinarith

/-- The full raw rechart event is bounded by the genuine table event plus the
non-independent raw-chart loss. -/
theorem rawRechartSpErr1PlanePointTable_eventProb_le_table_add_inv_card_dim3
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb (rawRechartSpErr1PlanePointTable r a T hTdeg ρ) ≤
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let E : Plane F 3 × (Fin 2 → F) → Prop :=
    rawRechartSpErr1PlanePointTable r a T hTdeg ρ
  have hsplit :=
    planePoint_eventProb_le_indep_add_inv_card_dim3 (F := F) E
  have hindep :
      Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) ≤
        Probability.eventProb (fun raw : RawIndepPlanePointSample (F := F) => E raw.1) :=
    planePoint_indep_eventProb_le_rawIndep_eventProb (F := F) E
  have hquot :
      Probability.eventProb (fun raw : RawIndepPlanePointSample (F := F) => E raw.1) =
        Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) := by
    simpa [E] using
      rawIndepPlanePoint_rawRechart_eventProb_eq_table T r hTdeg a ρ
  calc
    Probability.eventProb (rawRechartSpErr1PlanePointTable r a T hTdeg ρ)
        = Probability.eventProb E := rfl
    _ ≤ Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) +
          1 / (Fintype.card F : ℝ) := hsplit
    _ ≤ Probability.eventProb (fun raw : RawIndepPlanePointSample (F := F) => E raw.1) +
          1 / (Fintype.card F : ℝ) :=
        add_le_add hindep le_rfl
    _ = Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) +
          1 / (Fintype.card F : ℝ) := by rw [hquot]

/-- Raw plane-point `Err₁` for the recharted prover is bounded by the genuine
table event plus the two explicit raw-chart losses: one for reducing to
independent charts and one for the rechart pullback. -/
theorem rawPlanePoint_spErr1planeAt_rechart_eventProb_le_table_add_two_inv_card_dim3
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
        spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ
          sample.1 sample.2) ≤
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) +
        2 / (Fintype.card F : ℝ) := by
  classical
  have hpull :=
    rawPlanePoint_spErr1planeAt_rechart_eventProb_le_pullback_add_inv_card_dim3
      T r hTdeg a ρ
  have htable :=
    rawRechartSpErr1PlanePointTable_eventProb_le_table_add_inv_card_dim3
      T r hTdeg a ρ
  calc
    Probability.eventProb (fun sample : Plane F 3 × (Fin 2 → F) =>
        spErr1planeAt 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ
          sample.1 sample.2)
        ≤ Probability.eventProb (rawRechartSpErr1PlanePointTable r a T hTdeg ρ) +
          1 / (Fintype.card F : ℝ) := hpull
    _ ≤ (Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) +
          1 / (Fintype.card F : ℝ)) +
          1 / (Fintype.card F : ℝ) :=
        add_le_add htable le_rfl
    _ = Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) +
          2 / (Fintype.card F : ℝ) := by ring

/-- Base-point raw `Err₁` for the recharted prover has the same bound as the
raw plane-point event, by chart-invariant re-centering. -/
theorem rawPlane_spErr1plane_rechart_eventProb_le_table_add_two_inv_card_dim3
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (a : (Fin 3 → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun P : Plane F 3 =>
        spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ P) ≤
      Probability.eventProb (rs97SpErr1PlanePointTable 3 r a T ρ) +
        2 / (Fintype.card F : ℝ) := by
  classical
  have hinv :
      PlaneProverChartInvariant (rs97PlaneSetRechartPlaneProver T r hTdeg) :=
    rs97PlaneSetRechartPlaneProver_chartInvariant T r hTdeg
  rw [← spErr1planeAt_eventProb_eq_spErr1plane_of_chartInvariant a hinv ρ]
  exact rawPlanePoint_spErr1planeAt_rechart_eventProb_le_table_add_two_inv_card_dim3
    T r hTdeg a ρ

/--
Raw/base-point Claim 4.12 delta-form for a prover induced by an
`RS97PlaneSet` table.  This is not an arbitrary raw-prover theorem: the
chart-invariant rechart prover is exactly the object for which the raw sampler
transport is valid.
-/
theorem rawPlane_spErr1plane_rechart_eventProb_le_from_lemma46_delta_paper_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        Claims.rsLemma46Threshold (F := F) 3 r C c delta →
        0 < rho →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        Probability.eventProb (fun P : Plane F 3 =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) rho P) ≤
          Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) +
            2 * rho / delta + 2 / (Fintype.card F : ℝ) := by
  classical
  rcases rs97SpErr1PlanePointTable_eventProb_le_from_lemma46_delta_paper (F := F) with
    ⟨C, c, hC, hc, htableClaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho delta hTdeg hthreshold hrho_pos hdelta_pos hfield
  have hraw :=
    rawPlane_spErr1plane_rechart_eventProb_le_table_add_two_inv_card_dim3
      T r hTdeg a rho
  have htable :=
    htableClaim a T r rho delta hTdeg hthreshold hrho_pos hdelta_pos hfield
  linarith

/--
Cubic raw/base-point Claim 4.12 for a prover induced by a genuine
`RS97PlaneSet` table, with the finite raw-chart loss kept explicit.
-/
theorem rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaBudget_paper_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        Probability.eventProb (fun P : Plane F 3 =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) rho P) ≤
          C * rho ^ ((1 : ℝ) / 3) + 2 / (Fintype.card F : ℝ) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaBudget_paper (F := F) with
    ⟨C, c, hC, hc, htableClaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hrho_pos hfield hthreshold halpha
  have hraw :=
    rawPlane_spErr1plane_rechart_eventProb_le_table_add_two_inv_card_dim3
      T r hTdeg a rho
  have htable :=
    htableClaim a T r rho hTdeg hrho_pos hfield hthreshold halpha
  linarith

/--
Cubic raw/base-point Claim 4.12 for a prover induced by a genuine
`RS97PlaneSet` table, with the finite raw-chart loss absorbed into the
constant.  The final hypothesis is the exact finite-sampler loss introduced by
transporting from the chart-independent `RS97PlaneSet × F²` sampler to the raw
uniform `Plane F 3` sampler.
-/
theorem rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaBudget_absorbed_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        2 / (Fintype.card F : ℝ) ≤ rho ^ ((1 : ℝ) / 3) →
        Probability.eventProb (fun P : Plane F 3 =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) rho P) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaBudget_paper_dim3 (F := F) with
    ⟨C0, c, hC0, hc, hrawClaim⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · linarith
  intro a T r rho hTdeg hrho_pos hfield hthreshold halpha hrawLoss
  have hC0_le_Cout : C0 ≤ Cout := by
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (rho ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hbound :=
    hrawClaim a T r rho hTdeg hrho_pos hfield hthreshold0 halpha
  calc
    Probability.eventProb (fun P : Plane F 3 =>
        spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) rho P)
        ≤ C0 * rho ^ ((1 : ℝ) / 3) + 2 / (Fintype.card F : ℝ) := hbound
    _ ≤ C0 * rho ^ ((1 : ℝ) / 3) + rho ^ ((1 : ℝ) / 3) :=
      add_le_add le_rfl hrawLoss
    _ = Cout * rho ^ ((1 : ℝ) / 3) := by ring

omit [DecidableEq F] in
/--
The paper-style small-`alphaPlus` field budget also absorbs the finite raw-chart
sampler loss of the rechart transport.  This is the finite-field
numerics behind replacing the explicit `2 / |F|` term by the cubic scale.
-/
theorem two_inv_card_le_rpow_one_third_of_alphaPlus_le_rpow_four_thirds_div_four
    {r : ℕ} {rho : ℝ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4) :
    2 / (Fintype.card F : ℝ) ≤ rho ^ ((1 : ℝ) / 3) := by
  have hinv :
      1 / (Fintype.card F : ℝ) ≤
        Real.sqrt (RazSafra.alphaPlus (F := F) r) :=
    RazSafra.inv_card_le_sqrt_alphaPlus (F := F) r
  have hpow43_nonneg : 0 ≤ rho ^ ((4 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  have hsqrt_rho43 :
      Real.sqrt (rho ^ ((4 : ℝ) / 3)) = rho ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsqrt_alpha_le :
      Real.sqrt (RazSafra.alphaPlus (F := F) r) ≤
        rho ^ ((2 : ℝ) / 3) / 2 := by
    calc
      Real.sqrt (RazSafra.alphaPlus (F := F) r)
          ≤ Real.sqrt (rho ^ ((4 : ℝ) / 3) / 4) :=
            Real.sqrt_le_sqrt halphaSmall
      _ = Real.sqrt (rho ^ ((4 : ℝ) / 3)) / Real.sqrt (4 : ℝ) := by
        rw [Real.sqrt_div hpow43_nonneg]
      _ = rho ^ ((2 : ℝ) / 3) / 2 := by
        rw [hsqrt_rho43, hsqrt_four]
  have hrpow23_le :
      rho ^ ((2 : ℝ) / 3) ≤ rho ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
  calc
    2 / (Fintype.card F : ℝ)
        = 2 * (1 / (Fintype.card F : ℝ)) := by ring
    _ ≤ 2 * Real.sqrt (RazSafra.alphaPlus (F := F) r) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ ≤ 2 * (rho ^ ((2 : ℝ) / 3) / 2) :=
        mul_le_mul_of_nonneg_left hsqrt_alpha_le (by norm_num)
    _ = rho ^ ((2 : ℝ) / 3) := by ring
    _ ≤ rho ^ ((1 : ℝ) / 3) := hrpow23_le

/--
Cubic raw/base-point Claim 4.12 for `RS97PlaneSet` rechart provers,
with the raw sampler loss and the `r/|F|` field budget both derived from the
standard small-`alphaPlus` hypothesis.
-/
theorem rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaSmall_absorbed_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        Probability.eventProb (fun P : Plane F 3 =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) rho P) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaBudget_absorbed_dim3
      (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold
  rcases alphaPlus_small_four_thirds_to_claim412_budgets
      (F := F) (r := r) hrho_pos hrho_le_one halphaSmall with
    ⟨hfield, halpha⟩
  have hrawLoss :
      2 / (Fintype.card F : ℝ) ≤ rho ^ ((1 : ℝ) / 3) :=
    two_inv_card_le_rpow_one_third_of_alphaPlus_le_rpow_four_thirds_div_four
      (F := F) (r := r) hrho_pos hrho_le_one halphaSmall
  exact hclaim a T r rho hTdeg hrho_pos hfield hthreshold halpha hrawLoss

/--
Cubic raw/base-point Claim 4.12 for `RS97PlaneSet` rechart provers
from the bare Lemma-4.6 threshold.  This is the raw-plane counterpart of
`rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_paper_dim3`: the finite
raw-chart loss and the `alphaPlus`/field budgets are all derived from the
single threshold after increasing the absolute constant by `1`.
-/
theorem rawPlane_spErr1plane_rechart_cubic_fromLemma46_threshold_absorbed_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < rho →
        rho ≤ 1 →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho →
        Probability.eventProb (fun P : Plane F 3 =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) rho P) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaSmall_absorbed_dim3
      (F := F) with
    ⟨C0, c, hC0, hc, hclaim⟩
  let C := C0 + 1
  refine ⟨C, c, ?_, hc, ?_⟩
  · dsimp [C]
    linarith
  intro a T r rho hTdeg hrho_pos hrho_le_one hthreshold
  have hC0_le_C : C0 ≤ C := by
    dsimp [C]
    linarith
  have hC_one : 1 ≤ C := by
    dsimp [C]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold_C0_rho :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_C hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hrho_le_twothirds : rho ≤ rho ^ ((2 : ℝ) / 3) := by
    calc
      rho = rho ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ rho ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (rho ^ ((2 : ℝ) / 3)) :=
    lt_of_lt_of_le hthreshold_C0_rho hrho_le_twothirds
  have halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
    Claims.alphaPlus_le_four_thirds_div_four_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := rho) (C := C) (c := c)
      hC_one hc hrho_pos hrho_le_one hthreshold
  have hbound :=
    hclaim a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold0
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  exact hbound.trans (mul_le_mul_of_nonneg_right hC0_le_C hrpow_nonneg)

/--
Seeded SP-plane `Err₁` transport for the `RS97PlaneSet` rechart
prover in dimension `3`.  This combines:

* the raw-plane Claim 4.12 bound for each fixed outer seed; and
* the seeded Claim 4.13 sampler coupling, which replaces the SP plane
  distribution by a uniform raw plane with the explicit finite-field slack.

This is the paper's random-plane-assignment extension of Claim 4.12 applied to
the SP plane sampler, while keeping the point assignment `a` fixed.
-/
theorem subSp_spErr1plane_rechart_seeded_cubic_fromLemma46_alphaSmall_absorbed_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (rho : ℝ),
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr1plane 3 r a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                rho (spPlane Cflat sample.2)) ≤
          C * rho ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaSmall_absorbed_dim3
      (F := F) with
    ⟨C, c, hC, hc, hraw⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne m r Cflat a T hTdeg rho hrho_pos hrho_le_one halphaSmall hthreshold
  have hplane :
      Probability.eventProb
          (fun sample : Ξ × Plane F 3 =>
            spErr1plane 3 r a
              (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
              rho sample.2) ≤
        C * rho ^ ((1 : ℝ) / 3) := by
    refine Probability.eventProb_prod_le_of_right_fiber_bound
      (A := Ξ) (B := Plane F 3)
      (E := fun sample : Ξ × Plane F 3 =>
        spErr1plane 3 r a
          (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
          rho sample.2) ?_
    intro ξ
    exact hraw a (T ξ) r rho (hTdeg ξ) hrho_pos hrho_le_one halphaSmall hthreshold
  have hcouple :=
    Claims.claim_4_13_seeded_plane_event_coupling Cflat
      (fun ξ P₀ =>
        spErr1plane 3 r a
          (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) rho P₀)
  have hplane_with_slack :
      Probability.eventProb
          (fun sample : Ξ × Plane F 3 =>
            spErr1plane 3 r a
              (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
              rho sample.2) + Claims.claim413PlaneSlack F ≤
        C * rho ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
    linarith
  exact hcouple.trans hplane_with_slack

/--
Seeded SP-plane `Err₁` transport from the bare Lemma-4.6 threshold.

This is the threshold-only version of
`subSp_spErr1plane_rechart_seeded_cubic_fromLemma46_alphaSmall_absorbed_dim3`;
it is the seeded Claim 4.12 step used in the dimension-`3` Claim
4.16 argument.
-/
theorem subSp_spErr1plane_rechart_seeded_cubic_fromLemma46_threshold_absorbed_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (rho : ℝ),
        0 < rho →
        rho ≤ 1 →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho →
        Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr1plane 3 r a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                rho (spPlane Cflat sample.2)) ≤
          C * rho ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases subSp_spErr1plane_rechart_seeded_cubic_fromLemma46_alphaSmall_absorbed_dim3
      (F := F) with
    ⟨C0, c, hC0, hc, hclaim⟩
  let C := C0 + 1
  refine ⟨C, c, ?_, hc, ?_⟩
  · dsimp [C]
    linarith
  intro Ξ hΞ hΞne m r Cflat a T hTdeg rho hrho_pos hrho_le_one hthreshold
  have hC0_le_C : C0 ≤ C := by
    dsimp [C]
    linarith
  have hC_one : 1 ≤ C := by
    dsimp [C]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold_C0_rho :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_C hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hrho_le_twothirds : rho ≤ rho ^ ((2 : ℝ) / 3) := by
    calc
      rho = rho ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ rho ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (rho ^ ((2 : ℝ) / 3)) :=
    lt_of_lt_of_le hthreshold_C0_rho hrho_le_twothirds
  have halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
    Claims.alphaPlus_le_four_thirds_div_four_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := rho) (C := C) (c := c)
      hC_one hc hrho_pos hrho_le_one hthreshold
  have hbound :=
    hclaim Cflat a T hTdeg rho hrho_pos hrho_le_one halphaSmall hthreshold0
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  calc
    Probability.eventProb
        (fun sample : Ξ × SubSpThree F 3 m =>
          spErr1plane 3 r a
            (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
            rho (spPlane Cflat sample.2))
        ≤ C0 * rho ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := hbound
    _ ≤ C * rho ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
      add_le_add (mul_le_mul_of_nonneg_right hC0_le_C hrpow_nonneg) le_rfl

/-- `f` restricts to the prover's subspace-LDF `gU ω` on the whole subspace `U` selected at
`ω`: `f|_U = g^U` (§4.1, §4.2). This is agreement for every chart parameter of the
sampled affine subspace, not just at the local-reader query points. -/
def restrictsToSubspaceLDF {d m r : ℕ} (C : CommonFlat F d m) (f : LDF F d r)
    (gU : SubSpThree F d m → LDF F d r) (ω : SubSpThree F d m) : Prop :=
  ∀ p : SubSpParam F m,
    f.eval (subSpPoint C ω.1 p.1 p.2) = (gU ω).eval (subSpPoint C ω.1 p.1 p.2)

/-- **`spErr`** (§4.1, the subspace-level SP reader-error event): the
subspace-LDF `g^U = gU ω` agrees with the assignment `a` at the SP test point
`y = subSpThreePt C ω 0`, yet `g^U` is the restriction to `U` of **no** `ρ`-point-permissible
global LDF. This is the SP reader-error over the subspace `U` (not merely the
plane), as in the strengthened Lemma 4.3 statement of §4.1. -/
def spErr {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (gU : SubSpThree F d m → LDF F d r) (ρ : ℝ) (ω : SubSpThree F d m) : Prop :=
  (gU ω).eval (subSpThreePt C ω 0) = a (subSpThreePt C ω 0) ∧
    ¬ ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToSubspaceLDF C f gU ω

/-- **`spErr2`** (Claim 4.16, `Err₂`): the residual `spErr ∧ ¬ spErr1plane (P ω)` — no
`ρ`-permissible LDF restricts to `g^U` on `U`, yet (when `¬Err₁`) one *does* restrict on the
plane `P ω ⊆ U`. By construction `spErr ⊆ (spErr1plane ∘ P) ∪ spErr2`, so the split `hsub` is
the law of excluded middle (the paper's "obviously `Err ⊆ Err₁ ∪ Err₂`"). -/
def spErr2 {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (prv : PlaneProver F d r) (gU : SubSpThree F d m → LDF F d r) (ρ : ℝ)
    (ω : SubSpThree F d m) : Prop :=
  spErr C a gU ρ ω ∧ ¬ spErr1plane d r a prv ρ (spPlane C ω)

/-! ### The split `hsub` (the containment `Err ⊆ Err₁ ∪ Err₂` in the proof of Claim 4.16) -/

omit [DecidableEq F] in
/-- **`hsub` (Claim 4.16).** The concrete SP error splits as
`spErr ⊆ (spErr1plane ∘ P) ∪ spErr2`. This is the paper's "obviously `Err ⊆ Err₁ ∪ Err₂`":
`spErr2` is the literal residual `spErr ∧ ¬spErr1plane (P ω)`, so the split is the law of
excluded middle on `spErr1plane (P ω)`. -/
theorem spErr_sub {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (prv : PlaneProver F d r) (gU : SubSpThree F d m → LDF F d r) (ρ : ℝ)
    (ω : SubSpThree F d m) :
    spErr C a gU ρ ω →
      spErr1plane d r a prv ρ (spPlane C ω) ∨ spErr2 C a prv gU ρ ω := by
  intro hErr
  by_cases h1 : spErr1plane d r a prv ρ (spPlane C ω)
  · exact Or.inl h1
  · exact Or.inr ⟨hErr, h1⟩

/--
**Concrete Claim 4.16 assembly with an explicit plane-level constant.** If the
uniform raw-plane `Err₁` event has mass at most `A · ρ^(1/3)` and the residual
`Err₂` event has mass at most `ρ`, then the SP reader-error event has
mass at most `(A + 1) · ρ^(1/3)` plus the Claim 4.13 plane-marginal slack.

This theorem is the paper's Claim 4.16 union/coupling step specialized to the
concrete `spErr` events; its two inputs are the plane-level Claim 4.12 bound and the
`Err₂` counting bound. -/
theorem spErr_bound_from_planeErr1_bound {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r) {ρ A : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hplane : Probability.eventProb (fun P₀ : Plane F d => spErr1plane d r a prv ρ P₀) ≤
      A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb (fun ω : SubSpThree F d m => spErr2 C a prv gU ρ ω) ≤ ρ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spErr C a gU ρ ω) ≤
      (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
  Claims.claim_4_16_sampler_const C
    (fun P₀ : Plane F d => spErr1plane d r a prv ρ P₀)
    hρ_pos hρ_le
    (fun ω hErr => spErr_sub C a prv gU ρ ω hErr)
    hplane h2

/--
Seeded dimension-`3` rechart SP bound with the `Err₂` contribution supplied
as the paper §4.2 union-bound input.  The outer seed may choose both the
geometric plane table and the subspace prover; the assignment to the ambient
point function `a` remains fixed, as in the random-plane-assignment extension
of Claim 4.12.
-/
theorem spErr_bound_rechart_seeded_dim3_alphaSmall :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr2 Cflat a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                (gU sample.1) ρ sample.2) ≤ ρ →
        Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr Cflat a (gU sample.1) ρ sample.2) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases subSp_spErr1plane_rechart_seeded_cubic_fromLemma46_alphaSmall_absorbed_dim3
      (F := F) with
    ⟨C0, c, hC0, hc, hErr1⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · linarith
  intro Ξ hΞ hΞne m r Cflat a T hTdeg gU ρ hρ_pos hρ_le halphaSmall hthreshold h2
  have hC0_le_Cout : C0 ≤ Cout := by
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (ρ ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hErr1_bound :
      Probability.eventProb
          (fun sample : Ξ × SubSpThree F 3 m =>
            spErr1plane 3 r a
              (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
              ρ (spPlane Cflat sample.2)) ≤
        C0 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
    hErr1 Cflat a T hTdeg ρ hρ_pos hρ_le halphaSmall hthreshold0
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  calc
    Probability.eventProb
        (fun sample : Ξ × SubSpThree F 3 m =>
          spErr Cflat a (gU sample.1) ρ sample.2)
        ≤ Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr1plane 3 r a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                ρ (spPlane Cflat sample.2) ∨
              spErr2 Cflat a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                (gU sample.1) ρ sample.2) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          exact spErr_sub Cflat a
            (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
            (gU sample.1) ρ sample.2 hsample
    _ ≤ Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr1plane 3 r a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                ρ (spPlane Cflat sample.2)) +
          Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr2 Cflat a
                (rs97PlaneSetRechartPlaneProver (T sample.1) r (hTdeg sample.1))
                (gU sample.1) ρ sample.2) :=
          DHK.eventProb_or_le _ _
    _ ≤ (C0 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) + ρ :=
          add_le_add hErr1_bound h2
    _ ≤ Cout * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
          nlinarith

/-! ### The comparison `hplane_eq` (`eventProb_mono`) -/

/-- The "prover agrees with `a` at the plane base point" event, on `Plane F d`. The
uniform-plane mass of `spErr1plane` is at most this (dropping the "no permissible" conjunct). -/
def planeBaseAgree (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (P₀ : Plane F d) : Prop :=
  (prv P₀).eval (fun _ : Fin 2 => 0) = a P₀.base

instance (d r : ℕ) (a : (Fin d → F) → F) (prv : PlaneProver F d r) :
    DecidablePred (planeBaseAgree d r a prv) := fun _ => Classical.dec _

omit [DecidableEq F] in
/-- The uniform-plane mass of `spErr1plane` is at most the uniform-plane mass of
`planeBaseAgree` (drop the "no permissible" conjunct, then `eventProb_mono`). -/
theorem spErr1plane_eventProb_le_baseAgree (d r : ℕ) (a : (Fin d → F) → F)
    (prv : PlaneProver F d r) (ρ : ℝ) :
    Probability.eventProb (fun P₀ : Plane F d => spErr1plane d r a prv ρ P₀) ≤
      Probability.eventProb (fun P₀ : Plane F d => planeBaseAgree d r a prv P₀) := by
  apply Probability.eventProb_mono
  intro P₀ hP₀
  exact hP₀.1

/-! ### The redistribution `hplane_le` (the subspace-to-plane redistribution of §4.2)

The plane redistribution `hplane_le` (§4.2) is false for an arbitrary plane
prover `prv` (a single base-point slice need not be `≤` the uniform-point average). It
becomes an equality under the SP prover structure: the prover's plane-LDF is the
restriction of a fixed global LDF `gG`, i.e.
`(prv P).eval (fun i => if i = 0 then s else t) = gG.eval (P.embed s t)` for all `P, s, t`
(§4.2, `g^P := g^U|_P`). Under this structure:

* `planeAgreement a prv P s t` is the *point event* `gG.eval (P.embed s t) = a (P.embed s t)`,
  so `planeAgreementFraction a prv = eventProb_x[gG.eval x = a x]` by `embed_eventProb_eq`
  (a point on a uniform plane is a uniform point);
* `planeBaseAgree a prv P` is `gG.eval P.base = a P.base` (since `fun _ => 0 = fun i => if …`
  and `P.embed 0 0 = P.base`), and its uniform-plane mass is `eventProb_x[gG.eval x = a x]`
  too (the base of a uniform plane is a uniform point).

Hence the two sides are equal, and `hplane_le` holds. -/

omit [DecidableEq F] in
/-- **Base-uniformity.** The base point of a uniformly random plane is a uniformly random
ambient point: the uniform-plane mass of `(fun P => Q P.base)` equals the uniform-point mass
of `Q`. (The `Plane`'s first coordinate under `Plane.equivProd` is uniform.) -/
theorem planeBase_eventProb_eq {d : ℕ} (Q : (Fin d → F) → Prop) :
    Probability.eventProb (fun P : Plane F d => Q P.base) = Probability.eventProb Q := by
  classical
  rw [show (fun P : Plane F d => Q P.base) =
        (fun P => (fun r : (Fin d → F) × (Fin d → F) × (Fin d → F) => Q r.1)
          (Plane.equivProd F d P)) from rfl,
      DHK.eventProb_comp_equiv (Plane.equivProd F d)
        (fun r : (Fin d → F) × (Fin d → F) × (Fin d → F) => Q r.1)]
  exact DHK.eventProb_fst Q

/-- The SP prover structure (§4.2, `g^P := g^U|_P`): the plane-prover `prv` is the
restriction of the fixed global LDF `gG` — its plane-LDF on `P` evaluated at parameters
`(s, t)` equals `gG` at the ambient embedded point `P.embed s t`. -/
def isPlaneRestriction {d r : ℕ} (prv : PlaneProver F d r) (gG : LDF F d r) : Prop :=
  ∀ (P : Plane F d) (s t : F),
    (prv P).eval (fun i : Fin 2 => if i = 0 then s else t) = gG.eval (P.embed s t)

omit [DecidableEq F] in
/-- Under the SP prover structure `prv = gG|_·`, the plane-agreement fraction is exactly the
point-agreement event probability `eventProb_x[gG.eval x = a x]`: agreement at the prover's
plane-LDF reduces to the point event `gG.eval (P.embed s t) = a (P.embed s t)`, and a point on
a uniform plane is a uniform ambient point (`embed_eventProb_eq`). -/
theorem planeAgreementFraction_eq_of_restriction {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (gG : LDF F d r)
    (hprv : isPlaneRestriction prv gG) :
    planeAgreementFraction a prv =
      Probability.eventProb (fun x : Fin d → F => gG.eval x = a x) := by
  classical
  rw [← Claims.agreementFraction_eq_planeAgreementFraction, Claims.agreementFraction_eq_eventProb]
  rw [show (fun p : Plane F d × F × F => planeAgreement a prv p.1 p.2.1 p.2.2) =
        (fun p : Plane F d × F × F => gG.eval (p.1.embed p.2.1 p.2.2) = a (p.1.embed p.2.1 p.2.2))
        from ?_]
  · exact Claims.embed_eventProb_eq (fun x => gG.eval x = a x)
  · funext p
    unfold planeAgreement
    rw [hprv p.1 p.2.1 p.2.2]

omit [DecidableEq F] in
/-- **`hplane_le` under the SP prover structure.** When the
plane prover is the restriction of a fixed global LDF `gG` (`hprv`), the uniform-plane mass of
`planeBaseAgree` equals the plane-agreement fraction `planeAgreementFraction a prv` — both
equal the point-agreement event probability `eventProb_x[gG.eval x = a x]`. Hence the
§4.2 redistribution holds (with `≤`, indeed `=`). -/
theorem planeBaseAgree_eventProb_le_of_restriction {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (gG : LDF F d r)
    (hprv : isPlaneRestriction prv gG) :
    Probability.eventProb (fun P₀ : Plane F d => planeBaseAgree d r a prv P₀) ≤
      planeAgreementFraction a prv := by
  classical
  -- `planeBaseAgree P ↔ gG.eval P.base = a P.base`.
  have hbase_eq :
      (fun P₀ : Plane F d => planeBaseAgree d r a prv P₀) =
        (fun P₀ : Plane F d => gG.eval P₀.base = a P₀.base) := by
    funext P₀
    unfold planeBaseAgree
    have h0 : (fun _ : Fin 2 => (0 : F)) =
        (fun i : Fin 2 => if i = 0 then (0 : F) else 0) := by
      funext i; by_cases hi : i = 0 <;> simp [hi]
    rw [h0, hprv P₀ 0 0, P₀.embed_zero]
  rw [hbase_eq, planeBase_eventProb_eq (fun x => gG.eval x = a x),
      planeAgreementFraction_eq_of_restriction a prv gG hprv]

/-! ### The `Err₂` union bound `h2` (proof of Claim 4.16)

We now prove the `Err₂` bound `Probability.eventProb spErr2 ≤ ρ` (§4.2) by
composing: the per-`f` `Err₃` events
(`Err3SP`), the permissible-LDF count (`reconstruction_permissible_count_le` /
`PCP.DFKRS.ldf_permissible_count_le`), and the arithmetic gap (`err2_le_rho`).

The `Err₃(f)` event (proof of Claim 4.16) is `{f|_U ≠ g^U, f|_P = g^U|_P}`: the global
LDF `f` does **not** restrict to `g^U` on the subspace `U`, yet it **does** restrict to the
prover's plane-LDF on the SP plane `P = spPlane ω`. Under the prover structure
`prv P = g^U|_P` (§4.2, `g^P := g^U|_P`), the base-point identity
`(prv (spPlane ω)).eval 0 = (g^U ω).eval (y)` holds (`hbase`), which makes the `Err₁`
"`¬planeBaseAgree`" case vacuous on `spErr2`. The containment
`spErr2 ⊆ ⋃_{f ∈ Per} Err₃(f)` then follows from the de Morgan analysis of `¬spErr1plane`.
-/

/-- **`Err₃(f)` over the SP sampler** (Claim 4.16). The global LDF `f` does NOT restrict
to `g^U` on the subspace `U` (`¬ restrictsToSubspaceLDF`), yet it restricts to the prover's
plane-LDF on the SP plane `P = spPlane ω` (`restrictsToPlaneLDF`). This is the event whose
union over the `≤ 2/ρ` permissible LDFs contains `Err₂`. -/
def Err3SP {d m r : ℕ} (Cflat : CommonFlat F d m) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r) (f : LDF F d r) (ω : SubSpThree F d m) : Prop :=
  ¬ restrictsToSubspaceLDF Cflat f gU ω ∧ restrictsToPlaneLDF f prv (spPlane Cflat ω)

instance {d m r : ℕ} (Cflat : CommonFlat F d m) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r) (f : LDF F d r) :
    DecidablePred (Err3SP Cflat prv gU f) := fun _ => Classical.dec _

/-! ### The bound `hErr3` via per-fixed-`U` conditioning + Schwartz–Zippel within `V`

We prove the per-`f` `Err₃` bound `Pr[Err₃(f)] ≤ r/|F|` (§4.2) by
conditioning on `U` (= `V = ω.1`), with no statistical-distance slack:

* Conditioning on the SP subspace `U = V` is literally fixing the left factor `ω.1` of
  `SubSpThree = SubSpRand × Param³`.
* Within a fixed `V`, the test point `subSpThreePt C (V, ·) 0 = subSpPoint C V s t` is an
  affine function of the uniform parameter `param0 = (s, t) ∈ F^m × F^3 = F^{m+3}`.
* The restriction LDF `f|_V` (resp. `gG|_V`) is `f.comp ψ_V` (resp. `gG.comp ψ_V`) where
  `ψ_V` is the affine coordinate map of `subSpPoint`; SZ in the `(s, t)` parameters
  (`LDF.disagree_fraction`) gives the conditional `≤ r/|F|` for every `V`, and averaging
  over `V` preserves the bound (`eventProb_prod_le_of_left_fiber_bound`). -/

/-- The affine coordinate polynomials of `subSpPoint C V`: the `a`-th coordinate of
`subSpPoint C V s t` as a (degree-`≤ 1`) polynomial in the `m + 3` parameters `(s ‖ t)`. -/
def subSpPolyMap {d m : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d) :
    Fin d → MvPolynomial (Fin (m + 3)) F :=
  fun a => MvPolynomial.C (C.base a) +
    MvPolynomial.linearComb
      (Fin.append (fun i : Fin m => C.tailDirs i a) (fun j : Fin 3 => V.extraDirs j a))

omit [Fintype F] [DecidableEq F] in
/-- Each affine coordinate polynomial has total degree `≤ 1`. -/
theorem subSpPolyMap_totalDegree_le {d m : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d)
    (a : Fin d) : (subSpPolyMap C V a).totalDegree ≤ 1 := by
  unfold subSpPolyMap
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  apply max_le
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  · exact MvPolynomial.linearComb_totalDegree_le _

omit [Fintype F] [DecidableEq F] in
/-- Evaluating the affine coordinate map at `(s ‖ t)` recovers the SP point coordinate. -/
theorem subSpPolyMap_eval {d m : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d)
    (s : Fin m → F) (t : Fin 3 → F) (a : Fin d) :
    MvPolynomial.eval (Fin.append s t) (subSpPolyMap C V a) = subSpPoint C V s t a := by
  unfold subSpPolyMap subSpPoint
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.linearComb_eval]
  rw [add_assoc]
  congr 1
  rw [Fin.sum_univ_add
    (fun j => Fin.append s t j *
      Fin.append (fun i : Fin m => C.tailDirs i a) (fun j : Fin 3 => V.extraDirs j a) j)]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro i _; rw [Fin.append_left, Fin.append_left]
  · refine Finset.sum_congr rfl ?_
    intro j _; rw [Fin.append_right, Fin.append_right]

/-- **The restriction LDF `f|_V`** as a degree-`≤ r` LDF in the `m + 3` parameters `(s, t)`. -/
def spRestrictLDF {d m r : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d) (f : LDF F d r) :
    LDF F (m + 3) r :=
  (f.comp (subSpPolyMap C V) (subSpPolyMap_totalDegree_le C V)).ofLE
    (by rw [Nat.mul_one])

omit [Fintype F] [DecidableEq F] in
/-- The restriction LDF evaluates correctly: `f|_V (s ‖ t) = f (subSpPoint C V s t)`. -/
theorem spRestrictLDF_eval {d m r : ℕ} (C : CommonFlat F d m) (V : SubSpRand F d)
    (f : LDF F d r) (s : Fin m → F) (t : Fin 3 → F) :
    (spRestrictLDF C V f).eval (Fin.append s t) = f.eval (subSpPoint C V s t) := by
  unfold spRestrictLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  congr 1
  funext a
  exact subSpPolyMap_eval C V s t a

omit [Fintype F] [DecidableEq F] in
/-- **Distinctness of restrictions from `¬restrictsToSubspaceLDF`.** If `f` does not restrict
to `gG` on `V`, then `f|_V` and `gG|_V` are distinct polynomials over the parameters.
Contrapositively, equal restriction polynomials evaluate equally at every point of `V`. -/
theorem spRestrictLDF_poly_ne {d m r : ℕ} (C : CommonFlat F d m)
    (gU : SubSpThree F d m → LDF F d r) (gG : LDF F d r)
    (hgU : ∀ ω : SubSpThree F d m, gU ω = gG)
    (f : LDF F d r) (ω : SubSpThree F d m)
    (hne : ¬ restrictsToSubspaceLDF C f gU ω) :
    (spRestrictLDF C ω.1 f).poly ≠ (spRestrictLDF C ω.1 gG).poly := by
  intro hpoly
  apply hne
  intro p
  rw [hgU ω]
  have key : ∀ (s : Fin m → F) (t : Fin 3 → F),
      f.eval (subSpPoint C ω.1 s t) = gG.eval (subSpPoint C ω.1 s t) := by
    intro s t
    rw [← spRestrictLDF_eval C ω.1 f s t, ← spRestrictLDF_eval C ω.1 gG s t]
    unfold LDF.eval
    rw [hpoly]
  exact key p.1 p.2

omit [Fintype F] [DecidableEq F] in
/-- **Subspace-indexed distinctness from `¬restrictsToSubspaceLDF`.**
This is the variant of `spRestrictLDF_poly_ne` matching the paper: the SP prover
is indexed by the sampled subspace `V`, not by the whole point/plane sample.
If `f` does not restrict to `G V` on `V`, then their parameter-space
restrictions to `V` are distinct. -/
theorem spRestrictLDF_poly_ne_of_subspaceProver {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F d r) (f : LDF F d r) (ω : SubSpThree F d m)
    (hne : ¬ restrictsToSubspaceLDF C f (fun ω : SubSpThree F d m => G ω.1) ω) :
    (spRestrictLDF C ω.1 f).poly ≠ (spRestrictLDF C ω.1 (G ω.1)).poly := by
  intro hpoly
  apply hne
  intro p
  have key : ∀ (s : Fin m → F) (t : Fin 3 → F),
      f.eval (subSpPoint C ω.1 s t) = (G ω.1).eval (subSpPoint C ω.1 s t) := by
    intro s t
    rw [← spRestrictLDF_eval C ω.1 f s t,
      ← spRestrictLDF_eval C ω.1 (G ω.1) s t]
    unfold LDF.eval
    rw [hpoly]
  exact key p.1 p.2

/-- **Per-fixed-`V` Schwartz–Zippel on the test point.** For a fixed subspace `V` on which
`f|_V ≠ gG|_V` (distinct restriction polynomials), the probability over a uniform parameter
`param0 = (s, t)` that `f` agrees with `gG` at the SP test point `subSpPoint C V s t` is
`≤ r/|F|`. (Reindex `(s, t) ≃ (s ‖ t) ∈ F^{m+3}`, then `LDF.disagree_fraction` on the
restrictions.) -/
theorem testPoint_agree_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (V : SubSpRand F d) (f gG : LDF F d r)
    (hpoly : (spRestrictLDF C V f).poly ≠ (spRestrictLDF C V gG).poly) :
    Probability.eventProb (fun p : (Fin m → F) × (Fin 3 → F) =>
        f.eval (subSpPoint C V p.1 p.2) = gG.eval (subSpPoint C V p.1 p.2)) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  -- Reindex `(s, t) ↦ (s ‖ t)` via `Fin.appendEquiv`, turning the test-point agreement into
  -- the parameter-space agreement of the restriction LDFs.
  have hreindex :
      Probability.eventProb (fun p : (Fin m → F) × (Fin 3 → F) =>
          f.eval (subSpPoint C V p.1 p.2) = gG.eval (subSpPoint C V p.1 p.2)) =
        Probability.eventProb (fun x : Fin (m + 3) → F =>
          (spRestrictLDF C V f).eval x = (spRestrictLDF C V gG).eval x) := by
    rw [← DHK.eventProb_comp_equiv (Fin.appendEquiv m 3)
        (fun x : Fin (m + 3) → F =>
          (spRestrictLDF C V f).eval x = (spRestrictLDF C V gG).eval x)]
    congr 1
    funext p
    have he : (Fin.appendEquiv m 3) p = Fin.append p.1 p.2 := by
      funext a; rw [Fin.appendEquiv_apply]
    rw [he, spRestrictLDF_eval C V f p.1 p.2, spRestrictLDF_eval C V gG p.1 p.2]
  rw [hreindex]
  exact LDF.disagree_fraction hpoly

/-- **The per-`f` `Err₃` bound** (§4.2). For the SP prover structure
`hprv : isPlaneRestriction prv gG` and the link `hgU : gU = gG`, the per-`f` `Err₃` mass is
`≤ r/|F|`, by per-fixed-`V` Schwartz–Zippel on the test point. -/
theorem Err3SP_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (prv : PlaneProver F d r) (gU : SubSpThree F d m → LDF F d r) (gG : LDF F d r)
    (hprv : isPlaneRestriction prv gG) (hgU : ∀ ω : SubSpThree F d m, gU ω = gG)
    (f : LDF F d r) :
    Probability.eventProb (fun ω : SubSpThree F d m => Err3SP C prv gU f ω) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  -- Condition on the SP subspace `V = ω.1` (the left product factor); no SD slack.
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := SubSpRand F d)
    (B := SubSpParam F m × SubSpParam F m × SubSpParam F m)
    (fun ω : SubSpThree F d m => Err3SP C prv gU f ω) ?_
  intro V
  -- For a fixed `V`, case on whether the two restriction polynomials coincide.
  by_cases hpoly : (spRestrictLDF C V f).poly = (spRestrictLDF C V gG).poly
  · -- `f|_V = gG|_V`: then `restrictsToSubspaceLDF` holds everywhere, so `Err₃` is empty.
    have hempty : ∀ rest : SubSpParam F m × SubSpParam F m × SubSpParam F m,
        ¬ Err3SP C prv gU f (V, rest) := by
      intro rest hErr
      exact spRestrictLDF_poly_ne C gU gG hgU f (V, rest) hErr.1 hpoly
    rw [show (fun b : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
          (fun ω => Err3SP C prv gU f ω) (V, b)) = (fun _ => False) from
        funext (fun rest => eq_false (hempty rest))]
    rw [Probability.eventProb_false]
    positivity
  · -- `f|_V ≠ gG|_V`: `Err₃ ⟹` test-point agreement (via plane restriction at base + `hprv`);
    -- the test point depends only on `param0`, so marginalize `param1, param2` and apply SZ.
    refine Probability.eventProb_prod_rightAssoc_le_of_first_fiber_bound
      (A := SubSpParam F m) (B := SubSpParam F m) (C := SubSpParam F m)
      (fun rest : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
        Err3SP C prv gU f (V, rest)) ?_
    intro p1 p2
    -- Bound the `param0`-fiber by the test-point-agreement event, then SZ.
    refine le_trans (Probability.eventProb_mono ?_)
      (testPoint_agree_eventProb_le C V f gG hpoly)
    intro p0 hErr
    -- From `restrictsToPlaneLDF` at `(s, t) = (0, 0)` plus `hprv`, derive test-point agreement.
    have hplane := hErr.2 0 0
    -- `(spPlane C (V, p0, p1, p2)).base = subSpThreePt C (V,…) 0 = subSpPoint C V p0.1 p0.2`.
    have hbase : (spPlane C (V, p0, p1, p2)).embed 0 0 = subSpPoint C V p0.1 p0.2 := by
      rw [Plane.embed_zero]; rfl
    rw [hbase] at hplane
    rw [hplane, hprv (spPlane C (V, p0, p1, p2)) 0 0, hbase]

/-- **The §4.2 `Err₃` bound for a subspace-indexed prover.**
Let `G V` be the LDF assigned to the sampled subspace `V`. If the plane prover
agrees with `G V` at the sampled plane base point, then for every fixed global
candidate `f`, the event
`f|_V ≠ G V` but `f|_P` agrees with the plane prover has probability at most
`r / |F|`.

Unlike `Err3SP_eventProb_le`, this does not require a single global ambient LDF `gG`;
the proof conditions on `V` and applies
Schwartz-Zippel to the distinct restrictions `f|_V` and `(G V)|_V`. -/
theorem Err3SP_eventProb_le_subspaceProver {d m r : ℕ} (C : CommonFlat F d m)
    (prv : PlaneProver F d r) (G : SubSpRand F d → LDF F d r)
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ω.1).eval (subSpThreePt C ω 0))
    (f : LDF F d r) :
    Probability.eventProb (fun ω : SubSpThree F d m =>
        Err3SP C prv (fun ω : SubSpThree F d m => G ω.1) f ω) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := SubSpRand F d)
    (B := SubSpParam F m × SubSpParam F m × SubSpParam F m)
    (fun ω : SubSpThree F d m =>
      Err3SP C prv (fun ω : SubSpThree F d m => G ω.1) f ω) ?_
  intro V
  by_cases hpoly : (spRestrictLDF C V f).poly = (spRestrictLDF C V (G V)).poly
  · have hempty : ∀ rest : SubSpParam F m × SubSpParam F m × SubSpParam F m,
        ¬ Err3SP C prv (fun ω : SubSpThree F d m => G ω.1) f (V, rest) := by
      intro rest hErr
      exact spRestrictLDF_poly_ne_of_subspaceProver C G f (V, rest) hErr.1 hpoly
    rw [show (fun b : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
          (fun ω : SubSpThree F d m =>
            Err3SP C prv (fun ω : SubSpThree F d m => G ω.1) f ω) (V, b)) =
          (fun _ => False) from
        funext (fun rest => eq_false (hempty rest))]
    rw [Probability.eventProb_false]
    positivity
  · refine Probability.eventProb_prod_rightAssoc_le_of_first_fiber_bound
      (A := SubSpParam F m) (B := SubSpParam F m) (C := SubSpParam F m)
      (fun rest : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
        Err3SP C prv (fun ω : SubSpThree F d m => G ω.1) f (V, rest)) ?_
    intro p1 p2
    refine le_trans (Probability.eventProb_mono ?_)
      (testPoint_agree_eventProb_le C V f (G V) hpoly)
    intro p0 hErr
    have hplane := hErr.2 0 0
    have hbasePoint :
        (spPlane C (V, p0, p1, p2)).embed 0 0 = subSpPoint C V p0.1 p0.2 := by
      rw [Plane.embed_zero]
      rfl
    have hzero : (fun _ : Fin 2 => (0 : F)) =
        (fun i : Fin 2 => if i = 0 then (0 : F) else 0) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    have hbaseEval :
        (prv (spPlane C (V, p0, p1, p2))).eval
            (fun i : Fin 2 => if i = 0 then (0 : F) else 0) =
          (G V).eval (subSpPoint C V p0.1 p0.2) := by
      rw [← hzero, hbase (V, p0, p1, p2)]
      rfl
    rw [hbasePoint] at hplane
    rw [hplane, hbaseEval]

omit [Fintype F] [DecidableEq F] in
/-- **The base identity `hbase` from the SP prover structure.** Under
`hprv : isPlaneRestriction prv gG` and the link `hgU : gU = gG`, the prover's plane-LDF at the
base of the SP plane agrees with the subspace-LDF at the SP test point.
(`embed_zero` + `hprv` at `(s, t) = (0, 0)` + `hgU`.) -/
theorem spBase_of_structure {d m r : ℕ} (C : CommonFlat F d m)
    (prv : PlaneProver F d r) (gU : SubSpThree F d m → LDF F d r) (gG : LDF F d r)
    (hprv : isPlaneRestriction prv gG) (hgU : ∀ ω : SubSpThree F d m, gU ω = gG)
    (ω : SubSpThree F d m) :
    (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
      (gU ω).eval (subSpThreePt C ω 0) := by
  have h0 : (fun _ : Fin 2 => (0 : F)) =
      (fun i : Fin 2 => if i = 0 then (0 : F) else 0) := by
    funext i; by_cases hi : i = 0 <;> simp [hi]
  have hbase : (spPlane C ω).embed 0 0 = subSpThreePt C ω 0 := by
    rw [Plane.embed_zero]; rfl
  rw [h0, hprv (spPlane C ω) 0 0, hbase, hgU ω]

omit [DecidableEq F] in
/-- **The `Err₂ ⊆ ⋃_{f ∈ Per} Err₃(f)` containment** (§4.2). Under the
prover structure `hbase` (the prover's plane-LDF at the plane base agrees with the
subspace-LDF at the SP point `y`, i.e. `g^P = g^U|_P` evaluated at the base), and given that
`Per` contains every `ρ`-point-permissible LDF (`hPer_mem`), the
`spErr2` event is contained in the union of the `Err₃(f)` over `f ∈ Per`. -/
theorem spErr2_subset_iUnion_Err3 {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r) (ρ : ℝ) (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (gU ω).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (ω : SubSpThree F d m) :
    spErr2 Cflat a prv gU ρ ω → ∃ f : ↥Per, Err3SP Cflat prv gU (f : LDF F d r) ω := by
  rintro ⟨hErr, hnot1⟩
  -- The plane base agreement holds, from `spErr.1` and the prover structure `hbase`.
  have hbaseAgree : (prv (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) = a (spPlane Cflat ω).base := by
    rw [hbase ω]
    -- `(spPlane ω).base = subSpThreePt 0` by definition of `planeOfThree`.
    exact hErr.1
  -- `¬spErr1plane (spPlane ω)`: since the base-agreement holds, the "no permissible restricting
  -- on plane" conjunct must fail, i.e. ∃ permissible f restricting on the plane.
  have hex : ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToPlaneLDF f prv (spPlane Cflat ω) := by
    unfold spErr1plane at hnot1
    push Not at hnot1
    exact hnot1 hbaseAgree
  obtain ⟨f, hf_perm, hf_plane⟩ := hex
  -- This `f` does not restrict to `g^U` on `U` (else it would witness `spErr.2`).
  have hf_notU : ¬ restrictsToSubspaceLDF Cflat f gU ω := by
    intro hsub
    exact hErr.2 ⟨f, hf_perm, hsub⟩
  exact ⟨⟨f, hPer_mem f hf_perm⟩, hf_notU, hf_plane⟩

/-- **The `Err₂` union bound** `Probability.eventProb spErr2 ≤ ρ` (§4.2). Composes:
the containment `spErr2 ⊆ ⋃_{f ∈ Per} Err₃(f)` (`spErr2_subset_iUnion_Err3`), the
permissible-LDF count `|Per| ≤ 2/ρ` (`reconstruction_permissible_count_le` ⟹
`PCP.DFKRS.ldf_permissible_count_le`), the per-`f` `Err₃` bound `≤ r/|F|`
(`claim_4_16_err2_bound` ⟸ Claim 4.15, supplied as `hErr3`), and the arithmetic gap
`2r/(ρ|F|) ≤ ρ` (`err2_le_rho`, from `2r/|F| ≤ ρ²`).

The per-`f` `Err₃` bound `hErr3` is the §4.2 estimate
(`Pr[Err₃(f)|U=V] ≤ r/|F|`, by Claim 4.15 applied within each fixed `V`) — it is the only
geometric sub-fact of the `Err₂` argument that does not reduce to the union/count/arithmetic
steps here; `Err3SP_eventProb_le` proves it under the SP prover structure. -/
theorem spErr2_eventProb_le {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (gU ω).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (hErr3 : ∀ f : ↥Per,
      Probability.eventProb (fun ω : SubSpThree F d m => Err3SP Cflat prv gU (f : LDF F d r) ω) ≤
        (r : ℝ) / (Fintype.card F : ℝ))
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spErr2 Cflat a prv gU ρ ω) ≤ ρ := by
  classical
  -- Count bound: `|Per|·ρ ≤ 2`, hence `(card ↥Per : ℝ) ≤ 2/ρ`.
  have hcount_raw : (Per.card : ℝ) * ρ ≤ 2 :=
    PCP.DFKRS.ldf_permissible_count_le a ρ Per h_distinct
      (fun p hp => by
        rw [← Claims.ldfPointAgreementFraction_eq_eventProb_symm]
        exact h_perm p hp)
      h_gap_count
  have hcard : (Fintype.card ↥Per : ℝ) = (Per.card : ℝ) := by
    rw [Fintype.card_coe]
  have hcount : (Fintype.card ↥Per : ℝ) ≤ 2 / ρ := by
    rw [hcard, le_div_iff₀ hρ]; exact hcount_raw
  -- Union over the permissible LDFs.
  have hunion :
      Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SP Cflat prv gU (f : LDF F d r) ω) ≤
        2 * r / (ρ * Fintype.card F) :=
    Claims.claim_4_16_err2_bound (F := F)
      (Err3 := fun (f : ↥Per) ω => Err3SP Cflat prv gU (f : LDF F d r) ω)
      hcount hErr3
  -- Containment + monotonicity.
  have hmono :
      Probability.eventProb (fun ω : SubSpThree F d m => spErr2 Cflat a prv gU ρ ω) ≤
        Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SP Cflat prv gU (f : LDF F d r) ω) := by
    refine Probability.eventProb_mono ?_
    intro ω hω
    exact spErr2_subset_iUnion_Err3 Cflat a prv gU ρ Per hbase hPer_mem ω hω
  -- Arithmetic: `2r/(ρ|F|) ≤ ρ`.
  have harith : 2 * (r : ℝ) / (ρ * Fintype.card F) ≤ ρ := Claims.err2_le_rho hρ hF h_gap
  calc Probability.eventProb (fun ω : SubSpThree F d m => spErr2 Cflat a prv gU ρ ω)
      ≤ Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SP Cflat prv gU (f : LDF F d r) ω) := hmono
    _ ≤ 2 * r / (ρ * Fintype.card F) := hunion
    _ ≤ ρ := harith

/-- **The `Err₂` union bound for a subspace-indexed prover.**
This is the §4.2 `Err₂` argument with the per-`f` `Err₃` bound proved by
`Err3SP_eventProb_le_subspaceProver`: the LDF assigned to a sample is
`G ω.1`, depending only on the sampled subspace `V = ω.1`. -/
theorem spErr2_eventProb_le_subspaceProver {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F d r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (G ω.1).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m =>
        spErr2 Cflat a prv (fun ω : SubSpThree F d m => G ω.1) ρ ω) ≤ ρ :=
  spErr2_eventProb_le Cflat a prv (fun ω : SubSpThree F d m => G ω.1)
    hρ hF Per hbase hPer_mem h_distinct h_perm h_gap_count
    (fun f => Err3SP_eventProb_le_subspaceProver Cflat prv G hbase (f : LDF F d r))
    h_gap

/--
Seeded `Err₂` union bound.  This is the §4.2 `Err₂` argument
conditioned on an independent outer random seed and then averaged: in each
fiber one applies `spErr2_eventProb_le`, so the same `ρ` bound holds for the
joint seed/SP sampler.
-/
theorem spErr2_seeded_eventProb_le
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : Ξ → PlaneProver F d r)
    (gU : Ξ → SubSpThree F d m → LDF F d r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Ξ → Finset (LDF F d r))
    (hbase : ∀ (ξ : Ξ) (ω : SubSpThree F d m),
      (prv ξ (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (gU ξ ω).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ (ξ : Ξ) (f : LDF F d r),
      ρ ≤ ldfPointAgreementFraction a f → f ∈ Per ξ)
    (h_distinct : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ∀ q ∈ Per ξ, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ∀ ξ : Ξ,
      (((Per ξ).card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (hErr3 : ∀ ξ : Ξ, ∀ f : ↥(Per ξ),
      Probability.eventProb (fun ω : SubSpThree F d m =>
        Err3SP Cflat (prv ξ) (gU ξ) (f : LDF F d r) ω) ≤
          (r : ℝ) / (Fintype.card F : ℝ))
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spErr2 Cflat a (prv sample.1) (gU sample.1) ρ sample.2) ≤ ρ := by
  classical
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := SubSpThree F d m)
    (E := fun sample : Ξ × SubSpThree F d m =>
      spErr2 Cflat a (prv sample.1) (gU sample.1) ρ sample.2) ?_
  intro ξ
  exact spErr2_eventProb_le Cflat a (prv ξ) (gU ξ) hρ hF (Per ξ)
    (hbase ξ) (hPer_mem ξ) (h_distinct ξ) (h_perm ξ)
    (h_gap_count ξ) (hErr3 ξ) h_gap

/--
Seeded `Err₂` union bound for a subspace-indexed prover.

This is the random-plane-assignment version of the §4.2 `Err₂` argument
in Claim 4.16, with the `Err₃(f)` bound discharged internally.  For each
outer seed `ξ`, the subspace LDF depends only on the sampled subspace
`V = ω.1`, so the fixed-`V` Schwartz-Zippel argument from
`Err3SP_eventProb_le_subspaceProver` applies in every seed fiber.
-/
theorem spErr2_seeded_eventProb_le_subspaceProver
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : Ξ → PlaneProver F d r)
    (G : Ξ → SubSpRand F d → LDF F d r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Ξ → Finset (LDF F d r))
    (hbase : ∀ (ξ : Ξ) (ω : SubSpThree F d m),
      (prv ξ (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (G ξ ω.1).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ (ξ : Ξ) (f : LDF F d r),
      ρ ≤ ldfPointAgreementFraction a f → f ∈ Per ξ)
    (h_distinct : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ∀ q ∈ Per ξ, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ∀ ξ : Ξ,
      (((Per ξ).card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spErr2 Cflat a (prv sample.1)
        (fun ω : SubSpThree F d m => G sample.1 ω.1) ρ sample.2) ≤ ρ := by
  exact spErr2_seeded_eventProb_le Cflat a prv
    (fun ξ ω => G ξ ω.1) hρ hF Per hbase hPer_mem h_distinct h_perm
    h_gap_count
    (fun ξ f =>
      Err3SP_eventProb_le_subspaceProver Cflat (prv ξ) (G ξ) (hbase ξ)
        (f : LDF F d r))
    h_gap

/--
Concrete SP-reader `Err₁ ∪ Err₂` bound for the `RS97PlaneSet`
rechart prover in ambient dimension `3`.  This is the subspace-level
use of the raw Claim 4.12 bound:

* Claim 4.12 is applied to the rechart prover induced by an
  `RS97PlaneSet` table;
* Claim 4.13 transfers the uniform-plane bound to the SP sampler; and
* the `Err₂` contribution is supplied as the paper §4.2 union-bound input.

The theorem does not quantify over arbitrary chart-dependent raw provers.
-/
theorem spErr_bound_rechart_dim3_alphaSmall :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        Probability.eventProb (fun ω : SubSpThree F 3 m =>
          spErr2 Cflat a (rs97PlaneSetRechartPlaneProver T r hTdeg) gU ρ ω) ≤ ρ →
        Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaSmall_absorbed_dim3
      (F := F) with
    ⟨C0, c, hC0, hc, h12⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · linarith
  intro m r Cflat a T hTdeg gU ρ hρ_pos hρ_le halphaSmall hthreshold h2
  let prv : PlaneProver F 3 r := rs97PlaneSetRechartPlaneProver T r hTdeg
  have hC0_le_Cout : C0 ≤ Cout := by
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (ρ ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hplane :
      Probability.eventProb (fun P₀ : Plane F 3 => spErr1plane 3 r a prv ρ P₀) ≤
        C0 * ρ ^ ((1 : ℝ) / 3) := by
    simpa [prv] using
      h12 a T r ρ hTdeg hρ_pos hρ_le halphaSmall hthreshold0
  have hcouple :=
    Claims.claim_4_13_plane_event_coupling Cflat
      (fun P₀ : Plane F 3 => spErr1plane 3 r a prv ρ P₀)
  have hlift :
      Probability.eventProb
          (fun ω : SubSpThree F 3 m => spErr1plane 3 r a prv ρ (spPlane Cflat ω)) ≤
        C0 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
    le_trans hcouple (by linarith)
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  calc
    Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω)
        ≤ Probability.eventProb
            (fun ω : SubSpThree F 3 m =>
              spErr1plane 3 r a prv ρ (spPlane Cflat ω) ∨
                spErr2 Cflat a prv gU ρ ω) :=
          Probability.eventProb_mono (fun ω hω => spErr_sub Cflat a prv gU ρ ω hω)
    _ ≤ Probability.eventProb
            (fun ω : SubSpThree F 3 m => spErr1plane 3 r a prv ρ (spPlane Cflat ω)) +
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr2 Cflat a prv gU ρ ω) :=
          DHK.eventProb_or_le _ _
    _ ≤ (C0 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) + ρ :=
          add_le_add hlift h2
    _ ≤ Cout * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
          nlinarith

/--
The same dimension-`3` rechart SP bound with the `Err₂` union bound derived
from the §4.2 counting and per-encoding `Err₃` inputs.
-/
theorem spErr_bound_rechart_dim3_alphaSmall_dischargedH2 :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        ∀ Per : Finset (LDF F 3 r),
          (∀ ω : SubSpThree F 3 m,
            ((rs97PlaneSetRechartPlaneProver T r hTdeg) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (gU ω).eval (subSpThreePt Cflat ω 0)) →
          (∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          (∀ f : ↥Per,
            Probability.eventProb (fun ω : SubSpThree F 3 m =>
              Err3SP Cflat (rs97PlaneSetRechartPlaneProver T r hTdeg) gU
                (f : LDF F 3 r) ω) ≤ (r : ℝ) / (Fintype.card F : ℝ)) →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases spErr_bound_rechart_dim3_alphaSmall (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro m r Cflat a T hTdeg gU ρ hρ_pos hρ_le hF halphaSmall hthreshold
    Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  exact hbound Cflat a T hTdeg gU ρ hρ_pos hρ_le halphaSmall hthreshold
    (spErr2_eventProb_le Cflat a (rs97PlaneSetRechartPlaneProver T r hTdeg) gU
      hρ_pos hF Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap)

/--
Seeded dimension-`3` rechart SP bound with the `Err₂` union bound discharged
fiberwise over the outer seed.  The permissible LDF set is shared across
seeds, as in the paper: permissibility is defined only from the fixed point
assignment `a`, not from the random plane table.
-/
theorem spErr_bound_rechart_seeded_dim3_alphaSmall_dischargedH2 :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        ∀ Per : Finset (LDF F 3 r),
          (∀ (ξ : Ξ) (ω : SubSpThree F 3 m),
            ((rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (gU ξ ω).eval (subSpThreePt Cflat ω 0)) →
          (∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          (∀ (ξ : Ξ) (f : ↥Per),
            Probability.eventProb (fun ω : SubSpThree F 3 m =>
              Err3SP Cflat (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gU ξ)
                (f : LDF F 3 r) ω) ≤ (r : ℝ) / (Fintype.card F : ℝ)) →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
            spErr Cflat a (gU sample.1) ρ sample.2) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases spErr_bound_rechart_seeded_dim3_alphaSmall (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne m r Cflat a T hTdeg gU ρ hρ_pos hρ_le hF
    halphaSmall hthreshold Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  exact hbound Cflat a T hTdeg gU ρ hρ_pos hρ_le halphaSmall hthreshold
    (spErr2_seeded_eventProb_le Cflat a
      (fun ξ => rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) gU
      hρ_pos hF (fun _ : Ξ => Per) hbase
      (fun _ => hPer_mem)
      (fun _ => h_distinct)
      (fun _ => h_perm)
      (fun _ => h_gap_count)
      (fun ξ f => hErr3 ξ f)
      h_gap)

/--
Dimension-`3` rechart SP error bound with the `Err₂` union bound
derived and the Claim 4.13 finite sampling slack absorbed into the same
`ρ^(1/3)` budget.
-/
theorem spErr_bound_rechart_dim3_alphaSmall_dischargedH2_absorbed :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        ∀ Per : Finset (LDF F 3 r),
          (∀ ω : SubSpThree F 3 m,
            ((rs97PlaneSetRechartPlaneProver T r hTdeg) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (gU ω).eval (subSpThreePt Cflat ω 0)) →
          (∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          (∀ f : ↥Per,
            Probability.eventProb (fun ω : SubSpThree F 3 m =>
              Err3SP Cflat (rs97PlaneSetRechartPlaneProver T r hTdeg) gU
                (f : LDF F 3 r) ω) ≤ (r : ℝ) / (Fintype.card F : ℝ)) →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_dim3_alphaSmall_dischargedH2 (F := F) with
    ⟨C0, c, hC0, hc, hbound⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · linarith
  intro m r Cflat a T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hthreshold
    Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  have hC0_le_Cout : C0 ≤ Cout := by
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (ρ ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hraw :=
    hbound Cflat a T hTdeg gU ρ hρ_pos hρ_le hF halphaSmall hthreshold0
      Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  calc
    Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω)
        ≤ C0 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := hraw
    _ ≤ C0 * ρ ^ ((1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) :=
        add_le_add le_rfl hslack
    _ = Cout * ρ ^ ((1 : ℝ) / 3) := by ring

/--
Seeded dimension-`3` rechart SP error bound: the `Err₂` union bound is
derived fiberwise over the seed, and the Claim 4.13 finite sampling slack
is absorbed into the same `ρ^(1/3)` scale.
-/
theorem spErr_bound_rechart_seeded_dim3_alphaSmall_dischargedH2_absorbed :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        ∀ Per : Finset (LDF F 3 r),
          (∀ (ξ : Ξ) (ω : SubSpThree F 3 m),
            ((rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (gU ξ ω).eval (subSpThreePt Cflat ω 0)) →
          (∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          (∀ (ξ : Ξ) (f : ↥Per),
            Probability.eventProb (fun ω : SubSpThree F 3 m =>
              Err3SP Cflat (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gU ξ)
                (f : LDF F 3 r) ω) ≤ (r : ℝ) / (Fintype.card F : ℝ)) →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
            spErr Cflat a (gU sample.1) ρ sample.2) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_seeded_dim3_alphaSmall_dischargedH2 (F := F) with
    ⟨C0, c, hC0, hc, hbound⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · linarith
  intro Ξ hΞ hΞne m r Cflat a T hTdeg gU ρ hρ_pos hρ_le hF hslack
    halphaSmall hthreshold Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  have hC0_le_Cout : C0 ≤ Cout := by
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (ρ ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hraw :=
    hbound Cflat a T hTdeg gU ρ hρ_pos hρ_le hF halphaSmall hthreshold0
      Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  calc
    Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
        spErr Cflat a (gU sample.1) ρ sample.2)
        ≤ C0 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := hraw
    _ ≤ C0 * ρ ^ ((1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) :=
        add_le_add le_rfl hslack
    _ = Cout * ρ ^ ((1 : ℝ) / 3) := by ring

/--
Seeded dimension-`3` rechart SP error bound with the `Err₂` hypotheses
derived from the prover structure.  For every seed, the recharted
plane prover is assumed to be the restriction of a seed-dependent global LDF
`gG ξ`, and the subspace prover agrees with that same LDF on each sampled
subspace.  This gives the base identity by `spBase_of_structure` and the
per-`Err₃` bound by `Err3SP_eventProb_le`, leaving only the permissible-set
counting facts and arithmetic regime gap.
-/
theorem spErr_bound_rechart_seeded_dim3_alphaSmall_hErr3discharged :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (a : (Fin 3 → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (gG : Ξ → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        (∀ ξ : Ξ,
          isPlaneRestriction (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) →
        (∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
        ∀ Per : Finset (LDF F 3 r),
          (∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
            spErr Cflat a (gU sample.1) ρ sample.2) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_seeded_dim3_alphaSmall_dischargedH2_absorbed
      (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne m r Cflat a T hTdeg gU gG ρ hρ_pos hρ_le hF hslack
    halphaSmall hthreshold hprv hgU Per hPer_mem h_distinct h_perm h_gap_count h_gap
  exact hbound Cflat a T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hthreshold
    Per
    (fun ξ => spBase_of_structure Cflat
      (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gU ξ) (gG ξ)
      (hprv ξ) (hgU ξ))
    hPer_mem h_distinct h_perm h_gap_count
    (fun ξ f => Err3SP_eventProb_le Cflat
      (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gU ξ) (gG ξ)
      (hprv ξ) (hgU ξ) (f : LDF F 3 r))
    h_gap

/-! ### The concrete Lemma 4.2 bound from a plane-point reconstruction hypothesis

We now bound `Probability.eventProb (spErr …)` for the concrete SP
reader-error event, with the split `hsub` proved by `spErr_sub` and the plane-level
`O(ρ^{1/3})` obtained from the conditional Claim 4.12 helper
(`Claims.claim_4_12`), which assumes a plane-point reconstruction theorem `hrecon`. This
section is a conditional plane-point argument; the all-dimensional argument following the
paper is the structured `RS97PlaneSet` rechart family
`spErr_bound_rechartAllDim_threshold_lineConditioned*` above.

Besides `hrecon`, the inputs are two paper-§4.2 facts, stated as hypotheses:

* `hplane_le` (§4.2): the uniform-plane mass of `planeBaseAgree` (the prover's
  agreement at the plane point, with the "no permissible" conjunct already dropped) is at
  most the plane prover's agreement fraction `planeAgreementFraction a prv`. This is the
  redistribution step of §4.2 (changing the distribution of `(U, P, y)` so `P` is a
  uniform plane), which rests on the prover structure — not a pure reindexing.
* `h2` (§4.2): the `Err₂` union bound `Pr[Err₂] ≤ ρ`, which composes
  `claim_4_16_err2_bound` + `err2_le_rho` + `reconstruction_permissible_count_le` over the
  `≤ 2/ρ` permissible LDFs.

The later variants in this file derive `h2` and `hplane_le` from more basic hypotheses.
Everything else (the split `hsub`, the `spErr1plane ⊆ planeBaseAgree` monotonicity, the
conditional plane-level Claim 4.12, and the final union/coupling assembly) is proved here. -/

/-- **Conditional concrete Lemma 4.2 bound** for the SP reader-error event
`spErr`. Given a plane-point reconstruction hypothesis `hrecon`, the RS
threshold/no-permissible hypotheses (the conditional Claim 4.12 inputs), the §4.2 plane
redistribution `hplane_le`, and the §4.2 `Err₂` union bound `h2`, the SP reader-error
fraction is `≤ 2·ρ^{1/3} + Claims.claim413PlaneSlack F`.

The `hsub` split (§4.2) is proved by `spErr_sub`; the plane-level `O(ρ^{1/3})`
is obtained from `Claims.claim_4_12` and the supplied reconstruction hypothesis.
The bound is on `Probability.eventProb spErr`, a subspace-level
reader-error event over the SP sampler `SubSpThree`. -/
theorem spErr_bound_endToEnd {Cconst c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / Cconst ≤ ldfPointAgreementFraction f g)
    {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hthr : Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction a g < ρ ^ ((1 : ℝ) / 3) / Cconst)
    -- §4.2: plane redistribution (the prover-structure step).
    (hplane_le : Probability.eventProb (fun P₀ : Plane F d => planeBaseAgree d r a prv P₀) ≤
      planeAgreementFraction a prv)
    -- §4.2: the `Err₂` union bound.
    (h2 : Probability.eventProb (fun ω : SubSpThree F d m => spErr2 Cflat a prv gU ρ ω) ≤ ρ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spErr Cflat a gU ρ ω) ≤
      2 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  -- The plane-event identification: uniform-plane mass of `spErr1plane` ≤ agreement fraction.
  have hplane_eq :
      Probability.eventProb (fun P₀ : Plane F d => spErr1plane d r a prv ρ P₀) ≤
        planeAgreementFraction a prv :=
    le_trans (spErr1plane_eventProb_le_baseAgree d r a prv ρ) hplane_le
  -- Apply the SP-sampler bound (Claim 4.12 + Claim 4.13 coupling).
  exact Claims.claim_4_16_sampler_endToEnd (C := Cconst) (c := c) hrecon Cflat a prv
    (Err1plane := fun P₀ => spErr1plane d r a prv ρ P₀)
    hρ_pos hρ_le hthr h_no_perm
    (fun ω hErr => spErr_sub Cflat a prv gU ρ ω hErr)
    hplane_eq h2

/-- Raw-chart Claim 4.12 transport in the
dimension-`3` rechart argument.

This is not an arbitrary raw-`PlaneProver` theorem.  The
prover is induced by a geometric `RS97PlaneSet` table, which is exactly
the hypothesis needed for the chart-invariant raw quotient transport.  The
finite degenerate-chart loss and the field budget are absorbed by the standard
small-`alphaPlus` assumption. -/
theorem spErr1plane_eventProb_le_from_lemma46 :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (a : (Fin 3 → F) → F)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (ρ : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        0 < ρ → ρ ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        Probability.eventProb (fun P₀ : Plane F 3 =>
          spErr1plane 3 r a (rs97PlaneSetRechartPlaneProver T r hTdeg) ρ P₀) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  exact rawPlane_spErr1plane_rechart_cubic_fromLemma46_alphaSmall_absorbed_dim3 (F := F)

/-! ### The concrete Lemma 4.2 bound with `h2` derived

The variants below replace the `Err₂` union-bound hypothesis `h2` with the
§4.2 sub-facts that prove it (`spErr2_eventProb_le`): the prover-structure base identity
`hbase` (§4.2, `g^P = g^U|_P`), the permissible-LDF set `Per` (with membership
`hPer_mem`, distinctness `h_distinct`, permissibility `h_perm`, and count gap `h_gap_count`),
the per-`f` `Err₃` bound `hErr3` (§4.2, Claim 4.15 applied within each fixed `U`),
and the arithmetic regime gap `h_gap : 2r/|F| ≤ ρ²` (paper Claim 4.14, the `O(ρ^{1/3})`
threshold). The remaining §4.2 hypotheses are then the per-`f` Claim 4.15 geometry
`hErr3` and the regime gap. -/

/-- **The concrete Lemma 4.2 bound with `h2` derived.** `spErr_bound_endToEnd` with the
`Err₂` union bound `h2` obtained from `spErr2_eventProb_le` and the §4.2
sub-facts (`hbase`, the permissible set `Per`, the per-`f` `Err₃` bound `hErr3`, and the
regime gap `h_gap`). -/
theorem spErr_bound_endToEnd_dischargedH2 {Cconst c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / Cconst ≤ ldfPointAgreementFraction f g)
    {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hthr : Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction a g < ρ ^ ((1 : ℝ) / 3) / Cconst)
    (hplane_le : Probability.eventProb (fun P₀ : Plane F d => planeBaseAgree d r a prv P₀) ≤
      planeAgreementFraction a prv)
    -- §4.2 `Err₂` sub-facts (in place of `h2`):
    (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (gU ω).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (hErr3 : ∀ f : ↥Per,
      Probability.eventProb (fun ω : SubSpThree F d m => Err3SP Cflat prv gU (f : LDF F d r) ω) ≤
        (r : ℝ) / (Fintype.card F : ℝ))
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spErr Cflat a gU ρ ω) ≤
      2 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
  spErr_bound_endToEnd (Cconst := Cconst) (c := c) hrecon Cflat a prv gU
    hρ_pos hρ_le hthr h_no_perm hplane_le
    (spErr2_eventProb_le Cflat a prv gU hρ_pos hF Per hbase hPer_mem h_distinct h_perm
      h_gap_count hErr3 h_gap)

/-! ### The concrete Lemma 4.2 bound with `hplane_le` and `h2` derived

The plane redistribution `hplane_le` (§4.2)
is obtained from `planeBaseAgree_eventProb_le_of_restriction` and the SP
prover structure `hprv : isPlaneRestriction prv gG` (§4.2, `g^P := g^U|_P`); the
`Err₂` union bound `h2` is obtained from `spErr2_eventProb_le` and the §4.2
sub-facts. The plane-point reconstruction hypothesis `hrecon` of the conditional
Claim 4.12 helper remains an input. -/

/-- **The concrete Lemma 4.2 bound with `hplane_le` and `h2` derived.**
`spErr_bound_endToEnd` with `hplane_le` obtained from
`planeBaseAgree_eventProb_le_of_restriction` and the prover structure `hprv`, and `h2`
from `spErr2_eventProb_le`. The inputs are the reconstruction hypothesis `hrecon`, the
prover structure `hprv` (`g^P := g^U|_P`), the `Err₂` geometric sub-facts, and the
Claim-4.12 threshold hypotheses. -/
theorem spErr_bound_endToEnd_unconditional {Cconst c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / Cconst ≤ ldfPointAgreementFraction f g)
    {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hthr : Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction a g < ρ ^ ((1 : ℝ) / 3) / Cconst)
    -- the SP prover structure `prv = gG|_·`.
    (gG : LDF F d r) (hprv : isPlaneRestriction prv gG)
    -- §4.2 `Err₂` sub-facts (in place of `h2`):
    (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
        (gU ω).eval (subSpThreePt Cflat ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (hErr3 : ∀ f : ↥Per,
      Probability.eventProb (fun ω : SubSpThree F d m => Err3SP Cflat prv gU (f : LDF F d r) ω) ≤
        (r : ℝ) / (Fintype.card F : ℝ))
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spErr Cflat a gU ρ ω) ≤
      2 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
  spErr_bound_endToEnd_dischargedH2 (Cconst := Cconst) (c := c) hrecon Cflat a prv gU
    hρ_pos hρ_le hF hthr h_no_perm
    (planeBaseAgree_eventProb_le_of_restriction a prv gG hprv)
    Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap

/-! ### The concrete Lemma 4.2 bound with `hErr3` and `hbase` also derived

The variants below additionally derive the per-`f` `Err₃` bound `hErr3` (§4.2)
and the base identity `hbase`, both from the SP prover
structure `hprv : isPlaneRestriction prv gG` together with the subspace-LDF link
`hgU : ∀ ω, gU ω = gG` (`g^U = g^G|_U`): `hErr3` by `Err3SP_eventProb_le` (per-fixed-`V`
Schwartz–Zippel, no slack) and `hbase` by `spBase_of_structure`. The §4.2 inputs left
as hypotheses are the prover structure (`gG`, `hprv`, `hgU`), the permissible-set
counting facts, and the regime gap; the reconstruction hypothesis `hrecon` also remains. -/

/-- **The concrete Lemma 4.2 bound with `hbase` and `hErr3` derived.**
`spErr_bound_endToEnd_unconditional` with `hbase` (from `spBase_of_structure`) and `hErr3`
(from `Err3SP_eventProb_le`) obtained from the SP prover structure `hprv` and the
subspace-LDF link `hgU`. -/
theorem spErr_bound_endToEnd_hErr3discharged {Cconst c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / Cconst ≤ ldfPointAgreementFraction f g)
    {d m r : ℕ} (Cflat : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (gU : SubSpThree F d m → LDF F d r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hthr : Cconst * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction a g < ρ ^ ((1 : ℝ) / 3) / Cconst)
    -- the SP prover structure `prv = gG|_·` and the subspace-LDF link `g^U = gG`.
    (gG : LDF F d r) (hprv : isPlaneRestriction prv gG)
    (hgU : ∀ ω : SubSpThree F d m, gU ω = gG)
    (Per : Finset (LDF F d r))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spErr Cflat a gU ρ ω) ≤
      2 * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
  spErr_bound_endToEnd_unconditional (Cconst := Cconst) (c := c) hrecon Cflat a prv gU
    hρ_pos hρ_le hF hthr h_no_perm gG hprv Per
    (spBase_of_structure Cflat prv gU gG hprv hgU)
    hPer_mem h_distinct h_perm h_gap_count
    (fun f => Err3SP_eventProb_le Cflat prv gU gG hprv hgU (f : LDF F d r))
    h_gap

end

end SubspaceVsPoint
end
end PCP.DFKRS
