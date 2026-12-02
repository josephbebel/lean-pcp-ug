import PCP.DFKRS.SubspaceVsPoint.Lemma46
import PCP.RazSafra.LowDimensions
import PCP.RazSafra.LowDegreeTest
import PCP.RazSafra.Theorem7Strong

/-!
# Lemma 4.6 of DFKRS from the Raz–Safra plane-vs-plane theorem

This file relates the plane and low-degree-function (LDF) objects of Section 4.2 of
Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP: towards a
polynomially-small error-probability", to those of the Raz–Safra (1997) formalization in
`PCP.RazSafra`, and derives DFKRS Lemma 4.6 from the Raz–Safra plane-vs-plane theorem.

* `PCP.DFKRS.SubspaceVsPoint.Plane` and `RazSafra.AffPlane` are the same structure
  (`base, dir1, dir2 : Fin d → F`); `planeEquivAffPlane` is the equivalence, and
  `embed_eq_pointAt` the compatibility of `embed` with `pointAt`.
* `PCP.DFKRS.LDF` (a structure) and `RazSafra.RS97Encoding` (a subtype) both represent a
  multivariate polynomial of total degree at most `r`; `ldfEquivEncoding` is the equivalence,
  compatible with evaluation. The two types are related by an `Equiv` because each is the
  basic type of its own development.
* `planeAgreementFraction_eq_planePointAcceptProb` identifies the DFKRS plane-agreement fraction
  with the Raz–Safra plane-point acceptance probability.

The dimension-three proof of Lemma 4.6 follows from the dimension-three form of Raz–Safra
Theorem 9. The file also restates the dimension-three plane-point theorem of `PCP.RazSafra.Theorem7Strong`
in DFKRS types (`razSafra_geometric_dim3_cubic_reconstructionFromDelta`). This is a different
statement from Lemma 4.6, which is the one the events of DFKRS Claims 4.7, 4.8 and 4.12 use.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open PCP.RazSafra

/-! ### `Plane ≃ AffPlane` (identical structures) -/

/-- DFKRS's `Plane F d` and Raz–Safra's `AffPlane F d` are the same structure. -/
def planeEquivAffPlane (F : Type*) (d : ℕ) : Plane F d ≃ RazSafra.AffPlane F d where
  toFun P := { base := P.base, dir1 := P.dir1, dir2 := P.dir2 }
  invFun p := { base := p.base, dir1 := p.dir1, dir2 := p.dir2 }
  left_inv P := by cases P; rfl
  right_inv p := by cases p; rfl

/-- `Plane.embed P s t` is `AffPlane.pointAt` at parameters `![s, t]`. -/
theorem embed_eq_pointAt {F : Type*} [Field F] {d : ℕ} (P : Plane F d) (s t : F) :
    P.embed s t = (planeEquivAffPlane F d P).pointAt ![s, t] := by
  funext j
  simp only [Plane.embed, RazSafra.AffPlane.pointAt, planeEquivAffPlane, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### `LDF ≃ RS97Encoding` (struct ↔ subtype, same degree-bounded polynomial) -/

/-- DFKRS's `LDF F d r` and Raz–Safra's `RS97Encoding F d r` are equivalent: both consist of a
multivariate polynomial of total degree at most `r`. -/
def ldfEquivEncoding (F : Type*) [Field F] (d r : ℕ) :
    PCP.DFKRS.LDF F d r ≃ RazSafra.RS97Encoding F d r where
  toFun L := ⟨L.poly, L.total_degree_le⟩
  invFun g := { poly := (g : MvPolynomial (Fin d) F), total_degree_le := g.property }
  left_inv L := by cases L; rfl
  right_inv g := by cases g; rfl

/-- The two evaluation maps agree under the encoding equivalence. -/
theorem ldf_eval_eq {F : Type*} [Field F] {d r : ℕ} (L : PCP.DFKRS.LDF F d r) (x : Fin d → F) :
    L.eval x = MvPolynomial.eval x ((ldfEquivEncoding F d r L) : MvPolynomial (Fin d) F) := by
  rfl

/-! ### Plane agreement as a plane-point acceptance probability

We relate DFKRS's `planeAgreementFraction` (the uniform fraction of accepting triples in
`Plane F d × F × F`) to Raz–Safra's `planePointAcceptProb` (a `Probability.eventProb` over
`AffPlane F d × (Fin 2 → F)`).
-/

open scoped BigOperators

variable {F : Type*}

/-- The plane prover as a Raz–Safra plane table: at an affine plane `p`, the polynomial of
total degree at most `r` that the DFKRS prover assigns to the corresponding `Plane`. -/
noncomputable def proverPlaneTable [Field F] {d r : ℕ}
    (prv : PlaneProver F d r) : RazSafra.AffPlane F d → MvPolynomial (Fin 2) F :=
  fun p => (prv ((planeEquivAffPlane F d).symm p)).poly

/-- The prover's plane table is a degree-`≤ r` plane table (each entry has total
degree `≤ r`), as required by `rs97_theorem7`. -/
theorem proverPlaneTable_degreeLE [Field F] {d r : ℕ}
    (prv : PlaneProver F d r) :
    RazSafra.PlaneTableDegreeLE (proverPlaneTable prv) r := by
  intro p
  exact (prv ((planeEquivAffPlane F d).symm p)).total_degree_le

/-- The plane prover as a table on the Raz–Safra geometric plane set `RS97PlaneSet` (`S₂`),
read through the independent chart that each geometric plane carries. -/
noncomputable def proverPlaneSetTable [Field F] [Fintype F] [DecidableEq F] {d r : ℕ}
    (prv : PlaneProver F d r) :
    RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F :=
  fun P => (prv ((planeEquivAffPlane F d).symm (P.chart : AffPlane F d))).poly

/-- The prover's table on geometric planes has degree at most `r` on every plane. -/
theorem proverPlaneSetTable_degreeLE [Field F] [Fintype F] [DecidableEq F] {d r : ℕ}
    (prv : PlaneProver F d r) :
    RazSafra.RS97PlaneSetTableDegreeLE (proverPlaneSetTable prv) r := by
  intro P
  exact (prv ((planeEquivAffPlane F d).symm (P.chart : AffPlane F d))).total_degree_le

/-- Sample-space equivalence: a DFKRS triple `(P, s, t)` corresponds to the Raz–Safra sample
`(P, ![s, t])` of an affine plane and a parameter pair. -/
def planePointSampleEquiv (F : Type*) [Field F] (d : ℕ) :
    (Plane F d × F × F) ≃ (RazSafra.AffPlane F d × (Fin 2 → F)) where
  toFun p := (planeEquivAffPlane F d p.1, ![p.2.1, p.2.2])
  invFun q := ((planeEquivAffPlane F d).symm q.1, q.2 0, q.2 1)
  left_inv := by
    rintro ⟨P, s, t⟩
    simp [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨p, st⟩
    refine Prod.ext (by simp [Equiv.apply_symm_apply]) ?_
    funext i
    fin_cases i <;> simp

/-- `fun i => if i = 0 then s else t` is the matrix `![s, t]`. -/
theorem ite_eq_cons {s t : F} :
    (fun i : Fin 2 => if i = 0 then s else t) = ![s, t] := by
  funext i
  fin_cases i <;> simp

/-- Every `Fin 2` vector is the two-coordinate conditional vector used by
`planeAgreement`. -/
theorem fin2_eta (st : Fin 2 → F) :
    (fun i : Fin 2 => if i = 0 then st 0 else st 1) = st := by
  funext i
  fin_cases i <;> simp

/-- On each chart, the table `proverPlaneSetTable prv` accepts in the Raz–Safra plane-point
test exactly when the prover agrees with `f`. -/
theorem rs97PlaneSetPlanePointAccepts_proverPlaneSetTable_iff
    [Field F] [Fintype F] [DecidableEq F] {d r : ℕ}
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    RazSafra.rs97PlaneSetPlanePointAccepts f (proverPlaneSetTable prv) sample ↔
      planeAgreement f prv
        ((planeEquivAffPlane F d).symm (sample.1.chart : AffPlane F d))
        (sample.2 0) (sample.2 1) := by
  rcases sample with ⟨P, st⟩
  have hpoint :
      ((planeEquivAffPlane F d).symm (P.chart : AffPlane F d)).embed (st 0) (st 1) =
        (P.chart : AffPlane F d).pointAt st := by
    rw [embed_eq_pointAt ((planeEquivAffPlane F d).symm (P.chart : AffPlane F d)) (st 0)
      (st 1)]
    have hchart :
        (planeEquivAffPlane F d) ((planeEquivAffPlane F d).symm (P.chart : AffPlane F d)) =
          (P.chart : AffPlane F d) :=
      Equiv.apply_symm_apply (planeEquivAffPlane F d) (P.chart : AffPlane F d)
    have hst : ![st 0, st 1] = st := by
      rw [← ite_eq_cons, fin2_eta]
    rw [hchart, hst]
  unfold RazSafra.rs97PlaneSetPlanePointAccepts proverPlaneSetTable planeAgreement LDF.eval
  rw [fin2_eta st, hpoint]

/-- The Raz–Safra plane-point acceptance probability of `proverPlaneSetTable prv`, expressed
through the agreement of the prover with `f`. -/
theorem rs97PlaneSetPlanePointAcceptProb_proverPlaneSetTable_eq
    [Field F] [Fintype F] [DecidableEq F] {d r : ℕ}
    (f : (Fin d → F) → F) (prv : PlaneProver F d r) :
    RazSafra.rs97PlaneSetPlanePointAcceptProb f (proverPlaneSetTable prv) =
      Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          planeAgreement f prv
            ((planeEquivAffPlane F d).symm (sample.1.chart : AffPlane F d))
            (sample.2 0) (sample.2 1)) := by
  classical
  unfold RazSafra.rs97PlaneSetPlanePointAcceptProb
  apply le_antisymm
  · apply Probability.eventProb_mono
    intro sample hsample
    exact (rs97PlaneSetPlanePointAccepts_proverPlaneSetTable_iff f prv sample).1 hsample
  · apply Probability.eventProb_mono
    intro sample hsample
    exact (rs97PlaneSetPlanePointAccepts_proverPlaneSetTable_iff f prv sample).2 hsample

/-- DFKRS's `planeAgreementFraction f prv` equals Raz–Safra's
`planePointAcceptProb f (proverPlaneTable prv)`. -/
theorem planeAgreementFraction_eq_planePointAcceptProb [Field F] [Fintype F]
    [DecidableEq F] {d r : ℕ} (f : (Fin d → F) → F) (prv : PlaneProver F d r) :
    planeAgreementFraction f prv =
      RazSafra.planePointAcceptProb f (proverPlaneTable prv) := by
  classical
  -- DFKRS's fraction as a `Probability.eventProb` over `(P, s, t)`.
  have hfrac : planeAgreementFraction f prv =
      Probability.eventProb (fun p : Plane F d × F × F =>
        planeAgreement f prv p.1 p.2.1 p.2.2) := by
    unfold planeAgreementFraction Probability.eventProb Probability.avg
    rw [Fintype.card_prod, Fintype.card_prod]
    rw [Finset.sum_boole]
    congr 1
    push_cast
    ring
  rw [hfrac]
  -- Transport along the sample-space equivalence.
  rw [RazSafra.planePointAcceptProb]
  refine Probability.eventProb_equiv (planePointSampleEquiv F d)
    (fun p : Plane F d × F × F => planeAgreement f prv p.1 p.2.1 p.2.2)
    (RazSafra.planePointAccepts f (proverPlaneTable prv)) ?_
  rintro ⟨P, s, t⟩
  unfold planeAgreement RazSafra.planePointAccepts proverPlaneTable planePointSampleEquiv
  simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rw [embed_eq_pointAt P s t]
  constructor
  · intro h
    rw [← h]
    congr 1
    rw [ite_eq_cons]
  · intro h
    rw [← h]
    congr 1
    rw [ite_eq_cons]

/-! ### Pointwise agreement and dimension-three cubic reconstruction

The Raz–Safra plane-point test (`RazSafra.rs97_theorem7`) reconstructs, from a plane prover that
agrees with a point assignment `f`, a global function `g` of degree at most `r` whose point
table agrees with `f` on a linear fraction of `F^d`. Its conclusion is stated in DFKRS types
through the LDF point-agreement fraction below. -/

/-- Pointwise agreement fraction between an assignment `f` and a global
degree-`≤ r` LDF `g`: the fraction of points `x ∈ F^d` with `g(x) = f(x)`. -/
noncomputable def ldfPointAgreementFraction [Field F] [Fintype F] {d r : ℕ}
    (f : (Fin d → F) → F) (g : PCP.DFKRS.LDF F d r) : ℝ :=
  Probability.eventProb (fun x : Fin d → F => f x = g.eval x)

/-- `ldfPointAgreementFraction f g` equals Raz–Safra's
`pointAgreementFraction f (ldfEquivEncoding g)`. -/
theorem ldfPointAgreementFraction_eq [Field F] [Fintype F] {d r : ℕ}
    (f : (Fin d → F) → F) (g : PCP.DFKRS.LDF F d r) :
    ldfPointAgreementFraction f g =
      RazSafra.pointAgreementFraction f (ldfEquivEncoding F d r g) := by
  unfold ldfPointAgreementFraction RazSafra.pointAgreementFraction
  rfl

/--
Dimension-three cubic Raz–Safra reconstruction over the geometric plane sampler, in DFKRS
`LDF` form: there are constants `C > 0` and `c ≥ 2` such that, for `δ > 0` with
`r/|F| ≤ δ²/4` and a plane table of degree at most `r` on `RS97PlaneSet F 3`, if the plane-point
acceptance probability is at least some `γ > 2ρ/δ + sqrt(C · (3 · alphaPlus^(1/c) + δ) +
alphaPlus)`, then some `LDF F 3 r` agrees with the point table on at least a `ρ` fraction of
`F^3`. It is derived from `RazSafra.rs97_theorem7_dim3_strong_reconstructionFromDelta`.
-/
theorem razSafra_geometric_dim3_cubic_reconstructionFromDelta
    [Field F] [Fintype F] [DecidableEq F] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta gamma : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        2 * rho / delta +
            Real.sqrt
              (C * (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) + delta) +
                RazSafra.alphaPlus (F := F) r) <
          gamma →
        gamma ≤ RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        ∃ g : PCP.DFKRS.LDF F 3 r, rho ≤ ldfPointAgreementFraction Tpoint g := by
  classical
  rcases RazSafra.rs97_theorem7_dim3_strong_reconstructionFromDelta (F := F) with
    ⟨C, c, hC, hc, hRS⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho delta gamma hTdeg hdelta hfield hthreshold haccept
  obtain ⟨g, hg⟩ :=
    hRS Tpoint Tplane r rho delta gamma hTdeg hdelta hfield hthreshold haccept
  refine ⟨(ldfEquivEncoding F 3 r).symm g, ?_⟩
  simpa [ldfPointAgreementFraction_eq] using hg

/--
Contrapositive form of `razSafra_geometric_dim3_cubic_reconstructionFromDelta`: if no
`LDF F 3 r` agrees with the point table on a `ρ` fraction of `F^3`, the plane-point acceptance
probability over `RS97PlaneSet F 3` is at most `2ρ/δ + sqrt(C · (3 · alphaPlus^(1/c) + δ) +
alphaPlus)`.
-/
theorem razSafra_geometric_dim3_cubic_acceptanceBoundFromDelta
    [Field F] [Fintype F] [DecidableEq F] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : PCP.DFKRS.LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta +
            Real.sqrt
              (C * (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) + delta) +
                RazSafra.alphaPlus (F := F) r) := by
  classical
  rcases razSafra_geometric_dim3_cubic_reconstructionFromDelta (F := F) with
    ⟨C, c, hC, hc, hrec⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho delta hTdeg hdelta hfield hno
  by_contra hle
  have hgt :
      2 * rho / delta +
          Real.sqrt
            (C * (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) + delta) +
              RazSafra.alphaPlus (F := F) r) <
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane :=
    not_le.mp hle
  obtain ⟨g, hg⟩ :=
    hrec Tpoint Tplane r rho delta
      (RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane)
      hTdeg hdelta hfield hgt le_rfl
  exact not_le_of_gt (hno g) hg

/-! ### Lemma 4.6 and the stronger impermissible-pair bound -/

/-- An entry of a plane table on `RS97PlaneSet` is `ρ`-planewise permissible if it is the
restriction of a global encoding whose agreement with the plane table has mass at least `ρ`.
This is Definition 4.5 of DFKRS, for tables on `RS97PlaneSet`. -/
def rs97PlaneSetPlanewisePermissible
    [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (rho : ℝ) (P : RazSafra.RS97PlaneSet F d) : Prop :=
  RazSafra.rs97PlaneSetPlanewisePermissible (r := r) T rho P

/-- The probability of the bad event of DFKRS Lemma 4.6 for the Raz–Safra plane-pair
sampler: the two sampled planes' entries agree on their common line, but are not both
`ρ`-planewise permissible. -/
noncomputable def rs97PlaneSetNotBothPlanewiseAcceptProb
    [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (rho : ℝ) : ℝ :=
  RazSafra.rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) T rho

/-- The Lemma 4.6 bad event is contained in the impermissible event, where no common
permissible encoding explains both sampled planes: a common permissible encoding explaining
both planes makes both entries planewise permissible. -/
theorem rs97PlaneSetNotBothPlanewiseAcceptProb_le_impermissibleAcceptProb
    [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (rho : ℝ) :
    rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) T rho ≤
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) T rho := by
  exact RazSafra.rs97PlaneSetNotBothPlanewiseAcceptProb_le_impermissibleAcceptProb
    (r := r) T rho

/--
Impermissible-pair bound in dimension `3`: there are constants `C > 0` and `c ≥ 2` such that,
for every plane table of degree at most `r` on `RS97PlaneSet F 3` and every `ρ ≥ 0` with
`C · rs97ErrorScalePlus < ρ`, the probability of accepting a plane pair not explained by a
common `ρ`-planewise-permissible encoding is at most `C · ρ`. It follows from
`RazSafra.rs97_theorem9_dim3_strong` and does not use the all-dimensional Raz–Safra induction.
-/
theorem razSafra_lemma46_planeVsPlane_dim3_strong
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (r : ℕ) (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        0 ≤ ρ →
        RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane ρ ≤ C * ρ := by
  classical
  rcases RazSafra.rs97_theorem9_dim3_strong (F := F) with ⟨C₀, c, hC₀, hc, h9⟩
  refine ⟨C₀ + 1, c, by nlinarith [hC₀], hc, ?_⟩
  intro r Tplane ρ hTdeg hthr hρ
  have hscale_nonneg : 0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hC₀scale_lt :
      C₀ * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ := by
    have hC₀_le : C₀ ≤ C₀ + 1 := by linarith
    have hmul :
        C₀ * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          (C₀ + 1) * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC₀_le hscale_nonneg
    exact lt_of_le_of_lt hmul hthr
  have hmain :=
    h9 Tplane r (delta := ρ) hTdeg hρ
  calc
    RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane ρ
        ≤ C₀ * (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) + ρ) := hmain
    _ = C₀ * RazSafra.rs97ErrorScalePlus (F := F) 3 r c + C₀ * ρ := by
      simp [RazSafra.rs97ErrorScalePlus]
      ring
    _ ≤ ρ + C₀ * ρ := by
      nlinarith [le_of_lt hC₀scale_lt]
    _ = (C₀ + 1) * ρ := by ring

/--
Lemma 4.6 of DFKRS in dimension `3`: under the hypotheses of
`razSafra_lemma46_planeVsPlane_dim3_strong`, the probability of accepting a plane pair whose
entries are not both `ρ`-planewise permissible is at most `C · ρ`. It follows from that
impermissible-pair bound.
-/
theorem razSafra_lemma46_planeVsPlane_notBothPlanewise_dim3_strong
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (r : ℕ) (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        0 ≤ ρ →
        rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane ρ ≤ C * ρ := by
  classical
  rcases RazSafra.rs97_theorem9_dim3_strong (F := F) with ⟨C₀, c, hC₀, hc, h9⟩
  refine ⟨C₀ + 1, c, by nlinarith [hC₀], hc, ?_⟩
  intro r Tplane ρ hTdeg hthr hρ
  have hscale_nonneg : 0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hC₀_le : C₀ ≤ C₀ + 1 := by linarith
  have hC₀scale_lt :
      C₀ * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ := by
    have hmul :
        C₀ * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          (C₀ + 1) * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC₀_le hscale_nonneg
    exact lt_of_le_of_lt hmul hthr
  have himpermissible :
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane ρ ≤
        (C₀ + 1) * ρ := by
    have hmain :=
      h9 Tplane r (delta := ρ) hTdeg hρ
    calc
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane ρ
          ≤ C₀ * (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) + ρ) := hmain
      _ = C₀ * RazSafra.rs97ErrorScalePlus (F := F) 3 r c + C₀ * ρ := by
        simp [RazSafra.rs97ErrorScalePlus]
        ring
      _ ≤ ρ + C₀ * ρ := by
        nlinarith [le_of_lt hC₀scale_lt]
      _ = (C₀ + 1) * ρ := by ring
  exact (rs97PlaneSetNotBothPlanewiseAcceptProb_le_impermissibleAcceptProb
    (r := r) Tplane ρ).trans himpermissible

end SubspaceVsPoint
end
end PCP.DFKRS
