import UniqueGames.ConstantRegime.DHKBridge.Sampler.HadLintest
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Types
import PCP.DHK.HadLintest.FoldedCertificate

/-!
# Two-plane folded BLR/Had-lintest ⟹ supported outside-list bound (`≤ 3δ`)

This module formalizes the elementary change-of-variables transfer of
`UniqueGames/ConstantRegime/docs/notes/two_plane_blr_to_supported_sampler_transfer.md`.

Starting from the **proven** two-plane folded BLR/Had-lintest outside-list bound
`PCP.DHK.HadLintest.linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget`
(`≤ 2δ`, uniform over the two-plane oracle), we build a two-plane oracle from the
concrete supported-subspace oracle, apply the theorem, and then perform the
finite linear change of variables `(z,y) ↦ (q,w)` (per fixed nonzero parameter
`t ∈ F²`) to recover the supported-sampler consistency outside-list event.  The
transfer loses at most the conditioning factor `1/(1-|F|⁻²) ≤ 4/3`, yielding the
**unconditional** supported outside-list bound `≤ 3δ` (no MR interface).

The result is packaged as a `ListDecoderCertificate` with `listError := 3δ`.
-/

namespace UniqueGames.ConstantRegime
open Probability
namespace SupportedHadLintestFromTwoPlane

open scoped Classical BigOperators
open PCP.DHK
open PCP.DHK.HadLintest (heavyLinearCandidates linearAgreementProb outsideLinearList
  mem_heavyLinearCandidates LinTestOracle LinTestSample HadAmbient HadPlaneParam)
open UniqueGames.ConstantRegime.ConcreteSupportedSampler
open UniqueGames.ConstantRegime.SupportedMRFromPlowDim (Zeta XTriple withZeta zetaOf)

noncomputable section

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}

variable (coord : (Codes.Hadamard.QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
variable (V : ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → HadLintest.HadAmbient F m)

/-! ## Step 1: a two-plane oracle from the supported oracle (note §3) -/

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- The plane point `t 0 • z + t 1 • y` lies in `localSubspace (withZeta ζ (z,y,h))`,
because it lies in `span{z,y,h}` which is the right summand of `localSubspace`. -/
theorem planePoint_mem_localSubspace (ζ : Zeta ι F Constraint)
    (h z y : HadLintest.HadAmbient F m) (t : HadLintest.HadPlaneParam F) :
    t 0 • z + t 1 • y ∈ localSubspace coord V inst outPoint (withZeta ζ (z, y, h)) := by
  have hz : z ∈ localSubspace coord V inst outPoint (withZeta ζ (z, y, h)) :=
    x1_mem_localSubspace coord V inst outPoint (withZeta ζ (z, y, h))
  have hy : y ∈ localSubspace coord V inst outPoint (withZeta ζ (z, y, h)) :=
    x2_mem_localSubspace coord V inst outPoint (withZeta ζ (z, y, h))
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hy)

/-- The plane parameterization `t ↦ t 0 • z + t 1 • y`, codomain-restricted to the
queried subspace `localSubspace (withZeta ζ (z,y,h)) = T_ζ ⊔ span{z,y,h}`.  This is
the `φ` of note §3. -/
def planeIntoLocal (ζ : Zeta ι F Constraint) (h z y : HadLintest.HadAmbient F m) :
    HadLintest.HadPlaneParam F →ₗ[F]
      ↥(localSubspace coord V inst outPoint (withZeta ζ (z, y, h))) :=
  LinearMap.codRestrict _ (HadLintest.LinTestSample.planeLinearMap z y)
    (fun t => planePoint_mem_localSubspace coord V inst outPoint ζ h z y t)

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
@[simp]
theorem planeIntoLocal_apply_coe (ζ : Zeta ι F Constraint)
    (h z y : HadLintest.HadAmbient F m) (t : HadLintest.HadPlaneParam F) :
    (planeIntoLocal coord V inst outPoint ζ h z y t : HadLintest.HadAmbient F m)
      = t 0 • z + t 1 • y := rfl

/-- **Two-plane oracle from the supported oracle** (note §3).  For fixed
preliminary randomness `ζ` and auxiliary vector `h` (the eventual `x₃`), the
oracle answers `t ↦ A (localSubspace (withZeta ζ (z,y,h))) (t 0 • z + t 1 • y)`. -/
def twoPlaneOracleOfSupported (A : SupportedSubspaceOracle F m)
    (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m) :
    HadLintest.LinTestOracle F m :=
  fun zy => (A (localSubspace coord V inst outPoint (withZeta ζ (zy.1, zy.2, h)))).comp
    (planeIntoLocal coord V inst outPoint ζ h zy.1 zy.2)

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem twoPlaneOracleOfSupported_apply (A : SupportedSubspaceOracle F m)
    (ζ : Zeta ι F Constraint) (h z y : HadLintest.HadAmbient F m)
    (t : HadLintest.HadPlaneParam F) :
    twoPlaneOracleOfSupported coord V inst outPoint A ζ h (z, y) t =
      A (localSubspace coord V inst outPoint (withZeta ζ (z, y, h)))
        ⟨t 0 • z + t 1 • y, planePoint_mem_localSubspace coord V inst outPoint ζ h z y t⟩ :=
  rfl

/-! ## Step 3a: the 2×2 linear change of variables on `H × H` -/

section ChangeOfVars

variable {G : Type*} [AddCommGroup G] [Module F G]

/-- The pair map `(z,y) ↦ (a•z+b•y, c•z+d•y)` as an `Equiv` of `G × G`, valid when
the determinant `a*d - b*c` is nonzero (inverse given by the inverse matrix).  This
is the linear change of variables of note §4. -/
def pairEquivOfDet (a b c d : F) (hdet : a * d - b * c ≠ 0) : (G × G) ≃ (G × G) where
  toFun p := (a • p.1 + b • p.2, c • p.1 + d • p.2)
  invFun p := ((a * d - b * c)⁻¹ • (d • p.1 - b • p.2),
    (a * d - b * c)⁻¹ • (-(c • p.1) + a • p.2))
  left_inv := by
    rintro ⟨z, y⟩
    have h := hdet
    refine Prod.ext ?_ ?_ <;> simp only <;> match_scalars <;> field_simp <;> ring
  right_inv := by
    rintro ⟨q, w⟩
    have e1 : a * d - b * c ≠ 0 := hdet
    have e2 : -(c * b) + a * d ≠ 0 := by
      rw [show -(c * b) + a * d = a * d - b * c by ring]; exact hdet
    have e3 : -(c * b) + d * a ≠ 0 := by
      rw [show -(c * b) + d * a = a * d - b * c by ring]; exact hdet
    have e4 : a * d - c * b ≠ 0 := by
      rw [show a * d - c * b = a * d - b * c by ring]; exact hdet
    refine Prod.ext ?_ ?_ <;> simp only <;> match_scalars <;>
      field_simp [e1, e2, e3, e4] <;> ring

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem pairEquivOfDet_apply (a b c d : F) (hdet : a * d - b * c ≠ 0) (p : G × G) :
    pairEquivOfDet (G := G) a b c d hdet p = (a • p.1 + b • p.2, c • p.1 + d • p.2) := rfl

omit [Fintype F] [DecidableEq F] in
/-- `span{a•z+b•y, c•z+d•y, h} ≤ span{z,y,h}` (always, no determinant needed). -/
theorem span_triple_combo_le (a b c d : F) (z y h : G) :
    Submodule.span F {a • z + b • y, c • z + d • y, h} ≤
      Submodule.span F {z, y, h} := by
  rw [Submodule.span_le]
  intro x hx
  have hz : z ∈ Submodule.span F ({z, y, h} : Set G) := Submodule.subset_span (by simp)
  have hy : y ∈ Submodule.span F ({z, y, h} : Set G) := Submodule.subset_span (by simp)
  have hh : h ∈ Submodule.span F ({z, y, h} : Set G) := Submodule.subset_span (by simp)
  rcases hx with hx | hx | hx
  · rw [hx]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hy)
  · rw [hx]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hy)
  · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hh

omit [Fintype F] [DecidableEq F] in
/-- **Span equality under the change of variables** (note §4): if `(q,w)` is the
image of `(z,y)` under an invertible `2×2` map, then `span{q,w,h} = span{z,y,h}`. -/
theorem span_triple_pairEquivOfDet (a b c d : F) (hdet : a * d - b * c ≠ 0)
    (z y h : G) :
    Submodule.span F {a • z + b • y, c • z + d • y, h} =
      Submodule.span F {z, y, h} := by
  refine le_antisymm (span_triple_combo_le a b c d z y h) ?_
  -- backward: `z, y ∈ span{q, w, h}` via the explicit inverse formulas.
  set q := a • z + b • y with hq
  set w := c • z + d • y with hw
  have hzq : z = (a * d - b * c)⁻¹ • (d • q - b • w) := by
    rw [hq, hw]; have h := hdet
    match_scalars <;> field_simp; ring_nf
  have hyq : y = (a * d - b * c)⁻¹ • (-(c • q) + a • w) := by
    rw [hq, hw]; have h := hdet
    match_scalars <;> field_simp <;> ring_nf
  rw [Submodule.span_le]
  intro x hx
  have hqm : q ∈ Submodule.span F ({q, w, h} : Set G) := Submodule.subset_span (by simp)
  have hwm : w ∈ Submodule.span F ({q, w, h} : Set G) := Submodule.subset_span (by simp)
  have hhm : h ∈ Submodule.span F ({q, w, h} : Set G) := Submodule.subset_span (by simp)
  have hzm : z ∈ Submodule.span F ({q, w, h} : Set G) := by
    rw [hzq]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hqm) (Submodule.smul_mem _ _ hwm))
  have hym : y ∈ Submodule.span F ({q, w, h} : Set G) := by
    rw [hyq]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hqm))
        (Submodule.smul_mem _ _ hwm))
  rcases hx with hx | hx | hx
  · rw [hx]; exact hzm
  · rw [hx]; exact hym
  · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hhm

end ChangeOfVars

/-! ## Step 3b: `localSubspace` depends only on `span{x₁,x₂,x₃}` -/

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- `forcedSpan` depends only on the preliminary randomness `ζ`, not on the triple. -/
theorem forcedSpan_withZeta (ζ : Zeta ι F Constraint) (p p' : XTriple F m) :
    forcedSpan coord V inst outPoint (withZeta ζ p) =
      forcedSpan coord V inst outPoint (withZeta ζ p') := rfl

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- `localSubspace (withZeta ζ p)` depends on the triple `p` only through
`span{p.1, p.2.1, p.2.2}`. -/
theorem localSubspace_withZeta_eq_of_span_eq (ζ : Zeta ι F Constraint) (p p' : XTriple F m)
    (hspan : Submodule.span F {p.1, p.2.1, p.2.2} = Submodule.span F {p'.1, p'.2.1, p'.2.2}) :
    localSubspace coord V inst outPoint (withZeta ζ p) =
      localSubspace coord V inst outPoint (withZeta ζ p') := by
  rw [localSubspace_eq, localSubspace_eq, forcedSpan_withZeta coord V inst outPoint ζ p p']
  show forcedSpan coord V inst outPoint (withZeta ζ p') ⊔ Submodule.span F {p.1, p.2.1, p.2.2}
    = forcedSpan coord V inst outPoint (withZeta ζ p') ⊔ Submodule.span F {p'.1, p'.2.1, p'.2.2}
  rw [hspan]

/-! ## Step 3c: basis completion of a nonzero plane parameter -/

omit [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype Constraint] [Fintype Out] in
/-- **Basis completion** (note §4): a nonzero `t ∈ F²` extends to a basis `(t, s)` of
`F²`, witnessed by a concrete `s` with nonzero determinant `t 0 * s 1 - t 1 * s 0`. -/
theorem exists_complement_of_ne_zero (t : HadLintest.HadPlaneParam F) (ht : t ≠ 0) :
    ∃ s : HadLintest.HadPlaneParam F, t 0 * s 1 - t 1 * s 0 ≠ 0 := by
  by_cases h0 : t 0 = 0
  · -- then `t 1 ≠ 0`; take `s = (1, 0)`, det `= -t 1`.
    have h1 : t 1 ≠ 0 := by
      intro h1
      apply ht
      funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨![1, 0], ?_⟩
    simp [h0]
    exact h1
  · -- take `s = (0, 1)`, det `= t 0`.
    refine ⟨![0, 1], ?_⟩
    simpa using h0

/-! ## Step 3d: the supported event and the per-nonzero-`t` fiber equality -/

omit [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype Out] in
/-- Oracle evaluation is invariant under rewriting the subspace by a propositional
equality (the membership proof comes along).  Avoids dependent-`rw` motive failures. -/
theorem oracle_eval_congr (A : SupportedSubspaceOracle F m)
    {S S' : Submodule F (HadLintest.HadAmbient F m)} (hS : S = S')
    (x : HadLintest.HadAmbient F m) (hx : x ∈ S) (hx' : x ∈ S') :
    A S ⟨x, hx⟩ = A S' ⟨x, hx'⟩ := by
  subst hS; rfl

variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]

/-- The supported consistency outside-list event over a triple `(x₁,x₂,h)`, expressed
on the `(x₁,x₂)` pair with `h` fixed.  This is `p_sup`'s event of note §4. -/
def supEvent (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F)
    {δ : ℝ} (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m)
    (zw : HadLintest.HadAmbient F m × HadLintest.HadAmbient F m) : Prop :=
  supportedCons coord V inst outPoint A B (withZeta ζ (zw.1, zw.2, h)) ∧
    outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3))
      (withZeta ζ (zw.1, zw.2, h))

/-- The two-plane line-test outside-list event at a fixed parameter `t`, over `(z,y)`. -/
def lineEventAt (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F)
    {δ : ℝ} (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m)
    (t : HadLintest.HadPlaneParam F)
    (zy : HadLintest.HadAmbient F m × HadLintest.HadAmbient F m) : Prop :=
  HadLintest.linTestAcceptsAt B (twoPlaneOracleOfSupported coord V inst outPoint A ζ h)
      zy.1 zy.2 t ∧
    HadLintest.outsideLinearValueList B (heavyLinearCandidates B ((δ : ℝ) ^ 3))
      (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t)

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- **Per-nonzero-`t` fiber equality** (note §4, the core change of variables): for a
fixed nonzero parameter `t`, the line-test outside-list event over `(z,y)` has the
same uniform probability as the supported consistency outside-list event over the
pair `(x₁,x₂)`.  Proved by the linear bijection `(z,y) ↦ (q,w)` of `pairEquivOfDet`,
under which `span{z,y} = span{q,w}` (so `localSubspace` matches) and `q = t₀z+t₁y`. -/
theorem lineFiberProb_eq_supEvent (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m)
    (t : HadLintest.HadPlaneParam F) (ht : t ≠ 0) :
    eventProb (lineEventAt coord V inst outPoint A B (δ := δ) ζ h t) =
      eventProb (supEvent coord V inst outPoint A B (δ := δ) ζ h) := by
  classical
  obtain ⟨s, hdet⟩ := exists_complement_of_ne_zero t ht
  -- the bijection `(z,y) ↦ (t₀z+t₁y, s₀z+s₁y)`.
  refine eventProb_equiv (pairEquivOfDet (G := HadLintest.HadAmbient F m)
    (t 0) (t 1) (s 0) (s 1) hdet)
    (lineEventAt coord V inst outPoint A B (δ := δ) ζ h t)
    (supEvent coord V inst outPoint A B (δ := δ) ζ h) ?_
  rintro ⟨z, y⟩
  simp only [supEvent, pairEquivOfDet_apply]
  -- `q = t₀z+t₁y`, `w = s₀z+s₁y`.
  set q := t 0 • z + t 1 • y with hq
  set w := s 0 • z + s 1 • y with hw
  -- the queried subspace coincides for `(z,y,h)` and `(q,w,h)`.
  have hspan : Submodule.span F {z, y, h} = Submodule.span F {q, w, h} :=
    (span_triple_pairEquivOfDet (G := HadLintest.HadAmbient F m) (t 0) (t 1) (s 0) (s 1)
      hdet z y h).symm
  have hsub : localSubspace coord V inst outPoint (withZeta ζ (z, y, h)) =
      localSubspace coord V inst outPoint (withZeta ζ (q, w, h)) :=
    localSubspace_withZeta_eq_of_span_eq coord V inst outPoint ζ (z, y, h) (q, w, h) hspan
  -- the query point of the line test equals `q = (withZeta ζ (q,w,h)).x1`.
  have hquery : HadLintest.LinTestSample.planeLinearMap z y t = q := by
    rw [HadLintest.LinTestSample.planeLinearMap_apply]
  -- membership of `q` in each subspace.
  have hmemz : q ∈ localSubspace coord V inst outPoint (withZeta ζ (z, y, h)) :=
    planePoint_mem_localSubspace coord V inst outPoint ζ h z y t
  have hmemq : q ∈ localSubspace coord V inst outPoint (withZeta ζ (q, w, h)) :=
    x1_mem_localSubspace coord V inst outPoint (withZeta ζ (q, w, h))
  -- the oracle answer on `q` is the same whether keyed by `(z,y,h)` or `(q,w,h)`.
  have hoz : A (localSubspace coord V inst outPoint (withZeta ζ (z, y, h))) ⟨q, hmemz⟩ =
      A (localSubspace coord V inst outPoint (withZeta ζ (q, w, h))) ⟨q, hmemq⟩ :=
    oracle_eval_congr A hsub q hmemz hmemq
  constructor
  · -- forward: line event ⟹ supported event
    rintro ⟨hacc, hout⟩
    refine ⟨?_, ?_⟩
    · -- consistency: `A (localSubspace (q,w,h)) ⟨q⟩ = B q`
      have hacc' : twoPlaneOracleOfSupported coord V inst outPoint A ζ h (z, y) t = B q := by
        rw [HadLintest.linTestAcceptsAt, hquery] at hacc; exact hacc
      rw [twoPlaneOracleOfSupported_apply] at hacc'
      -- `hacc' : A (loc (z,y,h)) ⟨t₀z+t₁y, _⟩ = B q`; note `t₀z+t₁y = q` definitionally.
      show A (localSubspace coord V inst outPoint (withZeta ζ (q, w, h))) ⟨q, hmemq⟩ = B q
      rw [← hoz]; exact hacc'
    · -- outside-list at `x₁ = q`
      intro g hg
      have := hout g hg; rw [hquery] at this; exact this
  · -- backward: supported event ⟹ line event
    rintro ⟨hcons, hout⟩
    refine ⟨?_, ?_⟩
    · rw [HadLintest.linTestAcceptsAt, hquery, twoPlaneOracleOfSupported_apply]
      -- goal: `A (loc (z,y,h)) ⟨q, _⟩ = B q`
      rw [hoz]
      have hcons' : A (localSubspace coord V inst outPoint (withZeta ζ (q, w, h)))
          ⟨q, hmemq⟩ = B q := hcons
      exact hcons'
    · intro g hg
      rw [hquery]; exact hout g hg

/-! ## Step 3e: averaging over `t` -/

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- The two-plane line-test outside-list probability equals the average over `t` of the
per-`t` fiber probability (`eventProb_prod_eq_avg_left` after reindexing `LinTestSample`
as `(H×H) × F²`). -/
theorem linTestProb_eq_avg_t (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m) :
    HadLintest.linTestOutsideListAcceptProb B
        (twoPlaneOracleOfSupported coord V inst outPoint A ζ h)
        (heavyLinearCandidates B ((δ : ℝ) ^ 3)) =
      Probability.avg (fun t : HadLintest.HadPlaneParam F =>
        eventProb (lineEventAt coord V inst outPoint A B (δ := δ) ζ h t)) := by
  classical
  -- reindex `LinTestSample` as `(H×H) × F²`.
  let e : HadLintest.LinTestSample F m ≃
      ((HadLintest.HadAmbient F m × HadLintest.HadAmbient F m) × HadLintest.HadPlaneParam F) :=
    { toFun := fun R => ((R.z, R.y), R.t)
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := by rintro ⟨_, _, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  rw [HadLintest.linTestOutsideListAcceptProb]
  rw [eventProb_equiv e
      (fun R : HadLintest.LinTestSample F m =>
        HadLintest.linTestOutsideListAccepts B
          (twoPlaneOracleOfSupported coord V inst outPoint A ζ h)
          (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R)
      (fun p => lineEventAt coord V inst outPoint A B (δ := δ) ζ h p.2 p.1) ?_]
  · rw [eventProb_prod_eq_avg_left]
  · intro R
    rfl

omit [DecidableEq ι] [Fintype Out] in
/-- The per-`t` fiber probability is `p_sup` for nonzero `t`, and nonnegative for `t = 0`. -/
theorem lineFiberProb_ge (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m)
    (t : HadLintest.HadPlaneParam F) :
    (if t = 0 then (0 : ℝ) else eventProb (supEvent coord V inst outPoint A B (δ := δ) ζ h))
      ≤ eventProb (lineEventAt coord V inst outPoint A B (δ := δ) ζ h t) := by
  by_cases ht : t = 0
  · simp [ht]; exact eventProb_nonneg _
  · rw [ite_eq_right ht, lineFiberProb_eq_supEvent coord V inst outPoint A B ζ h t ht]

/-! ## Step 4: the conditioning factor and the per-`(ζ,h)` bound -/

omit [Fintype ι] [DecidableEq ι] [Fintype Constraint] [Fintype Out]
  [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)] in
/-- Sum of the per-`t` lower bound: zero at `t = 0`, the constant `c` elsewhere. -/
theorem sum_if_zero_eq (c : ℝ) :
    (∑ t : HadLintest.HadPlaneParam F, (if t = 0 then (0 : ℝ) else c)) =
      ((Fintype.card (HadLintest.HadPlaneParam F) : ℝ) - 1) * c := by
  classical
  have hpt : ∀ t : HadLintest.HadPlaneParam F,
      (if t = 0 then (0 : ℝ) else c) = c - (if t = 0 then c else 0) := by
    intro t; by_cases h : t = 0
    · simp [h]
    · simp [h]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] [Field F] [DecidableEq F] [Fintype Constraint] [Fintype Out]
  [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)] in
/-- `card (F²) = (card F)²`. -/
theorem card_planeParam : (Fintype.card (HadLintest.HadPlaneParam F) : ℝ) =
    (Fintype.card F : ℝ) ^ 2 := by
  have : Fintype.card (HadLintest.HadPlaneParam F) = Fintype.card F ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [this]; push_cast; ring

omit [DecidableEq ι] [Fintype Out] in
/-- **Per-`(ζ,h)` conditioning bound** (note §4): the supported event probability is at
most the line-test probability divided by the conditioning factor `1 - q⁻²`, in the
multiplied-out form `(1 - q⁻²) · p_sup ≤ p_line`. -/
theorem cond_mul_supEvent_le_lineProb (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m) :
    (1 - (Fintype.card F : ℝ)⁻¹ ^ 2) *
        eventProb (supEvent coord V inst outPoint A B (δ := δ) ζ h) ≤
      HadLintest.linTestOutsideListAcceptProb B
        (twoPlaneOracleOfSupported coord V inst outPoint A ζ h)
        (heavyLinearCandidates B ((δ : ℝ) ^ 3)) := by
  classical
  set ps := eventProb (supEvent coord V inst outPoint A B (δ := δ) ζ h) with hps
  rw [linTestProb_eq_avg_t]
  have hmono : Probability.avg (fun t : HadLintest.HadPlaneParam F => if t = 0 then (0 : ℝ) else ps)
      ≤ Probability.avg (fun t : HadLintest.HadPlaneParam F =>
        eventProb (lineEventAt coord V inst outPoint A B (δ := δ) ζ h t)) :=
    Probability.avg_le_avg' (fun t => lineFiberProb_ge coord V inst outPoint A B ζ h t)
  refine le_trans ?_ hmono
  -- compute the LHS average explicitly.
  have hcardpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hcardpos
  rw [Probability.avg, sum_if_zero_eq, card_planeParam]
  -- `((q²-1)·ps)/q² = (1 - q⁻²)·ps`.
  have hrw : (((Fintype.card F : ℝ) ^ 2 - 1) * ps) / (Fintype.card F : ℝ) ^ 2
      = (1 - (Fintype.card F : ℝ)⁻¹ ^ 2) * ps := by
    field_simp
  rw [hrw]

/-! ## Step 5: averaging over `(ζ, h = x₃)` -/

omit [DecidableEq F] [Fintype Out] in
/-- The full supported outside-list event probability is the average over `(ζ, h)` of the
per-`(ζ,h)` supported event probability `p_sup` (reindex `SupportedQFSample` as
`(x₁,x₂) × (ζ, x₃)`). -/
theorem supported_outsideList_eq_avg (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedCons coord V inst outPoint A B R ∧
          outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R)
      = Probability.avg (fun ζh : Zeta ι F Constraint × HadLintest.HadAmbient F m =>
          eventProb (supEvent coord V inst outPoint A B (δ := δ) ζh.1 ζh.2)) := by
  classical
  -- reindex `SupportedQFSample` as `(x₁,x₂) × (ζ, x₃)`.
  let e : SupportedQFSample ι F Constraint m ≃
      ((HadLintest.HadAmbient F m × HadLintest.HadAmbient F m) ×
        (Zeta ι F Constraint × HadLintest.HadAmbient F m)) :=
    { toFun := fun R => ((R.x1, R.x2), ((R.beta, R.gamma, R.init), R.x3))
      invFun := fun p => ⟨p.2.1.1, p.2.1.2.1, p.2.1.2.2, p.1.1, p.1.2, p.2.2⟩
      left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _, _⟩, _⟩; rfl }
  rw [eventProb_equiv e
      (fun R : SupportedQFSample ι F Constraint m =>
        supportedCons coord V inst outPoint A B R ∧
          outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R)
      (fun p => supEvent coord V inst outPoint A B (δ := δ) p.2.1 p.2.2 p.1) ?_]
  · rw [eventProb_prod_eq_avg_left]
  · intro R; rfl

/-! ## Step 6: the unconditional `3δ` supported outside-list bound (note §4) -/

omit [DecidableEq ι] [Fintype Out] in
/-- **Per-`(ζ,h)` supported bound `≤ 3δ`** (note §4): from the proven two-plane folded
BLR theorem (`p_line ≤ 2δ`) and the conditioning factor `1/(1-q⁻²) ≤ 4/3` (valid for
`|F| ≥ 2`), each `p_sup ζ h ≤ 8δ/3 ≤ 3δ`. -/
theorem supEvent_le_three_delta (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (hf : HadLintest.HomogeneousWord B) (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir : (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (hq : 2 ≤ (Fintype.card F : ℝ))
    (ζ : Zeta ι F Constraint) (h : HadLintest.HadAmbient F m) :
    eventProb (supEvent coord V inst outPoint A B (δ := δ) ζ h) ≤ 3 * δ := by
  classical
  -- the proven two-plane folded BLR/Had-lintest bound, applied to our two-plane oracle.
  have hline : HadLintest.linTestOutsideListAcceptProb B
      (twoPlaneOracleOfSupported coord V inst outPoint A ζ h)
      (heavyLinearCandidates B ((δ : ℝ) ^ 3)) ≤ 2 * δ := by
    have := HadLintest.linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
      (F := F) (m := m) B hf hm hδ_pos hδ_le_one hfield_power hDir
      (twoPlaneOracleOfSupported coord V inst outPoint A ζ h)
    -- align `δ^(3:ℕ)` with `δ^3`.
    simpa using this
  have hcond := cond_mul_supEvent_le_lineProb coord V inst outPoint A B (δ := δ) ζ h
  set ps := eventProb (supEvent coord V inst outPoint A B (δ := δ) ζ h) with hps
  set q := (Fintype.card F : ℝ) with hq'
  -- `(1 - q⁻²) ≥ 3/4` since `q ≥ 2 ⟹ q⁻² ≤ 1/4`.
  have hqpos : (0 : ℝ) < q := by rw [hq']; exact_mod_cast Fintype.card_pos
  have hfactor : (3 : ℝ) / 4 ≤ 1 - q⁻¹ ^ 2 := by
    have hqinv : q⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hqpos (by norm_num)]
      simpa using hq
    have hqinv_nonneg : 0 ≤ q⁻¹ := le_of_lt (inv_pos.mpr hqpos)
    nlinarith [hqinv, hqinv_nonneg]
  have hps_nonneg : 0 ≤ ps := eventProb_nonneg _
  -- `(3/4)·ps ≤ (1-q⁻²)·ps ≤ p_line ≤ 2δ`, so `ps ≤ 8δ/3 ≤ 3δ`.
  have h34 : (3 : ℝ) / 4 * ps ≤ 2 * δ := by
    have hstep : (3 : ℝ) / 4 * ps ≤ (1 - q⁻¹ ^ 2) * ps :=
      mul_le_mul_of_nonneg_right hfactor hps_nonneg
    exact le_trans hstep (le_trans hcond hline)
  nlinarith [h34, hδ_pos.le]

omit [Fintype Out] in
/--
**Unconditional supported Had-lintest outside-list bound (`≤ 3δ`)** (note §4 Corollary).

From the **proven** two-plane folded BLR/Had-lintest theorem, the supported-sampler
consistency event accepts outside the heavy list with probability at most `3δ`, with no
abstract MR-extraction interface.  The conditioning factor `1/(1-|F|⁻²) ≤ 4/3` (note §4)
turns the two-plane `2δ` into `8δ/3 ≤ 3δ`. -/
theorem supported_outsideList_le_three_delta (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (hf : HadLintest.HomogeneousWord B) (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir : (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (hq : 2 ≤ (Fintype.card F : ℝ)) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedCons coord V inst outPoint A B R ∧
          outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R)
      ≤ 3 * δ := by
  classical
  rw [supported_outsideList_eq_avg]
  have hpt : ∀ ζh : Zeta ι F Constraint × HadLintest.HadAmbient F m,
      eventProb (supEvent coord V inst outPoint A B (δ := δ) ζh.1 ζh.2) ≤ 3 * δ :=
    fun ζh => supEvent_le_three_delta coord V inst outPoint A B hf hm hδ_pos hδ_le_one
      hfield_power hDir hq ζh.1 ζh.2
  refine le_trans (Probability.avg_le_avg' (g := fun _ => 3 * δ) hpt) ?_
  -- average of the constant `3δ` is `3δ`.
  rw [Probability.avg]
  by_cases hcard : Fintype.card (Zeta ι F Constraint × HadLintest.HadAmbient F m) = 0
  · simp [hcard]; positivity
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Zeta ι F Constraint × HadLintest.HadAmbient F m) : ℝ) ≠ 0 := by
      exact_mod_cast hcard
    rw [mul_comm, mul_div_assoc, div_self hc, mul_one]

/-! ## Step 6: the unconditional `3δ` `ListDecoderCertificate` -/

variable [Fintype Fˣ]

omit [Fintype Out] in
/--
**Unconditional supported-sampler `ListDecoderCertificate` with `listError := 3δ`** (note
§6).  Mirrors `SupportedHadLintest.supportedListDecoderCertificate` but with the
unconditional two-plane bound `supported_outsideList_le_three_delta` in place of the
abstract `SupportedMRExtraction` interface, and `listError := 3δ`, `listSizeBudget :=
2/δ⁶`.

Hypotheses are exactly the two-plane folded BLR ones plus `|F| ≥ 2`; no MR interface. -/
def supportedListDecoderCertificate_threeDelta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (hf : HadLintest.HomogeneousWord B) (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir : (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (hq : 2 ≤ (Fintype.card F : ℝ)) :
    @Codes.ExternalIngredients.ListDecoderCertificate
      (SupportedQFSample ι F Constraint m)
      {g : HadLintest.HadAmbient F m →ₗ[F] F // g ∈ heavyLinearCandidates B ((δ : ℝ) ^ 3)}
      F _ (Finset.Subtype.fintype _) where
  accepts := supportedCons coord V inst outPoint A B
  observed := supportedObserved B
  candidateValue := fun g => supportedCandidateValue g.1
  listError := 3 * δ
  listSizeBudget := 2 / (δ : ℝ) ^ 6
  outsideListBound := by
    refine le_trans (eventProb_mono ?_)
      (supported_outsideList_le_three_delta coord V inst outPoint A B hf hm hδ_pos hδ_le_one
        hfield_power hDir hq)
    intro R hR
    exact ⟨hR.1,
      ConcreteSupportedSampler.missesAll_imp_outsideLinearList B ((δ : ℝ) ^ 3) R hR.2⟩
  card_bound := by
    -- `card = heavyList.card ≤ 2/δ³ ≤ 2/δ⁶` (Plotkin folded-concrete + `δ ≤ 1`).
    have hcard3 : ((heavyLinearCandidates B ((δ : ℝ) ^ (3 : ℕ))).card : ℝ) ≤ 2 / δ ^ (3 : ℕ) :=
      HadLintest.heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete_fieldPowerBudget
        (F := F) (m := m) B hδ_pos hδ_le_one hfield_power
    rw [Fintype.card_eq_nat_card, Nat.card_eq_finsetCard]
    refine le_trans hcard3 ?_
    -- `2/δ³ ≤ 2/δ⁶` since `δ⁶ ≤ δ³` for `0 < δ ≤ 1`.
    have hpow : δ ^ (6 : ℕ) ≤ δ ^ (3 : ℕ) :=
      pow_le_pow_of_le_one hδ_pos.le hδ_le_one (by norm_num)
    have h6pos : 0 < δ ^ (6 : ℕ) := by positivity
    have hmono : 2 / δ ^ (3 : ℕ) ≤ 2 / δ ^ (6 : ℕ) := by
      apply div_le_div_of_nonneg_left (by norm_num) h6pos hpow
    exact hmono

end

end SupportedHadLintestFromTwoPlane
end UniqueGames.ConstantRegime
