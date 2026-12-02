import UniqueGames.ConstantRegime.DHKBridge.Sampler.Concrete
import PCP.DHK.Hadamard.QFSoundness
import PCP.DHK.Hadamard.GoodCandidates
import PCP.DHK.SubspaceAgreement.LinearFunctional
import PCP.LinearAlgebra.LinearFunctionalAgreement
import PCP.Composition.Soundness
import PCP.Composition.PaperSoundness

/-!
# Supported-subspace sampler component bounds (note §I.7–I.9, §I.5/§I.8)

This file proves, for the **concrete supported-subspace sampler** of
`UniqueGames/ConstantRegime/DHKBridge/Sampler/Concrete.lean`, the four per-candidate component bounds
that the generic budget assembly `UniqueGames.ConstantRegime.SupportedBadEvent.badEvent_le_three_delta` consumes:

* `supportedLocalBad_prob_le_inv_card`  — the good-candidate local-bad bound `≤ 1/q`  (§I.9, `hLocal`),
* `supportedGoodCollision_prob_le_two_div_card` — the collision bound `≤ 2/q`  (§I.8, `hAgree`),
* `supportedBadCandidate_prob_le_three_div_card` — the bad-candidate bound `≤ 3/q`  (§I.7, `hBad`),
* `supportedHeavyList_card_le` — the Plotkin candidate-list size `≤ 2/τ²`  (§I.5).

The key reduction is the **fiber-lift** of the proven fixed-`T` local-consistency estimate
`UniqueGames.ConstantRegime.SamplerGeometry.supportedLocalConsistency` over the preliminary randomness
`ζ = (β, γ, init)`: for fixed `ζ` the forced span `T_ζ = forcedSpan R` is constant, the fiber event
over `(x₁,x₂,x₃)` is exactly `localBadEvent T_ζ (dfam A g)` (via
`supportedLocalBad_iff_localBadEvent`), and the fiber bound lifts through
`Probability.eventProb_prod_le_of_right_fiber_bound`.

The two QF-algebraic facts are *sampler-independent*; they are restated here as thin **bare-`g`**
corollaries (`mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard` and
`initialVerifier_zero_eventProb_le_two_div_card`) taking a bare global functional `g : H →ₗ[F] F`
directly, proved through the bare-`g` Hadamard-evaluation identity `eval_eq_hadamard_vector_bare`.

No `axiom`.
-/

namespace UniqueGames.ConstantRegime
namespace ConcreteSupportedSampler

open scoped Classical BigOperators
open Codes Probability

noncomputable section

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}

/-! ## Bare-`g` Hadamard evaluation identity and QF corollaries

`PCP/DHK/Hadamard/QFSoundness.lean` proves the QF soundness facts over a
`FoldedConcreteQuadraticCandidate` `i`, evaluating its `i.1`.  Here we restate them for a bare
global functional `g : H →ₗ[F] F`.  The only ingredient is the Hadamard-evaluation identity
`g (coord α) = hadamard (fun q => g (coord (basisVector q))) α`, which is
`PCP.DHK.Hadamard.linearMap_apply_eq_hadamard_basis` applied to `g.comp coord.toLinearMap`. -/

/-- The bare-`g` coordinate readout `gvec q = g (coord (basisVector q))`. -/
def gvec (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) : Hadamard.QuadraticIndex ι → F :=
  fun q => g (coord (Hadamard.basisVector (K := F) q))

omit [Fintype F] [DecidableEq F] [Fintype Constraint] [Fintype Out] in
/-- Bare-`g` evaluation identity: `g (coord α)` is the Hadamard evaluation of `g`'s coordinate
readout, the bare analogue of `Hadamard.foldedConcreteCandidate_eval_eq_hadamard_vector`. -/
theorem eval_eq_hadamard_vector_bare
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) (α : Hadamard.QuadraticIndex ι → F) :
    g (coord α) = Hadamard.hadamard (gvec coord g) α := by
  let L : (Hadamard.QuadraticIndex ι → F) →ₗ[F] F := g.comp coord.toLinearMap
  change
    g (coord α) =
      Hadamard.hadamard
        (fun i : Hadamard.QuadraticIndex ι =>
          g (coord (Hadamard.basisVector (K := F) i))) α
  exact PCP.DHK.Hadamard.linearMap_apply_eq_hadamard_basis (F := F) (L := L) α

omit [Fintype Constraint] [Fintype Out] in
/-- **Bare-`g` multiplication-test corollary** (§I.7 non-QH branch).  If the coordinate readout of
`g` is not the quadratic-Hadamard encoding of its first-coordinate block, then the random `β,γ`
multiplication identity for `g` passes with probability at most `2/q`. -/
theorem mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (hneq : gvec coord g ≠
      Hadamard.quadraticHadamardVector (fun k => gvec coord g (Sum.inl k))) :
    eventProb
        (fun p : (ι → F) × (ι → F) =>
          g (coord (Hadamard.linearQuery p.1)) * g (coord (Hadamard.linearQuery p.2)) -
              g (coord (Hadamard.productQuery p.1 p.2)) = 0)
      ≤ 2 / (Fintype.card F : ℝ) := by
  have hsound :=
    Hadamard.linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard
      (K := F) (w := gvec coord g) hneq
  have hevent :
      (fun p : (ι → F) × (ι → F) =>
          g (coord (Hadamard.linearQuery p.1)) * g (coord (Hadamard.linearQuery p.2)) -
              g (coord (Hadamard.productQuery p.1 p.2)) = 0) =
        (fun p : (ι → F) × (ι → F) =>
          Hadamard.hadamard (gvec coord g) (Hadamard.linearQuery p.1) *
              Hadamard.hadamard (gvec coord g) (Hadamard.linearQuery p.2) -
                Hadamard.hadamard (gvec coord g) (Hadamard.productQuery p.1 p.2) = 0) := by
    funext p
    rw [eval_eq_hadamard_vector_bare, eval_eq_hadamard_vector_bare, eval_eq_hadamard_vector_bare]
  rw [hevent]
  exact hsound

omit [DecidableEq F] [Fintype Out] in
/-- **Bare-`g` initial-verifier corollary** (§I.7 invalid-QH branch).  If the coordinate readout of
`g` is the quadratic-Hadamard encoding of an *invalid* initial proof vector, then the random `init`
check for `g` passes with probability at most `2/q`. -/
theorem initialVerifier_zero_eventProb_le_two_div_card
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    {inst : Instance} {π : Proof}
    (hinvalid : ¬ V.validProof inst π)
    (hvec : gvec coord g = Hadamard.quadraticHadamardVector (V.proofVector π)) :
    eventProb
        (fun ρ : Constraint → F =>
          (V.poly inst ρ).constant + g (coord (V.poly inst ρ).qhQuery) = 0)
      ≤ 2 / (Fintype.card F : ℝ) := by
  have hsound := V.soundness_qhQuery hinvalid
  have hevent :
      (fun ρ : Constraint → F =>
          (V.poly inst ρ).constant + g (coord (V.poly inst ρ).qhQuery) = 0) =
        (fun ρ : Constraint → F =>
          (V.poly inst ρ).constant +
              Hadamard.quadraticHadamard (V.proofVector π) (V.poly inst ρ).qhQuery = 0) := by
    funext ρ
    rw [eval_eq_hadamard_vector_bare, hvec]
    rfl
  rw [hevent]
  exact hsound

/-! ## Theorem 1 — the good-candidate local-bad bound `≤ 1/q` (note §I.9, `hLocal`)

The fiber-lift of the proven fixed-`T` estimate `supportedLocalConsistency` over `ζ = (β,γ,init)`. -/

variable (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
variable (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)

/-- Regroup a `SupportedQFSample` as `ζ × (x₁,x₂,x₃)` with `ζ = (β,γ,init)`.  This is the product
shape on which the fiber-lift `eventProb_prod_le_of_right_fiber_bound` runs. -/
@[simps]
def zetaSplitEquiv :
    SupportedQFSample ι F Constraint m ≃
      (((ι → F) × (ι → F) × (Constraint → F)) ×
        (PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m)) where
  toFun R := ((R.beta, R.gamma, R.init), (R.x1, R.x2, R.x3))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _, _, _⟩; rfl

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- `forcedSpan` depends only on `ζ = (β,γ,init)`, not on the sampled points `x₁,x₂,x₃`. -/
theorem forcedSpan_zetaSplitEquiv_symm_const
    (ζ : (ι → F) × (ι → F) × (Constraint → F))
    (x x' : PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m) :
    forcedSpan coord V inst outPoint ((zetaSplitEquiv (ι := ι) (F := F)
        (Constraint := Constraint) (m := m)).symm (ζ, x))
      = forcedSpan coord V inst outPoint ((zetaSplitEquiv (ι := ι) (F := F)
        (Constraint := Constraint) (m := m)).symm (ζ, x')) := by
  rfl

omit [Fintype Out] in
/--
**Theorem 1 (§I.9, `hLocal`).**  For the concrete supported sampler the good-candidate local-bad
event has probability at most `1/|F|`.

Proof: transport across `zetaSplitEquiv`, lift over `ζ` with
`eventProb_prod_le_of_right_fiber_bound`; for each fixed `ζ` the forced span `T_ζ` is constant
(`forcedSpan_zetaSplitEquiv_symm_const`), the fiber event over `(x₁,x₂,x₃)` is exactly
`localBadEvent T_ζ (dfam A g)` (`supportedLocalBad_iff_localBadEvent`), and the fiber bound is the
proven `supportedLocalConsistency T_ζ (dfam A g)`. -/
theorem supportedLocalBad_prob_le_inv_card
    (A : SupportedSubspaceOracle F m) (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) :
    eventProb (supportedLocalBad coord V inst outPoint A g)
      ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  -- Transport to the product shape `ζ × triple`.
  rw [eventProb_equiv (zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m))
        (supportedLocalBad coord V inst outPoint A g)
        (fun p => supportedLocalBad coord V inst outPoint A g
          ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm p))
        (fun R => by simp only [Equiv.symm_apply_apply])]
  -- Fiber-lift over `ζ`.
  have : Nonempty ((ι → F) × (ι → F) × (Constraint → F)) := ⟨(fun _ => 0, fun _ => 0, fun _ => 0)⟩
  apply eventProb_prod_le_of_right_fiber_bound
  intro ζ
  -- Fix `ζ`; the fiber event is `localBadEvent T_ζ (dfam A g)`, bounded by `1/q`.
  have hbridge :
      (fun x : PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m =>
          supportedLocalBad coord V inst outPoint A g
            ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm (ζ, x)))
        = (fun x => UniqueGames.ConstantRegime.SamplerGeometry.localBadEvent
            (forcedSpan coord V inst outPoint
              ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm
                (ζ, (x.1, x.2.1, x.2.2)))) (dfam A g) x) := by
    funext x
    apply propext
    have h := supportedLocalBad_iff_localBadEvent coord V inst outPoint A g
      ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm (ζ, x))
    change supportedLocalBad coord V inst outPoint A g
        ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm (ζ, x))
      ↔ UniqueGames.ConstantRegime.SamplerGeometry.localBadEvent
        (forcedSpan coord V inst outPoint
          ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm
            (ζ, x))) (dfam A g) (x.1, x.2.1, x.2.2)
    simpa [zetaSplitEquiv] using h
  rw [hbridge]
  -- The forced span is constant in `x`; rewrite each occurrence to `T_ζ` from a fixed witness.
  set T := forcedSpan coord V inst outPoint
    ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm
      (ζ, (0, 0, 0))) with hT
  have hconst :
      (fun x : PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m =>
          UniqueGames.ConstantRegime.SamplerGeometry.localBadEvent
            (forcedSpan coord V inst outPoint
              ((zetaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m)).symm
                (ζ, (x.1, x.2.1, x.2.2)))) (dfam A g) x)
        = (fun x => UniqueGames.ConstantRegime.SamplerGeometry.localBadEvent T (dfam A g) x) := by
    funext x
    rw [hT, forcedSpan_zetaSplitEquiv_symm_const coord V inst outPoint ζ
      (x.1, x.2.1, x.2.2) (0, 0, 0)]
  rw [hconst]
  exact UniqueGames.ConstantRegime.SamplerGeometry.supportedLocalConsistency T (dfam A g)

/-! ## Theorem 2 — the good-candidate collision bound `≤ 2/q` (note §I.8, `hAgree`) -/

/-- Regroup a `SupportedQFSample` as `(β,γ,init,x₂,x₃) × x₁`, isolating the hidden point `x₁` in the
right factor so that the agreement event `g x₁ = h x₁` marginalizes to a uniform `x₁`. -/
@[simps]
def x1SplitEquiv :
    SupportedQFSample ι F Constraint m ≃
      (((ι → F) × (ι → F) × (Constraint → F) ×
          PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m) ×
        PCP.DHK.HadLintest.HadAmbient F m) where
  toFun R := ((R.beta, R.gamma, R.init, R.x2, R.x3), R.x1)
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.2, p.1.2.2.2.1, p.1.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _, _, _⟩, _⟩; rfl

omit [Fintype Out] in
/--
**Theorem 2 (§I.8, `hAgree`).**  For distinct candidates `g ≠ h` the collision event
`g x₁ = h x₁` has probability at most `2/|F|`.

`supportedCandidateValue g R = g R.x1`, so after isolating `x₁` (`x1SplitEquiv`) and lifting over
the remaining randomness, the fiber event is `g x₁ = h x₁` over a uniform `x₁`, which by the
nonzero-functional kernel density `linearMap_agreement_eventProb_le` is `≤ 1/|F| ≤ 2/|F|`. -/
theorem supportedGoodCollision_prob_le_two_div_card
    (g h : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) (hne : g ≠ h) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedCandidateValue g R = supportedCandidateValue h R)
      ≤ 2 / (Fintype.card F : ℝ) := by
  classical
  have hq0 : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eventProb_equiv (x1SplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m))
        (fun R : SupportedQFSample ι F Constraint m =>
          supportedCandidateValue g R = supportedCandidateValue h R)
        (fun p => g p.2 = h p.2)
        (fun R => by simp [supportedCandidateValue])]
  have : Nonempty ((ι → F) × (ι → F) × (Constraint → F) ×
      PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m) :=
    ⟨(fun _ => 0, fun _ => 0, fun _ => 0, 0, 0)⟩
  apply eventProb_prod_le_of_right_fiber_bound
  intro _a
  have hagree := PCP.HadLintest.linearMap_agreement_eventProb_le
    (K := F) (V := PCP.DHK.HadLintest.HadAmbient F m) (g := g) (h := h) hne
  have h2 : (1 : ℝ) / (Fintype.card F : ℝ) ≤ 2 / (Fintype.card F : ℝ) := by
    gcongr
    norm_num
  exact le_trans hagree h2

/-! ## Theorem 3 — the bad-candidate bound `≤ 3/q` (note §I.7, `hBad`)

The bad-candidate branch is the most involved component.  We factor it into:

* the *core implication* `supportedFullAccept_match_imp_test_or_localBad_*`: if a sample fully
  accepts and matches `g` at the hidden point, then either the corresponding algebraic test passes
  for `g`, or the good-candidate local-bad event for `g` occurs;
* the *marginalization* of the `g`-mul-test event to `(β,γ)` (`mulTest`) and the `g`-init event to
  `init` (`initTest`), each `≤ 2/q` by the bare-`g` QF corollaries;
* the two branch lemmas `supportedBadCandidate_nonQH_branch` / `supportedBadCandidate_QH_branch`,
  each bounding the bad event by `3/q` via `eventProb_mono` into the union (test ∨ localBad). -/

/-- The `g`-multiplication-test event over the supported sample (the algebraic check for `g`). -/
def gMulTest (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) (R : SupportedQFSample ι F Constraint m) : Prop :=
  g (mulLeftPoint coord R) * g (mulRightPoint coord R) = g (mulProdPoint coord R)

/-- The `g`-initial-verifier event over the supported sample (the algebraic check for `g`). -/
def gInitTest (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) (R : SupportedQFSample ι F Constraint m) : Prop :=
  g (initPoint coord V inst R) + (V.poly inst R.init).constant = 0

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- If the oracle answer on the sampled subspace equals `g` restricted there, then the local
evaluation at any forced query point equals `g` at that point. -/
theorem localEval_eq_g_of_oracle_eq
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance) (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)
    (A : SupportedSubspaceOracle F m) (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (R : SupportedQFSample ι F Constraint m)
    (hAg : A (localSubspace coord V inst outPoint R)
      = g.domRestrict (localSubspace coord V inst outPoint R))
    (x : PCP.DHK.HadLintest.HadAmbient F m) (hx : x ∈ localSubspace coord V inst outPoint R) :
    localEval coord V inst outPoint A R x hx = g x := by
  rw [localEval, hAg, LinearMap.domRestrict_apply]

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- **Core implication, mul-test form.**  If a sample fully accepts and matches `g` at the hidden
point, then either the `g`-mul-test passes or the good-candidate local-bad event for `g` occurs. -/
theorem fullAccept_match_imp_gMulTest_or_localBad
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance) (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)
    (A : SupportedSubspaceOracle F m) (B : PCP.DHK.HadLintest.HadAmbient F m → F)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) (R : SupportedQFSample ι F Constraint m)
    (hAcc : supportedFullAccept coord V inst outPoint A B R)
    (hmatch : supportedObserved B R = supportedCandidateValue g R) :
    gMulTest coord g R ∨ supportedLocalBad coord V inst outPoint A g R := by
  obtain ⟨hcons, _hinit, hmul⟩ := hAcc
  by_cases hAg : A (localSubspace coord V inst outPoint R)
      = g.domRestrict (localSubspace coord V inst outPoint R)
  · -- oracle = g|_S: the mul-test passes for g.
    left
    have h1 := localEval_eq_g_of_oracle_eq coord V inst outPoint A g R hAg
      (mulLeftPoint coord R) (mulLeft_mem_localSubspace coord V inst outPoint R)
    have h2 := localEval_eq_g_of_oracle_eq coord V inst outPoint A g R hAg
      (mulRightPoint coord R) (mulRight_mem_localSubspace coord V inst outPoint R)
    have h3 := localEval_eq_g_of_oracle_eq coord V inst outPoint A g R hAg
      (mulProdPoint coord R) (mulProd_mem_localSubspace coord V inst outPoint R)
    rw [gMulTest, ← h1, ← h2, ← h3]
    exact hmul
  · -- oracle ≠ g|_S: local-bad holds, using consistency at x₁.
    right
    refine ⟨hAg, ?_⟩
    have hgx : B R.x1 = g R.x1 := by
      simpa [supportedObserved, supportedCandidateValue] using hmatch
    -- consistency: localEval x₁ = B x₁ = g x₁
    have := hcons
    rw [localEval] at this
    rw [this, hgx]

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- **Core implication, init-test form.**  If a sample fully accepts and matches `g` at the hidden
point, then either the `g`-init-test passes or the good-candidate local-bad event for `g` occurs. -/
theorem fullAccept_match_imp_gInitTest_or_localBad
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance) (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)
    (A : SupportedSubspaceOracle F m) (B : PCP.DHK.HadLintest.HadAmbient F m → F)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) (R : SupportedQFSample ι F Constraint m)
    (hAcc : supportedFullAccept coord V inst outPoint A B R)
    (hmatch : supportedObserved B R = supportedCandidateValue g R) :
    gInitTest coord V inst g R ∨ supportedLocalBad coord V inst outPoint A g R := by
  obtain ⟨hcons, hinit, _hmul⟩ := hAcc
  by_cases hAg : A (localSubspace coord V inst outPoint R)
      = g.domRestrict (localSubspace coord V inst outPoint R)
  · left
    have h1 := localEval_eq_g_of_oracle_eq coord V inst outPoint A g R hAg
      (initPoint coord V inst R) (initPoint_mem_localSubspace coord V inst outPoint R)
    rw [gInitTest, ← h1]
    -- hinit : localEval ... initPoint + const = 0
    linear_combination hinit
  · right
    refine ⟨hAg, ?_⟩
    have hgx : B R.x1 = g R.x1 := by
      simpa [supportedObserved, supportedCandidateValue] using hmatch
    have := hcons
    rw [localEval] at this
    rw [this, hgx]

/-! ### Marginalization of the algebraic-test events -/

/-- Regroup a `SupportedQFSample` as `(β,γ) × (init,x₁,x₂,x₃)`. -/
@[simps]
def betaGammaSplitEquiv :
    SupportedQFSample ι F Constraint m ≃
      (((ι → F) × (ι → F)) ×
        ((Constraint → F) × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m ×
          PCP.DHK.HadLintest.HadAmbient F m)) where
  toFun R := ((R.beta, R.gamma), (R.init, R.x1, R.x2, R.x3))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _, _, _, _⟩; rfl

/-- Regroup a `SupportedQFSample` as `init × (β,γ,x₁,x₂,x₃)`. -/
@[simps]
def initSplitEquiv :
    SupportedQFSample ι F Constraint m ≃
      ((Constraint → F) ×
        ((ι → F) × (ι → F) × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m ×
          PCP.DHK.HadLintest.HadAmbient F m)) where
  toFun R := (R.init, (R.beta, R.gamma, R.x1, R.x2, R.x3))
  invFun p := ⟨p.2.1, p.2.2.1, p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl

/-- Probability of an event depending only on the first product coordinate equals the probability of
that event on the first coordinate alone. -/
theorem eventProb_fst {A C : Type*} [Fintype A] [Fintype C] [Nonempty C]
    (P : A → Prop) :
    eventProb (fun p : A × C => P p.1) = eventProb P := by
  classical
  rw [eventProb_prod_eq_avg_left (fun p : A × C => P p.1)]
  unfold Probability.avg
  have hcard : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

omit [Fintype Out] in
/-- The `g`-mul-test event marginalizes to the `(β,γ)`-event of the bare-`g` mul-test corollary, so
it has probability at most `2/q` in the non-QH case. -/
theorem gMulTest_prob_le_two_div_card
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (hneq : gvec coord g ≠
      Hadamard.quadraticHadamardVector (fun k => gvec coord g (Sum.inl k))) :
    eventProb (fun R : SupportedQFSample ι F Constraint m => gMulTest coord g R)
      ≤ 2 / (Fintype.card F : ℝ) := by
  classical
  -- transport to `(β,γ) × rest`, the event depends only on `(β,γ)`.
  rw [eventProb_equiv (betaGammaSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m))
        (fun R : SupportedQFSample ι F Constraint m => gMulTest coord g R)
        (fun p : ((ι → F) × (ι → F)) × _ =>
          g (coord (Hadamard.linearQuery p.1.1)) * g (coord (Hadamard.linearQuery p.1.2)) -
            g (coord (Hadamard.productQuery p.1.1 p.1.2)) = 0)
        (fun R => by
          simp only [gMulTest, mulLeftPoint, mulRightPoint, mulProdPoint,
            betaGammaSplitEquiv_apply, sub_eq_zero])]
  have : Nonempty ((Constraint → F) × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m ×
      PCP.DHK.HadLintest.HadAmbient F m) := ⟨(fun _ => 0, 0, 0, 0)⟩
  rw [eventProb_fst (P := fun q : (ι → F) × (ι → F) =>
    g (coord (Hadamard.linearQuery q.1)) * g (coord (Hadamard.linearQuery q.2)) -
      g (coord (Hadamard.productQuery q.1 q.2)) = 0)]
  exact mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard coord g hneq

omit [DecidableEq F] [Fintype Out] in
/-- The `g`-init-test event marginalizes to the `init`-event of the bare-`g` init corollary, so it
has probability at most `2/q` in the invalid-QH case. -/
theorem gInitTest_prob_le_two_div_card
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    {inst : Instance} {π : Proof}
    (hinvalid : ¬ V.validProof inst π)
    (hvec : gvec coord g = Hadamard.quadraticHadamardVector (V.proofVector π)) :
    eventProb (fun R : SupportedQFSample ι F Constraint m => gInitTest coord V inst g R)
      ≤ 2 / (Fintype.card F : ℝ) := by
  classical
  rw [eventProb_equiv (initSplitEquiv (ι := ι) (F := F) (Constraint := Constraint) (m := m))
        (fun R : SupportedQFSample ι F Constraint m => gInitTest coord V inst g R)
        (fun p : (Constraint → F) × _ =>
          (V.poly inst p.1).constant + g (coord (V.poly inst p.1).qhQuery) = 0)
        (fun R => by
          simp only [gInitTest, initPoint, initSplitEquiv_apply]
          rw [add_comm])]
  have : Nonempty ((ι → F) × (ι → F) × PCP.DHK.HadLintest.HadAmbient F m × PCP.DHK.HadLintest.HadAmbient F m ×
      PCP.DHK.HadLintest.HadAmbient F m) := ⟨(fun _ => 0, fun _ => 0, 0, 0, 0)⟩
  rw [eventProb_fst (P := fun ρ : Constraint → F =>
    (V.poly inst ρ).constant + g (coord (V.poly inst ρ).qhQuery) = 0)]
  exact initialVerifier_zero_eventProb_le_two_div_card coord g V hinvalid hvec

/-! ### Assembly of the two bad-candidate branches -/

omit [Fintype Out] in
/-- **Non-QH branch** (§I.7).  When the coordinate readout of `g` is not a quadratic-Hadamard vector,
the bad event is bounded by `2/q` (mul-test) `+ 1/q` (local-bad) `= 3/q`. -/
theorem supportedBadCandidate_nonQH_branch
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance) (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)
    (A : SupportedSubspaceOracle F m) (B : PCP.DHK.HadLintest.HadAmbient F m → F)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (hneq : gvec coord g ≠
      Hadamard.quadraticHadamardVector (fun k => gvec coord g (Sum.inl k))) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedFullAccept coord V inst outPoint A B R ∧
          supportedObserved B R = supportedCandidateValue g R)
      ≤ 3 / (Fintype.card F : ℝ) := by
  classical
  have hmono : eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedFullAccept coord V inst outPoint A B R ∧
          supportedObserved B R = supportedCandidateValue g R)
      ≤ eventProb (fun R : SupportedQFSample ι F Constraint m =>
          gMulTest coord g R ∨ supportedLocalBad coord V inst outPoint A g R) := by
    apply eventProb_mono
    rintro R ⟨hAcc, hmatch⟩
    exact fullAccept_match_imp_gMulTest_or_localBad coord V inst outPoint A B g R hAcc hmatch
  refine le_trans hmono (le_trans (eventProb_or_le _ _) ?_)
  have h1 := gMulTest_prob_le_two_div_card (Constraint := Constraint) coord g hneq
  have h2 := supportedLocalBad_prob_le_inv_card coord V inst outPoint A g
  have hsum : (2 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)
      = 3 / (Fintype.card F : ℝ) := by
    ring
  linarith [h1, h2, hsum]

omit [Fintype Out] in
/-- **Invalid-QH branch** (§I.7).  When the coordinate readout of `g` is the quadratic-Hadamard
encoding of an *invalid* proof vector, the bad event is bounded by `2/q` (init) `+ 1/q` (local-bad)
`= 3/q`. -/
theorem supportedBadCandidate_QH_branch
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance) (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)
    (A : SupportedSubspaceOracle F m) (B : PCP.DHK.HadLintest.HadAmbient F m → F)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F) {π : Proof}
    (hinvalid : ¬ V.validProof inst π)
    (hvec : gvec coord g = Hadamard.quadraticHadamardVector (V.proofVector π)) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedFullAccept coord V inst outPoint A B R ∧
          supportedObserved B R = supportedCandidateValue g R)
      ≤ 3 / (Fintype.card F : ℝ) := by
  classical
  have hmono : eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedFullAccept coord V inst outPoint A B R ∧
          supportedObserved B R = supportedCandidateValue g R)
      ≤ eventProb (fun R : SupportedQFSample ι F Constraint m =>
          gInitTest coord V inst g R ∨ supportedLocalBad coord V inst outPoint A g R) := by
    apply eventProb_mono
    rintro R ⟨hAcc, hmatch⟩
    exact fullAccept_match_imp_gInitTest_or_localBad coord V inst outPoint A B g R hAcc hmatch
  refine le_trans hmono (le_trans (eventProb_or_le _ _) ?_)
  have h1 := gInitTest_prob_le_two_div_card coord g V hinvalid hvec
  have h2 := supportedLocalBad_prob_le_inv_card coord V inst outPoint A g
  linarith [h1, h2, (by ring :
    (2 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) = 3 / (Fintype.card F : ℝ))]

omit [Fintype Out] in
/--
**Theorem 3 (§I.7, `hBad`).**  For a candidate `g` that is *not* good, the bad event
`FullAccept ∧ observed = candidateValue g` has probability at most `3/|F|`.

The negation of `supportedGoodCandidates g` is case-split on whether the coordinate readout `gvec g`
is a quadratic-Hadamard vector:

* **non-QH** (`hqh` false): `supportedBadCandidate_nonQH_branch` (mul-test `2/q` + local `1/q`);
* **QH** (`hqh` true): the linear block is realized by a proof vector via `hwitness`, hence
  `gvec g = QH (proofVector π)`; `¬ good` then forces `¬ validProof π`, and
  `supportedBadCandidate_QH_branch` applies (init `2/q` + local `1/q`).

The `hwitness` hypothesis (the linear block is in the image of `V.proofVector`) is the exact
interface needed to extract an invalid proof in the QH branch; it holds whenever `V.proofVector`
realizes coordinate vectors (the standard DHK setup where proofs *are* the vectors). -/
theorem supportedBadCandidate_prob_le_three_div_card
    (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] PCP.DHK.HadLintest.HadAmbient F m)
    (V : PCP.DHK.ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
    (inst : Instance) (outPoint : Out → PCP.DHK.HadLintest.HadAmbient F m)
    (A : SupportedSubspaceOracle F m) (B : PCP.DHK.HadLintest.HadAmbient F m → F)
    (g : PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)
    (hng : ¬ supportedGoodCandidates (ι := ι) (Constraint := Constraint) coord V inst g)
    (hwitness : ∃ π : Proof, V.proofVector π = (fun k => gvec coord g (Sum.inl k))) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedFullAccept coord V inst outPoint A B R ∧
          supportedObserved B R = supportedCandidateValue g R)
      ≤ 3 / (Fintype.card F : ℝ) := by
  classical
  by_cases hqh : gvec coord g
      = Hadamard.quadraticHadamardVector (fun k => gvec coord g (Sum.inl k))
  · -- QH branch: realize the linear block as a proof vector and extract invalidity.
    obtain ⟨π, hπ⟩ := hwitness
    have hvec : gvec coord g = Hadamard.quadraticHadamardVector (V.proofVector π) := by
      rw [hπ]; exact hqh
    have hinvalid : ¬ V.validProof inst π := by
      intro hvalid
      exact hng ⟨π, hvalid, by
        change gvec coord g = Hadamard.quadraticHadamardVector (V.proofVector π)
        exact hvec⟩
    exact supportedBadCandidate_QH_branch coord V inst outPoint A B g hinvalid hvec
  · -- non-QH branch.
    exact supportedBadCandidate_nonQH_branch coord V inst outPoint A B g hqh

/-! ## Theorem 4 — the Plotkin candidate-list size bound `≤ 2/τ²` (note §I.5) -/

omit [DecidableEq ι] [Fintype Constraint] [Fintype Out] in
/--
**Theorem 4 (§I.5).**  The heavy global linear list of the point prover `B` at threshold `τ` has
size at most `2/τ²`, whenever the field budget `1/|F| ≤ τ²/2` holds.

This is the repo Plotkin bound `heavyLinearCandidates_card_le_two_div_tau_sq_of_pairwise_agreement`
fed the linear-functional pairwise agreement `1/|F|` (`linearMap_agreement_eventProb_le`). -/
theorem supportedHeavyList_card_le
    [Nonempty (PCP.DHK.HadLintest.HadAmbient F m)]
    [Fintype (PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (PCP.DHK.HadLintest.HadAmbient F m →ₗ[F] F)]
    (B : PCP.DHK.HadLintest.HadAmbient F m → F) {τ : ℝ} (hτ : 0 < τ)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ τ ^ (2 : ℕ) / 2) :
    ((PCP.DHK.HadLintest.heavyLinearCandidates B τ).card : ℝ) ≤ 2 / τ ^ (2 : ℕ) := by
  refine PCP.DHK.HadLintest.heavyLinearCandidates_card_le_two_div_tau_sq_of_pairwise_agreement
    (K := F) (V := PCP.DHK.HadLintest.HadAmbient F m) B hτ hfield ?_
  intro g h hgh
  exact PCP.HadLintest.linearMap_agreement_eventProb_le
    (K := F) (V := PCP.DHK.HadLintest.HadAmbient F m) hgh

end

end ConcreteSupportedSampler
end UniqueGames.ConstantRegime
