import UniqueGames.ConstantRegime.DHKBridge.Sampler.LocalConsistencyDefs
import UniqueGames.ConstantRegime.DHKBridge.Sampler.LocalConsistency
import PCP.DHK.HadLintest.Linearity
import PCP.DHK.ExternalIngredients
import Codes.Hadamard.Basic

/-!
# Concrete supported-subspace DHK sampler (note §1–§6, §I.1–I.2)

This file builds the **concrete supported-subspace sampler** that replaces the false 2-D product
sampler `FoldedConcreteQFVerifierSample` (see `UniqueGames/ConstantRegime/docs/notes/concrete_sampler_geometry_proof.md`
and `UniqueGames/ConstantRegime/docs/notes/concrete_dhk_supported_sampler_for_ugc.md`).

A sample is `R = (β, γ, ρ, x₁, x₂, x₃)`.  The preliminary randomness `(β, γ, ρ)` determines the
forced QF query points

* `u₁ = coord (linearQuery β)`,
* `u₂ = coord (linearQuery γ)`,
* `u₃ = coord (productQuery β γ)`,
* `z  = coord (V.poly inst ρ).qhQuery`,

together with the forced output points `outPoint o` (`o : Out`).  The forced span is

`forcedSpan R = span {u₁, u₂, u₃, z} ∪ range outPoint`,

and the **local queried subspace** is

`localSubspace R = forcedSpan R ⊔ span {x₁, x₂, x₃}`.

The first prover is a `SupportedSubspaceOracle` `A : (S : Submodule F H) → S →ₗ[F] F`, whose answer
depends only on `S` (not on the hidden point `x₁`).  The point prover is `B : H → F`.

**Key construction fact (replacing `hQuerySupport`):** every forced query point and each `xⱼ` lies
in `localSubspace R`, proved by `Submodule.subset_span` lifted along `le_sup_left`/`le_sup_right`.
These are the eight membership lemmas below.

`localSubspace` is **definitionally** `suppSubspace (forcedSpan R) (R.x1, R.x2, R.x3)`, so the
proven `UniqueGames.ConstantRegime.SamplerGeometry.supportedLocalConsistency` applies downstream.
-/

namespace UniqueGames.ConstantRegime
namespace ConcreteSupportedSampler

open scoped Classical BigOperators
open PCP.DHK Codes
open UniqueGames.ConstantRegime.SamplerGeometry (suppSubspace)

noncomputable section

/-- The ambient Hadamard vector space `H = HadAmbient F m`. -/
local notation3 "𝓗" => HadLintest.HadAmbient

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}

/-- A sample of the concrete supported sampler: the multiplication-test randomness `β, γ`, the
initial-verifier randomness `init`, and three fresh ambient points `x₁, x₂, x₃`. -/
structure SupportedQFSample (ι F Constraint : Type*) (m : ℕ) where
  /-- left multiplication-test randomness -/
  beta  : ι → F
  /-- right multiplication-test randomness -/
  gamma : ι → F
  /-- initial-verifier randomness -/
  init  : Constraint → F
  /-- first fresh ambient point (the hidden consistency point) -/
  x1    : HadLintest.HadAmbient F m
  /-- second fresh ambient point -/
  x2    : HadLintest.HadAmbient F m
  /-- third fresh ambient point -/
  x3    : HadLintest.HadAmbient F m

/-- Equivalence of `SupportedQFSample` with the underlying product type, used to transport the
`Fintype` instance. -/
@[simps]
def supportedQFSampleEquiv :
    SupportedQFSample ι F Constraint m ≃
      ((ι → F) × (ι → F) × (Constraint → F) ×
        HadLintest.HadAmbient F m × HadLintest.HadAmbient F m × HadLintest.HadAmbient F m) where
  toFun R := (R.beta, R.gamma, R.init, R.x1, R.x2, R.x3)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl

instance instFintypeSupportedQFSample :
    Fintype (SupportedQFSample ι F Constraint m) :=
  Fintype.ofEquiv _ supportedQFSampleEquiv.symm

/-! ## Parameters of the sampler

`coord` is the coordinate equivalence used by the folded Hadamard files; `V` is the initial
verifier certificate; `inst` is the fixed instance; `outPoint` lists the forced output points. -/

variable (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
variable (V : ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → HadLintest.HadAmbient F m)

/-! ## Forced query points -/

/-- Forced multiplication-test point `u₁ = coord (linearQuery β)`. -/
def mulLeftPoint (R : SupportedQFSample ι F Constraint m) : HadLintest.HadAmbient F m :=
  coord (Hadamard.linearQuery R.beta)

/-- Forced multiplication-test point `u₂ = coord (linearQuery γ)`. -/
def mulRightPoint (R : SupportedQFSample ι F Constraint m) : HadLintest.HadAmbient F m :=
  coord (Hadamard.linearQuery R.gamma)

/-- Forced multiplication-test point `u₃ = coord (productQuery β γ)`. -/
def mulProdPoint (R : SupportedQFSample ι F Constraint m) : HadLintest.HadAmbient F m :=
  coord (Hadamard.productQuery R.beta R.gamma)

/-- Forced initial-verifier point `z = coord (V.poly inst ρ).qhQuery`. -/
def initPoint (R : SupportedQFSample ι F Constraint m) : HadLintest.HadAmbient F m :=
  coord (V.poly inst R.init).qhQuery

/-- The forced span `T_R = span {u₁, u₂, u₃, z} ∪ range outPoint`.  The insert-chain form (rather
than `{..} ∪ range`) makes each forced point a `Submodule.subset_span (by simp)` witness. -/
def forcedSpan (R : SupportedQFSample ι F Constraint m) : Submodule F (HadLintest.HadAmbient F m) :=
  Submodule.span F
    (insert (mulLeftPoint coord R)
      (insert (mulRightPoint coord R)
        (insert (mulProdPoint coord R)
          (insert (initPoint coord V inst R) (Set.range outPoint)))))

/-- The local queried subspace `S_R = T_R ⊔ span {x₁, x₂, x₃}`.

By construction this is **definitionally** `suppSubspace (forcedSpan R) (R.x1, R.x2, R.x3)`, so
`UniqueGames.ConstantRegime.SamplerGeometry.supportedLocalConsistency` applies downstream. -/
def localSubspace (R : SupportedQFSample ι F Constraint m) :
    Submodule F (HadLintest.HadAmbient F m) :=
  suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3)

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem localSubspace_eq (R : SupportedQFSample ι F Constraint m) :
    localSubspace coord V inst outPoint R =
      forcedSpan coord V inst outPoint R ⊔ Submodule.span F {R.x1, R.x2, R.x3} := rfl

/-! ## Oracle types and local evaluation -/

/-- The first-prover oracle: it answers a linear functional on the queried subspace, depending only
on the subspace `S` (this is the interface condition that defeats the hidden point). -/
abbrev SupportedSubspaceOracle (F : Type*) (m : ℕ) [Field F] :=
  (S : Submodule F (HadLintest.HadAmbient F m)) → (S →ₗ[F] F)

/-- Evaluate the local oracle on a member `x ∈ localSubspace R`. -/
def localEval (A : SupportedSubspaceOracle F m) (R : SupportedQFSample ι F Constraint m)
    (x : HadLintest.HadAmbient F m) (hx : x ∈ localSubspace coord V inst outPoint R) : F :=
  A (localSubspace coord V inst outPoint R) ⟨x, hx⟩

/-! ## Membership/support lemmas (the `hQuerySupport` discharge, note §5/§I.2) -/

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- `forcedSpan R ≤ localSubspace R`: the forced span is the left summand. -/
theorem forcedSpan_le_localSubspace (R : SupportedQFSample ι F Constraint m) :
    forcedSpan coord V inst outPoint R ≤ localSubspace coord V inst outPoint R :=
  le_sup_left

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- The right summand `span {x₁, x₂, x₃} ≤ localSubspace R`. -/
theorem span_x_le_localSubspace (R : SupportedQFSample ι F Constraint m) :
    Submodule.span F {R.x1, R.x2, R.x3} ≤ localSubspace coord V inst outPoint R :=
  le_sup_right

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem mulLeft_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    mulLeftPoint coord R ∈ localSubspace coord V inst outPoint R :=
  forcedSpan_le_localSubspace coord V inst outPoint R
    (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem mulRight_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    mulRightPoint coord R ∈ localSubspace coord V inst outPoint R :=
  forcedSpan_le_localSubspace coord V inst outPoint R
    (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem mulProd_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    mulProdPoint coord R ∈ localSubspace coord V inst outPoint R :=
  forcedSpan_le_localSubspace coord V inst outPoint R
    (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem initPoint_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    initPoint coord V inst R ∈ localSubspace coord V inst outPoint R :=
  forcedSpan_le_localSubspace coord V inst outPoint R
    (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem outPoint_mem_localSubspace (o : Out) (R : SupportedQFSample ι F Constraint m) :
    outPoint o ∈ localSubspace coord V inst outPoint R :=
  forcedSpan_le_localSubspace coord V inst outPoint R
    (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem x1_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    R.x1 ∈ localSubspace coord V inst outPoint R :=
  span_x_le_localSubspace coord V inst outPoint R (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem x2_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    R.x2 ∈ localSubspace coord V inst outPoint R :=
  span_x_le_localSubspace coord V inst outPoint R (Submodule.subset_span (by simp))

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
theorem x3_mem_localSubspace (R : SupportedQFSample ι F Constraint m) :
    R.x3 ∈ localSubspace coord V inst outPoint R :=
  span_x_le_localSubspace coord V inst outPoint R (Submodule.subset_span (by simp))

/-! ## Observed value, candidate value, and full acceptance -/

/-- The point-prover anchor value observed at the hidden point: `observed R = B R.x1`. -/
def supportedObserved (B : HadLintest.HadAmbient F m → F)
    (R : SupportedQFSample ι F Constraint m) : F :=
  B R.x1

/-- The value a global linear candidate predicts at the hidden point: `candidateValue g R = g x₁`. -/
def supportedCandidateValue (g : HadLintest.HadAmbient F m →ₗ[F] F)
    (R : SupportedQFSample ι F Constraint m) : F :=
  g R.x1

/-- The supported full-acceptance event (note §6/§I.1): the three checks (consistency, initial QF,
multiplication QF) evaluated using the local oracle, threading the membership proofs.

* consistency: `A_S x₁ = B x₁`,
* initial QF: `A_S z + (V.poly inst R.init).constant = 0`,
* multiplication QF: `(A_S u₁) * (A_S u₂) = A_S u₃`. -/
def supportedFullAccept (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) (R : SupportedQFSample ι F Constraint m) : Prop :=
  localEval coord V inst outPoint A R R.x1 (x1_mem_localSubspace coord V inst outPoint R)
      = B R.x1 ∧
    localEval coord V inst outPoint A R (initPoint coord V inst R)
        (initPoint_mem_localSubspace coord V inst outPoint R)
      + (V.poly inst R.init).constant = 0 ∧
    localEval coord V inst outPoint A R (mulLeftPoint coord R)
        (mulLeft_mem_localSubspace coord V inst outPoint R)
      * localEval coord V inst outPoint A R (mulRightPoint coord R)
          (mulRight_mem_localSubspace coord V inst outPoint R)
      = localEval coord V inst outPoint A R (mulProdPoint coord R)
          (mulProd_mem_localSubspace coord V inst outPoint R)

/-! ## Globalization and the local-bad family `dfam` -/

/-- Extend a functional from a subspace `S` to a global functional on `H`.  Over a field every
subspace functional extends (`LinearMap.exists_extend`); we pick one such extension.  Only the
values on `S` matter downstream, and there `globalize` agrees with the input (`globalize_apply`). -/
def globalize {S : Submodule F (HadLintest.HadAmbient F m)} (f : S →ₗ[F] F) :
    HadLintest.HadAmbient F m →ₗ[F] F :=
  Classical.choose (LinearMap.exists_extend f)

omit [Fintype F] [DecidableEq F] in
theorem globalize_comp {S : Submodule F (HadLintest.HadAmbient F m)} (f : S →ₗ[F] F) :
    (globalize f).comp S.subtype = f :=
  Classical.choose_spec (LinearMap.exists_extend f)

omit [Fintype F] [DecidableEq F] in
theorem globalize_apply {S : Submodule F (HadLintest.HadAmbient F m)} (f : S →ₗ[F] F)
    (x : HadLintest.HadAmbient F m) (hx : x ∈ S) :
    globalize f x = f ⟨x, hx⟩ := by
  have := LinearMap.congr_fun (globalize_comp f) (⟨x, hx⟩ : S)
  simpa using this

/-- The per-subspace difference functional `d_S = A_S - g|_S`, globalized to `H`.  This is the
`dfam` consumed by `UniqueGames.ConstantRegime.SamplerGeometry.localBadEvent`.  On members of `S` it equals
`A_S ⟨x⟩ - g x` (`dfam_apply_mem`); since `localBadEvent` only touches members of `S`, the choice of
extension is irrelevant. -/
def dfam (A : SupportedSubspaceOracle F m) (g : HadLintest.HadAmbient F m →ₗ[F] F)
    (S : Submodule F (HadLintest.HadAmbient F m)) : HadLintest.HadAmbient F m →ₗ[F] F :=
  globalize (A S - g.domRestrict S)

omit [Fintype F] [DecidableEq F] in
theorem dfam_apply_mem (A : SupportedSubspaceOracle F m) (g : HadLintest.HadAmbient F m →ₗ[F] F)
    (S : Submodule F (HadLintest.HadAmbient F m)) (x : HadLintest.HadAmbient F m) (hx : x ∈ S) :
    dfam A g S x = A S ⟨x, hx⟩ - g x := by
  rw [dfam, globalize_apply _ x hx]
  simp [LinearMap.domRestrict_apply]

/-! ## Good candidates (note §I.6, existential `π` form) -/

/-- The good candidates of the supported sampler: a global linear functional `g` is good when its
quadratic-Hadamard coordinate vector `q ↦ g (coord (basisVector q))` is the QH-encoding of a *valid*
proof vector for the instance.  This is the existential-`π` form of §I.6 (it avoids inverting a
proof from coordinates): `g` is good iff there is a valid proof `π` whose QH-encoding agrees with
`g`'s coordinate readout.  We read the proof coordinates off the linear block via `proofVector`. -/
def supportedGoodCandidates (g : HadLintest.HadAmbient F m →ₗ[F] F) : Prop :=
  ∃ π : Proof, V.validProof inst π ∧
    (fun q : Hadamard.QuadraticIndex ι => g (coord (Hadamard.basisVector q)))
      = Hadamard.quadraticHadamardVector (V.proofVector π)

/-! ## Local bad event (note §I.9) and the bridge to `localBadEvent` -/

/-- The good-candidate local-bad event (note §I.9): the local subspace answer differs from `g`
restricted to `S`, yet they agree at the hidden point.  Expressed directly on the oracle. -/
def supportedLocalBad (A : SupportedSubspaceOracle F m)
    (g : HadLintest.HadAmbient F m →ₗ[F] F) (R : SupportedQFSample ι F Constraint m) : Prop :=
  A (localSubspace coord V inst outPoint R)
      ≠ g.domRestrict (localSubspace coord V inst outPoint R) ∧
    A (localSubspace coord V inst outPoint R)
        ⟨R.x1, x1_mem_localSubspace coord V inst outPoint R⟩ = g R.x1

omit [DecidableEq ι] [Fintype Out] in
/--
**Bridge to the proven local-consistency estimate.**  For a *fixed* preliminary randomness `ζ`,
once the forced span is fixed to `T`, the supported local-bad event for samples with
`forcedSpan R = T` is exactly `SamplerGeometry.localBadEvent T (dfam A g) (x₁, x₂, x₃)`.

This shows `supportedLocalBad` is the oracle-level shadow of the `dfam`-keyed bad event consumed by
`supportedLocalConsistency`, so the `1/q` bound applies fiber-by-fiber over `ζ`. -/
theorem supportedLocalBad_iff_localBadEvent (A : SupportedSubspaceOracle F m)
    (g : HadLintest.HadAmbient F m →ₗ[F] F) (R : SupportedQFSample ι F Constraint m) :
    supportedLocalBad coord V inst outPoint A g R ↔
      UniqueGames.ConstantRegime.SamplerGeometry.localBadEvent (forcedSpan coord V inst outPoint R) (dfam A g)
        (R.x1, R.x2, R.x3) := by
  classical
  have hSeq : suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3)
      = localSubspace coord V inst outPoint R := rfl
  constructor
  · rintro ⟨hne, hcons⟩
    refine ⟨?_, ?_⟩
    · -- `dfam` is nonzero somewhere on `S`: otherwise `A S = g|_S`.
      by_contra hzero
      push Not at hzero
      apply hne
      ext y
      have hy : (y : HadLintest.HadAmbient F m) ∈ localSubspace coord V inst outPoint R := y.2
      have hyS : (y : HadLintest.HadAmbient F m)
          ∈ suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3) := by
        rw [hSeq]; exact hy
      have hd := hzero (y : HadLintest.HadAmbient F m) hyS
      rw [dfam_apply_mem A g _ (y : HadLintest.HadAmbient F m) hyS] at hd
      have : A (localSubspace coord V inst outPoint R) y
          - g (y : HadLintest.HadAmbient F m) = 0 := by
        have hA :
            A (suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3))
                ⟨(y : HadLintest.HadAmbient F m), hyS⟩ =
              A (localSubspace coord V inst outPoint R) y := by
          congr 1
        rw [hA] at hd
        exact hd
      rw [LinearMap.domRestrict_apply]
      exact sub_eq_zero.mp this
    · -- `dfam` vanishes at `x₁`.
      have hx1 : R.x1 ∈ suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3) := by
        rw [hSeq]; exact x1_mem_localSubspace coord V inst outPoint R
      rw [dfam_apply_mem A g _ R.x1 hx1]
      have : A (suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3))
          ⟨R.x1, hx1⟩ = A (localSubspace coord V inst outPoint R)
            ⟨R.x1, x1_mem_localSubspace coord V inst outPoint R⟩ := by
        congr 1
      rw [this, hcons, sub_self]
  · rintro ⟨⟨s, hsmem, hsne⟩, hx1z⟩
    refine ⟨?_, ?_⟩
    · -- mismatch: `A S ≠ g|_S` because `dfam ≠ 0` at `s`.
      intro hAg
      apply hsne
      have hsmem' : s ∈ localSubspace coord V inst outPoint R := by rw [← hSeq]; exact hsmem
      rw [dfam_apply_mem A g _ s hsmem]
      have : A (suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3)) ⟨s, hsmem⟩
          = A (localSubspace coord V inst outPoint R) ⟨s, hsmem'⟩ := by congr 1
      rw [this, hAg, LinearMap.domRestrict_apply, sub_self]
    · -- consistency at `x₁` from `dfam x₁ = 0`.
      have hx1 : R.x1 ∈ suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3) := by
        rw [hSeq]; exact x1_mem_localSubspace coord V inst outPoint R
      have hd := hx1z
      rw [dfam_apply_mem A g _ R.x1 hx1] at hd
      have heq : A (suppSubspace (forcedSpan coord V inst outPoint R) (R.x1, R.x2, R.x3)) ⟨R.x1, hx1⟩
          = A (localSubspace coord V inst outPoint R)
              ⟨R.x1, x1_mem_localSubspace coord V inst outPoint R⟩ := by congr 1
      have : A (localSubspace coord V inst outPoint R)
          ⟨R.x1, x1_mem_localSubspace coord V inst outPoint R⟩ - g R.x1 = 0 := by
        rw [← heq]; simpa [Prod.fst] using hd
      exact sub_eq_zero.mp this

end

end ConcreteSupportedSampler
end UniqueGames.ConstantRegime
