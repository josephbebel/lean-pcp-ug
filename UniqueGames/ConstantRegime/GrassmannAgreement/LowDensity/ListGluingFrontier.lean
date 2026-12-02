import UniqueGames.GrassmannAgreement.LocalMajorityConsistency

/-!
# Low-density list-gluing frontier

This file states the exact finite list-gluing theorem surface that the future concrete Grassmann
subspace system must instantiate.  The model is abstract over the eventual Grassmann definitions,
but it fixes the required conclusion: noticeable pair agreement must be explained on a positive
patch mass by a bounded list of global labels.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/--
Finite data for a Grassmann-style list-gluing theorem.

`Patch` will eventually be the finite set of `k`-subspaces, `LocalLabel W` the linear functionals
on `W`, and `GlobalLabel` the ambient labels whose evaluation functionals restrict to each patch.
The abstract field `pairAgreement` is kept here so that this frontier can be connected to either
the patch-mass or accepted-edge version of the future Grassmann test.
-/
structure ListGluingModel where
  Patch : Type
  fintypePatch : Fintype Patch
  nonemptyPatch : Nonempty Patch
  GlobalLabel : Type
  fintypeGlobalLabel : Fintype GlobalLabel
  decidableEqGlobalLabel : DecidableEq GlobalLabel
  LocalLabel : Patch → Type
  fintypeLocalLabel : ∀ W, Fintype (LocalLabel W)
  decidableEqLocalLabel : ∀ W, DecidableEq (LocalLabel W)
  restrictGlobal : GlobalLabel → ∀ W, LocalLabel W
  pairAgreement : (∀ W, LocalLabel W) → ℝ

namespace ListGluingModel
open UniqueGames.GrassmannAgreement

instance instFintypePatch (M : ListGluingModel) : Fintype M.Patch :=
  M.fintypePatch

instance instNonemptyPatch (M : ListGluingModel) : Nonempty M.Patch :=
  M.nonemptyPatch

instance instFintypeGlobalLabel (M : ListGluingModel) : Fintype M.GlobalLabel :=
  M.fintypeGlobalLabel

instance instDecidableEqGlobalLabel (M : ListGluingModel) : DecidableEq M.GlobalLabel :=
  M.decidableEqGlobalLabel

instance instFintypeLocalLabel (M : ListGluingModel) (W : M.Patch) :
    Fintype (M.LocalLabel W) :=
  M.fintypeLocalLabel W

instance instDecidableEqLocalLabel (M : ListGluingModel) (W : M.Patch) :
    DecidableEq (M.LocalLabel W) :=
  M.decidableEqLocalLabel W

/-- Patch mass explained by a finite list of global labels. -/
def explainedPatchMass (M : ListGluingModel)
    (f : ∀ W, M.LocalLabel W) (Λ : Finset M.GlobalLabel) : ℝ :=
  Probability.avg fun W : M.Patch =>
    if ∃ lam ∈ Λ, f W = M.restrictGlobal lam W then (1 : ℝ) else 0

lemma explainedPatchMass_nonneg (M : ListGluingModel)
    (f : ∀ W, M.LocalLabel W) (Λ : Finset M.GlobalLabel) :
    0 ≤ M.explainedPatchMass f Λ := by
  unfold explainedPatchMass
  exact finiteAvg_indicator_nonneg
    (fun W : M.Patch => ∃ lam ∈ Λ, f W = M.restrictGlobal lam W)

lemma explainedPatchMass_le_one (M : ListGluingModel)
    (f : ∀ W, M.LocalLabel W) (Λ : Finset M.GlobalLabel) :
    M.explainedPatchMass f Λ ≤ 1 := by
  unfold explainedPatchMass
  exact finiteAvg_indicator_le_one
    (fun W : M.Patch => ∃ lam ∈ Λ, f W = M.restrictGlobal lam W)

end ListGluingModel

/--
Low-density Grassmann list gluing.

For every agreement density `α`, there are constants `L, β` independent of the ambient dimension
and instance size such that any local labeling with pair agreement at least `α` is explained on
`β` patch mass by at most `L` global labels.
-/
def GrassmannLowDensityListGluing (M : ListGluingModel) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ L : ℕ, 0 < L ∧ ∃ β : ℝ, 0 < β ∧
      ∀ f : ∀ W, M.LocalLabel W,
        α ≤ M.pairAgreement f →
          ∃ Λ : Finset M.GlobalLabel,
            Λ.card ≤ L ∧ β ≤ M.explainedPatchMass f Λ

/-- Data for the lift-decoding fallback if ordinary global-label gluing has cover obstructions. -/
structure LiftGluingModel extends ListGluingModel where
  LiftCertificate : Type
  fintypeLiftCertificate : Fintype LiftCertificate
  decidableEqLiftCertificate : DecidableEq LiftCertificate
  liftExplainedPatchMass :
    (∀ W, LocalLabel W) → Finset LiftCertificate → ℝ

namespace LiftGluingModel

instance instFintypeLiftCertificate (M : LiftGluingModel) : Fintype M.LiftCertificate :=
  M.fintypeLiftCertificate

instance instDecidableEqLiftCertificate (M : LiftGluingModel) :
    DecidableEq M.LiftCertificate :=
  M.decidableEqLiftCertificate

end LiftGluingModel

/--
Lift-decoding variant of the frontier.

If ordinary list gluing fails because of cover/monodromy obstructions, the concrete Grassmann
route should instantiate this surface instead of claiming an ordinary global-label list.
-/
def GrassmannLowDensityLiftGluing (M : LiftGluingModel) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ L : ℕ, 0 < L ∧ ∃ β : ℝ, 0 < β ∧
      ∀ f : ∀ W, M.LocalLabel W,
        α ≤ M.pairAgreement f →
          ∃ certificates : Finset M.LiftCertificate,
            certificates.card ≤ L ∧ β ≤ M.liftExplainedPatchMass f certificates

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
