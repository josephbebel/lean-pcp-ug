import PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete
import PCP.DFKRS.SubspaceVsPoint.RechartDim3Soundness
import PCP.DFKRS.CRConstructor

/-!
# The Subspace-vs-Point error event as the base round of the CR induction

This file turns the Subspace-vs-Point (SP) reader-error event `spErr` over the SP sampler
`SubSpThree` into a base round `CRSoundRound F ρ A₀ Cp 0` of the composition–recursion (CR)
error-rate induction of `PCP.DFKRS.CRConstructor`, following Section 4 of
Dinur–Fischer–Kindler–Raz–Safra (DFKRS). The `TupleReader` defined here is not the paper's SP
local reader: its `accepts` field is the error event `spErr` itself, so it serves for bounding
the error rate, but not for the completeness statement (Claim 3.4) or for generating local
equations. Readers with linear local tests are `ConcreteTupleReader`s (`PCP.DFKRS.Reader`).

## Three kinds of reader

* `Domain.LDFReader` (`PCP.DFKRS.Foundations`): the local readers of the extension and pullback
  steps.
* `TupleReader` (`PCP.DFKRS.Reader`): the local readers of composition and of the CR induction.
* `spErr` (`PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete`): the SP reader-error event over
  `SubSpThree`, bounded using the plane-vs-plane Lemma 4.6 together with Claims 4.7, 4.8 and
  4.12.

## Main definitions

* `spTupleReader`, `spSeededTupleReader`: a width-`1` `TupleReader` with
  `accepts ω a := spErr C a gU ρ ω`. Its `isErroneous` event is contained in `spErr` (the extra
  conjunct `∀ permissible f, ∃ i, evaluator ≠ f.eval (xs i)` only shrinks it), so by
  `eventProb_mono` its erroneous fraction is at most any bound on the probability of `spErr`
  (Lemma 4.2).
* `spBaseRound`, `spSeededBaseRound`: the base round, given the Lemma 4.2 bound as the
  hypothesis `hSPsound`.
* `spBaseRound_rechart_dim3_alphaSmall` and its variants: the base round with `hSPsound` proved
  from the dimension-`3` rechart bounds on `spErr`.
* `spCRConstructorInstance` and its variants: `crConstructorInstance` with one of these base
  rounds in place of the never-accepting `crTrivialBase`; each composition round uses
  `crTrivialProvider`.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

-- The CR base round's randomness field is `Type` (universe 0); the SP sampler `SubSpThree F d m`
-- inhabits `Type` exactly when `F : Type`. We therefore work at universe 0 here (the intended
-- regime: `F = ZMod p` etc.).
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### The SP error-event `TupleReader`

The reader lives on the SP domain `spDomain` with `param = univ` (so its `IsPermissible` is SP
point-permissibility, by `spDomain_isPermissible_iff`), and its randomness is the SP sampler
`SubSpThree F d m`. Its `accepts` is the SP reader-error event `spErr`, not the paper's local
test, so this reader is used only to bound error rates. -/

/-- The SP error-event `TupleReader`: width `1`, randomness the SP sampler `SubSpThree F d m`,
on the SP domain with `param = univ`. `accepts ω a` is `spErr C a gU ρ ω`; the query point and
the evaluator are both constantly `0`. -/
def spTupleReader {d m r s : ℕ} (hsr : s ≤ r) (C : CommonFlat F d m)
    (gU : SubSpThree F d m → LDF F d r) (ρ : ℝ) :
    TupleReader (spDomain F d s r hsr) (SubSpThree F d m) 1 where
  xs := fun _ _ => 0
  accepts := fun ω b => spErr C b gU ρ ω
  evaluator := fun _ω _b _i => 0

/-- The `isErroneous` event of `spTupleReader` is contained in `spErr`: `isErroneous` is the
conjunction of `accepts`, which is `spErr` at the assignment `b`, with the evaluator clause. -/
theorem spTupleReader_isErroneous_imp {d m r s : ℕ} (hsr : s ≤ r) (C : CommonFlat F d m)
    (gU : SubSpThree F d m → LDF F d r) (ρ : ℝ)
    (ω : SubSpThree F d m) (b : (spDomain F d s r hsr).Assignment) :
    (spTupleReader hsr C gU ρ).isErroneous ω ρ b → spErr C b gU ρ ω := by
  intro h
  exact h.1

/-- The seeded SP `TupleReader`, for the random-plane-assignment form of Claim 4.16. The
randomness is a pair: an outer seed `ξ : Ξ`, which chooses the subspace prover `gU ξ` (built
from a recharted plane table), and an SP sample. `accepts` is `spErr` for `gU ξ`; the assignment
`b` is fixed. -/
def spSeededTupleReader {m r s : ℕ} (hsr : s ≤ r) (C : CommonFlat F 3 m)
    {Ξ : Type} (gU : Ξ → SubSpThree F 3 m → LDF F 3 r) (ρ : ℝ) :
    TupleReader (spDomain F 3 s r hsr) (Ξ × SubSpThree F 3 m) 1 where
  xs := fun _ _ => 0
  accepts := fun sample b => spErr C b (gU sample.1) ρ sample.2
  evaluator := fun _sample _b _i => 0

/-- The seeded SP reader's `isErroneous` event is contained in the seeded
`spErr` event. -/
theorem spSeededTupleReader_isErroneous_imp {m r s : ℕ} (hsr : s ≤ r)
    (C : CommonFlat F 3 m) {Ξ : Type}
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r) (ρ : ℝ)
    (sample : Ξ × SubSpThree F 3 m) (b : (spDomain F 3 s r hsr).Assignment) :
    (spSeededTupleReader hsr C gU ρ).isErroneous sample ρ b →
      spErr C b (gU sample.1) ρ sample.2 := by
  intro h
  exact h.1

/-! ### Base rounds from a bound on `spErr` -/

/-- **The SP base round.** The `CRSoundRound F ρ A₀ Cp 0` whose `TupleReader` is
`spTupleReader`. Its `(ρ, A₀ ρ^{1/3})`-soundness follows from the hypothesis `hSPsound`: for
every assignment `b`, the probability of `spErr` is at most `A₀ ρ^{1/3}` (Lemma 4.2).

The definitions `spBaseRound_rechart_*` below prove `hSPsound` from the rechart bounds. -/
def spBaseRound {d m r s : ℕ} (hsr : s ≤ r) (C : CommonFlat F d m)
    (gU : SubSpThree F d m → LDF F d r) (A₀ ρ : ℝ) (Cp : ℝ)
    (hSPsound : ∀ b : (Fin d → F) → F,
      Probability.eventProb (fun ω : SubSpThree F d m => spErr C b gU ρ ω) ≤
        A₀ * ρ ^ ((1 : ℝ) / 3))
    [Nonempty (SubSpThree F d m)] :
    CRSoundRound F ρ A₀ Cp 0 where
  D' := spDomain F d s r hsr
  k := 1
  Rand := SubSpThree F d m
  T := spTupleReader hsr C gU ρ
  sound := by
    intro b
    -- `isErroneous` is contained in `spErr` at the assignment `b`.
    have hmono :
        Probability.eventProb (fun ω => (spTupleReader hsr C gU ρ).isErroneous ω ρ b) ≤
          Probability.eventProb (fun ω => spErr C b gU ρ ω) := by
      refine Probability.eventProb_mono ?_
      intro ω hω
      exact spTupleReader_isErroneous_imp hsr C gU ρ ω b hω
    -- At round `0` the CR rate is `A₀ · ρ^{1/3}`.
    have hgoal :
        A₀ * ρ ^ ((1 : ℝ) / 3) ≤
          crErrorConst A₀ Cp 0 * ρ ^ crExponent 0 := by
      rw [crErrorConst_zero, crExponent_zero]
    exact le_trans hmono (le_trans (hSPsound b) hgoal)

/-- The seeded SP base round: the `CRSoundRound` whose reader is `spSeededTupleReader`, with
randomness the product of the outer plane-assignment seed and the SP sampler, as in Claims 4.12
and 4.16. Its soundness follows from the hypothesis `hSPsound` bounding the probability of the
seeded `spErr` event by `A₀ ρ^{1/3}`. -/
def spSeededBaseRound {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) (C : CommonFlat F 3 m)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r) (A₀ ρ : ℝ) (Cp : ℝ)
    (hSPsound : ∀ b : (Fin 3 → F) → F,
      Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
        spErr C b (gU sample.1) ρ sample.2) ≤
        A₀ * ρ ^ ((1 : ℝ) / 3)) :
    CRSoundRound F ρ A₀ Cp 0 where
  D' := spDomain F 3 s r hsr
  k := 1
  Rand := Ξ × SubSpThree F 3 m
  T := spSeededTupleReader hsr C gU ρ
  sound := by
    intro b
    have hmono :
        Probability.eventProb
            (fun sample =>
              (spSeededTupleReader hsr C gU ρ).isErroneous sample ρ b) ≤
          Probability.eventProb
            (fun sample : Ξ × SubSpThree F 3 m =>
              spErr C b (gU sample.1) ρ sample.2) := by
      refine Probability.eventProb_mono ?_
      intro sample hsample
      exact spSeededTupleReader_isErroneous_imp hsr C gU ρ sample b hsample
    have hgoal :
        A₀ * ρ ^ ((1 : ℝ) / 3) ≤
          crErrorConst A₀ Cp 0 * ρ ^ crExponent 0 := by
      rw [crErrorConst_zero, crExponent_zero]
    exact le_trans hmono (le_trans (hSPsound b) hgoal)

/-! ### The CR constructor with the SP base round

The definitions below apply `crConstructorInstance` with an SP base round in place of the
never-accepting `crTrivialBase`. Each composition round uses `crTrivialProvider`, which composes
with a never-accepting inner reader; only the base round is the SP reader. -/

/-- `Nonempty (SubSpThree F d m)` from `Nonempty F` (it is a product of `Nonempty` types). -/
instance spThree_nonempty {d m : ℕ} [Nonempty F] : Nonempty (SubSpThree F d m) := by
  unfold SubSpThree
  infer_instance

/-- **The SP-based CR constructor instance.** `crConstructorInstance` with base round
`spBaseRound` and composition step `crTrivialProvider`; its output carries the
`O(ρ^{4^{−K}/3})` error bound of `crSoundChain` with base constant `A₀`.

The inputs are the SP sampler data (`C`, `gU`), the threshold `ρ > 0`, the constants `A₀ > 0`
and `Cp ≥ 0`, and the Lemma 4.2 bound `hSPsound`. -/
noncomputable def spCRConstructorInstance {d m r s : ℕ} (hsr : s ≤ r) [Nonempty F]
    (C : CommonFlat F d m) (gU : SubSpThree F d m → LDF F d r)
    (A₀ ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hA₀_pos : 0 < A₀) (hCp : 0 ≤ Cp)
    (hSPsound : ∀ b : (Fin d → F) → F,
      Probability.eventProb (fun ω : SubSpThree F d m => spErr C b gU ρ ω) ≤
        A₀ * ρ ^ ((1 : ℝ) / 3)) :
    CRConstructorInstance F :=
  crConstructorInstance F (ρ := ρ) (A₀ := A₀) (Cp := Cp) hρ_pos hA₀_pos hCp
    (crTrivialProvider F hρ_pos (le_of_lt hA₀_pos) hCp)
    (spBaseRound hsr C gU A₀ ρ Cp hSPsound)

/-- **CR base round from the dimension-`3` rechart bound.**

The base round `spBaseRound`, with `hSPsound` proved by
`spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual` (whose permissible list for
Claim 4.14 and counting data for `Err₂` are constructed there). The hypotheses are: `T` is a
plane table of degree at most `r`; `0 < ρ ≤ 1`; the Claim 4.13 slack is at most `ρ^{1/3}`;
`alphaPlus r ≤ ρ^{4/3} / 4` and `r / |F| ≤ ρ² / 4`; `gU` is constantly equal to a global LDF
`gG` that is a plane restriction of the recharted plane prover of `T`; and the Lemma 4.6
threshold holds at `ρ^{2/3}`. -/
noncomputable def spBaseRound_rechart_dim3_alphaSmall {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (halphaSmall : RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
            hρ_pos hρ_le hF hslack halphaSmall hfield hstructure).choose
        (spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
            hρ_pos hρ_le hF hslack halphaSmall hfield hstructure).choose_spec.choose
        (ρ ^ ((2 : ℝ) / 3))) :
    CRSoundRound F ρ
      (spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
        hρ_pos hρ_le hF hslack halphaSmall hfield hstructure).choose
      Cp 0 :=
  let H :=
    spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
      hρ_pos hρ_le hF hslack halphaSmall hfield hstructure
  spBaseRound hsr C gU H.choose ρ Cp
    (fun b => H.choose_spec.choose_spec.2.2 hthreshold b)

/-- **Seeded CR base round from the dimension-`3` rechart bound.**

The random-plane-table form used in Claim 4.16: `spSeededBaseRound`, with its soundness hypothesis
proved by `spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global`. The hypotheses
are those of `spBaseRound_rechart_dim3_alphaSmall`, for each seed `ξ`. -/
noncomputable def spSeededBaseRound_rechart_seeded_dim3_alphaSmall
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (halphaSmall : RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : Ξ → LDF F 3 r,
        (∀ ξ : Ξ,
          isPlaneRestriction
            (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
          ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global
          (F := F)).choose
        (spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global
          (F := F)).choose_spec.choose
        (ρ ^ ((2 : ℝ) / 3))) :
    CRSoundRound F ρ
      (spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global
        (F := F)).choose
      Cp 0 :=
  let H := spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global (F := F)
  spSeededBaseRound hsr C gU H.choose ρ Cp
    (fun b =>
      H.choose_spec.choose_spec.2.2 C T hTdeg gU ρ hρ_pos hρ_le hF
        hslack halphaSmall hfield hthreshold hstructure b)

/-- **CR base round from the threshold-only dimension-`3` rechart bound.**

The same SP reader as `spBaseRound_rechart_dim3_alphaSmall`, without the hypotheses on
`alphaPlus` and on `r / |F|`: the caller supplies the Lemma 4.6 threshold `rsLemma46Threshold`
at `ρ` (that is, `C₀ * rs97ErrorScalePlus 3 r c < ρ` for the constants `C₀, c` given by
`spErr_bound_rechart_dim3_threshold_canonicalResidual_global`), and that lemma derives the other
two bounds from it. -/
noncomputable def spBaseRound_rechart_dim3_threshold {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_dim3_threshold_canonicalResidual_global (F := F)).choose
        (spErr_bound_rechart_dim3_threshold_canonicalResidual_global
          (F := F)).choose_spec.choose
        ρ) :
    CRSoundRound F ρ
      (spErr_bound_rechart_dim3_threshold_canonicalResidual_global (F := F)).choose
      Cp 0 :=
  let H := spErr_bound_rechart_dim3_threshold_canonicalResidual_global (F := F)
  spBaseRound hsr C gU H.choose ρ Cp
    (fun b =>
      H.choose_spec.choose_spec.2.2 C T hTdeg gU ρ hρ_pos hρ_le hF hslack
        hthreshold hstructure b)

/-- **Seeded CR base round from the threshold-only dimension-`3` rechart bound.**

The random-plane-table version of `spBaseRound_rechart_dim3_threshold`, as used in
Claim 4.16. -/
noncomputable def spSeededBaseRound_rechart_seeded_dim3_threshold
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : Ξ → LDF F 3 r,
        (∀ ξ : Ξ,
          isPlaneRestriction
            (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
          ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global
          (F := F)).choose
        (spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global
          (F := F)).choose_spec.choose
        ρ) :
    CRSoundRound F ρ
      (spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global
        (F := F)).choose
      Cp 0 :=
  let H := spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global (F := F)
  spSeededBaseRound hsr C gU H.choose ρ Cp
    (fun b =>
      H.choose_spec.choose_spec.2.2 C T hTdeg gU ρ hρ_pos hρ_le hF
        hslack hthreshold hstructure b)

/-- **CR base round from the threshold-only dimension-`3` rechart bound, with the Claim 4.13
slack bounded from the field size.**

As `spBaseRound_rechart_dim3_threshold`, but the hypotheses on `claim413PlaneSlack` and on
`|F| > 0` are replaced by the single field-size condition `7 / |F| ≤ ρ^{1/3}`. -/
noncomputable def spBaseRound_rechart_dim3_threshold_fieldSlack {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hfieldSlack : 7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_dim3_threshold_fieldSlack_global (F := F)).choose
        (spErr_bound_rechart_dim3_threshold_fieldSlack_global
          (F := F)).choose_spec.choose
        ρ) :
    CRSoundRound F ρ
      (spErr_bound_rechart_dim3_threshold_fieldSlack_global (F := F)).choose
      Cp 0 :=
  let H := spErr_bound_rechart_dim3_threshold_fieldSlack_global (F := F)
  spBaseRound hsr C gU H.choose ρ Cp
    (fun b =>
      H.choose_spec.choose_spec.2.2 C T hTdeg gU ρ hρ_pos hρ_le
        hfieldSlack hthreshold hstructure b)

/-- **Seeded CR base round from the threshold-only dimension-`3` rechart bound, with the
Claim 4.13 slack bounded from the field size.** The random-plane-table version of
`spBaseRound_rechart_dim3_threshold_fieldSlack`. -/
noncomputable def spSeededBaseRound_rechart_seeded_dim3_threshold_fieldSlack
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hfieldSlack : 7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : Ξ → LDF F 3 r,
        (∀ ξ : Ξ,
          isPlaneRestriction
            (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
          ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global
          (F := F)).choose
        (spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global
          (F := F)).choose_spec.choose
        ρ) :
    CRSoundRound F ρ
      (spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global
        (F := F)).choose
      Cp 0 :=
  let H := spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global (F := F)
  spSeededBaseRound hsr C gU H.choose ρ Cp
    (fun b =>
      H.choose_spec.choose_spec.2.2 C T hTdeg gU ρ hρ_pos hρ_le
        hfieldSlack hthreshold hstructure b)

/-- **The SP-based CR constructor from the dimension-`3` rechart bound.**
`crConstructorInstance` with base round `spBaseRound_rechart_dim3_alphaSmall` and composition
step `crTrivialProvider`; the base constant `A₀` is the one given by
`spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual`. The hypotheses are those of
`spBaseRound_rechart_dim3_alphaSmall` together with `Cp ≥ 0`. -/
noncomputable def spCRConstructorInstance_rechart_dim3_alphaSmall {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ)) (hCp : 0 ≤ Cp)
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (halphaSmall : RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
            hρ_pos hρ_le hF hslack halphaSmall hfield hstructure).choose
        (spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
            hρ_pos hρ_le hF hslack halphaSmall hfield hstructure).choose_spec.choose
        (ρ ^ ((2 : ℝ) / 3)))
    : CRConstructorInstance F :=
  let H :=
    spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual C T hTdeg gU ρ
      hρ_pos hρ_le hF hslack halphaSmall hfield hstructure
  crConstructorInstance F (ρ := ρ) (A₀ := H.choose) (Cp := Cp)
    hρ_pos H.choose_spec.choose_spec.1 hCp
    (crTrivialProvider F hρ_pos (le_of_lt H.choose_spec.choose_spec.1) hCp)
    (spBaseRound_rechart_dim3_alphaSmall hsr C T hTdeg gU ρ Cp
      hρ_pos hρ_le hF hslack halphaSmall hfield hstructure hthreshold)

/-- **Seeded SP-based CR constructor from the dimension-`3` rechart bound.**

The form used in Claim 4.16 with random plane assignments: the base round is
`spSeededBaseRound_rechart_seeded_dim3_alphaSmall`, whose reader samples an outer seed together
with the SP sample, and whose soundness comes from the seeded Lemma 4.2 bound. -/
noncomputable def spCRConstructorInstance_rechart_seeded_dim3_alphaSmall
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ)) (hCp : 0 ≤ Cp)
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (halphaSmall : RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : Ξ → LDF F 3 r,
        (∀ ξ : Ξ,
          isPlaneRestriction
            (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
          ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global
          (F := F)).choose
        (spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global
          (F := F)).choose_spec.choose
        (ρ ^ ((2 : ℝ) / 3))) :
    CRConstructorInstance F :=
  let H := spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global (F := F)
  crConstructorInstance F (ρ := ρ) (A₀ := H.choose) (Cp := Cp)
    hρ_pos H.choose_spec.choose_spec.1 hCp
    (crTrivialProvider F hρ_pos (le_of_lt H.choose_spec.choose_spec.1) hCp)
    (spSeededBaseRound_rechart_seeded_dim3_alphaSmall hsr C T hTdeg gU ρ Cp
      hρ_pos hρ_le hF hslack halphaSmall hfield hstructure hthreshold)

/-- **SP-based CR constructor from the threshold-only dimension-`3` rechart bound.**

Compared with `spCRConstructorInstance_rechart_dim3_alphaSmall`, the hypotheses on `alphaPlus`
and on `r / |F|` (Claim 4.14) and the threshold at `ρ^{2/3}` are replaced by the Lemma 4.6
threshold at `ρ`, from which the other bounds are derived. The base round is
`spBaseRound_rechart_dim3_threshold`. -/
noncomputable def spCRConstructorInstance_rechart_dim3_threshold {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ)) (hCp : 0 ≤ Cp)
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_dim3_threshold_canonicalResidual_global
          (F := F)).choose
        (spErr_bound_rechart_dim3_threshold_canonicalResidual_global
          (F := F)).choose_spec.choose
        ρ) :
    CRConstructorInstance F :=
  let H := spErr_bound_rechart_dim3_threshold_canonicalResidual_global (F := F)
  crConstructorInstance F (ρ := ρ) (A₀ := H.choose) (Cp := Cp)
    hρ_pos H.choose_spec.choose_spec.1 hCp
    (crTrivialProvider F hρ_pos (le_of_lt H.choose_spec.choose_spec.1) hCp)
    (spBaseRound_rechart_dim3_threshold hsr C T hTdeg gU ρ Cp
      hρ_pos hρ_le hF hslack hstructure hthreshold)

/-- **Seeded SP-based CR constructor from the threshold-only dimension-`3` rechart bound.**

The seeded (random-plane-table) counterpart of
`spCRConstructorInstance_rechart_dim3_threshold`. -/
noncomputable def spCRConstructorInstance_rechart_seeded_dim3_threshold
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ)) (hCp : 0 ≤ Cp)
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : Ξ → LDF F 3 r,
        (∀ ξ : Ξ,
          isPlaneRestriction
            (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
          ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global
          (F := F)).choose
        (spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global
          (F := F)).choose_spec.choose
        ρ) :
    CRConstructorInstance F :=
  let H := spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global (F := F)
  crConstructorInstance F (ρ := ρ) (A₀ := H.choose) (Cp := Cp)
    hρ_pos H.choose_spec.choose_spec.1 hCp
    (crTrivialProvider F hρ_pos (le_of_lt H.choose_spec.choose_spec.1) hCp)
    (spSeededBaseRound_rechart_seeded_dim3_threshold hsr C T hTdeg gU ρ Cp
      hρ_pos hρ_le hF hslack hstructure hthreshold)

/-- **SP-based CR constructor from the field-slack dimension-`3` rechart bound.**

The CR constructor built on `spBaseRound_rechart_dim3_threshold_fieldSlack`, in which the
Claim 4.13 slack is bounded by the field-size condition `7 / |F| ≤ ρ^{1/3}`. -/
noncomputable def spCRConstructorInstance_rechart_dim3_threshold_fieldSlack {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hCp : 0 ≤ Cp)
    (hfieldSlack : 7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_dim3_threshold_fieldSlack_global
          (F := F)).choose
        (spErr_bound_rechart_dim3_threshold_fieldSlack_global
          (F := F)).choose_spec.choose
        ρ) :
    CRConstructorInstance F :=
  let H := spErr_bound_rechart_dim3_threshold_fieldSlack_global (F := F)
  crConstructorInstance F (ρ := ρ) (A₀ := H.choose) (Cp := Cp)
    hρ_pos H.choose_spec.choose_spec.1 hCp
    (crTrivialProvider F hρ_pos (le_of_lt H.choose_spec.choose_spec.1) hCp)
    (spBaseRound_rechart_dim3_threshold_fieldSlack hsr C T hTdeg gU ρ Cp
      hρ_pos hρ_le hfieldSlack hstructure hthreshold)

/-- **Seeded SP-based CR constructor from the field-slack dimension-`3` rechart bound.** The
seeded counterpart of `spCRConstructorInstance_rechart_dim3_threshold_fieldSlack`. -/
noncomputable def spCRConstructorInstance_rechart_seeded_dim3_threshold_fieldSlack
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] {m r s : ℕ}
    (hsr : s ≤ r) [Nonempty F] (C : CommonFlat F 3 m)
    (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
    (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
    (ρ Cp : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hCp : 0 ≤ Cp)
    (hfieldSlack : 7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3))
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : Ξ → LDF F 3 r,
        (∀ ξ : Ξ,
          isPlaneRestriction
            (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
          ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ)
    (hthreshold :
      Claims.rsLemma46Threshold (F := F) 3 r
        (spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global
          (F := F)).choose
        (spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global
          (F := F)).choose_spec.choose
        ρ) :
    CRConstructorInstance F :=
  let H := spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global (F := F)
  crConstructorInstance F (ρ := ρ) (A₀ := H.choose) (Cp := Cp)
    hρ_pos H.choose_spec.choose_spec.1 hCp
    (crTrivialProvider F hρ_pos (le_of_lt H.choose_spec.choose_spec.1) hCp)
    (spSeededBaseRound_rechart_seeded_dim3_threshold_fieldSlack hsr C T hTdeg gU ρ Cp
      hρ_pos hρ_le hfieldSlack hstructure hthreshold)

end

end SubspaceVsPoint
end
end PCP.DFKRS
