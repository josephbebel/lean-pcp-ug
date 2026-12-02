import PCP.DFKRS.SubspaceVsPoint.Sampler
import PCP.DFKRS.SubspaceVsPoint.Lemma46
import PCP.DFKRS.SubspaceVsPoint.Claims47To416
import PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete
import PCP.DFKRS.SubspaceVsPoint.ConcreteLocalReader
import PCP.DFKRS.SubspaceVsPoint.RechartDim3Soundness

/-!
# DFKRS subspace-versus-point reconstruction in dimension three

Assembles the concrete dimension-three reader and reconstruction estimates, and records the general error split with its explicit Err₁ estimate. The all-dimensional predicates also specify the corresponding unrestricted statement.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

local instance lemma42PlaneDecidableEq {F : Type} [DecidableEq F] {d : ℕ} :
    DecidableEq (Plane F d) :=
  Classical.decEq _

variable {F : Type*}

/-! ### All-dimensional active-chart form -/

/--
Lemma 4.2 for active-chart provers, seeded form: there are constants `C > 0` and `c ≥ 2` such
that, for `n ≥ 2`, every assignment `a` on `F^(n+1)`, every seeded family `G` of chart LDFs, and
every `ρ ∈ (0, 1]` with `C · rs97ErrorScalePlus < ρ`, `1/|F| ≤ ρ^(1/3)` and
`r/|F| ≤ ρ²/4`, the probability of `spChartErr` is at most
`C · ρ^(1/3) + claim413PlaneSlack F`.

This is the form of the paper's Claim 4.16 argument: the plane assignment is built from `G` by
choosing, for each raw plane, a random containing subspace and restricting `G` to that plane, so
no Raz–Safra plane table is supplied.
-/
def concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundnessWithConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (C c : ℝ) : Prop :=
  0 < C ∧ 2 ≤ c ∧
    ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ],
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      Probability.eventProb (fun sample : Ξ × SubSpThree F (n + 1) m =>
        spChartErr Cflat a (G sample.1) ρ sample.2) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- The corresponding bound for some choice of soundness constants. -/
def concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundnessWithConstants F C c

/-- Lemma 4.2 for active-chart provers without a seed: the same bound as
`concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundness` for a single chart-LDF
family `G`. -/
def concreteSPLemma42AllDimThresholdActiveChartCanonicalSoundnessWithConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (C c : ℝ) : Prop :=
  0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (G : SubSpRand F (n + 1) → LDF F (m + 3) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spChartErr Cflat a G ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- The corresponding bound for some choice of soundness constants. -/
def concreteSPLemma42AllDimThresholdActiveChartCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, concreteSPLemma42AllDimThresholdActiveChartCanonicalSoundnessWithConstants F C c

/--
Lemma 4.2 for the restricted SP reader `concreteSPTargetReader`: with the same constants and
hypotheses as `concreteSPLemma42AllDimThresholdActiveChartCanonicalSoundness`, for every reader
assignment `A` whose active variables read the chart LDF family `G`
(`A (Sum.inr (V, u)) = (G V).eval u`), the probability that the reader is `ρ`-erroneous is at
most `C · ρ^(1/3) + claim413PlaneSlack F`. The point-table part of `A` is arbitrary.
-/
def concreteSPLemma42AllDimThresholdActiveChartReaderCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r s : ℕ} (Cflat : CommonFlat F (n + 1) m) (hsr : s ≤ r)
      (G : SubSpRand F (n + 1) → LDF F (m + 3) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      ∀ A : SPConcreteVar F (n + 1) m → F,
        (∀ (V : SubSpRand F (n + 1)) (u : Fin (m + 3) → F),
          A (Sum.inr (V, u)) = (G V).eval u) →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          (concreteSPTargetReader Cflat hsr).isErroneous ω ρ A) ≤
          C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2, assuming the `Err₂` bound: there are constants `C > 0` and
`c ≥ 2` such that, for `n ≥ 2`, every assignment `a`, every degree-`r` Raz–Safra plane table `T`
and every subspace-indexed prover `gU`, if `C · rs97ErrorScalePlus < ρ ≤ 1`,
`2/|F| ≤ ρ^(1/3)` and the event `spErr2` for the recharted plane prover has probability at most
`ρ`, then `spErr` has probability at most `C · ρ^(1/3) + claim413PlaneSlack F`.

The hypothesis `2/|F| ≤ ρ^(1/3)` absorbs the loss from presenting planes by raw charts; the
Claim 4.13 sampling slack stays in the conclusion. -/
def concreteSPLemma42RechartAllDimThresholdSoundness
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (gU : SubSpThree F (n + 1) m → LDF F (n + 1) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spErr2 Cflat a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU ρ ω) ≤ ρ →
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spErr Cflat a gU ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2 for a constant prover: as
`concreteSPLemma42RechartAllDimThresholdSoundness`, but instead of assuming the `Err₂` bound it
assumes that the recharted plane table is the restriction of one LDF `gG` and that `gU` is
constantly `gG`. The `Err₂` bound is then derived by a union bound over a finite list `Per` that
contains every `ρ`-permissible LDF, consists of `ρ`-permissible LDFs with distinct polynomials,
and satisfies `(|Per| - 1) · r/|F| ≤ ρ` (Claim 4.14); the bound also uses
`2r/|F| ≤ ρ²`. -/
def concreteSPLemma42RechartAllDimThresholdHErr3Soundness
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (gU : SubSpThree F (n + 1) m → LDF F (n + 1) r)
      (gG : LDF F (n + 1) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      isPlaneRestriction (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gG →
      (∀ ω : SubSpThree F (n + 1) m, gU ω = gG) →
      ∀ Per : Finset (LDF F (n + 1) r),
        (∀ f : LDF F (n + 1) r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
        (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
        (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
        ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
        2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spErr Cflat a gU ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2 for a subspace-indexed prover, following the paper's §4.2
setup `U ↦ g^U`: the active LDF is `G V` for the sampled subspace `V`. The hypotheses are that
the recharted plane table and `G V` agree at the base point of each sample, a finite list `Per`
with the Claim 4.14 properties (as in
`concreteSPLemma42RechartAllDimThresholdHErr3Soundness`), and the field-size conditions; the
`Err₃` Schwartz–Zippel bound is proved inside. The conclusion bounds `spErr` by
`C · ρ^(1/3) + claim413PlaneSlack F`. -/
def concreteSPLemma42RechartAllDimThresholdSubspaceSoundness
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (G : SubSpRand F (n + 1) → LDF F (n + 1) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ∀ Per : Finset (LDF F (n + 1) r),
        (∀ ω : SubSpThree F (n + 1) m,
          ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
              (fun _ : Fin 2 => 0) =
            (G ω.1).eval (subSpThreePt Cflat ω 0)) →
        (∀ f : LDF F (n + 1) r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
        (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
        (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
        ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
        2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          spErr Cflat a (fun ω : SubSpThree F (n + 1) m => G ω.1) ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2 for a subspace-indexed prover, with the Claim 4.14 list taken
to be the canonical list of `ρ`-point-permissible LDFs for `a`. Compared with
`concreteSPLemma42RechartAllDimThresholdSubspaceSoundness`, the list and its properties are not
hypotheses; in exchange the field condition `r/|F| ≤ ρ²/4` is assumed. -/
def concreteSPLemma42RechartAllDimThresholdSubspaceCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (G : SubSpRand F (n + 1) → LDF F (n + 1) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      (∀ ω : SubSpThree F (n + 1) m,
        ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
            (fun _ : Fin 2 => 0) =
          (G ω.1).eval (subSpThreePt Cflat ω 0)) →
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spErr Cflat a (fun ω : SubSpThree F (n + 1) m => G ω.1) ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2 for active-chart provers, with the canonical Claim 4.14 list:
for each sampled subspace `V` the prover supplies an LDF `G V` on the chart `F^(m+3)`, which
need not be the restriction `spRestrictLDF Cflat V (G' V)` of an ambient LDF. Assuming that the
recharted plane table and `G` agree at the base point of each sample, `spChartErr` has
probability at most `C · ρ^(1/3) + claim413PlaneSlack F`. -/
def concreteSPLemma42RechartAllDimThresholdActiveChartCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (G : SubSpRand F (n + 1) → LDF F (m + 3) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      (∀ ω : SubSpThree F (n + 1) m,
        ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
            (fun _ : Fin 2 => 0) =
          (G ω.1).eval (subSpThreeParam ω 0)) →
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spChartErr Cflat a G ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Seeded rechart form of Lemma 4.2 for active-chart provers, with the canonical Claim 4.14
list. The constants do not depend on the seed type `Ξ`. The seed may choose the Raz–Safra plane
table and the chart-LDF family, while the point assignment is fixed; this is the random plane
assignment used in Claim 4.16. -/
def concreteSPLemma42RechartAllDimThresholdSeededActiveChartCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ],
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : Ξ → RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
      (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      (∀ (ξ : Ξ) (ω : SubSpThree F (n + 1) m),
        ((rs97PlaneSetRechartPlaneProverAllDim (T ξ) r (hTdeg ξ))
            (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
          (G ξ ω.1).eval (subSpThreeParam ω 0)) →
      Probability.eventProb (fun sample : Ξ × SubSpThree F (n + 1) m =>
        spChartErr Cflat a (G sample.1) ρ sample.2) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Claim 4.16 for seeded active-chart provers: if the plane error event `spErr1plane`, for
the plane prover obtained from `G` through a random choice of containing subspace for each
plane, has probability at most `A · ρ^(1/3)`, then `spChartErr` has probability at most
`(A + 1) · ρ^(1/3) + claim413PlaneSlack F`. The `Err₂` term is bounded with the canonical
Claim 4.14 list, using `r/|F| ≤ ρ²/4`. -/
theorem spChartErr_seeded_bound_from_jointFiberErr1_bound_canonicalList
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : Ξ → SubSpRand F d → LDF F (m + 3) r)
    {ρ A : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (hjoint :
      Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
            ρ sample.2.2) ≤
          A * ρ ^ ((1 : ℝ) / 3)) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr C a (G sample.1) ρ sample.2) ≤
        (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  let Per : Ξ → Finset (LDF F d r) := fun _ =>
    pointPermissibleLDFs (F := F) (d := d) (r := r) a ρ
  have hdegreeGap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ (2 : ℕ) := by
    have hρ_sq_nonneg : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
    calc
      2 * (r : ℝ) / (Fintype.card F : ℝ)
          = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
      _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
      _ = ρ ^ (2 : ℕ) / 2 := by ring
      _ ≤ ρ ^ (2 : ℕ) := by nlinarith [hρ_sq_nonneg]
  have h2 :
      Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
        spChartErr2Sample C a (G sample.1) ρ sample.2) ≤ ρ :=
    spChartErr2Sample_seeded_eventProb_le (F := F) C a G hρ_pos hF Per
      (fun ξ f hf => (mem_pointPermissibleLDFs_iff (F := F) a ρ f).mpr hf)
      (fun ξ p _ q _ hne => LDF.poly_ne_of_ne hne)
      (fun ξ p hp => (mem_pointPermissibleLDFs_iff (F := F) a ρ p).mp hp)
      (fun ξ => pointPermissibleLDFs_countGap (F := F) a hρ_pos hfield)
      hdegreeGap
  exact spChartErr_seeded_bound_from_jointFiberErr1_bound (F := F) C a G hρ_pos hρ_le
    hjoint h2

/-- Rechart form of Lemma 4.2 for the restricted SP reader `concreteSPTargetReader`: with the
hypotheses of `concreteSPLemma42RechartAllDimThresholdActiveChartCanonicalSoundness`, for every
reader assignment `A` whose active variables read the chart LDF family `G`, the probability that
the reader is `ρ`-erroneous is at most `C · ρ^(1/3) + claim413PlaneSlack F`. The point-table
part of `A` is arbitrary. -/
def concreteSPLemma42RechartAllDimThresholdActiveChartReaderCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r s : ℕ} (Cflat : CommonFlat F (n + 1) m) (hsr : s ≤ r)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (G : SubSpRand F (n + 1) → LDF F (m + 3) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      (∀ ω : SubSpThree F (n + 1) m,
        ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
            (fun _ : Fin 2 => 0) =
          (G ω.1).eval (subSpThreeParam ω 0)) →
      ∀ A : SPConcreteVar F (n + 1) m → F,
        (∀ (V : SubSpRand F (n + 1)) (u : Fin (m + 3) → F),
          A (Sum.inr (V, u)) = (G V).eval u) →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          (concreteSPTargetReader Cflat hsr).isErroneous ω ρ A) ≤
          C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2 for active-chart LDFs that are restrictions
`spRestrictLDF Cflat V (G V)` of a subspace-indexed ambient prover `G`: assuming that the
recharted plane table and `G` agree at the base point of each sample, `spChartErr` has
probability at most `C · ρ^(1/3) + claim413PlaneSlack F`. -/
def concreteSPLemma42RechartAllDimThresholdSubspaceChartCanonicalSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
      (a : (Fin (n + 1) → F) → F)
      (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (G : SubSpRand F (n + 1) → LDF F (n + 1) r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      (∀ ω : SubSpThree F (n + 1) m,
        ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
            (fun _ : Fin 2 => 0) =
          (G ω.1).eval (subSpThreePt Cflat ω 0)) →
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spChartErr Cflat a (fun V => spRestrictLDF Cflat V (G V)) ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F

/-- Rechart form of Lemma 4.2 in dimension `3`, the case `k = 1` of the SP sampler
(`k + 2 = 3`). There are constants `C > 0` and `c ≥ 2` such that, for every Raz–Safra plane
table `T` of degree `r` and every prover `gU`, if `ρ ∈ (0, 1]`, the Claim 4.13 slack is at most
`ρ^(1/3)`, `alphaPlus r ≤ ρ^(4/3)/4`, `r/|F| ≤ ρ²/4`, the Lemma 4.6 threshold condition holds
at `ρ^(2/3)`, and there is an LDF `gG` such that the recharted plane table is the restriction of
`gG` and `gU` is constantly `gG`, then `spErr` has probability at most `C · ρ^(1/3)` for every
assignment `a`.

The last hypothesis is written `∀ _ : (Fin 3 → F) → F, ∃ gG, …`; its body does not depend on the
assignment, so it asserts a single `gG`. -/
def concreteSPLemma42RechartDim3AlphaSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
      (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (gU : SubSpThree F 3 m → LDF F 3 r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
      RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      Claims.rsLemma46Threshold (F := F) 3 r C c (ρ ^ ((2 : ℝ) / 3)) →
      (∀ _ : (Fin 3 → F) → F,
        ∃ gG : LDF F 3 r,
          isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
            ∀ ω : SubSpThree F 3 m, gU ω = gG) →
      ∀ a : (Fin 3 → F) → F,
        Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3)

/-- Rechart form of Lemma 4.2 in dimension `3`. The proof combines Lemma 4.6 at threshold
`ρ^(2/3)`, the cube-root conversion of Claim 4.12, the transfer to the SP sampler of Claim 4.16,
and the absorption of the Claim 4.13 sampling slack. -/
theorem lemma42_rechartDim3_alphaSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartDim3AlphaSoundness F :=
  spErr_bound_rechart_dim3_alphaSmall_canonicalResidual_global (F := F)

/-- Seeded rechart form of Lemma 4.2 in dimension `3`: the hypotheses of
`concreteSPLemma42RechartDim3AlphaSoundness`, where a uniformly random seed `ξ : Ξ` may choose
the Raz–Safra plane table and the prover, while the point assignment is fixed. For each seed the
prover must be constantly equal to an LDF `gG ξ` whose restriction is the plane table `T ξ`. The
permissible list and its counting facts are proved inside. -/
def concreteSPLemma42RechartDim3SeededAlphaSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
      {m r : ℕ} (Cflat : CommonFlat F 3 m)
      (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
      (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
      (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
      RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      Claims.rsLemma46Threshold (F := F) 3 r C c (ρ ^ ((2 : ℝ) / 3)) →
      (∀ _ : (Fin 3 → F) → F,
        ∃ gG : Ξ → LDF F 3 r,
          (∀ ξ : Ξ,
            isPlaneRestriction
              (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
            ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
      ∀ a : (Fin 3 → F) → F,
        Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
          spErr Cflat a (gU sample.1) ρ sample.2) ≤
          C * ρ ^ ((1 : ℝ) / 3)

/-- Seeded rechart form of Lemma 4.2 in dimension `3`. -/
theorem lemma42_rechartDim3_seededAlphaSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartDim3SeededAlphaSoundness F :=
  spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global (F := F)

/-! ### Dimension-`3` rechart form from the Lemma 4.6 threshold alone -/

/-- Rechart form of Lemma 4.2 in dimension `3` from the single threshold condition
`C · rs97ErrorScalePlus < ρ`. Unlike `concreteSPLemma42RechartDim3AlphaSoundness`, there are no
separate `alphaPlus`, field-size or `ρ^(2/3)` threshold hypotheses; they follow from this one.
The Claim 4.13 slack condition and the hypothesis that `gU` is constantly an LDF restricting to
the plane table remain. -/
def concreteSPLemma42RechartDim3ThresholdSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
      (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (gU : SubSpThree F 3 m → LDF F 3 r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
      C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
      (∀ _ : (Fin 3 → F) → F,
        ∃ gG : LDF F 3 r,
          isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
            ∀ ω : SubSpThree F 3 m, gU ω = gG) →
      ∀ a : (Fin 3 → F) → F,
        Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3)

/-- Rechart form of Lemma 4.2 in dimension `3` from the Lemma 4.6 threshold alone. -/
theorem lemma42_rechartDim3_thresholdSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartDim3ThresholdSoundness F :=
  spErr_bound_rechart_dim3_threshold_canonicalResidual_global (F := F)

/-- Seeded version of `concreteSPLemma42RechartDim3ThresholdSoundness`, where a random seed
chooses the plane table and the prover; this is the use of Claim 4.12 under a random plane
assignment in Claim 4.16. -/
def concreteSPLemma42RechartDim3SeededThresholdSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
      {m r : ℕ} (Cflat : CommonFlat F 3 m)
      (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
      (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
      (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
      C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
      (∀ _ : (Fin 3 → F) → F,
        ∃ gG : Ξ → LDF F 3 r,
          (∀ ξ : Ξ,
            isPlaneRestriction
              (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
            ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
      ∀ a : (Fin 3 → F) → F,
        Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
          spErr Cflat a (gU sample.1) ρ sample.2) ≤
          C * ρ ^ ((1 : ℝ) / 3)

/-- Seeded rechart form of Lemma 4.2 in dimension `3` from the Lemma 4.6 threshold alone. -/
theorem lemma42_rechartDim3_seededThresholdSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartDim3SeededThresholdSoundness F :=
  spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global (F := F)

/-- Rechart form of Lemma 4.2 in dimension `3` from the Lemma 4.6 threshold, with the
`O(1/|F|)` slack of Claim 4.13 replaced by the field-size condition `7/|F| ≤ ρ^(1/3)`. -/
def concreteSPLemma42RechartDim3FieldSlackSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
      (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
      (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
      (gU : SubSpThree F 3 m → LDF F 3 r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3) →
      C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
      (∀ _ : (Fin 3 → F) → F,
        ∃ gG : LDF F 3 r,
          isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
            ∀ ω : SubSpThree F 3 m, gU ω = gG) →
      ∀ a : (Fin 3 → F) → F,
        Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3)

/-- Rechart form of Lemma 4.2 in dimension `3` under `7/|F| ≤ ρ^(1/3)`. -/
theorem lemma42_rechartDim3_fieldSlackSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartDim3FieldSlackSoundness F :=
  spErr_bound_rechart_dim3_threshold_fieldSlack_global (F := F)

/-- Seeded version of `concreteSPLemma42RechartDim3FieldSlackSoundness`. -/
def concreteSPLemma42RechartDim3SeededFieldSlackSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
    ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
      {m r : ℕ} (Cflat : CommonFlat F 3 m)
      (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
      (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
      (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3) →
      C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
      (∀ _ : (Fin 3 → F) → F,
        ∃ gG : Ξ → LDF F 3 r,
          (∀ ξ : Ξ,
            isPlaneRestriction
              (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
            ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
      ∀ a : (Fin 3 → F) → F,
        Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
          spErr Cflat a (gU sample.1) ρ sample.2) ≤
          C * ρ ^ ((1 : ℝ) / 3)

/-- Seeded rechart form of Lemma 4.2 in dimension `3` under `7/|F| ≤ ρ^(1/3)`. -/
theorem lemma42_rechartDim3_seededFieldSlackSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartDim3SeededFieldSlackSoundness F :=
  spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global (F := F)

/-- The bound of `lemma42_rechartDim3_alphaSoundness` together with the paper's global
exponent parameter `c_g = 1 / c ∈ (0, 1/2]`. -/
theorem lemma42_rechartDim3_alphaConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ c_g C c : ℝ, 0 < c_g ∧ c_g ≤ 1 / 2 ∧ 0 < C ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r C c (ρ ^ ((2 : ℝ) / 3)) →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : LDF F 3 r,
            isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
              ∀ ω : SubSpThree F 3 m, gU ω = gG) →
        ∀ a : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
            C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases lemma42_rechartDim3_alphaSoundness F with ⟨C, c, hC, hc, hbound⟩
  exact ⟨ppcp49_c_g c, C, c, ppcp49_c_g_pos hc, ppcp49_c_g_le_half hc, hC, hc, hbound⟩

/-- The bound of `lemma42_rechartDim3_thresholdSoundness` together with the paper's global
exponent parameter `c_g = 1 / c ∈ (0, 1/2]`. -/
theorem lemma42_rechartDim3_thresholdConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ c_g C c : ℝ, 0 < c_g ∧ c_g ≤ 1 / 2 ∧ 0 < C ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : LDF F 3 r,
            isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
              ∀ ω : SubSpThree F 3 m, gU ω = gG) →
        ∀ a : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
            C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases lemma42_rechartDim3_thresholdSoundness F with ⟨C, c, hC, hc, hbound⟩
  exact ⟨ppcp49_c_g c, C, c, ppcp49_c_g_pos hc, ppcp49_c_g_le_half hc, hC, hc, hbound⟩

/-- The bound of `lemma42_rechartDim3_fieldSlackSoundness` together with the paper's global
exponent parameter `c_g = 1 / c ∈ (0, 1/2]`. This is the form closest to the paper's use of
Claim 4.13, where the slack is `O(1/|F|) ≤ ρ^(1/3)`. -/
theorem lemma42_rechartDim3_fieldSlackConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ c_g C c : ℝ, 0 < c_g ∧ c_g ≤ 1 / 2 ∧ 0 < C ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3) →
        C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : LDF F 3 r,
            isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
              ∀ ω : SubSpThree F 3 m, gU ω = gG) →
        ∀ a : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat a gU ρ ω) ≤
            C * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases lemma42_rechartDim3_fieldSlackSoundness F with ⟨C, c, hC, hc, hbound⟩
  exact ⟨ppcp49_c_g c, C, c, ppcp49_c_g_pos hc, ppcp49_c_g_le_half hc, hC, hc, hbound⟩

end

end SubspaceVsPoint
end
end PCP.DFKRS
