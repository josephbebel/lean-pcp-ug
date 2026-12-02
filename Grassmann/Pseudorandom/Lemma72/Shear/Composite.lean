import Grassmann.Pseudorandom.Lemma72.RoleSupport.PaperRolesNormalFormEquiv
import Grassmann.Pseudorandom.Lemma72.Kernel.FullAssignmentCovariance
import Grassmann.Pseudorandom.Eq30.StaticBatch.Linear

/-!
# Lemma 7.2: linear packaging of the source composites

`notes/Grassmann.Pseudorandom/20260805f.md` (Q13) states the supported four-copy
Poisson mechanism `supportedFourPullbackPoisson`
(`MainTheorem/Lemma72/SupportedPoisson.lean`) in terms of four linear maps
`Φᵢ : U → Zᵢ`, represented by their transposes `Aᵢ : (κᵢ → F2) →ₗ[F2] (ι → F2)`
acting via `tupleLinearMapAction`.  The concrete Term-1 source composites
producing `pt1,…,pt4` in `sourceSharedSupportNormalForm`
(`JointShearedPartialFourierSquares.lean`) are built from
`termOneFixedPrefixPQBatchShear`, `termOneStaticOuterEquiv`,
`staticAssignmentOfBatches`, and `semanticRawSplitAssignmentEquiv`.  This file
records, for each of these four constructions, whether it is genuinely LINEAR
(as opposed to affine with a nonzero constant term).

## Verdict

All four are exactly F2-**linear**, not affine.  None introduces a
case-independent nonzero constant; every one is built either from vector
addition alone or from pure index/coordinate relabeling (a permutation of
`Pi`/`Prod` structure, which is automatically linear).  The explicit `0`
arguments seen at call sites (`staticAssignmentOfBatches data V outer
gammaBar1 0 sheared.1.2 0` and similar) are ordinary evaluations of an
already-linear map at a point where some argument *blocks* are set to zero;
this is a linear specialization (restricting a jointly-linear map to a
coordinate subspace of its domain), not an affine shift, and does not
introduce a constant term.

* `termOneFixedPrefixPQBatchShearFun` (`RoleSupportMachinery.lean`): built
  entirely from `+` (an elementary shear/row-operation, matching its proven
  involutivity). Packaged below as a genuine `LinearEquiv`.
* `staticAssignmentOfBatches` (`Eq30/StaticBatches.lean`): definitionally
  `(cleanKStaticBatchAssignmentEquiv …).symm` applied to a pure tupling of its
  five arguments.  `Fourier/StaticPQ/BatchLinear.lean` already proves the
  *same* underlying map is the coercion of a genuine `F2`-`LinearEquiv`
  (`cleanKStaticBatchLinearEquiv`, via `cleanKStaticBatchLinearEquiv_symm_apply`
  and `cleanKStaticBatchAssignmentEquiv_symm_add`).  Bridged below.
* `semanticRawSplitAssignmentEquiv` (`FullAssignmentCovariance.lean`): already
  proved (in that same file) to equal `rawSplitAssignmentEquiv` applied to
  `tupleLinearMapAction (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap`
  of the assembled semantic assignment — i.e. it is *by construction* a
  `tupleLinearMapAction` of a genuine `LinearEquiv`
  (`Basis26.NormalForm.form18ToBasis26CoordinateEquiv`) composed with the pure
  static/live splitting equivalence `rawSplitAssignmentEquiv`, which that file
  already proves additive (`rawSplitAssignmentEquiv_add`).  Composed below.
* `termOneStaticOuterEquiv` (`OuterSplit.lean`): built purely from
  `Equiv.arrowCongr _ (Equiv.refl V)`, `Equiv.sumArrowEquivProdArrow`, and a
  hand-written reordering `Equiv`, none of which perform any value-level
  combination (only index relabeling/regrouping). It is therefore also
  linear, by the same general principle used by `cleanKStaticBatchLinearEquiv`
  for the structurally analogous `cleanKStaticBatchAssignmentEquiv`; packaging
  it as an explicit `LinearEquiv` is supplied below by
   `termOneStaticOuterEquivLinear`, with its evaluation and additivity laws.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The fixed-common-coordinate batch shear is additive: it is built entirely
from vector addition, with no case-independent constant term. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [AddCommGroup V]
    (batch1 batch2 : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V (batch1 + batch2) =
      MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch1 +
        MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch2 := by
  rcases batch1 with ⟨⟨⟨first1, third1⟩, deltaP1⟩, deltaQ1⟩
  rcases batch2 with ⟨⟨⟨first2, third2⟩, deltaP2⟩, deltaQ2⟩
  simp only [MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun, Prod.mk_add_mk]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) ?_
  · funext coordinate
    rcases coordinate with w | omega
    · rfl
    · show (first1 + first2) (Sum.inr omega) + (third1 + third2) (Sum.inr omega) =
          (first1 (Sum.inr omega) + third1 (Sum.inr omega)) +
            (first2 (Sum.inr omega) + third2 (Sum.inr omega))
      simp only [Pi.add_apply]
      abel
  · funext delta
    show (deltaP1 + deltaP2) delta + (deltaQ1 + deltaQ2) delta =
        (deltaP1 delta + deltaQ1 delta) + (deltaP2 delta + deltaQ2 delta)
    simp only [Pi.add_apply]
    abel

/-- The fixed-common-coordinate batch shear commutes with `F2`-scalar
multiplication, by the ordinary module distributive law `smul_add` (no
characteristic-two case split is needed). -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_smul
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [AddCommGroup V] [Module F2 V]
    (c : F2) (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V (c • batch) =
      c • MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch := by
  rcases batch with ⟨⟨⟨first, third⟩, deltaP⟩, deltaQ⟩
  simp only [MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun, Prod.smul_mk]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) ?_
  · funext coordinate
    rcases coordinate with w | omega
    · rfl
    · show c • first (Sum.inr omega) + c • third (Sum.inr omega) =
          c • (first (Sum.inr omega) + third (Sum.inr omega))
      rw [smul_add]
  · funext delta
    show c • deltaP delta + c • deltaQ delta = c • (deltaP delta + deltaQ delta)
    rw [smul_add]

/-- `termOneFixedPrefixPQBatchShearFun`, packaged as a genuine `F2`-linear
map. -/
def MainTheorem.Eq30.termOneFixedPrefixPQBatchShearLinearMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V] [Module F2 V] :
    MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →ₗ[F2]
      MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V where
  toFun := MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V
  map_add' := MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_add data
  map_smul' := MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_smul data

/-- The fixed-common-coordinate batch shear as a genuine `F2`-`LinearEquiv`
(it is a linear involution). This upgrades the existing plain `Equiv`
`termOneFixedPrefixPQBatchShear` with its linear structure. -/
def MainTheorem.Eq30.termOneFixedPrefixPQBatchShearLinearEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V] [Module F2 V] :
    MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V ≃ₗ[F2]
      MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V :=
  LinearEquiv.ofLinearMap
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchShearLinearMap data V)
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchShearLinearMap data V)
    (by
      apply LinearMap.ext
      intro batch
      exact MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_involutive data V batch)
    (by
      apply LinearMap.ext
      intro batch
      exact MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_involutive data V batch)

/-- The linear-equivalence packaging of the batch shear has the same
underlying map as the plain `Equiv` `termOneFixedPrefixPQBatchShear`. -/
@[simp] theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShearLinearEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [AddCommGroup V] [Module F2 V]
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearLinearEquiv data V batch =
      MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V batch := by
  rfl

/-- `staticAssignmentOfBatches`, jointly in its five batch arguments, is
literally `(cleanKStaticBatchLinearEquiv …).symm` applied to their pure
tupling: it is a genuine `F2`-linear reconstruction, not an affine one.  In
particular the explicit `0` arguments used at Term-1 call sites (e.g.
`staticAssignmentOfBatches data V outer gammaBar1 0 sheared.1.2 0`) are linear
specializations at a zero coordinate block, not affine shifts. -/
theorem MainTheorem.Eq30.staticAssignmentOfBatches_eq_cleanKStaticBatchLinearEquiv_symm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ =
      (cleanKStaticBatchLinearEquiv
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
          V).symm
        (((((outer, gammaBarValues), psiValues), deltaP), deltaQ)) := by
  unfold MainTheorem.Eq30.staticAssignmentOfBatches
  rw [cleanKStaticBatchLinearEquiv_symm_apply]

-- `staticAssignmentOfBatches`'s joint additivity in its five batch arguments
-- is already proved as `MainTheorem.Eq30.staticAssignmentOfBatches_add`
-- (`MainTheorem/Eq30/StaticBatchCharacter.lean`); reused directly below.

/-- `semanticRawSplitAssignmentEquiv` is additive, hence `F2`-linear: it is a
composite of `tupleLinearMapAction` of the genuine `LinearEquiv`
`data.form18ToBasis26CoordinateEquiv hnormal` (additive by
`tupleLinearMapAction_add`) with the pure static/live splitting equivalence
`rawSplitAssignmentEquiv` (additive by `rawSplitAssignmentEquiv_add`). -/
theorem MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (a b : HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal (a + b) =
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal a).1 +
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal b).1,
        (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal a).2 +
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal b).2) := by
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply,
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply,
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  have hsum : Sum.elim (a + b).1 (a + b).2 =
      Sum.elim a.1 a.2 + Sum.elim b.1 b.2 := by
    funext x
    rcases x with x | x <;> rfl
  rw [hsum, tupleLinearMapAction_add]
  exact MainTheorem.Eq30.rawSplitAssignmentEquiv_add data _ _

/-!
### `termOneStaticOuterEquiv`: packaged as a genuine `LinearEquiv`

`termOneStaticOuterEquiv` never performs a value-level `+`; it is built
entirely from `Equiv.arrowCongr _ (Equiv.refl V)`, `Equiv.sumArrowEquivProdArrow`,
`Equiv.prodCongr`, and a hand-written `Prod`/`Sum` regrouping `Equiv` — all
pure coordinate relabelings/regroupings with no value combination.

A direct `rfl` (and `decide`) attempt at `termOneStaticOuterEquiv (a+b) =
termOneStaticOuterEquiv a + termOneStaticOuterEquiv b` was tried and FAILS:
`simp only [termOneStaticOuterEquiv]`/`unfold` show the two sides do unfold to
syntactically parallel but not kernel-defeq trees. This is because
`termOneStaticOuterEquiv` (and the index-level equivalences
`termOneStaticCoreEquiv`/`termOneStaticCountEquiv`/`termOneRemovedRowEquiv` it
is built from) are `def`s elaborated in *tactic mode* (`:= by let … exact …`);
comparing `f (a+b)` against `f a + f b` for an abstract `Equiv` composite forces
the kernel to push `+` through every `match`/`Sum.elim` arm of that tactic
term, which does not reduce by `rfl` for abstract (non-constructor) `a`, `b`.

The fix used below mirrors `cleanKStaticBatchLinearEquiv`
(`Fourier/StaticPQ/BatchLinear.lean`): reconstruct the *same* combinator
skeleton from scratch using `LinearEquiv.piCongrLeft'`/
`LinearEquiv.sumPiEquivProdPi`/`LinearEquiv.prodCongr` in place of
`Equiv.arrowCongr`/`Equiv.sumArrowEquivProdArrow`/`Equiv.prodCongr`. The
*bridge* lemma comparing the new `LinearEquiv`'s `toFun` against
`termOneStaticOuterEquiv`'s `toFun` (an ordinary equality of two definitions of
the same map, at a FIXED point, not an additivity statement) closes by plain
`rfl`, exactly as `cleanKStaticBatchLinearEquiv_apply` does; additivity then
follows for free from `map_add` of the packaged `LinearEquiv`, without ever
asking the kernel to distribute `+` through the raw combinator tree.
-/

/-- Linear version of `termOneStaticCountEquiv`: the geometric block sizes in
`FinalStaticOuter` and the numeric normal-form counts differ only by index
relabelings (`finCongr`/`Equiv.sumCongr`), packaged here as `F2`-linear
`Pi`-reindexings. -/
def MainTheorem.Eq30.termOneStaticCountEquivLinear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V] :
    MainTheorem.Eq30.FinalStaticOuter data V ≃ₗ[F2]
      CleanKStaticOuterAssignment V data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.omega1 data.HN.carriers.omega2
        data.HN.carriers.gamma data.HN.carriers.w := by
  let coreIndex :=
    Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr
            (finCongr data.countsMatch.g_eq.symm)
            (finCongr data.countsMatch.rRows_eq.symm))
          (finCongr data.countsMatch.v_eq.symm))
        (finCongr data.countsMatch.gamma_eq.symm))
      (finCongr data.countsMatch.w_eq.symm)
  let omegaIndex := Equiv.sumCongr
    (finCongr data.countsMatch.omega1_eq.symm)
    (finCongr data.countsMatch.omega2_eq.symm)
  exact LinearEquiv.prodCongr
    (LinearEquiv.prodCongr
      (LinearEquiv.piCongrLeft' F2 (fun _ => V) coreIndex)
      (LinearEquiv.piCongrLeft' F2 (fun _ => V) omegaIndex))
    (LinearEquiv.piCongrLeft' F2 (fun _ => V) omegaIndex)

/-- The linear version of `termOneStaticCountEquiv` has the same underlying
map. -/
@[simp] theorem MainTheorem.Eq30.termOneStaticCountEquivLinear_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V) :
    MainTheorem.Eq30.termOneStaticCountEquivLinear data V outer =
      MainTheorem.Eq30.termOneStaticCountEquiv data V outer := by
  rfl

/-- The exact three-way outer-variable split used before Lemma A.5, packaged
as a genuine `F2`-`LinearEquiv`.  Same combinator skeleton as
`termOneStaticOuterEquiv`, rebuilt with `LinearEquiv.piCongrLeft'`/
`LinearEquiv.sumPiEquivProdPi`/`LinearEquiv.prodCongr` in place of the plain
`Equiv` analogues, plus a hand-written `Prod`/`Sum` regrouping whose
`map_add'`/`map_smul'` fields hold by `rfl` (elementwise `Pi`/`Prod`
addition). -/
def MainTheorem.Eq30.termOneStaticOuterEquivLinear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V] :
    MainTheorem.Eq30.FinalStaticOuter data V ≃ₗ[F2]
      (((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
        (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)) := by
  let Common := MainTheorem.Eq30.TermOneCommonOuterIndex data
  let FirstCore := Fin data.HN.carriers.r13 ⊕ Fin data.HN.carriers.v
  let Omega := Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2
  let core :=
    (LinearEquiv.piCongrLeft' F2 (fun _ => V)
      (MainTheorem.Eq30.termOneStaticCoreEquiv data)).trans
      ((LinearEquiv.sumPiEquivProdPi F2 _ _ (fun _ => V)).trans
        (LinearEquiv.prodCongr (LinearEquiv.sumPiEquivProdPi F2 _ _ (fun _ => V))
          (LinearEquiv.refl F2 _)))
  let split :=
    (MainTheorem.Eq30.termOneStaticCountEquivLinear data V).trans
      (LinearEquiv.prodCongr
        (LinearEquiv.prodCongr core (LinearEquiv.refl F2 (Omega → V)))
        (LinearEquiv.refl F2 (Omega → V)))
  -- `reorder` is assembled as a chain of genuine `LinearEquiv`s
  -- (`prodAssoc`/`prodProdProdComm`/`sumPiEquivProdPi.symm`) rather than a
  -- hand-rolled `Equiv`-style anonymous structure: additivity is then
  -- automatic from composing `LinearEquiv`s, with no `map_add'`/`map_smul'`
  -- proof obligation to discharge directly (those closed by `rfl` for the
  -- `Prod`-only regrouping in `BatchLinear.lean`, but genuinely fail by
  -- `rfl` once a fresh `sumPiEquivProdPi.symm`/`Sum.rec` is introduced, since
  -- `Pi` addition does not distribute through an unapplied `Sum.rec` by
  -- kernel defeq).
  let assocOuter :=
    LinearEquiv.prodAssoc F2
      (((Common → V) × (FirstCore → V)) × (Fin data.HN.carriers.w → V))
      (Omega → V) (Omega → V)
  let assocABC :=
    LinearEquiv.prodCongr
      (LinearEquiv.prodAssoc F2 (Common → V) (FirstCore → V)
        (Fin data.HN.carriers.w → V))
      (LinearEquiv.refl F2 ((Omega → V) × (Omega → V)))
  let assocIn :=
    LinearEquiv.prodAssoc F2 (Common → V)
      ((FirstCore → V) × (Fin data.HN.carriers.w → V))
      ((Omega → V) × (Omega → V))
  let swap :=
    LinearEquiv.prodCongr (LinearEquiv.refl F2 (Common → V))
      (LinearEquiv.prodProdProdComm F2 (FirstCore → V)
        (Fin data.HN.carriers.w → V) (Omega → V) (Omega → V))
  let assocOut :=
    (LinearEquiv.prodAssoc F2 (Common → V)
      ((FirstCore → V) × (Omega → V))
      ((Fin data.HN.carriers.w → V) × (Omega → V))).symm
  let combine :=
    LinearEquiv.prodCongr
      (LinearEquiv.prodCongr (LinearEquiv.refl F2 (Common → V))
        (LinearEquiv.sumPiEquivProdPi F2 FirstCore Omega (fun _ => V)).symm)
      (LinearEquiv.sumPiEquivProdPi F2 (Fin data.HN.carriers.w) Omega
        (fun _ => V)).symm
  let reorder :=
    assocOuter.trans (assocABC.trans (assocIn.trans
      (swap.trans (assocOut.trans combine))))
  exact split.trans reorder

/-- The linear-equivalence packaging of the outer split has the same
underlying map as the plain `Equiv` `termOneStaticOuterEquiv`. -/
@[simp] theorem MainTheorem.Eq30.termOneStaticOuterEquivLinear_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V) :
    MainTheorem.Eq30.termOneStaticOuterEquivLinear data V outer =
      MainTheorem.Eq30.termOneStaticOuterEquiv data V outer := by
  rfl

/-- `termOneStaticOuterEquiv` is additive, hence `F2`-linear: this is the
`map_add` of `termOneStaticOuterEquivLinear`, transported through the bridge
lemma above rather than proved by unfolding the raw combinator tree. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (a b : MainTheorem.Eq30.FinalStaticOuter data V) :
    MainTheorem.Eq30.termOneStaticOuterEquiv data V (a + b) =
      MainTheorem.Eq30.termOneStaticOuterEquiv data V a +
        MainTheorem.Eq30.termOneStaticOuterEquiv data V b := by
  rw [← MainTheorem.Eq30.termOneStaticOuterEquivLinear_apply,
    ← MainTheorem.Eq30.termOneStaticOuterEquivLinear_apply,
    ← MainTheorem.Eq30.termOneStaticOuterEquivLinear_apply, map_add]

/-- `termOneStaticOuterEquiv`'s inverse is likewise `F2`-linear, needed
because `sourceSharedSupportNormalForm` applies `.symm` to assemble `outer`. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (a b :
      ((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
        (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)) :
    (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm (a + b) =
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm a +
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm b := by
  have hpt : ∀ x :
      ((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
        (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V),
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm x =
        (MainTheorem.Eq30.termOneStaticOuterEquivLinear data V).symm x := by
    intro x
    apply (MainTheorem.Eq30.termOneStaticOuterEquivLinear data V).injective
    rw [MainTheorem.Eq30.termOneStaticOuterEquivLinear_apply]
    simp
  rw [hpt, hpt, hpt, map_add]

/-!
### `termOneCommonOuterEquivPrefix`: packaged as a genuine `LinearEquiv`

`sourceSharedSupportNormalForm` (`JointShearedPartialFourierSquares.lean`)
also builds `outer` from `(termOneCommonOuterEquivPrefix data V).symm common`,
so this fifth construction's linearity was a real gap left open by the
`2026-08-05 (I)`/`(J)` audit above (which only covered the four constructions
listed in the module docstring). `termOneCommonOuterEquivPrefix`
(`RoleSupportMachinery.lean`) is built purely from `Equiv.arrowCongr indexEquiv
(Equiv.refl V)` for an index-only equivalence `indexEquiv` assembled from
`Equiv.sumCongr`/`finSumFinEquiv`/`finCongr` — no value-level combination at
all — so it is `F2`-linear by the same `LinearEquiv.piCongrLeft'` principle as
`termOneStaticCountEquivLinear`. -/
def MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V] :
    (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ≃ₗ[F2]
      HVertex (Fin (termOneD1PrefixLength data)) V :=
  let indexEquiv :
      MainTheorem.Eq30.TermOneCommonOuterIndex data ≃
        Fin (termOneD1PrefixLength data) :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
      finSumFinEquiv).trans
        (finCongr
          (MainTheorem.Eq30.termOnePrefixLength_eq_commonOuterCount
            data).symm)
  LinearEquiv.piCongrLeft' F2 (fun _ => V) indexEquiv

/-- The linear-equivalence packaging of `termOneCommonOuterEquivPrefix` has
the same underlying map as the plain `Equiv`. -/
@[simp] theorem MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V) :
    MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear data V common =
      MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V common := by
  rfl

/-- `termOneCommonOuterEquivPrefix` is additive, hence `F2`-linear: `map_add`
of the packaged `LinearEquiv`, transported through the bridge lemma above. -/
theorem MainTheorem.Eq30.termOneCommonOuterEquivPrefix_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (a b : MainTheorem.Eq30.TermOneCommonOuterIndex data → V) :
    MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V (a + b) =
      MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V a +
        MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V b := by
  rw [← MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear_apply,
    ← MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear_apply,
    ← MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear_apply, map_add]

/-- `termOneCommonOuterEquivPrefix`'s inverse is likewise `F2`-linear (the
`LinearEquiv.symm` of the packaged equivalence), needed because
`sourceSharedSupportNormalForm` applies `.symm` at the fold's `common`
coordinate. -/
theorem MainTheorem.Eq30.termOneCommonOuterEquivPrefix_symm_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (a b : HVertex (Fin (termOneD1PrefixLength data)) V) :
    (MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm (a + b) =
      (MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm a +
        (MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm b := by
  have hpt : ∀ x : HVertex (Fin (termOneD1PrefixLength data)) V,
      (MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm x =
        (MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear data V).symm x := by
    intro x
    apply (MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear data V).injective
    rw [MainTheorem.Eq30.termOneCommonOuterEquivPrefixLinear_apply]
    simp
  rw [hpt, hpt, hpt, map_add]

end Grassmann.Pseudorandom
