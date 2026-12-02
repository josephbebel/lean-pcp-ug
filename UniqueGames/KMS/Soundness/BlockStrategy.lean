import UniqueGames.KMS.Block.Completeness
import UniqueGames.KMS.Soundness.FixedQuestion
import UniqueGames.KMS.Soundness.Parameters
import UniqueGames.KMS.Outer.Soundness
import UniqueGames.KMS.Soundness.ColoringBridge

/-!
# KMS: prover strategies from a global block assignment

This file carries out the last step of the soundness analysis of the Khot–Minzer–Safra (KMS)
reduction (Section 5 of the paper): from a global list assignment on the block game it builds
explicit strategies for the two provers of the outer points game and bounds their value
`pointsValue` from below. The Grassmann parameters and their numerical hypotheses are explicit
arguments; `exists_points_strategy_of_globalBlockListAssignment_of_GrassmannMain2_numeric`
chooses them from `GrassmannMain2`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom
open GlobalColoring
open UniqueGames.KMS.TransitiveGame Grassmann

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E]
variable {k : ℕ}

/-- The first prover's strategy determined by a global block assignment `(Assigned, F)`: on
an equation tuple `U` and a question `Q` it plays `blockLuckyStrategyFirst` for the lists `F U`
restricted to the fiber of `Assigned` over `U`, with threshold `C`. -/
noncomputable def globalBlockStrategyFirst
    {inst : ThreeLin ι E} {ell q k : ℕ}
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) (C : ℝ) :
    Finset E → GrVertex q (Space ι) → Space ι :=
  fun U Q => blockLuckyStrategyFirst
    (fun U v => blockSupportFilter (globalBlockFiber Assigned U) (F U) v)
    C U Q

/-- The second prover's strategy determined by a global block assignment `(Assigned, F)`: the
`i`-th of the `decodedAnswerCount j C` decoded answers (`coordinateDecodedAnswerStrategySecond`)
on the fibers of `Assigned`, with threshold `C / 4`. -/
noncomputable def globalBlockStrategySecond
    {inst : ThreeLin ι E} {ell q k j : ℕ}
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) (C : ℝ)
    (i : Fin (decodedAnswerCount j C)) :
    Finset ι → GrVertex q (Space ι) → Space ι :=
  coordinateDecodedAnswerStrategySecond (decodedAnswerCount j C)
    (fun U => globalBlockFiber Assigned U) F (C / 4) i

open Boolean
open Classical in
/-- A lower bound on `pointsValue` for strategies built from a list assignment `F` on a
support `S` equal to the fibers of `Assigned`: if `F` respects the `FoldRel` matching, a `d`
fraction of the legitimate tuples are good, and on each good tuple the intersection of the lucky,
smooth and transverse advice events has probability at least `a`, then some
second-prover index `i` achieves value at least
`d · a · (C/4) · (1 - 2^q / 2^k) · C / (8j)`. The support is kept abstract in the statement;
`hS` identifies it with the fibers of `Assigned`. -/
theorem exists_points_strategy_of_globalBlockListAssignment_abstract
    {inst : ThreeLin ι E} {β : ℝ} {j ell q k : ℕ} {d C a : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (S : BlockSupport (inst := inst) ell k)
    (hS : ∀ U, S U = globalBlockFiber Assigned U)
    (hFglobal : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U →
      aVertexBlockVertex b ∈ globalBlockFiber Assigned b.U → ∀ f,
      f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    (hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j)
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hGoodDensity : d * ((legitTuples inst k).card : ℝ) ≤
      (Good.card : ℝ))
    (hj : 0 < j) (hd : 0 ≤ d)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hqell : q < ell) (hellk : ell ≤ k)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32)
    (herror : ∀ U ∈ Good,
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        C / 2)
    (ha0 : 0 ≤ a)
    (ha : ∀ U ∈ Good,
      a ≤ adviceEventExp inst β q U
        (fun Q =>
          (blockLucky U (blockSupportFilter (S U) (F U)) C Q ∧
            Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥))
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ i : Fin (decodedAnswerCount j C),
      d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (C / (8 * (j : ℝ))) ≤
        pointsValue inst β q k
          (spanAdviceStrategyFirst
            (fun U Q => blockLuckyStrategyFirst
              (fun U v => blockSupportFilter (S U) (F U) v) C U Q))
          (spanAdviceStrategySecond
            (coordinateDecodedAnswerStrategySecond
              (decodedAnswerCount j C) S F (C / 4) i)) := by
  have hF : blockRestrictedListCovariance S F :=
    blockRestrictedListCovariance_of_foldRel hthin S F (by
      intro a b hrel ha hb f
      exact hFglobal hrel
        (by simpa [hS a.U] using ha) (by simpa [hS b.U] using hb) f)
  let hbase := exists_luckySmooth_points_strategy
    (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
    (C := C) (a := a) (d := d) (S := S) (F := F)
  exact hbase hβ0 hβ1 hF hcard hj hC0 hC1 hqell hellk hden Good hGood hd
    hGoodDensity herror ha0 ha hlegit

open Boolean
open Classical in
/-- The bound of `exists_points_strategy_of_globalBlockListAssignment_abstract` with the support
taken to be the fibers of `Assigned`, stated for `globalBlockStrategyFirst` and
`globalBlockStrategySecond`. -/
theorem exists_points_strategy_of_globalBlockListAssignment_canonical
    {inst : ThreeLin ι E} {β : ℝ} {j ell q k : ℕ} {d C a : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hFglobal : ∀ {a b : AVertex inst k ell} (hrel : FoldRel a b),
      aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U →
      aVertexBlockVertex b ∈ globalBlockFiber Assigned b.U → ∀ f,
      f ∈ F a.U (aVertexBlockVertex a) ↔
        aVertex_blockColorEquiv hthin a b hrel f ∈
          F b.U (aVertexBlockVertex b))
    (hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j)
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hGoodDensity : d * ((legitTuples inst k).card : ℝ) ≤
      (Good.card : ℝ))
    (hj : 0 < j) (hd : 0 ≤ d)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hqell : q < ell) (hellk : ell ≤ k)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32)
    (herror : ∀ U ∈ Good,
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        C / 2)
    (ha0 : 0 ≤ a)
    (ha : ∀ U ∈ Good,
      a ≤ adviceEventExp inst β q U
        (fun Q =>
          (blockLucky U
              (blockSupportFilter (globalBlockFiber Assigned U) (F U)) C Q ∧
            Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥))
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ i : Fin (decodedAnswerCount j C),
      d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (C / (8 * (j : ℝ))) ≤
        pointsValue inst β q k
          (spanAdviceStrategyFirst (globalBlockStrategyFirst Assigned F C))
          (spanAdviceStrategySecond (globalBlockStrategySecond Assigned F C i)) := by
  let S : BlockSupport (inst := inst) ell k :=
    fun U => globalBlockFiber Assigned U
  have hF : blockRestrictedListCovariance S F :=
    blockRestrictedListCovariance_of_foldRel hthin S F (by
      intro a b hrel ha hb f
      exact hFglobal hrel (by simpa [S] using ha) (by simpa [S] using hb) f)
  have hresult := exists_luckySmooth_points_strategy
    (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
    (d := d) (C := C) (a := a) hβ0 hβ1 S F hF hcard hj hC0 hC1
    hqell hellk hden Good hGood hd hGoodDensity herror ha0 ha hlegit
  unfold globalBlockStrategyFirst globalBlockStrategySecond
  simpa [S] using hresult

open Boolean
open Classical in
/-- The bound of `exists_points_strategy_of_globalBlockListAssignment_canonical` for a
`(j, δ)` global block list assignment (`IsGlobalBlockListAssignment`), with density `d = δ / 2`
of good tuples. -/
theorem exists_points_strategy_of_globalBlockListAssignment
    {inst : ThreeLin ι E} {β : ℝ} {j ell q k : ℕ} {δ C a : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hAssignment : IsGlobalBlockListAssignment (inst := inst) (j := j)
      hthin δ Assigned F)
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hGoodDensity : δ / 2 * ((legitTuples inst k).card : ℝ) ≤
      (Good.card : ℝ))
    (hj : 0 < j) (hδ : 0 < δ)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hqell : q < ell) (hellk : ell ≤ k)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32)
    (herror : ∀ U ∈ Good,
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        C / 2)
    (ha0 : 0 ≤ a)
    (ha : ∀ U ∈ Good,
      a ≤ adviceEventExp inst β q U
        (fun Q =>
          (blockLucky U
              (blockSupportFilter (globalBlockFiber Assigned U) (F U)) C Q ∧
            Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥))
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ i : Fin (decodedAnswerCount j C),
      (δ / 2) * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (C / (8 * (j : ℝ))) ≤
        pointsValue inst β q k
          (spanAdviceStrategyFirst (globalBlockStrategyFirst Assigned F C))
          (spanAdviceStrategySecond (globalBlockStrategySecond Assigned F C i)) := by
  let S : BlockSupport (inst := inst) ell k :=
    fun U => globalBlockFiber Assigned U
  have hF : blockRestrictedListCovariance S F :=
    blockRestrictedListCovariance_of_foldRel hthin S F (by
      intro a b hrel ha hb f
      exact hAssignment.2.2.2.2.1 hrel
        (by simpa [S] using ha) (by simpa [S] using hb) f)
  have hd : 0 ≤ δ / 2 := by linarith
  have hresult := exists_luckySmooth_points_strategy
    (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
    (d := δ / 2) (C := C) (a := a) hβ0 hβ1 S F hF hAssignment.2.2.1
    hj hC0 hC1 hqell hellk hden Good hGood hd hGoodDensity herror ha0 ha hlegit
  unfold globalBlockStrategyFirst globalBlockStrategySecond
  simpa [S] using hresult

open Boolean Grassmann
open Classical in
/-- The lower bound on the provers' success probability in the soundness analysis (Section 5.3 of
the paper) for a global block list assignment, assuming `GrassmannMain2`: there are parameters `q`, `C`, `α` and
thresholds `ell₀`, `θ`, `k₀`, `n₀` such that, whenever `ell ≥ ell₀`, `k ≥ k₀`, `n₀ ≤ 2k` and
`√β · k^{1/4} ≤ θ`, some pair of strategies has `pointsValue` at least the positive quantity
`(δ/2) · (α ell / 2) · (C/4) · (1 - 2^q / 2^k) · C / (8j)`. The thresholds are chosen for the
given `ell` and `k`, and the positivity of the coefficient is part of the conclusion. -/
theorem exists_points_strategy_of_globalBlockListAssignment_of_GrassmannMain2_numeric
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {β : ℝ} {j ell k : ℕ} {δ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hAssignment : IsGlobalBlockListAssignment (inst := inst) (j := j)
      hthin δ Assigned F)
    (hj : 1 ≤ j) (hδ : 0 < δ)
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ q : ℕ, ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      ∃ θ : ℝ, ∃ k₀ : ℕ, ∃ n₀ : ℕ,
          0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
          0 < θ ∧
          (ell₀ ≤ ell →
            k₀ ≤ k →
            n₀ ≤ 2 * k →
            Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
            ∃ s₁ : Finset E → Advice ι q → Space ι,
              ∃ s₂ : Finset ι → Advice ι q → Space ι,
              0 < (δ / 2) *
                  ((α ell / 2) * (C / 4) *
                    (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                  (C / (8 * (j : ℝ))) ∧
                (δ / 2) *
                    ((α ell / 2) * (C / 4) *
                      (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                    (C / (8 * (j : ℝ))) ≤
                pointsValue inst β q k s₁ s₂) := by
  have hδhalf : 0 < δ / 2 := by linarith
  obtain ⟨q, C, hC0, hC1, α, hα, ellMain, hellMain⟩ :=
    exists_commonGrassmann_blockLuckyWindow
      (hMain2 := hMain2) (inst := inst) (j := j) (k := k)
      (δ := δ / 2) hj hδhalf
  have hαell : 0 < α ell := (hα ell).1
  obtain ⟨ellNum, hellNum⟩ :=
    exists_kms_soundness_parameter_regime
      (α := α ell) (C := C) hαell hC0 hC1 j q
  obtain ⟨kPow, hkPow⟩ :=
    exists_pow_div_le q (ε := α ell / 24) (by positivity)
  let ell₀ : ℕ := max ellMain ellNum
  by_cases hEll : ell₀ ≤ ell
  · have hEllMain : ellMain ≤ ell :=
      le_trans (le_max_left _ _) hEll
    have hEllNum : ellNum ≤ ell :=
      le_trans (le_max_right _ _) hEll
    obtain ⟨nMain, hMainN⟩ := hellMain ell hEllMain
    obtain ⟨θRaw, hθRaw, kNum, hNum⟩ := hellNum ell hEllNum
    let θ : ℝ := min θRaw (1 / 2)
    have hθ : 0 < θ := by
      dsimp [θ]
      exact lt_min hθRaw (by norm_num)
    let k₀ : ℕ := max kNum (max ell (max nMain kPow))
    refine ⟨q, C, α, ell₀, θ, k₀, nMain, hC0, hC1, hα, hθ, ?_⟩
    intro _ hk₀ hn₀ hscale
    have hkNum : kNum ≤ k := by
      exact le_trans (le_max_left _ _) hk₀
    have hellk : ell ≤ k := by
      exact le_trans
        (le_trans (le_max_left _ _)
          (le_max_right kNum (max ell (max nMain kPow)))) hk₀
    have hkPowBound : kPow ≤ k := by
      exact le_trans
        (le_trans
          (le_trans (le_max_right nMain kPow)
            (le_max_right ell (max nMain kPow)))
          (le_max_right kNum (max ell (max nMain kPow)))) hk₀
    have hscaleRaw :
        Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θRaw := by
      exact le_trans (by simpa [θ] using hscale) (min_le_left _ _)
    have hscaleHalf :
        Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
      exact le_trans (by simpa [θ] using hscale) (min_le_right _ _)
    have hNum' := hNum k hkNum β hβ0 hβ1 hscaleRaw
    have hell1 : 1 ≤ ell := hNum'.1.1
    have hqell : q < ell := hNum'.1.2.1
    have hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 :=
      hNum'.1.2.2
    have hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8 := hNum'.2.1
    have herror := hNum'.2.2.1
    have hell2k : ell ≤ 2 * k := by omega
    obtain ⟨Good, hGoodSubset, hGoodDensity, hLocal, _, _⟩ :=
      exists_good_globalBlockListAssignment
        (inst := inst) hthin hell2k hδ Assigned F hAssignment
    have hGood : ∀ U ∈ Good, U ∈ legitTuples inst k := by
      intro U hU
      exact hGoodSubset hU
    have herrorGood : ∀ U ∈ Good,
        (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
            2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
          C / 2 := by
      intro U hU
      have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
      simpa [hcardU] using herror
    let W : Finset E → Submodule F2 (Space ι) := fun U =>
      Classical.choose (exists_block_complement (inst := inst) U)
    have hWH : ∀ U,
        W U ⊔ (inst.sideCondition U).H = inst.varSpace U := by
      intro U
      dsimp [W]
      exact (Classical.choose_spec
        (exists_block_complement (inst := inst) U)).2.1
    have hWbot : ∀ U,
        W U ⊓ (inst.sideCondition U).H = ⊥ := by
      intro U
      dsimp [W]
      exact (Classical.choose_spec
        (exists_block_complement (inst := inst) U)).2.2
    have hWrank : ∀ U ∈ Good,
        Module.finrank F2 (W U) = 2 * k := by
      intro U hU
      have hlegitU : inst.Legit U :=
        legit_of_mem_legitTuples (hGood U hU)
      have hcardU : U.card = k :=
        card_of_mem_legitTuples (hGood U hU)
      have hvarrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
        rw [finrank_varSpace hlegitU, hcardU]
      have hHrank : Module.finrank F2 (inst.sideCondition U).H = U.card := by
        change Module.finrank F2 (inst.eqSpace U) = U.card
        exact finrank_eqSpace hlegitU
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (W U) (inst.sideCondition U).H
      rw [hWH U, hWbot U, finrank_bot] at hsup
      omega
    have hqk : q ≤ k := by omega
    have hq2k : q ≤ 2 * k := by omega
    have hwindow : ∀ U ∈ Good,
        α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (inst.varSpace U))
            (fun Q => @ite ℝ
              (blockLucky U
                (blockSupportFilter (globalBlockFiber Assigned U) (F U)) C Q)
              (Classical.propDecidable _) (1 : ℝ) 0) := by
      intro U hU
      have hMainWindow := hMainN (2 * k) hn₀ U (hGood U hU) (W U)
        (hWH U) (hWbot U) (globalBlockFiber Assigned U) (F U)
        (hLocal U hU) (hWrank U hU) hqk hq2k
      have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
      rw [hcardU] at hMainWindow
      simpa [hcardU] using hMainWindow
    have haEvent : ∀ U ∈ Good, α ell / 2 ≤
        adviceEventExp inst β q U
          (fun Q =>
            (blockLucky U
                (blockSupportFilter (globalBlockFiber Assigned U) (F U)) C Q ∧
              Smooth inst β ell k U Q) ∧
              (Q : Submodule F2 (Space ι)) ⊓
                (inst.sideCondition U).H = ⊥) := by
      by_cases hq0 : q = 0
      · subst q
        have hsmall : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24 := by
          have hpow := hkPow k hkPowBound
          have hdenpow : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            (2 : ℝ) ^ k / 2 ^ (3 * k) = 1 / 2 ^ (2 * k) := by
              rw [show 3 * k = k + 2 * k by omega, pow_add]
              field_simp
            _ ≤ 1 / 2 ^ k := by
              apply (div_le_div_iff₀ (by positivity) (by positivity)).2
              simpa using hdenpow
            _ = (2 : ℝ) ^ 0 / 2 ^ k := by norm_num
            _ ≤ α ell / 24 := hpow
        exact adviceEventExp_ge_of_uniformLucky_numeric_zero
          (inst := inst) (β := β) (ell := ell) (k := k)
          (C := C) (a := α ell) hβ0 hβ1
          (fun U => globalBlockFiber Assigned U) F Good hGood
          hαell (hα ell).2 hell1 hellk hβell hscaleHalf hsmall hwindow
      · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
        have hformula' : α ell / 2 ≤
            kmsAdviceEventFormula (α ell) β q k k := by
          simpa [kmsAdviceEventFormula] using hNum'.2.2.2
        have hqell' : q ≤ ell - 1 := by omega
        exact adviceEventExp_ge_of_uniformLucky_numeric
          (inst := inst) (β := β) (ell := ell) (q := q) (k := k)
          (C := C) (a := α ell) hβ0 hβ1
          (fun U => globalBlockFiber Assigned U) F Good hGood
          hq1 hqell' hell1 hellk hβell hwindow hformula'
    have ha0 : 0 ≤ α ell / 2 := by positivity
    have hqk' : q < k := by omega
    have hpow_lt : (2 : ℝ) ^ q < 2 ^ k := by
      exact pow_lt_pow_right₀ (by norm_num) hqk'
    have hratio : (2 : ℝ) ^ q / 2 ^ k < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      simpa using hpow_lt
    have hfactor : 0 < 1 - (2 : ℝ) ^ q / 2 ^ k := by
      linarith
    have hjpos : 0 < (j : ℝ) := by
      exact_mod_cast (show 0 < j by omega)
    have hpositive :
        0 < (δ / 2) *
          ((α ell / 2) * (C / 4) *
            (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (C / (8 * (j : ℝ))) := by
      positivity
    obtain ⟨i, hi⟩ := exists_points_strategy_of_globalBlockListAssignment
      (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
      (δ := δ) (C := C) (a := α ell / 2) hβ0 hβ1 hthin Assigned F
      hAssignment Good hGood hGoodDensity (by omega) hδ hC0 hC1 hqell hellk
      hden herrorGood ha0 haEvent hlegit
    exact ⟨spanAdviceStrategyFirst (globalBlockStrategyFirst Assigned F C),
      spanAdviceStrategySecond (globalBlockStrategySecond Assigned F C i),
      hpositive, hi⟩
  · refine ⟨q, C, α, ell₀, 1, 0, 0, hC0, hC1, hα, by norm_num, ?_⟩
    intro hEll0
    omega

open Classical in
/-- For a `(j, δ)` coloring of the block game of a regular instance with soundness `s`, the
positive lower bound on `pointsValue` from
`exists_points_strategy_of_jDeltaColoring_of_GrassmannMain2_numeric` is at most the one-round upper
bound `1 - (β/3) · 2^{-q} · (1 - s)/2` of `pointsValue_le_one_sub_supported_rejection`.

The two bounds are compatible, so this comparison does not rule out a coloring. The paper's
soundness argument instead uses parallel repetition of the outer game to bring its value below
the positive lower bound. -/
theorem literal_soundness_compatibility_of_jDeltaColoring
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {s β : ℝ} {j ell k : ℕ} {δ : ℝ}
    (hs1 : s < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hell : 1 ≤ ell)
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hlegit : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E) :
    ∃ q : ℕ, ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      ∃ θ : ℝ, ∃ k₀ : ℕ, ∃ n₀ : ℕ,
        0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
        0 < θ ∧
        (ell₀ ≤ ell →
          k₀ ≤ k →
          n₀ ≤ 2 * k →
          Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
          0 < (δ / 2) *
              ((α ell / 2) * (C / 4) *
                (1 - (2 : ℝ) ^ q / 2 ^ k)) *
              (C / (8 * (j : ℝ))) ∧
            (δ / 2) *
                ((α ell / 2) * (C / 4) *
                  (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                (C / (8 * (j : ℝ))) ≤
              1 - (β / 3) *
                ((1 : ℝ) / (2 : ℝ) ^ q) *
                ((1 - s) / 2)) := by
  obtain ⟨q, C, α, ell₀, θ, k₀, n₀, hC0, hC1, hα, hθ, hthreshold⟩ :=
    exists_points_strategy_of_jDeltaColoring_of_GrassmannMain2_numeric
      (hMain2 := hMain2) (inst := inst) (β := β) (j := j) (ell := ell)
      (k := k) (δ := δ) hβ0 hβ1 hthin Assigned F hell hColor hj hδ hlegit
  refine ⟨q, C, α, ell₀, θ, k₀, n₀, hC0, hC1, hα, hθ, ?_⟩
  intro hell₀ hk₀ hn₀ hscale
  obtain ⟨s₁, s₂, hpositive, hlower⟩ :=
    hthreshold hell₀ hk₀ hn₀ hscale
  have hupper := pointsValue_le_one_sub_supported_rejection
    (inst := inst) (s := s) (β := β) hs1 hβ0 hβ1 hk hlegit hreg hsat hsize s₁ s₂
  exact ⟨hpositive, hlower.trans hupper⟩

end OuterPoints
end UniqueGames.KMS
