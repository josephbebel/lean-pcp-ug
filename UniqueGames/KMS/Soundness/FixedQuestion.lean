import UniqueGames.DKKMS.Soundness.LemS
import UniqueGames.KMS.Soundness.RestrictedLists
import UniqueGames.KMS.Soundness.SecondProver

/-!
# Khot–Minzer–Safra (KMS): from a lucky question to a points strategy

This file carries out the soundness argument of the KMS reduction at a fixed equation tuple `U`
and assembles the resulting points-game strategy. Starting from a lucky question `Q` at which the
first prover's functional has conditional agreement at least `C` with the block lists, it

* compares the agreement over the zoom-in on `Q` with the agreement of the block lists
  (`fixedBlockAgreement_transverse_ge`), losing the mass of non-transverse spaces;
* moves to the conditioned covering distribution using smoothness of `Q`
  (`fixedBlockAgreement_condDist_ge`), with the comparison lemmas of
  `UniqueGames.DKKMS.Soundness.LemS`;
* disintegrates over restrictions and passes from mean `C/2` to a `C/4`-good restriction
  (`fixedBlockAgreement_goodRestriction_ge`), using the restricted lists of
  `UniqueGames.KMS.Soundness.RestrictedLists`;
* averages over the advice (`restrictionWeighted_conditionalGood_advice_ge`), decodes the second
  prover's candidates at threshold `C/4`, and selects one by a seed
  (`exists_luckySmooth_points_strategy`).

The last part of the file applies the Grassmann hypothesis `GrassmannMain2` to every legitimate
block with one common choice of `q`, `C` and `α` (`exists_commonGrassmann_parameters`,
`exists_commonGrassmann_blockLuckyWindow`) and combines it with the strategy above
(`exists_luckySmooth_points_strategy_of_GrassmannMain2`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open Boolean Grassmann

universe u v

variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {E : Type v} [DecidableEq E] [Fintype E]

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] in
/-- Casting a local function along an equality of subspaces, pointwise. -/
theorem localFun_cast_apply {W : Submodule F2 (Space ι)}
    {A B : Submodule F2 W} (h : A = B) (f : LocalFun A) (y : B) :
    (h ▸ f) y = f (h.symm ▸ y) := by
  cases h
  rfl

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] in
theorem localFun_cast_injective {W : Submodule F2 (Space ι)}
    {A B : Submodule F2 W} (h : A = B) :
    Function.Injective (fun f : LocalFun A => h ▸ f) := by
  intro f₁ f₂ hf
  cases h
  exact hf

omit [DecidableEq E] [Fintype E] in
theorem blockColor_transport_mem {inst : ThreeLin ι E} {ell k : ℕ} {U : Finset E}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (w w' : BlockVertex inst ell k U) (g : BlockColor inst ell k U w)
    (h : w = w') (hg : g ∈ F U w) : h ▸ g ∈ F U w' := by
  cases h
  exact hg

omit [DecidableEq E] [Fintype E] in
theorem blockColor_transport_global {inst : ThreeLin ι E} {ell k : ℕ} {U : Finset E}
    (G : Space ι →ₗ[F2] F2)
    (w w' : BlockVertex inst ell k U) (g : BlockColor inst ell k U w)
    (h : w = w') (hg : g.1 = globalRes G w.1) :
    (h ▸ g).1 = globalRes G w'.1 := by
  cases h
  exact hg

omit [DecidableEq E] [Fintype E] in
theorem blockVertex_respects_globalRes {inst : ThreeLin ι E} {ell k : ℕ} {U : Finset E}
    (G : Space ι →ₗ[F2] F2) (hGside : blockGlobalRespects (inst := inst) U G)
    (v : BlockVertex inst ell k U) :
    (inst.sideCondition U).Respects (blockVertex_side_le v)
      (globalRes G v.1) := by
  change resLE (blockVertex_side_le v) (globalRes G v.1) =
    (inst.sideCondition U).h
  calc
    resLE (blockVertex_side_le v) (globalRes G v.1) =
        globalRes G (inst.sideCondition U).H := by
      rw [resLE_globalRes]
    _ = resLE (le_top : (inst.sideCondition U).H ≤
        (⊤ : Submodule F2 (Space ι)))
        (globalRes G (⊤ : Submodule F2 (Space ι))) := by
      rw [resLE_globalRes]
    _ = (inst.sideCondition U).h := by
      change resLE (le_top : (inst.sideCondition U).H ≤
        (⊤ : Submodule F2 (Space ι)))
        (globalRes G (⊤ : Submodule F2 (Space ι))) =
        (inst.sideCondition U).h at hGside
      exact hGside

omit [DecidableEq E] [Fintype E] in
theorem blockColorTrace_globalRes {inst : ThreeLin ι E} {ell k : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)} (v : BlockVertex inst ell k U)
    (K : Submodule F2 W) (htraceK : blockTrace W v = K)
    (G : Space ι →ₗ[F2] F2)
    (hside : (inst.sideCondition U).Respects (blockVertex_side_le v)
      (globalRes G v.1)) :
    htraceK ▸ blockColorTrace (W := W) v
        (⟨globalRes G v.1, hside⟩ : BlockColor inst ell k U v) =
      globalRes (globalRes G W) K := by
  have htraceSub :
      Submodule.comap W.subtype (v.1 ⊓ W) = K := htraceK
  ext x
  have hxcast :
      (htraceK ▸ blockColorTrace (W := W) v
          (⟨globalRes G v.1, hside⟩ : BlockColor inst ell k U v)) x =
        blockColorTrace (W := W) v
          (⟨globalRes G v.1, hside⟩ : BlockColor inst ell k U v)
          (htraceK.symm ▸ x) :=
    localFun_cast_apply htraceK _ x
  rw [hxcast]
  simp [blockColorTrace, resLE, globalRes]
  simp [blockTraceToInf]
  change G (↑(blockTraceToInf W v (htraceK.symm ▸ x))) = G (x : Space ι)
  have hcoe_apply {A B : Submodule F2 W} (h : A = B) (y : B) :
      ((h.symm ▸ y : A) : W) = (y : W) := by
    cases h
    rfl
  have hx :
      (blockTraceToInf W v (htraceK.symm ▸ x) : Space ι) =
        (x : Space ι) := by
    change
      ((Submodule.comapSubtypeEquivOfLe
        (inf_le_right : v.1 ⊓ W ≤ W) (htraceSub.symm ▸ x) :
          ↥(v.1 ⊓ W)) : Space ι) = (x : Space ι)
    rw [Submodule.comapSubtypeEquivOfLe_apply_coe]
    exact congrArg (fun y : W => (y : Space ι)) (hcoe_apply htraceSub x)
  rw [hx]

omit [DecidableEq E] [Fintype E] in
/-- A functional in the trace list at a block vertex has its restriction to the corresponding
ambient space `L` in the restricted list at `L`.

The parent of `L` is recovered from the transverse ambient space. -/
theorem blockTraceAgreement_mem_ambientRestrictedList
    {inst : ThreeLin ι E} {ell k : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (V : Finset ι) (hV : coordSpace V ≤ inst.varSpace U)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (L : GrVertex ell (Space ι))
    (hLle : (L : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hLinf : (L : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hAssigned :
      blockLiftVertex hUcard hU hUB
          (le_trans (le_sup_left : W ≤ W ⊔
            (inst.sideCondition U).H) hWH.le)
          hWbot
          (blockComplementVertex hWH hWbot L hLle hLinf) ∈ S U)
    (htrace :
      globalRes (globalRes G W)
          (blockComplementVertex hWH hWbot L hLle hLinf :
            Submodule F2 W) ∈
        blockTraceAssignment hUcard hU hUB hWH hWbot (S U) (F U)
          (blockComplementVertex hWH hWbot L hLle hLinf)) :
    globalRes G (L : Submodule F2 (Space ι)) ∈
      ambientRestrictedList S V F L := by
  classical
  let hWle : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
  let K : GrVertex ell W :=
    blockComplementVertex hWH hWbot L hLle hLinf
  let v : BlockVertex inst ell k U :=
    blockLiftVertex hUcard hU hUB hWle hWbot K
  let htraceK : blockTrace W v = (K : Submodule F2 W) :=
    blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot K
  have htraceSub :
      Submodule.comap W.subtype (v.1 ⊓ W) = (K : Submodule F2 W) :=
    htraceK
  have hvAssigned : v ∈ S U := by
    simpa [v, K, hWle] using hAssigned
  have hmem :
      globalRes (globalRes G W) (K : Submodule F2 W) ∈
        (F U v).image (fun f : BlockColor inst ell k U v =>
          htraceK ▸ (blockColorEquiv hWH hWbot v f)) := by
    simpa [K, v, blockTraceAssignment, hWle, hvAssigned] using htrace
  have hGside_v := blockVertex_respects_globalRes G hGside v
  let gBlock : BlockColor inst ell k U v :=
    ⟨globalRes G v.1, hGside_v⟩
  have htraceGlobal :
      htraceK ▸ blockColorTrace (W := W) v gBlock =
        globalRes (globalRes G W) (K : Submodule F2 W) :=
    blockColorTrace_globalRes v (K : Submodule F2 W) htraceK G hGside_v
  rcases Finset.mem_image.mp hmem with ⟨f, hf, hfeq⟩
  have hcast_inj := localFun_cast_injective (W := W) htraceK
  have hcolor : f = gBlock := by
    apply (blockColorEquiv hWH hWbot v).injective
    apply hcast_inj
    exact hfeq.trans htraceGlobal.symm
  have hfG : f.1 = globalRes G v.1 := by
    rw [hcolor]
  have hvspan :
      v.1 = (L : Submodule F2 (Space ι)) ⊔
        (inst.sideCondition U).H := by
    change (K : Submodule F2 W).map W.subtype ⊔
      (inst.sideCondition U).H = _
    change (blockAmbientVertex K : Submodule F2 (Space ι)) ⊔
      (inst.sideCondition U).H = _
    exact blockComplementVertex_sup_side_eq hWH hWbot L hLle hLinf
  obtain ⟨a, rfl, haL, haspan⟩ :=
    exists_aVertex_of_transverse_span hUcard hU hUB L hLle hLinf
  have hva : v = aVertexBlockVertex a := by
    apply Subtype.ext
    calc
      v.1 = (L : Submodule F2 (Space ι)) ⊔
          (inst.sideCondition a.U).H := hvspan
      _ = a.span := haspan.symm
      _ = (aVertexBlockVertex a).1 := rfl
  let fa : BlockColor inst ell k a.U (aVertexBlockVertex a) := hva ▸ f
  have hfa : fa ∈ F a.U (aVertexBlockVertex a) := by
    simp only [fa]
    exact blockColor_transport_mem F v _ f hva hf
  have hfaG : fa.1 = globalRes G (aVertexBlockVertex a).1 := by
    simp only [fa]
    exact blockColor_transport_global G v _ f hva hfG
  have hSa : aVertexBlockVertex a ∈ S a.U := by
    rw [← hva]
    exact hvAssigned
  exact ambientRestrictedList_mem_globalRes_of_parent_of_restrictedListCovariance
    V S F hF haL hV hSa G fa hfa hfaG

/-- The indicator that the restriction of a global functional `G` to the ambient `ell`-space `L`
lies in the restricted list `ambientRestrictedList S V F L`. -/
noncomputable def ambientRestrictedAgreement
    {inst : ThreeLin ι E} {ell : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) : ℝ := by
  classical
  exact if globalRes G (L : Submodule F2 (Space ι)) ∈ ambientRestrictedList S V F L
    then 1 else 0

omit [DecidableEq E] [Fintype E] in
theorem ambientRestrictedAgreement_nonneg
    {inst : ThreeLin ι E} {ell : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) :
    0 ≤ ambientRestrictedAgreement S V F G L := by
  classical
  dsimp [ambientRestrictedAgreement]
  split <;> norm_num

omit [DecidableEq E] [Fintype E] in
theorem ambientRestrictedAgreement_le_one
    {inst : ThreeLin ι E} {ell : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) :
    ambientRestrictedAgreement S V F G L ≤ 1 := by
  classical
  dsimp [ambientRestrictedAgreement]
  split <;> norm_num

/-! ## The fixed-question agreement functional -/

/-- The indicator that the restriction of `G` lies in the block trace list at the block vertex of
`L`, for `L ≤ varSpace U` transverse to the side-condition space `H`; it is `0` for any other `L`.

Unlike `ambientRestrictedAgreement`, it does not depend on the second question `V`, so the
smoothness comparison for the covering distribution can be applied to it before the
disintegration over restrictions. -/
noncomputable def fixedBlockAgreement
    {inst : ThreeLin ι E} {k ell : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) : ℝ := by
  classical
  let hlegitcard : U.card = k := card_of_mem_legitTuples hU
  let hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  let hlegitB : inst.LegitB U := legitB_of_mem_legitTuples hU
  by_cases hL :
      (L : Submodule F2 (Space ι)) ≤ inst.varSpace U ∧
        (L : Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥
  · let K : GrVertex ell W :=
      blockComplementVertex hWH hWbot L hL.1 hL.2
    exact if globalRes (globalRes G W) (K : Submodule F2 W) ∈
        blockTraceAssignment hlegitcard hlegit hlegitB hWH hWbot (S U) (F U) K
      then 1 else 0
  · exact 0

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
theorem fixedBlockAgreement_le_ambientRestrictedAgreement
    {inst : ThreeLin ι E} {k ell : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (V : Finset ι) (hV : coordSpace V ≤ inst.varSpace U)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (L : GrVertex ell (Space ι))
    (hLle : (L : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hLinf : (L : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥) :
    fixedBlockAgreement hU hWH hWbot S F G L ≤
      ambientRestrictedAgreement S V F G L := by
  let K : GrVertex ell W :=
    blockComplementVertex hWH hWbot L hLle hLinf
  by_cases htrace :
      globalRes (globalRes G W) (K : Submodule F2 W) ∈
        blockTraceAssignment (card_of_mem_legitTuples hU) (legit_of_mem_legitTuples hU)
          (legitB_of_mem_legitTuples hU)
          hWH hWbot (S U) (F U) K
  · have hamb : globalRes G (L : Submodule F2 (Space ι)) ∈
        ambientRestrictedList S V F L := by
      have hAssigned :
          blockLiftVertex (card_of_mem_legitTuples hU) (legit_of_mem_legitTuples hU)
              (legitB_of_mem_legitTuples hU)
              (le_trans (le_sup_left : W ≤ W ⊔
                (inst.sideCondition U).H) hWH.le)
              hWbot K ∈ S U := by
        by_contra hnot
        have hempty :
            blockTraceAssignment (card_of_mem_legitTuples hU) (legit_of_mem_legitTuples hU)
              (legitB_of_mem_legitTuples hU) hWH hWbot (S U) (F U) K = ∅ := by
          simp [blockTraceAssignment, hnot]
        rw [hempty] at htrace
        simp at htrace
      exact blockTraceAgreement_mem_ambientRestrictedList
        (card_of_mem_legitTuples hU) (legit_of_mem_legitTuples hU)
        (legitB_of_mem_legitTuples hU) hWH hWbot V hV S F hF
        L hLle hLinf G hGside hAssigned htrace
    simp [fixedBlockAgreement, K, hLle, htrace,
      ambientRestrictedAgreement, hamb]; split <;> norm_num
  · simp [fixedBlockAgreement, K, hLle, htrace,
      ambientRestrictedAgreement]; split <;> norm_num

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
theorem fixedBlockAgreement_nonneg
    {inst : ThreeLin ι E} {k ell : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) :
    0 ≤ fixedBlockAgreement hU hWH hWbot S F G L := by
  unfold fixedBlockAgreement
  split
  · dsimp
    split <;> norm_num
  · norm_num

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
theorem fixedBlockAgreement_le_one
    {inst : ThreeLin ι E} {k ell : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) :
    fixedBlockAgreement hU hWH hWbot S F G L ≤ 1 := by
  unfold fixedBlockAgreement
  split
  · dsimp
    split <;> norm_num
  · norm_num

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
theorem fixedBlockAgreement_abs_le_one
    {inst : ThreeLin ι E} {k ell : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
  (G : Space ι →ₗ[F2] F2) (L : GrVertex ell (Space ι)) :
    |fixedBlockAgreement hU hWH hWbot S F G L| ≤ 1 := by
  rw [abs_of_nonneg (fixedBlockAgreement_nonneg hU hWH hWbot S F G L)]
  exact fixedBlockAgreement_le_one hU hWH hWbot S F G L

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- If `G` respects the side conditions and has conditional agreement at least `C` with the block
lists at a transverse `q`-space `Q ≤ varSpace U`, then the average of `fixedBlockAgreement` over the
`ell`-spaces of `varSpace U` containing `Q` is at least `C - 2^(|U| + ell + 1) / 2^(3k)`; the error
term bounds the non-transverse spaces. -/
theorem fixedBlockAgreement_transverse_ge
    {inst : ThreeLin ι E} {k ell q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (support : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hC : C ≤ blockConditionalAgreement U
      (blockSupportFilter (support U) (F U)) Q G)
    (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k) :
    C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) ≤
      Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
        (inst.varSpace U)) (fixedBlockAgreement hU hWH hWbot support F G) := by
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let hWle : W ≤ S := by
    calc
      W ≤ W ⊔ H := le_sup_left
      _ = S := hWH
  let W' : Submodule F2 S := Submodule.comap S.subtype W
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  let eW : (W' : Type _) ≃ₗ[F2] (W : Type _) :=
    Submodule.comapSubtypeEquivOfLe hWle
  let hcompl : IsCompl W' H' := block_complement_comap_isCompl hWH hWbot
  have hlegitcard : U.card = k := card_of_mem_legitTuples hU
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hSrank : Module.finrank F2 S = 3 * k := by
    dsimp [S]
    rw [finrank_varSpace hlegit, hcard]
  have hHrank : Module.finrank F2 H = U.card := by
    change Module.finrank F2 (inst.eqSpace U) = U.card
    exact finrank_eqSpace hlegit
  have hWHrank := Submodule.finrank_sup_add_finrank_inf_eq W H
  have hWH' : W ⊔ H = S := hWH
  rw [hWH', hWbot, finrank_bot] at hWHrank
  have hWrank : Module.finrank F2 W = 2 * k := by
    omega
  have hellS : ell ≤ Module.finrank F2 S := by
    rw [hSrank]
    omega
  have hW'rank : Module.finrank F2 W' = Module.finrank F2 W := by
    exact (Submodule.comapSubtypeEquivOfLe hWle).finrank_eq
  have hellW' : ell ≤ Module.finrank F2 W' := by
    rw [hW'rank, hWrank]
    omega
  let QZ : Grassmann.ZoomType q (⊥ : Submodule F2 (Space ι)) S :=
    ⟨Q, bot_le, hQvar⟩
  let Q0 : GrVertex q S := DKKMS.windowPull S QZ
  have hQpush :
      ((DKKMS.windowPush S Q0).1 : Submodule F2 (Space ι)) =
        (Q : Submodule F2 (Space ι)) := by
    exact congrArg
      (fun z : Grassmann.ZoomType q (⊥ : Submodule F2 (Space ι)) S =>
        (z.1 : Submodule F2 (Space ι)))
      ((DKKMS.windowGrEquiv S).right_inv QZ)
  have hQobj : (DKKMS.windowPush S Q0).1 = Q := by
    apply Subtype.ext
    exact hQpush
  have hQ0trans :
      (Q0 : Submodule F2 S) ⊓ H' = ⊥ := by
    change
      Submodule.comap S.subtype (Q : Submodule F2 (Space ι)) ⊓
        Submodule.comap S.subtype H = ⊥
    rw [← Submodule.comap_inf, hQH, Submodule.comap_bot]
    exact Submodule.ker_subtype S
  let QX : TransverseFibers.transverseSpace q H' := ⟨Q0, hQ0trans⟩
  let KQ : GrVertex q W :=
    blockComplementVertex hWH hWbot Q hQvar hQH
  let KQ' : GrVertex q W' :=
    TransverseFibers.traceVertex W' H' hcompl QX
  let eQ : GrVertex q W' ≃ GrVertex q W :=
    Grassmann.grVertexCongr eW q
  have hKQ : eQ KQ' = KQ := by
    change blockComplementTraceVertex hWH hWbot Q0 hQ0trans = KQ
    calc
      blockComplementTraceVertex hWH hWbot Q0 hQ0trans =
          blockComplementVertex hWH hWbot (DKKMS.windowPush S Q0).1
            (DKKMS.windowPush S Q0).2.2
            (windowPush_transverse_inf_side_eq_bot QX) :=
        blockComplementTraceVertex_eq_blockComplementVertex
          hWH hWbot Q0 hQ0trans (DKKMS.windowPush S Q0).2.2
            (windowPush_transverse_inf_side_eq_bot QX)
      _ = KQ := by
        dsimp [KQ]
        apply GrVertex.ext
        simp [blockComplementVertex, hQpush]
  let φ : GrVertex ell W → ℝ := fun K =>
    if globalRes (globalRes G W) (K : Submodule F2 W) ∈
        blockTraceAssignment hlegitcard hlegit (legitB_of_mem_legitTuples hU)
          hWH hWbot (support U) (F U) K then (1 : ℝ) else 0
  have hCcomp : C ≤ blockConditionalAgreement U
      (blockSupportFilter (support U) (F U))
      (blockAmbientVertex KQ) G := by
    have hsup := blockComplementVertex_sup_side_eq
      hWH hWbot Q hQvar hQH
    have heq : blockConditionalAgreement U (blockSupportFilter (support U) (F U)) Q G =
        blockConditionalAgreement U (blockSupportFilter (support U) (F U))
          (blockAmbientVertex KQ) G := by
      unfold blockConditionalAgreement
      rw [blockZoom_eq_of_sup_side hsup.symm]
    rw [heq] at hC
    exact hC
  have hCphi : C ≤ Probability.avgOn
      (zoom ell (KQ : Submodule F2 W) (⊤ : Submodule F2 W)) φ := by
    have hlist := blockConditionalAgreement_eq_conditionalListAgreement_of_support
      hlegitcard hlegit (legitB_of_mem_legitTuples hU) hWH hWbot (support U) (F U) KQ G
      (globalRes G W) hGside rfl
    rw [hlist] at hCcomp
    unfold conditionalListAgreement at hCcomp
    -- `avgOn_congr` and `convert … using 1` below, rather than `exact`: the two `ite`s use
    -- different (propositionally equal) `Decidable` instances, and unifying them directly inside
    -- the `Finset.sum` of `Probability.avgOn` is slow.
    refine le_trans hCcomp (le_of_eq (DKKMS.avgOn_congr _ fun L _ => ?_))
    simp only [φ]
    congr 1
  let eEll : GrVertex ell W' ≃ GrVertex ell W :=
    Grassmann.grVertexCongr eW ell
  let φ' : GrVertex ell W' → ℝ := fun K => φ (eEll K)
  have hKmap :
      (KQ' : Submodule F2 W').map eW.toLinearMap =
        (KQ : Submodule F2 W) := by
    change (eQ KQ' : Submodule F2 W) = (KQ : Submodule F2 W)
    exact congrArg (fun z : GrVertex q W => (z : Submodule F2 W)) hKQ
  have hcont (K : GrVertex ell W') :
      K ∈ zoom ell (KQ' : Submodule F2 W')
          (⊤ : Submodule F2 W') ↔
        eEll K ∈ zoom ell (KQ : Submodule F2 W)
          (⊤ : Submodule F2 W) := by
    rw [mem_zoom_top, mem_zoom_top, ← hKmap]
    change (KQ' : Submodule F2 W') ≤ (K : Submodule F2 W') ↔
      (KQ' : Submodule F2 W').map eW.toLinearMap ≤
        (K : Submodule F2 W').map eW.toLinearMap
    exact (Submodule.map_le_map_iff_of_injective eW.injective _ _).symm
  let eZoom :
      {K : GrVertex ell W' // K ∈ zoom ell (KQ' : Submodule F2 W')
          (⊤ : Submodule F2 W')} ≃
        {K : GrVertex ell W // K ∈ zoom ell (KQ : Submodule F2 W)
          (⊤ : Submodule F2 W)} :=
    { toFun := fun K => ⟨eEll K.1, (hcont K.1).1 K.2⟩
      invFun := fun K => ⟨eEll.symm K.1, (hcont _).2 (by simpa using K.2)⟩
      left_inv := by
        intro K
        apply Subtype.ext
        exact eEll.left_inv K.1
      right_inv := by
        intro K
        apply Subtype.ext
        exact eEll.right_inv K.1 }
  have hzoom :
      Probability.avgOn (zoom ell (KQ' : Submodule F2 W')
          (⊤ : Submodule F2 W')) φ' =
        Probability.avgOn (zoom ell (KQ : Submodule F2 W)
          (⊤ : Submodule F2 W)) φ := by
    apply DKKMS.avgOn_eq_avgOn_of_equiv eZoom
    intro K
    rfl
  have htransAvg := TransverseFibers.avgOn_transverseZoom_trace_eq W' H' hcompl QX
    hqell.le hellW' φ'
  let Z : Finset (GrVertex ell (Space ι)) :=
    zoom ell (Q : Submodule F2 (Space ι)) S
  let T : Finset (GrVertex ell (Space ι)) :=
    Z.filter fun L => (L : Submodule F2 (Space ι)) ⊓ H = ⊥
  let T' : Finset (TransverseFibers.transverseSpace ell H') :=
    (Finset.univ : Finset (TransverseFibers.transverseSpace ell H')).filter
      fun L => (Q0 : Submodule F2 S) ≤ L.1
  let eSource :
      {L : TransverseFibers.transverseSpace ell H' // L ∈ T'} ≃
        {L : GrVertex ell (Space ι) // L ∈ T} :=
    { toFun := fun L => by
        let Lpush := DKKMS.windowPush S L.1.1
        have hLQ : (Q0 : Submodule F2 S) ≤ L.1.1 := by
          simpa [T'] using (Finset.mem_filter.1 L.2)
        have hQle : (Q : Submodule F2 (Space ι)) ≤
            (Lpush.1 : Submodule F2 (Space ι)) := by
          have h := (DKKMS.windowPush_le_iff S Q0 L.1.1).2 hLQ
          simpa [hQpush] using h
        have hLle : (Lpush.1 : Submodule F2 (Space ι)) ≤ S := Lpush.2.2
        have hLtrans := windowPush_transverse_inf_side_eq_bot
          (inst := inst) L.1
        exact ⟨Lpush.1, Finset.mem_filter.2
          ⟨mem_zoom.2 ⟨hQle, hLle⟩, hLtrans⟩⟩
      invFun := fun L => by
        have hLz : L.1 ∈ Z ∧
            (L.1 : Submodule F2 (Space ι)) ⊓ H = ⊥ := by
          simpa [T] using (Finset.mem_filter.1 L.2)
        have hLzoom := mem_zoom.1 hLz.1
        let Lz : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S :=
          ⟨L.1, bot_le, hLzoom.2⟩
        let L0 : GrVertex ell S := DKKMS.windowPull S Lz
        have hLtrans : (L0 : Submodule F2 S) ⊓ H' = ⊥ := by
          change Submodule.comap S.subtype
            ((L : Submodule F2 (Space ι)) ⊓ H) = ⊥
          rw [hLz.2, Submodule.comap_bot]
          exact Submodule.ker_subtype S
        have hLpush :
            ((DKKMS.windowPush S L0).1 : Submodule F2 (Space ι)) =
              (L : Submodule F2 (Space ι)) := by
          exact congrArg
            (fun z : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S =>
              (z.1 : Submodule F2 (Space ι)))
            ((DKKMS.windowGrEquiv S).right_inv Lz)
        have hQle : (Q0 : Submodule F2 S) ≤ L0 := by
          apply (DKKMS.windowPush_le_iff S Q0 L0).1
          rw [hQpush, hLpush]
          exact hLzoom.1
        exact ⟨⟨L0, hLtrans⟩, Finset.mem_filter.2
          ⟨Finset.mem_univ _, hQle⟩⟩
      left_inv := by
        intro L
        apply Subtype.ext
        apply Subtype.ext
        exact (DKKMS.windowGrEquiv S).left_inv L.1.1
      right_inv := by
        intro L
        apply Subtype.ext
        have hLmemZ : L.1 ∈ Z := by
          simpa [T] using (Finset.mem_filter.1 L.2).1
        have hLzoom := mem_zoom.1 hLmemZ
        exact congrArg
          (fun z : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S =>
            (z.1 : GrVertex ell (Space ι)))
          ((DKKMS.windowGrEquiv S).right_inv
            ⟨L.1, bot_le, hLzoom.2⟩) }
  have hsourceAvg :
      Probability.avgOn T'
          (fun L => φ' (TransverseFibers.traceVertex W' H' hcompl L)) =
        Probability.avgOn T (fixedBlockAgreement hU hWH hWbot support F G) := by
    apply DKKMS.avgOn_eq_avgOn_of_equiv eSource
    intro L
    let Lpush := DKKMS.windowPush S L.1.1
    have hLle : (Lpush.1 : Submodule F2 (Space ι)) ≤
        inst.varSpace U := by
      exact Lpush.2.2
    have hLtrans := windowPush_transverse_inf_side_eq_bot
      (inst := inst) L.1
    have htraceVertex :
        eEll (TransverseFibers.traceVertex W' H' hcompl L.1) =
          blockComplementVertex hWH hWbot Lpush.1 hLle hLtrans := by
      change blockComplementTraceVertex hWH hWbot L.1.1 L.1.2 = _
      exact blockComplementTraceVertex_eq_blockComplementVertex
        hWH hWbot L.1.1 L.1.2 Lpush.2.2 hLtrans
    have hpushle :
        (windowPush S L.1.1).1 ≤ inst.varSpace U := by
      simpa [Lpush] using hLle
    have hpushtrans :
        ((windowPush S L.1.1).1 : Submodule F2 (Space ι)) ⊓
            (inst.sideCondition U).H = ⊥ := by
      simpa [Lpush] using hLtrans
    have htraceVertex' :
        eEll (TransverseFibers.traceVertex W' H' hcompl L.1) =
          blockComplementVertex hWH hWbot (windowPush S L.1.1).1
            hpushle hpushtrans := by
      simpa [Lpush] using htraceVertex
    have hvalid :
        ((windowPush S L.1.1).1 : Submodule F2 (Space ι)) ≤
            inst.varSpace U ∧
          ((windowPush S L.1.1).1 : Submodule F2 (Space ι)) ⊓
            inst.eqSpace U = ⊥ := by
      exact ⟨hpushle, by simpa [ThreeLin.sideCondition] using hpushtrans⟩
    by_cases hm :
        globalRes (globalRes G W)
            (eEll (TransverseFibers.traceVertex W' H' hcompl L.1) :
              Submodule F2 W) ∈
          blockTraceAssignment hlegitcard hlegit (legitB_of_mem_legitTuples hU)
            hWH hWbot (support U) (F U)
              (eEll (TransverseFibers.traceVertex W' H' hcompl L.1))
    · have heSource : (eSource L).1 = Lpush.1 := by
        rfl
      dsimp [eSource]
      have hmPush :
          globalRes (globalRes G W)
              (blockComplementVertex hWH hWbot (windowPush S L.1.1).1
                hpushle hpushtrans : Submodule F2 W) ∈
            blockTraceAssignment hlegitcard hlegit (legitB_of_mem_legitTuples hU)
              hWH hWbot (support U) (F U)
                (blockComplementVertex hWH hWbot (windowPush S L.1.1).1
                  hpushle hpushtrans) := by
        rw [htraceVertex'] at hm
        exact hm
      simp [φ, φ', fixedBlockAgreement, hm, hmPush, hvalid,
        ThreeLin.sideCondition]
    · have heSource : (eSource L).1 = Lpush.1 := by
        rfl
      dsimp [eSource]
      have hmPush :
          globalRes (globalRes G W)
              (blockComplementVertex hWH hWbot (windowPush S L.1.1).1
                hpushle hpushtrans : Submodule F2 W) ∉
            blockTraceAssignment hlegitcard hlegit (legitB_of_mem_legitTuples hU)
              hWH hWbot (support U) (F U)
                (blockComplementVertex hWH hWbot (windowPush S L.1.1).1
                  hpushle hpushtrans) := by
        rw [htraceVertex'] at hm
        exact hm
      simp [φ, φ', fixedBlockAgreement, hm, hmPush, hvalid,
        ThreeLin.sideCondition]
  have hCgood : C ≤ Probability.avgOn T (fixedBlockAgreement hU hWH hWbot support F G) := by
    calc
      C ≤ Probability.avgOn (zoom ell (KQ : Submodule F2 W)
          (⊤ : Submodule F2 W)) φ := hCphi
      _ = Probability.avgOn (zoom ell (KQ' : Submodule F2 W')
          (⊤ : Submodule F2 W')) φ' := hzoom.symm
      _ = Probability.avgOn T' (fun L =>
          φ' (TransverseFibers.traceVertex W' H' hcompl L)) := by
        simpa [T'] using htransAvg.symm
      _ = Probability.avgOn T (fixedBlockAgreement hU hWH hWbot support F G) := hsourceAvg
  have hTne : T.Nonempty := by
    by_contra hT
    have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    have hCnonpos : C ≤ 0 := by
      simpa [hTempty, Probability.avgOn] using hCgood
    exact (not_le_of_gt hC0) hCnonpos
  let α : Type _ := {L : GrVertex ell (Space ι) // L ∈ Z}
  let p : α → Prop := fun L =>
    (L.1 : Submodule F2 (Space ι)) ⊓ H = ⊥
  have hZne : Z.Nonempty := by
    exact zoom_nonempty hQvar (by rw [Q.2]; omega) hellS
  have : Nonempty α := by
    rcases hZne with ⟨L, hL⟩
    exact ⟨⟨L, hL⟩⟩
  let eGood :
      {L : α // p L} ≃ {L : GrVertex ell (Space ι) // L ∈ T} :=
    { toFun := fun L => ⟨L.1, Finset.mem_filter.2 ⟨L.1.2, L.2⟩⟩
      invFun := fun L => ⟨⟨L.1, (Finset.mem_filter.1 L.2).1⟩,
        (Finset.mem_filter.1 L.2).2⟩
      left_inv := by
        intro L
        rfl
      right_inv := by
        intro L
        rfl }
  have hgoodAvg :
      Probability.avg (fun L : {L : α // p L} =>
        fixedBlockAgreement hU hWH hWbot support F G L.1.1) =
        Probability.avgOn T (fixedBlockAgreement hU hWH hWbot support F G) := by
    exact DKKMS.avg_eq_avgOn_of_equiv eGood
      (fixedBlockAgreement hU hWH hWbot support F G)
  have hfullAvg :
      Probability.avg (fun L : α => fixedBlockAgreement hU hWH hWbot support F G L.1) =
        Probability.avgOn Z (fixedBlockAgreement hU hWH hWbot support F G) := by
    simpa [α] using
      (DKKMS.avg_eq_avgOn_of_equiv (Equiv.refl α)
        (fixedBlockAgreement hU hWH hWbot support F G))
  have hdiscard := avg_subtype_sub_complDensity_le p
    (show Nonempty {L : α // p L} by
      rcases hTne with ⟨L, hL⟩
      have hLz : L ∈ Z ∧
          (L : Submodule F2 (Space ι)) ⊓ H = ⊥ := by
        simpa [T] using (Finset.mem_filter.1 hL)
      exact ⟨⟨⟨L, hLz.1⟩, hLz.2⟩⟩)
    (fun L : α => fixedBlockAgreement hU hWH hWbot support F G L.1)
    (fun L => fixedBlockAgreement_nonneg hU hWH hWbot support F G L.1)
    (fun L => fixedBlockAgreement_le_one hU hWH hWbot support F G L.1)
  have hbadRatio :
      (Fintype.card {L : α // ¬ p L} : ℝ) / Fintype.card α =
    Probability.avgOn Z (fun L =>
          if (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0) := by
    let eBad :
        {L : α // ¬ p L} ≃
          {L : GrVertex ell (Space ι) //
            L ∈ Z.filter (fun L : GrVertex ell (Space ι) =>
              (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥)} :=
      { toFun := fun L =>
          ⟨L.1.1, Finset.mem_filter.2 ⟨L.1.2, L.2⟩⟩
        invFun := fun L =>
          ⟨⟨L.1, (Finset.mem_filter.1 L.2).1⟩,
            (Finset.mem_filter.1 L.2).2⟩
        left_inv := by intro L; rfl
        right_inv := by intro L; rfl }
    have hbadCard :
        Fintype.card {L : α // ¬ p L} =
          (Z.filter (fun L : GrVertex ell (Space ι) =>
            (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥)).card := by
      rw [Fintype.card_congr eBad, Fintype.card_coe]
    have hαCard : Fintype.card α = Z.card := by
      change Fintype.card {L : GrVertex ell (Space ι) // L ∈ Z} = Z.card
      exact Fintype.card_coe Z
    rw [DKKMS.avgOn_indicator]
    rw [hbadCard, hαCard]
  have hbad := blockNontransverseConditionalMass_le
    hU Q hQvar hQH hqell hellk
  have hdiscard' :
      C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) ≤
        Probability.avgOn Z (fixedBlockAgreement hU hWH hWbot support F G) := by
    rw [hgoodAvg, hfullAvg, hbadRatio] at hdiscard
    have hbad' :
        Probability.avgOn Z (fun L =>
          if (L : Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) := by
      simpa [Z, H] using hbad
    linarith
  simpa [Z, S] using hdiscard'

open Boolean Grassmann
open Classical in
/-- The smoothness step: under the hypotheses of `fixedBlockAgreement_transverse_ge` and smoothness
of `Q`, the expectation of `fixedBlockAgreement` under the covering distribution conditioned on
containing `Q` is at least `C - 2^(|U| + ell + 1) / 2^(3k) - 2 √β k^{1/4} 2^(ell + 5)`. -/
theorem fixedBlockAgreement_condDist_ge
    {inst : ThreeLin ι E} {β : ℝ} {k ell q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hC : C ≤ blockConditionalAgreement U
      (blockSupportFilter (S U) (F U)) Q G)
    (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k)
    (hsmooth : Smooth inst β ell k U Q) :
    C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) -
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
      wexp (Finset.univ : Finset (GrVertex ell (Space ι)))
        (condDist (coveringDist inst β ell U)
          (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
        (fixedBlockAgreement hU hWH hWbot S F G) := by
  have hAvg := fixedBlockAgreement_transverse_ge
    hU hWH hWbot S F C Q hQvar hQH G hGside hC hC0 hqell hellk
  have htransfer := avgOn_sub_le_wexp_condDist_covering
    (inst := inst) (ell := ell) Q hQvar hqell.le
      (by
        have hlegit := legit_of_mem_legitTuples hU
        have hcard := card_of_mem_legitTuples hU
        rw [finrank_varSpace hlegit, hcard]
        omega)
      hsmooth (fixedBlockAgreement hU hWH hWbot S F G)
      (fun L => by
        rw [abs_le]
        exact ⟨by linarith [fixedBlockAgreement_nonneg hU hWH hWbot S F G L],
          fixedBlockAgreement_le_one hU hWH hWbot S F G L⟩)
  linarith

open Boolean Grassmann
open Classical in
/-- The bound of `fixedBlockAgreement_condDist_ge`, with the conditional expectation disintegrated
over the restrictions `p` and the fixed block indicator replaced by the restricted-list indicator
`ambientRestrictedAgreement` on each fiber. -/
theorem fixedBlockAgreement_restrictionWeightedAmbient_ge
    {inst : ThreeLin ι E} {β : ℝ} {k ell q : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hC : C ≤ blockConditionalAgreement U
      (blockSupportFilter (S U) (F U)) Q G)
    (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k)
    (hsmooth : Smooth inst β ell k U Q)
    (hQmass : coveringDist inst β q U Q ≠ 0) :
    C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) -
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p)))
              (ambientRestrictedAgreement S (pointVariables inst U p) F G)) /
        coveringDist inst β q U Q := by
  have hfixed := fixedBlockAgreement_condDist_ge
    hU hWH hWbot S F C Q hQvar hQH G hGside hC hC0 hqell hellk hsmooth
  rw [DKKMS.ThreeLin.wexp_condDist_covering_eq (inst := inst) (β := β)
      (ell := ell) (q := q)
      (legit_of_mem_legitTuples hU) (card_of_mem_legitTuples hU)
      hqell.le hellk hQmass] at hfixed
  have hnum :
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p)))
              (fixedBlockAgreement hU hWH hWbot S F G)) ≤
      ∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p)))
              (ambientRestrictedAgreement S (pointVariables inst U p) F G) := by
    apply Finset.sum_le_sum
    intro p hp
    let w := restrictionWeight inst β U p
    let u := uniformCoordDist q (restrVars inst U p) Q
    by_cases hwu : w * u = 0
    · simp [w, u, hwu]
    · have hw : w ≠ 0 := by
        intro hz
        apply hwu
        simp [hz]
      have hu : u ≠ 0 := by
        intro hz
        apply hwu
        simp [hz]
      have hvalid : inst.ValidRestriction U (toRestriction U p) :=
        validRestriction_of_restrictionWeight_ne_zero hw
      have hV : coordSpace (pointVariables inst U p) ≤ inst.varSpace U := by
        dsimp [pointVariables]
        exact coordSpace_restrictVars_le hvalid
      have havg :
          Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p)))
              (fixedBlockAgreement hU hWH hWbot S F G) ≤
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p)))
              (ambientRestrictedAgreement S (pointVariables inst U p) F G) := by
        apply KMS.avgOn_le_avgOn _
        intro L hL
        have hLleV : (L : Submodule F2 (Space ι)) ≤
            coordSpace (pointVariables inst U p) := by
          exact (mem_zoom.1 hL).2
        by_cases hLtrans :
            (L : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥
        · exact fixedBlockAgreement_le_ambientRestrictedAgreement
            hU hWH hWbot S (pointVariables inst U p) hV F hF G hGside L
            (hLleV.trans hV) hLtrans
        · have hzero :
              fixedBlockAgreement hU hWH hWbot S F G L = 0 := by
            by_cases hLleU : (L : Submodule F2 (Space ι)) ≤ inst.varSpace U
            · have hLtrans' : ¬
                  (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ := by
                simpa only [DKKMS.ThreeLin.sideCondition_H] using hLtrans
              simp [fixedBlockAgreement, hLleU, hLtrans']
            · simp [fixedBlockAgreement, hLleU]
          rw [hzero]
          exact ambientRestrictedAgreement_nonneg
            S (pointVariables inst U p) F G L
      exact mul_le_mul_of_nonneg_left havg
        (mul_nonneg (restrictionWeight_nonneg hβ0 hβ1 U p)
          (uniformCoordDist_nonneg q (restrVars inst U p) Q))
  have hmass0 : 0 ≤ coveringDist inst β q U Q :=
    coveringDist_nonneg hβ0 hβ1 q U Q
  have hmasspos : 0 < coveringDist inst β q U Q :=
    lt_of_le_of_ne hmass0 (Ne.symm hQmass)
  have hratio := div_le_div_of_nonneg_right hnum hmasspos.le
  have hfixed' :
      C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) -
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
              uniformCoordDist q (restrVars inst U p) Q *
              Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
                (coordSpace (restrVars inst U p)))
                (fixedBlockAgreement hU hWH hWbot S F G)) /
          coveringDist inst β q U Q := by
    exact hfixed
  exact hfixed'.trans (by simpa [pointVariables] using hratio)

open Grassmann
omit [Fintype E] in
open Classical in
/-- Averaging step of the paper for the restriction posterior at a fixed `Q`: if `f ≤ 1` on the
restrictions and its posterior mean is at least `C/2`, then the posterior probability of
`C/4 ≤ f` is at least `C/4`. -/
theorem restrictionWeighted_indicator_ge_of_mean
    {inst : ThreeLin ι E} {β : ℝ} {q : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (C : ℝ) (Q : GrVertex q (Space ι))
    (f : (∀ e ∈ U, Option ι) → ℝ)
    (hC0 : 0 < C)
    (hQmass : coveringDist inst β q U Q ≠ 0)
    (hf1 : ∀ p ∈ restrictionFinset inst U, f p ≤ 1)
    (hmean : C / 2 ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q * f p) /
        coveringDist inst β q U Q) :
    C / 4 ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q *
            (if C / 4 ≤ f p then (1 : ℝ) else 0)) /
        coveringDist inst β q U Q := by
  let R := restrictionFinset inst U
  let joint : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q
  let event : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    if C / 4 ≤ f p then (1 : ℝ) else 0
  let goodMass : ℝ := ∑ p ∈ R, joint p * event p
  have hmass : ∑ p ∈ R, joint p = coveringDist inst β q U Q := by
    simp [R, joint, coveringDist, wexp, restrVars]
  have hjoint : ∀ p ∈ R, 0 ≤ joint p := by
    intro p hp
    dsimp [joint]
    exact mul_nonneg (restrictionWeight_nonneg hβ0 hβ1 U p)
      (uniformCoordDist_nonneg q (restrVars inst U p) Q)
  have hmass0 : 0 ≤ coveringDist inst β q U Q := by
    rw [← hmass]
    exact Finset.sum_nonneg fun p hp => hjoint p hp
  have hmasspos : 0 < coveringDist inst β q U Q :=
    lt_of_le_of_ne hmass0 (Ne.symm hQmass)
  have hgood0 : 0 ≤ goodMass := by
    dsimp [goodMass]
    apply Finset.sum_nonneg
    intro p hp
    exact mul_nonneg (hjoint p hp) (by
      dsimp [event]
      split <;> norm_num)
  have hpoint : ∀ p ∈ R,
      joint p * f p ≤ joint p *
        (event p + C / 4 * (1 - event p)) := by
    intro p hp
    have hj := hjoint p hp
    by_cases hgood : C / 4 ≤ f p
    · have hle : f p ≤ 1 := hf1 p hp
      simpa [event, hgood] using mul_le_mul_of_nonneg_left hle hj
    · have hbad : f p ≤ C / 4 := (lt_of_not_ge hgood).le
      simpa [event, hgood] using mul_le_mul_of_nonneg_left hbad hj
  have hsum :
      (∑ p ∈ R, joint p * f p) ≤
        ∑ p ∈ R, joint p *
          (event p + C / 4 * (1 - event p)) := by
    exact Finset.sum_le_sum fun p hp => hpoint p hp
  have hdecomp :
      (∑ p ∈ R, joint p *
          (event p + C / 4 * (1 - event p))) =
        goodMass + C / 4 *
          (coveringDist inst β q U Q - goodMass) := by
    calc
      (∑ p ∈ R, joint p *
          (event p + C / 4 * (1 - event p))) =
          (∑ p ∈ R, joint p * event p) +
            ∑ p ∈ R, joint p * (C / 4 * (1 - event p)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p hp
            ring
      _ = goodMass + ∑ p ∈ R, joint p * (C / 4 * (1 - event p)) := by
            rfl
      _ = goodMass + C / 4 *
          ((∑ p ∈ R, joint p) - goodMass) := by
            congr 1
            calc
              (∑ p ∈ R, joint p * (C / 4 * (1 - event p))) =
                  ∑ p ∈ R, C / 4 * (joint p * (1 - event p)) := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    ring
              _ = C / 4 * (∑ p ∈ R, joint p * (1 - event p)) := by
                    rw [Finset.mul_sum]
              _ = C / 4 * ((∑ p ∈ R, joint p) - goodMass) := by
                    congr 1
                    dsimp [goodMass]
                    calc
                      (∑ p ∈ R, joint p * (1 - event p)) =
                          ∑ p ∈ R, (joint p - joint p * event p) := by
                            apply Finset.sum_congr rfl
                            intro p hp
                            ring
                      _ = (∑ p ∈ R, joint p) -
                          ∑ p ∈ R, joint p * event p := by
                            rw [Finset.sum_sub_distrib]
      _ = goodMass + C / 4 *
          (coveringDist inst β q U Q - goodMass) := by rw [hmass]
  have hmean' : C / 2 * coveringDist inst β q U Q ≤
      ∑ p ∈ R, joint p * f p := by
    exact (le_div_iff₀ hmasspos).mp (by simpa [R, joint] using hmean)
  have hmain : C / 2 * coveringDist inst β q U Q ≤
      goodMass + C / 4 *
        (coveringDist inst β q U Q - goodMass) := by
    calc
      C / 2 * coveringDist inst β q U Q ≤
          ∑ p ∈ R, joint p * f p := hmean'
      _ ≤ ∑ p ∈ R, joint p *
          (event p + C / 4 * (1 - event p)) := hsum
      _ = goodMass + C / 4 *
          (coveringDist inst β q U Q - goodMass) := hdecomp
  have hscaled : (1 - C / 4) * goodMass ≤ goodMass := by
    have hscaled' := mul_le_of_le_one_right hgood0 (by linarith : 1 - C / 4 ≤ 1)
    simpa [mul_comm] using hscaled'
  apply (le_div_iff₀ hmasspos).2
  nlinarith [hmain, hscaled]

open Boolean Grassmann
open Classical in
/-- At a lucky and smooth question `Q` with error terms at most `C/2`, the posterior probability
of a restriction whose restricted-list agreement is at least `C/4` is at least `C/4`. -/
theorem fixedBlockAgreement_goodRestriction_ge
    {inst : ThreeLin ι E} {β : ℝ} {k ell q : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hC : C ≤ blockConditionalAgreement U
      (blockSupportFilter (S U) (F U)) Q G)
    (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k)
    (hsmooth : Smooth inst β ell k U Q)
    (herror :
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤ C / 2)
    (hQmass : coveringDist inst β q U Q ≠ 0) :
    C / 4 ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q *
            (if C / 4 ≤
                Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
                  (coordSpace (restrVars inst U p)))
                  (ambientRestrictedAgreement S (pointVariables inst U p) F G)
             then (1 : ℝ) else 0)) /
        coveringDist inst β q U Q := by
  let f : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
      (coordSpace (restrVars inst U p)))
      (ambientRestrictedAgreement S (pointVariables inst U p) F G)
  have hmean := fixedBlockAgreement_restrictionWeightedAmbient_ge
    (W := W) hβ0 hβ1 hU hWH hWbot S F hF C Q hQvar hQH G hGside hC hC0
    hqell hellk hsmooth hQmass
  have hmean' : C / 2 ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q * f p) /
        coveringDist inst β q U Q := by
    change C / 2 ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
                (coordSpace (restrVars inst U p)))
                (ambientRestrictedAgreement S (pointVariables inst U p) F G)) /
        coveringDist inst β q U Q
    linarith
  apply restrictionWeighted_indicator_ge_of_mean hβ0 hβ1 C Q f hC0 hQmass
  · intro p hp
    dsimp [f]
    exact KMS.avgOn_le_one_of_le_one _ (fun L hL =>
      ambientRestrictedAgreement_le_one S (pointVariables inst U p) F G L)
  · exact hmean'

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- The average of `ambientRestrictedAgreement` over the zoom-in on `Q` inside `coordSpace V` is
the conditional list agreement of the coordinate restricted lists at `Q`. -/
theorem ambientRestrictedAgreement_avg_eq_conditionalListAgreement
    {inst : ThreeLin ι E} {ell q : ℕ}
    (support : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (Q : GrVertex q (Space ι))
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V)
    (G : Space ι →ₗ[F2] F2) :
    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V))
        (ambientRestrictedAgreement support V F G) =
      conditionalListAgreement (coordinateRestrictedListAssignment support V F)
        (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩)
        (globalRes G (coordSpace V)) := by
  let S := coordSpace V
  let QZ : Grassmann.ZoomType q (⊥ : Submodule F2 (Space ι)) S :=
    ⟨Q, bot_le, hQV⟩
  let QL : GrVertex q S := windowPull S QZ
  have hQpush : (windowPush S QL).1 = Q := by
    exact congrArg
      (fun z : Grassmann.ZoomType q (⊥ : Submodule F2 (Space ι)) S => z.1)
      ((windowGrEquiv S).right_inv QZ)
  let e :
      {K : GrVertex ell S // K ∈ zoom ell (QL : Submodule F2 S) (⊤ : Submodule F2 S)} ≃
        {L : GrVertex ell (Space ι) //
          L ∈ zoom ell (Q : Submodule F2 (Space ι)) S} :=
    { toFun := fun K => by
        let L := windowPush S K.1
        have hQle : (Q : Submodule F2 (Space ι)) ≤ (L.1 : Submodule F2 (Space ι)) := by
          rw [← hQpush]
          exact (windowPush_le_iff S QL K.1).2 (mem_zoom_top.1 K.2)
        exact ⟨L.1, mem_zoom.2 ⟨hQle, L.2.2⟩⟩
      invFun := fun L => by
        let LZ : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S :=
          ⟨L.1, bot_le, (mem_zoom.1 L.2).2⟩
        let K := windowPull S LZ
        have hpushK : (windowPush S K).1 = L.1 := by
          exact congrArg
            (fun z : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S => z.1)
            ((windowGrEquiv S).right_inv LZ)
        have hQle :
            ((windowPush S QL).1 : Submodule F2 (Space ι)) ≤
              ((windowPush S K).1 : Submodule F2 (Space ι)) := by
          rw [hQpush, hpushK]
          exact (mem_zoom.1 L.2).1
        have hK : K ∈ zoom ell (QL : Submodule F2 S) (⊤ : Submodule F2 S) := by
          rw [mem_zoom_top]
          exact (windowPush_le_iff S QL K).1 hQle
        exact ⟨K, hK⟩
      left_inv := by
        intro K
        apply Subtype.ext
        exact (windowGrEquiv S).left_inv K.1
      right_inv := by
        intro L
        apply Subtype.ext
        let LZ : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S :=
          ⟨L.1, bot_le, (mem_zoom.1 L.2).2⟩
        exact congrArg
          (fun z : Grassmann.ZoomType ell (⊥ : Submodule F2 (Space ι)) S => z.1)
          ((windowGrEquiv S).right_inv LZ) }
  unfold conditionalListAgreement
  symm
  apply DKKMS.avgOn_eq_avgOn_of_equiv e
  intro K
  let L := (windowPush S K.1).1
  have hL : L = blockAmbientVertex K.1 := by
    apply GrVertex.ext
    rfl
  have he : (e K).1 = L := by
    rfl
  have hmem := ambientListToCoordSpace_mem_globalRes_iff
    (A := fun L => ambientRestrictedList support V F L) K.1 G
  let localMem : Prop :=
    globalRes (globalRes G S) (K.1 : Submodule F2 S) ∈
      coordinateRestrictedListAssignment support V F K.1
  let ambientMem : Prop :=
    globalRes G (L : Submodule F2 (Space ι)) ∈ ambientRestrictedList support V F L
  have hiff : localMem ↔ ambientMem := by
    change localMem ↔
      globalRes G (L : Submodule F2 (Space ι)) ∈ ambientRestrictedList support V F L
    rw [hL]
    simp only [localMem, coordinateRestrictedListAssignment]
    exact hmem.symm
  rw [he]
  -- Rewrite by `propext hiff` and then `congr 1` rather than `simpa`: the `Decidable` instances
  -- here and inside `ambientRestrictedAgreement` differ, and unifying them directly is slow.
  unfold ambientRestrictedAgreement
  congr 1
  exact propext hiff

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- If the restricted-list agreement of `G` around `Q ≤ coordSpace V` is at least `C/4`, then the
restriction of `G` to `coordSpace V` is in the list decoded at threshold `C/4`. -/
theorem goodRestriction_implies_listDecoded
    {inst : ThreeLin ι E} {ell q : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V)
    (G : Space ι →ₗ[F2] F2)
    (hgood : C / 4 ≤
      Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V))
        (ambientRestrictedAgreement S V F G)) :
    globalRes G (coordSpace V) ∈
      listDecoded (coordinateRestrictedListAssignment S V F)
        (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) (C / 4) := by
  have hcond : C / 4 ≤
      conditionalListAgreement (coordinateRestrictedListAssignment S V F)
        (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩)
        (globalRes G (coordSpace V)) := by
    rw [← ambientRestrictedAgreement_avg_eq_conditionalListAgreement
      S V F Q hQV G]
    exact hgood
  simp only [listDecoded, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hcond

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- Under `j · 2^{-(ell - q)} ≤ C²/32`, the candidate set decoded at threshold `C/4` has at most
`decodedAnswerCount j C = ⌊8j/C⌋` elements. -/
theorem coordinateDecodedAnswerSet_card_le_eight_mul_of_quarter
    {inst : ThreeLin ι E} {ell q : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) (j : ℕ)
    (hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j)
    (hC : 0 < C)
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V)
    (hell : ell ≤ Module.finrank F2 (coordSpace V))
    (hqell : q ≤ ell)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) :
    (coordinateDecodedAnswerSet S V F (C / 4) Q).card ≤
      decodedAnswerCount j C := by
  let K : GrVertex q (coordSpace V) :=
    windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩
  let T := listDecoded (coordinateRestrictedListAssignment S V F) K (C / 4)
  have hquarter : 0 < C / 4 := by positivity
  have hstrict : (j : ℝ) * (1 / 2 ^ (ell - q)) < (C / 4) ^ 2 := by
    have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
    nlinarith
  have hlist := listDecoded_card_le hqell hell
    (coordinateRestrictedListAssignment S V F) K j (C / 4)
    (fun L => coordinateRestrictedListAssignment_card_le V S F
      (fun U v _ => hcard U v) L) hquarter hstrict
  have hdenom : 0 < (C / 4) ^ 2 -
      (j : ℝ) * (1 / 2 ^ (ell - q)) := sub_pos.mpr hstrict
  have hdenom_lower : C ^ 2 / 32 ≤
      (C / 4) ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q)) := by
    nlinarith
  have hscale : 0 ≤ 8 * (j : ℝ) / C := by positivity
  have hscale' := mul_le_mul_of_nonneg_left hdenom_lower hscale
  have hnormal :
      (8 * (j : ℝ) / C) * (C ^ 2 / 32) = (j : ℝ) * C / 4 := by
    field_simp [ne_of_gt hC]
    ring
  have htarget :
      (j : ℝ) * (C / 4) /
          ((C / 4) ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q))) ≤
        8 * (j : ℝ) / C := by
    apply (div_le_iff₀ hdenom).2
    calc
      (j : ℝ) * (C / 4) ≤
          (8 * (j : ℝ) / C) * (C ^ 2 / 32) := by
        rw [hnormal]
        nlinarith
      _ ≤ (8 * (j : ℝ) / C) *
          ((C / 4) ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q))) := hscale'
  have hset := coordinateDecodedAnswerSet_card_le S V F (C / 4) Q hQV
  have hset' :
      ((coordinateDecodedAnswerSet S V F (C / 4) Q).card : ℝ) ≤
        (T.card : ℝ) := by
    exact_mod_cast hset
  have hlist' : (T.card : ℝ) ≤
      (j : ℝ) * (C / 4) /
        ((C / 4) ^ 2 - (j : ℝ) * (1 / 2 ^ (ell - q))) := by
    simpa [T, K] using hlist
  have hbound :
      ((coordinateDecodedAnswerSet S V F (C / 4) Q).card : ℝ) ≤
        8 * (j : ℝ) / C := hset'.trans (hlist'.trans htarget)
  unfold decodedAnswerCount
  exact Nat.le_floor hbound

open Grassmann
omit [Fintype E] in
open Classical in
/-- If, for every `Q` with property `B` and positive covering mass, the posterior probability of
`good p Q` is at least `C/4`, then the joint mass of `B Q ∧ good p Q` is at least `C/4` times the
covering mass of `B`. -/
theorem coveringDist_conditionalGood_joint_ge
    {inst : ThreeLin ι E} {β : ℝ} {q : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (C : ℝ)
    (B : GrVertex q (Space ι) → Prop)
    (good : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → Prop)
    (hgood : ∀ Q, B Q → coveringDist inst β q U Q ≠ 0 →
      C / 4 ≤
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if good p Q then (1 : ℝ) else 0)) /
          coveringDist inst β q U Q) :
    C / 4 *
        wexp (Finset.univ : Finset (GrVertex q (Space ι)))
          (coveringDist inst β q U)
          (fun Q => if B Q then (1 : ℝ) else 0) ≤
      wexp (restrictionFinset inst U) (restrictionWeight inst β U)
        (fun p =>
          wexp (Finset.univ : Finset (GrVertex q (Space ι)))
            (uniformCoordDist q (restrVars inst U p))
            (fun Q =>
              if B Q ∧ good p Q then (1 : ℝ) else 0)) := by
  have hpoint : ∀ Q : GrVertex q (Space ι),
      C / 4 *
          (coveringDist inst β q U Q *
            (if B Q then (1 : ℝ) else 0)) ≤
        ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if B Q ∧ good p Q then (1 : ℝ) else 0) := by
    intro Q
    have hnonneg : 0 ≤
        ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if B Q ∧ good p Q then (1 : ℝ) else 0) := by
      apply Finset.sum_nonneg
      intro p hp
      exact mul_nonneg
        (mul_nonneg (restrictionWeight_nonneg hβ0 hβ1 U p)
          (uniformCoordDist_nonneg q (restrVars inst U p) Q)) (by
            split <;> norm_num)
    by_cases hBQ : B Q
    · by_cases hmass : coveringDist inst β q U Q = 0
      · have hnonneg' : 0 ≤
            ∑ p ∈ restrictionFinset inst U,
              if good p Q then
                restrictionWeight inst β U p *
                  uniformCoordDist q (restrVars inst U p) Q
              else 0 := by
          apply Finset.sum_nonneg
          intro p hp
          by_cases hgoodp : good p Q
          · simp [hgoodp]
            exact mul_nonneg (restrictionWeight_nonneg hβ0 hβ1 U p)
              (uniformCoordDist_nonneg q (restrVars inst U p) Q)
          · simp [hgoodp]
        simpa [hBQ, hmass] using hnonneg'
      · have hmass0 : 0 ≤ coveringDist inst β q U Q :=
          coveringDist_nonneg hβ0 hβ1 q U Q
        have hmasspos : 0 < coveringDist inst β q U Q :=
          lt_of_le_of_ne hmass0 (Ne.symm hmass)
        have hcond := (le_div_iff₀ hmasspos).mp (hgood Q hBQ hmass)
        simpa [hBQ] using hcond
    · simp [hBQ]
  unfold wexp
  calc
    C / 4 *
        ∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
          coveringDist inst β q U Q *
            (if B Q then (1 : ℝ) else 0) =
      ∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
        C / 4 *
          (coveringDist inst β q U Q *
            (if B Q then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
    _ ≤
        ∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
          ∑ p ∈ restrictionFinset inst U,
            restrictionWeight inst β U p *
              uniformCoordDist q (restrVars inst U p) Q *
                (if B Q ∧ good p Q then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact hpoint Q
    _ =
        ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            ∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
              uniformCoordDist q (restrVars inst U p) Q *
                (if B Q ∧ good p Q then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]

open Grassmann Boolean
open Classical in
/-- If `a` bounds the advice-event expectation of `B` from below and the hypothesis of
`coveringDist_conditionalGood_joint_ge` holds, then the restriction-weighted advice average of
`B ∧ good` is at least `a · (C/4) · (1 - 2^q / 2^k)`; the last factor accounts for linearly
dependent advice. -/
theorem restrictionWeighted_conditionalGood_advice_ge
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : U ∈ legitTuples inst k) (hqk : q ≤ k)
    (C : ℝ) (hC0 : 0 < C)
    (B : GrVertex q (Space ι) → Prop)
    (good : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → Prop)
    (hgood : ∀ Q, B Q → coveringDist inst β q U Q ≠ 0 →
      C / 4 ≤
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if good p Q then (1 : ℝ) else 0)) /
          coveringDist inst β q U Q)
    {a : ℝ} (ha : a ≤ adviceEventExp inst β q U B) :
    a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) ≤
      wexp (restrictionFinset inst U) (restrictionWeight inst β U)
        (fun p =>
          let V := pointVariables inst U p
          adviceAvg q V (fun x =>
            if hx : LinearIndependent F2 x then
              if B (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx)) ∧
                  good p (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx))
              then (1 : ℝ) else 0
            else 0)) := by
  let R := restrictionFinset inst U
  let w := restrictionWeight inst β U
  let rawB : ℝ :=
    wexp R w (fun p =>
      let V := pointVariables inst U p
      wexp (Finset.univ : Finset (GrVertex q (Space ι)))
        (uniformCoordDist q V) (fun Q => if B Q then (1 : ℝ) else 0))
  let rawGood : ℝ :=
    wexp R w (fun p =>
      wexp (Finset.univ : Finset (GrVertex q (Space ι)))
        (uniformCoordDist q (restrVars inst U p)) (fun Q =>
          if B Q ∧ good p Q then (1 : ℝ) else 0))
  have hbaseEq : adviceEventExp inst β q U B =
      wexp R w (fun p =>
        let V := pointVariables inst U p
        (1 - dependentTupleDensity q V.card) *
          wexp (Finset.univ : Finset (GrVertex q (Space ι)))
            (uniformCoordDist q V)
            (fun Q => if B Q then (1 : ℝ) else 0)) := by
    simpa [adviceEventExp, R, w] using
      (restrictionWeightedAdviceAvg_independent_span_uniformCoordDist
        (inst := inst) (β := β) (q := q) (k := k) (U := U) hU hqk
        (fun _U _V Q => if B Q then (1 : ℝ) else 0))
  have hrawB : adviceEventExp inst β q U B ≤ rawB := by
    rw [hbaseEq]
    unfold rawB
    have hw : IsProbWeight R w :=
      isProbWeight_restrictionWeight hβ0 hβ1 U
    apply hw.wexp_le_wexp
    intro p hp
    dsimp
    have hA0 : 0 ≤
        wexp (Finset.univ : Finset (GrVertex q (Space ι)))
          (uniformCoordDist q (pointVariables inst U p))
          (fun Q => if B Q then (1 : ℝ) else 0) := by
      unfold wexp
      apply Finset.sum_nonneg
      intro Q hQ
      exact mul_nonneg
        (uniformCoordDist_nonneg q (pointVariables inst U p) Q) (by
          by_cases hB : B Q <;> simp [hB])
    have hd0 : 0 ≤ dependentTupleDensity q
        (pointVariables inst U p).card := by
      unfold dependentTupleDensity
      positivity
    have hfactor : 1 - dependentTupleDensity q
        (pointVariables inst U p).card ≤ 1 := by linarith
    simpa using (mul_le_mul_of_nonneg_right hfactor hA0)
  have hrawGood : C / 4 * rawB ≤ rawGood := by
    have hjoint := coveringDist_conditionalGood_joint_ge
      hβ0 hβ1 C B good hgood
    rw [wexp_coveringDist_eq_restrictionWeightedUniformCoordDist
      (inst := inst) (β := β) (q := q) (U := U)
      (fun Q => if B Q then (1 : ℝ) else 0)] at hjoint
    simpa [rawB, rawGood, R, w] using hjoint
  have hrawGoodAdvice :
      (1 - (2 : ℝ) ^ q / 2 ^ k) * rawGood ≤
        wexp R w (fun p =>
          let V := pointVariables inst U p
          adviceAvg q V (fun x =>
            if hx : LinearIndependent F2 x then
              if B (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx)) ∧
                  good p (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx))
              then (1 : ℝ) else 0
            else 0)) := by
    unfold rawGood
    unfold wexp
    calc
      (1 - (2 : ℝ) ^ q / 2 ^ k) *
          ∑ p ∈ R, w p *
            (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
              uniformCoordDist q (restrVars inst U p) Q *
                (if B Q ∧ good p Q then (1 : ℝ) else 0)) =
        ∑ p ∈ R, (1 - (2 : ℝ) ^ q / 2 ^ k) *
          (w p *
            (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
              uniformCoordDist q (restrVars inst U p) Q *
                (if B Q ∧ good p Q then (1 : ℝ) else 0))) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ R, w p *
          (1 - dependentTupleDensity q
            (pointVariables inst U p).card) *
            (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
              uniformCoordDist q (restrVars inst U p) Q *
                (if B Q ∧ good p Q then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases hwp : w p = 0
        · simp [hwp]
        · have hvalid : inst.ValidRestriction U (toRestriction U p) :=
            validRestriction_of_restrictionWeight_ne_zero hwp
          have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
          have hcard : U.card = k := card_of_mem_legitTuples hU
          have hVcard : k ≤ (pointVariables inst U p).card := by
            dsimp [pointVariables]
            simpa [hcard] using le_card_restrictVars hlegit hvalid
          have hqV : q ≤ (pointVariables inst U p).card := hqk.trans hVcard
          have hdp : dependentTupleDensity q
              (pointVariables inst U p).card ≤ (2 : ℝ) ^ q / 2 ^ k := by
            have hdp' := dependentTupleDensity_le hqV
            have hpow : (2 : ℝ) ^ k ≤
                2 ^ (pointVariables inst U p).card := by
              exact pow_le_pow_right₀ (by norm_num) hVcard
            calc
              dependentTupleDensity q (pointVariables inst U p).card ≤
                  (2 : ℝ) ^ q /
                    2 ^ (pointVariables inst U p).card := hdp'
              _ ≤ (2 : ℝ) ^ q / 2 ^ k := by
                apply (div_le_div_iff₀ (by positivity) (by positivity)).2
                exact mul_le_mul_of_nonneg_left hpow (by positivity)
          have hA0 : 0 ≤
              ∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                uniformCoordDist q (restrVars inst U p) Q *
                  (if B Q ∧ good p Q then (1 : ℝ) else 0) := by
            apply Finset.sum_nonneg
            intro Q hQ
            exact mul_nonneg
              (uniformCoordDist_nonneg q (restrVars inst U p) Q) (by
                split <;> norm_num)
          have hpowqk : (2 : ℝ) ^ q ≤ 2 ^ k :=
            pow_le_pow_right₀ (by norm_num) hqk
          have hrho0 : 0 ≤ 1 - (2 : ℝ) ^ q / 2 ^ k := by
            apply sub_nonneg.mpr
            exact (div_le_iff₀ (by positivity)).2 (by simpa using hpowqk)
          have hfactor : 1 - (2 : ℝ) ^ q / 2 ^ k ≤
              1 - dependentTupleDensity q
                (pointVariables inst U p).card := by linarith
          have hleft :
              (1 - (2 : ℝ) ^ q / 2 ^ k) *
                  (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                    uniformCoordDist q (restrVars inst U p) Q *
                      (if B Q ∧ good p Q then (1 : ℝ) else 0)) ≤
                (1 - dependentTupleDensity q
                  (pointVariables inst U p).card) *
                  (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                    uniformCoordDist q (restrVars inst U p) Q *
                      (if B Q ∧ good p Q then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_right hfactor hA0
          calc
            (1 - (2 : ℝ) ^ q / 2 ^ k) *
                (w p *
                  (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                    uniformCoordDist q (restrVars inst U p) Q *
                      (if B Q ∧ good p Q then (1 : ℝ) else 0))) ≤
                w p *
                  ((1 - dependentTupleDensity q
                    (pointVariables inst U p).card) *
                    (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                      uniformCoordDist q (restrVars inst U p) Q *
                        (if B Q ∧ good p Q then (1 : ℝ) else 0))) := by
              calc
                (1 - (2 : ℝ) ^ q / 2 ^ k) *
                    (w p *
                      (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                        uniformCoordDist q (restrVars inst U p) Q *
                          (if B Q ∧ good p Q then (1 : ℝ) else 0))) =
                    w p * ((1 - (2 : ℝ) ^ q / 2 ^ k) *
                      (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                        uniformCoordDist q (restrVars inst U p) Q *
                          (if B Q ∧ good p Q then (1 : ℝ) else 0))) := by ring
                _ ≤ w p *
                    ((1 - dependentTupleDensity q
                      (pointVariables inst U p).card) *
                      (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                        uniformCoordDist q (restrVars inst U p) Q *
                          (if B Q ∧ good p Q then (1 : ℝ) else 0))) :=
                  mul_le_mul_of_nonneg_left hleft
                    (restrictionWeight_nonneg hβ0 hβ1 U p)
            _ = w p *
                (1 - dependentTupleDensity q
                  (pointVariables inst U p).card) *
                (∑ Q ∈ (Finset.univ : Finset (GrVertex q (Space ι))),
                  uniformCoordDist q (restrVars inst U p) Q *
                    (if B Q ∧ good p Q then (1 : ℝ) else 0)) := by ring
      _ = wexp R w (fun p =>
          let V := pointVariables inst U p
          adviceAvg q V (fun x =>
            if hx : LinearIndependent F2 x then
              if B (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx)) ∧
                  good p (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx))
              then (1 : ℝ) else 0
            else 0)) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hwp : w p = 0
        · simp [hwp]
        · have hvalid : inst.ValidRestriction U (toRestriction U p) :=
            validRestriction_of_restrictionWeight_ne_zero hwp
          have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
          have hcard : U.card = k := card_of_mem_legitTuples hU
          have hVcard : k ≤ (pointVariables inst U p).card := by
            dsimp [pointVariables]
            simpa [hcard] using le_card_restrictVars hlegit hvalid
          have hqV : q ≤ (pointVariables inst U p).card := hqk.trans hVcard
          have hrewrite := adviceAvg_independent_span_uniformCoordDist
            hqV (fun Q => if B Q ∧ good p Q then (1 : ℝ) else 0)
          dsimp
          rw [hrewrite]
          simp only [pointVariables, restrVars, wexp]
          ring
  have hrho0 : 0 ≤ 1 - (2 : ℝ) ^ q / 2 ^ k := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).2 (by simpa using
      (pow_le_pow_right₀ (by norm_num) hqk))
  calc
    a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) ≤
        adviceEventExp inst β q U B * (C / 4) *
          (1 - (2 : ℝ) ^ q / 2 ^ k) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha (by positivity)) hrho0
    _ ≤ rawB * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hrawB (by positivity)) hrho0
    _ ≤ rawGood * (1 - (2 : ℝ) ^ q / 2 ^ k) := by
      calc
        rawB * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) =
            (C / 4 * rawB) * (1 - (2 : ℝ) ^ q / 2 ^ k) := by ring
        _ ≤ rawGood * (1 - (2 : ℝ) ^ q / 2 ^ k) :=
          mul_le_mul_of_nonneg_right hrawGood hrho0
    _ ≤ _ := by simpa [mul_comm] using hrawGoodAdvice

open Boolean Grassmann
open Classical in
/-- The bound of `restrictionWeighted_conditionalGood_advice_ge` for the event that `Q` is lucky,
smooth and transverse, with `good` the event that the lucky first-prover functional has
restricted-list agreement at least `C/4`. -/
theorem fixedU_luckySmoothGood_advice_ge
    {inst : ThreeLin ι E} {β : ℝ} {k ell q : ℕ} {U : Finset E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (C : ℝ) (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k)
    (herror :
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤ C / 2)
    {a : ℝ}
    (ha : a ≤ adviceEventExp inst β q U
      (fun Q =>
        (blockLucky U (blockSupportFilter (S U) (F U)) C Q ∧
          Smooth inst β ell k U Q) ∧
          (Q : Submodule F2 (Space ι)) ⊓
            (inst.sideCondition U).H = ⊥)) :
    a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) ≤
      wexp (restrictionFinset inst U) (restrictionWeight inst β U)
        (fun p =>
          let V := pointVariables inst U p
          adviceAvg q V (fun x =>
            if hx : LinearIndependent F2 x then
              if
                ((blockLucky U (blockSupportFilter (S U) (F U)) C
                    (adviceVertex (liftAdvice x)
                      (liftAdvice_linearIndependent x hx)) ∧
                  Smooth inst β ell k U
                    (adviceVertex (liftAdvice x)
                      (liftAdvice_linearIndependent x hx))) ∧
                ((adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx) :
                      GrVertex q (Space ι)) : Submodule F2 (Space ι)) ⊓
                    (inst.sideCondition U).H = ⊥) ∧
                (∀ hQ : blockLucky U (blockSupportFilter (S U) (F U)) C
                    (adviceVertex (liftAdvice x)
                      (liftAdvice_linearIndependent x hx)),
                  C / 4 ≤
                    Probability.avgOn
                      (zoom ell
                        ((adviceVertex (liftAdvice x)
                          (liftAdvice_linearIndependent x hx) :
                          GrVertex q (Space ι)) :
                          Submodule F2 (Space ι))
                        (coordSpace (pointVariables inst U p)))
                      (ambientRestrictedAgreement S
                        (pointVariables inst U p) F
                        (dotFun (blockLuckyAnswer U
                          (blockSupportFilter (S U) (F U)) C
                          (adviceVertex (liftAdvice x)
                            (liftAdvice_linearIndependent x hx)) hQ))))
              then (1 : ℝ) else 0
            else 0)) := by
  let B : GrVertex q (Space ι) → Prop := fun Q =>
    (blockLucky U (blockSupportFilter (S U) (F U)) C Q ∧
      Smooth inst β ell k U Q) ∧
      (Q : Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥
  let good : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → Prop :=
    fun p Q => ∀ hQ : blockLucky U (blockSupportFilter (S U) (F U)) C Q,
      C / 4 ≤
        Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
          (coordSpace (restrVars inst U p)))
        (ambientRestrictedAgreement S (pointVariables inst U p) F
            (dotFun (blockLuckyAnswer U
              (blockSupportFilter (S U) (F U)) C Q hQ)))
  let : ∀ (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)),
      Decidable (good p Q) := fun _ _ => Classical.propDecidable _
  have hgood : ∀ Q, B Q → coveringDist inst β q U Q ≠ 0 →
      C / 4 ≤
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if good p Q then (1 : ℝ) else 0)) /
          coveringDist inst β q U Q := by
    intro Q hBQ hQmass
    have hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U :=
      le_varSpace_of_coveringDist_ne_zero hQmass
    have hQlucky : blockLucky U (blockSupportFilter (S U) (F U)) C Q := hBQ.1.1
    have hspec := blockLuckyAnswer_spec U (blockSupportFilter (S U) (F U)) C Q hQlucky
    have hfiber := fixedBlockAgreement_goodRestriction_ge
      hβ0 hβ1 hU hWH hWbot S F hF C Q hQvar hBQ.2
      (dotFun (blockLuckyAnswer U (blockSupportFilter (S U) (F U)) C Q hQlucky))
      hspec.1 hspec.2
      hC0 hqell hellk hBQ.1.2 herror hQmass
    have hgood_iff (p : ∀ e ∈ U, Option ι) :
        good p Q ↔
          C / 4 ≤
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p)))
              (ambientRestrictedAgreement S (pointVariables inst U p) F
                (dotFun (blockLuckyAnswer U
                  (blockSupportFilter (S U) (F U)) C Q hQlucky))) := by
      constructor
      · intro h
        exact h hQlucky
      · intro h hQ
        have heq : hQ = hQlucky := Subsingleton.elim _ _
        cases heq
        exact h
    have hsum :
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if good p Q then (1 : ℝ) else 0)) =
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if (C / 4 ≤
                    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
                      (coordSpace (restrVars inst U p)))
                    (ambientRestrictedAgreement S (pointVariables inst U p) F
                      (dotFun (blockLuckyAnswer U
                        (blockSupportFilter (S U) (F U)) C Q hQlucky)))) then
                (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [hgood_iff]
    have hfiber' : C / 4 ≤
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q *
              (if good p Q then (1 : ℝ) else 0)) /
          coveringDist inst β q U Q := by
      rw [hsum]
      simpa [good, hQlucky, pointVariables, restrVars] using hfiber
    exact hfiber'
  have hgen := restrictionWeighted_conditionalGood_advice_ge
    hβ0 hβ1 hU (by omega : q ≤ k) C hC0 B good hgood ha
  convert hgen using 1
  congr 1
  funext p
  dsimp
  congr 1
  funext x
  by_cases hx : LinearIndependent F2 x
  · rw [dite_eq_left hx, dite_eq_left hx]
    by_cases hEvent : B (adviceVertex (liftAdvice x)
        (liftAdvice_linearIndependent x hx)) ∧
        good p (adviceVertex (liftAdvice x)
          (liftAdvice_linearIndependent x hx))
    · simp only [B, good, pointVariables, restrVars,
        Grassmann.zoom_eq_grSlice, ThreeLin.sideCondition] at hEvent ⊢
      simp [hEvent]
    · simp only [B, good, pointVariables, restrVars,
        Grassmann.zoom_eq_grSlice, ThreeLin.sideCondition] at hEvent ⊢
      simp [hEvent]
  · simp [hx]

open Boolean Grassmann
open Classical in
/-- The points strategy of the paper. Let `Good` be a set of legitimate tuples of density at least
`d`, and suppose that for every `U ∈ Good` the error terms are at most `C/2` and the advice
expectation of the lucky, smooth, transverse event is at least `a`. Then, with the lucky first
prover and the decoded second prover, some seed `i` gives points value at least
`d · a · (C/4) · (1 - 2^q / 2^k) · C/(8j)`.

The factor `C/(8j)` is the cost of choosing one of the decoded candidates by the seed. -/
theorem exists_luckySmooth_points_strategy
    {inst : ThreeLin ι E} {β : ℝ} {j ell q k : ℕ} {C a d : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j)
    (hj : 0 < j) (hC0 : 0 < C) (hC1 : C < 1)
    (hqell : q < ell) (hellk : ell ≤ k)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32)
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hd : 0 ≤ d)
    (hGoodDensity : d * ((legitTuples inst k).card : ℝ) ≤
      (Good.card : ℝ))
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
  let Fsupport : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v) :=
    fun U v => blockSupportFilter (S U) (F U) v
  let W : Finset E → Submodule F2 (Space ι) := fun U =>
    Classical.choose (exists_block_complement (inst := inst) U)
  have hWH : ∀ U, W U ⊔ (inst.sideCondition U).H = inst.varSpace U := by
    intro U
    dsimp [W]
    exact (Classical.choose_spec
      (exists_block_complement (inst := inst) U)).2.1
  have hWbot : ∀ U, W U ⊓ (inst.sideCondition U).H = ⊥ := by
    intro U
    dsimp [W]
    exact (Classical.choose_spec
      (exists_block_complement (inst := inst) U)).2.2
  let B : Finset E → GrVertex q (Space ι) → Prop := fun U Q =>
    (blockLucky U (Fsupport U) C Q ∧ Smooth inst β ell k U Q) ∧
      (Q : Submodule F2 (Space ι)) ⊓
        (inst.sideCondition U).H = ⊥
  let P : Finset E → Finset ι → GrVertex q (Space ι) → Prop :=
    fun U V Q =>
      U ∈ Good ∧
        ((Q : Submodule F2 (Space ι)) ≤ coordSpace V ∧
          B U Q ∧
            ∀ hQ : blockLucky U (Fsupport U) C Q,
              C / 4 ≤
                Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
                  (coordSpace V))
                  (ambientRestrictedAgreement S V F
                    (dotFun (blockLuckyAnswer U (Fsupport U) C Q hQ))))
  have hfixed : ∀ U ∈ Good,
      a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) ≤
        wexp (restrictionFinset inst U) (restrictionWeight inst β U)
          (fun p =>
            let V := pointVariables inst U p
            adviceAvg q V (fun x =>
              if hx : LinearIndependent F2 x then
                if P U V (adviceVertex (liftAdvice x)
                    (liftAdvice_linearIndependent x hx)) then
                  (1 : ℝ) else 0
              else 0)) := by
    intro U hU
    have hFU := fixedU_luckySmoothGood_advice_ge
      (inst := inst) (β := β) (k := k) (ell := ell) (q := q) (U := U)
      hβ0 hβ1 (hGood U hU) (W := W U) (hWH U) (hWbot U) S F hF C hC0
      hqell hellk (herror U hU) (ha U hU)
    convert hFU using 1
    congr 1
    funext p
    simp only
    congr 1
    funext x
    by_cases hx : LinearIndependent F2 x
    · rw [dite_eq_left hx, dite_eq_left hx]
      let Q := adviceVertex (liftAdvice x)
        (liftAdvice_linearIndependent x hx)
      have hQV : (Q : Submodule F2 (Space ι)) ≤
          coordSpace (pointVariables inst U p) := by
        dsimp [Q, adviceVertex]
        exact adviceSpan_le_coordSpace x
      by_cases hEvent : B U Q ∧
          (∀ hQ : blockLucky U (Fsupport U) C Q,
            C / 4 ≤
              Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
                (coordSpace (pointVariables inst U p)))
                (ambientRestrictedAgreement S (pointVariables inst U p) F
                  (dotFun (blockLuckyAnswer U (Fsupport U) C Q hQ))))
      · have hPtrue : P U (pointVariables inst U p) Q :=
          ⟨hU, hQV, hEvent.1, hEvent.2⟩
        have hPtrue' : P U (pointVariables inst U p)
            (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx)) := by
          simpa [Q] using hPtrue
        rw [ite_eq_left hPtrue', ite_eq_left hEvent]
      · have hPfalse : ¬ P U (pointVariables inst U p) Q := by
          intro hP
          exact hEvent ⟨hP.2.2.1, hP.2.2.2⟩
        have hPfalse' : ¬ P U (pointVariables inst U p)
            (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx)) := by
          simpa [Q] using hPfalse
        rw [ite_eq_right hPfalse', ite_eq_right hEvent]
    · simp [hx]
  have hpow : (2 : ℝ) ^ q ≤ 2 ^ k := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrho : 0 ≤ 1 - (2 : ℝ) ^ q / 2 ^ k := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).2 (by simpa using hpow)
  have hcoef : 0 ≤ a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) := by
    positivity
  let I : Finset E → ℝ := fun U =>
    wexp (restrictionFinset inst U) (restrictionWeight inst β U)
      (fun p =>
        let V := pointVariables inst U p
        adviceAvg q V (fun x =>
          if hx : LinearIndependent F2 x then
            if P U V (adviceVertex (liftAdvice x)
                (liftAdvice_linearIndependent x hx)) then
              (1 : ℝ) else 0
          else 0))
  have hI_nonneg : ∀ U ∈ legitTuples inst k, 0 ≤ I U := by
    intro U _
    dsimp [I]
    apply (isProbWeight_restrictionWeight hβ0 hβ1 U).wexp_nonneg
    intro p _
    apply Probability.avg_nonneg
    intro x
    by_cases hx : LinearIndependent F2 x
    · by_cases hP : P U (pointVariables inst U p)
          (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
      · simp [hx, hP]
      · simp [hx, hP]
    · simp [hx]
  have hcardpos : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hlegit
  have hfilter :
      (legitTuples inst k).filter (fun U => U ∈ Good) = Good := by
    ext U
    constructor
    · intro hU
      exact (Finset.mem_filter.1 hU).2
    · intro hU
      exact Finset.mem_filter.2 ⟨hGood U hU, hU⟩
  have hIndicator :
      Probability.avgOn (legitTuples inst k)
          (fun U => if U ∈ Good then (1 : ℝ) else 0) =
        (Good.card : ℝ) / ((legitTuples inst k).card : ℝ) := by
    rw [DKKMS.avgOn_indicator, hfilter]
  have hweighted :
      d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) ≤
        Probability.avgOn (legitTuples inst k)
          (fun U =>
            if U ∈ Good then
              a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) else 0) := by
    have hdensity : d ≤
        (Good.card : ℝ) / ((legitTuples inst k).card : ℝ) :=
      (le_div_iff₀ hcardpos).2 hGoodDensity
    have hmul := mul_le_mul_of_nonneg_right hdensity hcoef
    have heq :
        Probability.avgOn (legitTuples inst k)
            (fun U =>
              if U ∈ Good then
                a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) else 0) =
          (Good.card : ℝ) / ((legitTuples inst k).card : ℝ) *
            (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) := by
      calc
        _ = Probability.avgOn (legitTuples inst k)
            (fun U =>
              (if U ∈ Good then (1 : ℝ) else 0) *
                (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k))) := by
          apply DKKMS.avgOn_congr
          intro U _
          by_cases hU : U ∈ Good <;> simp [hU]
        _ = Probability.avgOn (legitTuples inst k)
              (fun U => if U ∈ Good then (1 : ℝ) else 0) *
            (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) := by
          exact DKKMS.avgOn_mul_right _ _ _
        _ = _ := by rw [hIndicator]
    calc
      _ ≤ (Good.card : ℝ) / ((legitTuples inst k).card : ℝ) *
          (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) := hmul
      _ = _ := heq.symm
  have hmonotone :
      Probability.avgOn (legitTuples inst k)
          (fun U =>
            if U ∈ Good then
              a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) else 0) ≤
        Probability.avgOn (legitTuples inst k) I := by
    apply KMS.avgOn_le_avgOn
    intro U hU
    by_cases hUG : U ∈ Good
    · rw [ite_eq_left hUG]
      simpa [I] using hfixed U hUG
    · rw [ite_eq_right hUG]
      exact hI_nonneg U hU
  have hspan : d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) ≤
      spanEventExp inst β q k P := by
    calc
      _ ≤ Probability.avgOn (legitTuples inst k)
          (fun U =>
            if U ∈ Good then
              a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k) else 0) := hweighted
      _ ≤ Probability.avgOn (legitTuples inst k) I := hmonotone
      _ = spanEventExp inst β q k P := by
        dsimp [I]
        simp only [spanEventExp, pointsExp]
        apply congrArg (Probability.avgOn (legitTuples inst k))
        funext U
        apply congrArg
          (wexp (restrictionFinset inst U) (restrictionWeight inst β U))
        funext p
        apply congrArg (adviceAvg q (pointVariables inst U p))
        funext x
        by_cases hx : LinearIndependent F2 x
        · have hxlift : LinearIndependent F2 (liftAdvice x) :=
            liftAdvice_linearIndependent x hx
          rw [dite_eq_left hx, dite_eq_left hxlift]
          split <;> simp_all
        · have hxlift : ¬ LinearIndependent F2 (liftAdvice x) := by
            intro h
            exact hx (LinearIndependent.of_comp
              (coordSpace (pointVariables inst U p)).subtype h)
          rw [dite_eq_right hx, dite_eq_right hxlift]
  have hPcard : ∀ U : Finset E, ∀ V : Finset ι,
      ∀ Q : GrVertex q (Space ι), P U V Q →
        (coordinateDecodedAnswerSet S V F (C / 4) Q).card ≤
          decodedAnswerCount j C := by
    intro U V Q hP
    have hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V := hP.2.1
    have hB := hP.2.2.1
    have hLucky : blockLucky U (Fsupport U) C Q := hB.1.1
    have hzoom : (zoom ell (Q : Submodule F2 (Space ι))
        (coordSpace V)).Nonempty := by
      by_contra hne
      have hempty : zoom ell (Q : Submodule F2 (Space ι))
          (coordSpace V) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hfalse : ¬ C / 4 ≤ (0 : ℝ) := by linarith
      have hgood := hP.2.2.2 hLucky
      rw [hempty] at hgood
      exact hfalse (by simpa [Probability.avgOn] using hgood)
    obtain ⟨L, hL⟩ := hzoom
    have hLle : (L : Submodule F2 (Space ι)) ≤ coordSpace V :=
      (mem_zoom.1 hL).2
    have hell : ell ≤ Module.finrank F2 (coordSpace V) := by
      calc
        ell = Module.finrank F2 (L : Submodule F2 (Space ι)) := L.2.symm
        _ ≤ Module.finrank F2 (coordSpace V) :=
          Submodule.finrank_mono hLle
    exact coordinateDecodedAnswerSet_card_le_eight_mul_of_quarter
      S V F C Q j hcard hC0 hQV hell (by omega) hden
  have hPwin : ∀ U : Finset E, ∀ V : Finset ι,
      ∀ Q : GrVertex q (Space ι), P U V Q →
        ∃ b ∈ coordinateDecodedAnswerSet S V F (C / 4) Q,
          pointsAccepts inst U V
            (blockLuckyStrategyFirst Fsupport C U Q) b := by
    intro U V Q hP
    have hUlegit : inst.Legit U :=
      legit_of_mem_legitTuples (hGood U hP.1)
    have hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V := hP.2.1
    have hB := hP.2.2.1
    have hLucky : blockLucky U (Fsupport U) C Q := hB.1.1
    have hdecoded := goodRestriction_implies_listDecoded S V F C Q hQV
      (dotFun (blockLuckyAnswer U (Fsupport U) C Q hLucky))
      (hP.2.2.2 hLucky)
    have hsat : ∀ e ∈ U,
        inst.Satisfies (blockLuckyAnswer U (Fsupport U) C Q hLucky) e :=
      satisfies_of_blockGlobalRespects hUlegit
        (blockLuckyAnswer_spec U (Fsupport U) C Q hLucky).1
    obtain ⟨b, hb, hacc⟩ :=
      coordinateDecodedAnswerSet_exists_pointsAccepts_of_decoded
        U S V Q F (C / 4)
        (blockLuckyAnswer U (Fsupport U) C Q hLucky) hQV hdecoded hsat
    refine ⟨b, hb, ?_⟩
    simpa [blockLuckyStrategyFirst, hLucky, Fsupport] using hacc
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hj)
  have hcount : 1 ≤ 8 * (j : ℝ) / C := by
    apply (le_div_iff₀ hC0).2
    nlinarith [hC1]
  have hN : 0 < decodedAnswerCount j C :=
    decodedAnswerCount_pos hcount
  have hstrategy := exists_coordinateDecodedAnswerStrategySecond
    (inst := inst) (ell := ell) (q := q) (k := k)
    (N := decodedAnswerCount j C) (β := β) (C := C / 4)
    (a := d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)))
    hβ0 hβ1 hN
    (fun U Q => blockLuckyStrategyFirst Fsupport C U Q) P S F hPcard hPwin hspan
  have hstrategyCoef :
      0 ≤ d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) := by
    exact mul_nonneg hd hcoef
  have hinv := inv_decodedAnswerCount_ge hj hC0 hcount
  obtain ⟨i, hi⟩ := hstrategy
  refine ⟨i, ?_⟩
  calc
    d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (C / (8 * (j : ℝ))) ≤
        d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) *
          (decodedAnswerCount j C : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hinv hstrategyCoef
    _ = (d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k))) /
          (decodedAnswerCount j C : ℝ) := by
      simp only [div_eq_mul_inv]
    _ ≤ _ := hi

open Grassmann Boolean
open Classical in
/-- The points strategy from a uniform lucky-span estimate: if for every `U ∈ Good` the
probability that a `q`-space is lucky is at least `b`, and `a` is at most `b` minus the losses for
smoothness, linearly dependent advice and non-transverse spaces (`haFormula`), then the conclusion
of `exists_luckySmooth_points_strategy` holds. -/
theorem exists_luckySmooth_points_strategy_of_uniformLucky
    {inst : ThreeLin ι E} {β : ℝ} {j ell q k : ℕ} {C a b d : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j)
    (hj : 0 < j) (hC0 : 0 < C) (hC1 : C < 1)
    (hq1 : 1 ≤ q) (hqell : q < ell) (hell1 : 1 ≤ ell) (hellk : ell ≤ k)
    (hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32)
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hd : 0 ≤ d)
    (hGoodDensity : d * ((legitTuples inst k).card : ℝ) ≤
      (Good.card : ℝ))
    (hblock : ∀ U ∈ Good,
      b ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (inst.varSpace U))
        (fun Q => if blockLucky U (blockSupportFilter (S U) (F U)) C Q
          then (1 : ℝ) else 0))
    (herror : ∀ U ∈ Good,
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        C / 2)
    (ha0 : 0 ≤ a)
    (haFormula : ∀ U ∈ Good,
      a ≤
        ((b - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
            (2 : ℝ) ^ q / 2 ^ k) +
          ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
            2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
            (2 : ℝ) ^ q / 2 ^ k) - 1) +
        (((1 - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) -
            2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
            (2 : ℝ) ^ q / 2 ^ k) - 1))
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
  have hqk : q ≤ k := by omega
  have hqell' : q ≤ ell - 1 := by omega
  have hpow : (2 : ℝ) ^ q ≤ 2 ^ ell := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 := by
    exact (mul_le_mul_of_nonneg_right hpow hβ0).trans hβell
  refine exists_luckySmooth_points_strategy
    (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
    (C := C) (a := a) (d := d) hβ0 hβ1 S F hF hcard hj hC0 hC1
    hqell hellk hden Good hGood hd hGoodDensity herror ha0 ?_ hlegit
  intro U hU
  have hLuckySmooth := adviceLuckySmoothEventExp_ge
    (inst := inst) (β := β) (ell := ell) (q := q) (k := k) (U := U)
    hβ0 (hGood U hU) hq1 hqell' hell1 hellk hβell
    (fun Q => blockLucky U (blockSupportFilter (S U) (F U)) C Q) (hblock U hU)
  have hTrans := adviceEventExp_intersection_transverse_ge
    (inst := inst) (β := β) (ell := ell) (q := q) (k := k) (U := U)
    hβ0 hβ1 (hGood U hU) hq1 hqk hβq
    (fun Q => blockLucky U (blockSupportFilter (S U) (F U)) C Q)
    hLuckySmooth
  linarith [hTrans, haFormula U hU]

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- The parameters supplied by `GrassmannMain2`, stated without any source instance: given `j ≥ 1`
and `δ > 0`, there are `q`, `C ∈ (0, 1)`, `α` and dimension thresholds such that every Grassmann
list assignment in large enough dimension has lucky probability at least `α ell`.

As in the paper, `q`, `C` and `α` are chosen before the 3Lin instance, the tuple and the coloring.
-/
theorem exists_commonGrassmann_parameters
    (hMain2 : GrassmannMain2.{u}) {j : ℕ} {δ : ℝ}
    (hj : 1 ≤ j) (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell ≤ 1) ∧
      ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V]
          [Fintype V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
            IsGrassmannListAssignment ell j δ S F →
            α ell ≤ Probability.avg (fun Q : GrVertex q V =>
              if ∃ g : V →ₗ[F2] F2,
                C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0) := by
  -- Peel off the quantifiers and `convert` only the final `ite`: its `Decidable` instance differs
  -- from the one inside `GrassmannMain2`, and unifying them through the whole statement is slow.
  obtain ⟨q, C, hC0, hC1, α, hα, ell₀, hRest⟩ := hMain2 j hj δ hδ
  refine ⟨q, C, hC0, hC1, α, hα, ell₀, fun ell hell => ?_⟩
  obtain ⟨n₀, hn⟩ := hRest ell hell
  refine ⟨n₀, fun n hn' V _ _ _ _ _ hV S F hF => ?_⟩
  have hres := hn n hn' V hV S F hF
  convert hres using 2
  funext Q
  congr 1

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- The Grassmann estimate in a fixed dimension `n` applied to one block: for a legitimate tuple `U`
with complement `W` of dimension `n` and a side-conditioned list assignment, the probability that
a `q`-space of `varSpace U` is lucky is at least `α ell - 2^(|U| + q) / 2^(3k)`.

The dimension `n` is a parameter, so a caller can fix it from `GrassmannMain2` before enlarging the
source instance. -/
theorem commonGrassmann_blockLuckyWindow_at_parameters
    {inst : ThreeLin ι E} {j k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ} {ell n : ℕ}
    (hMainAt :
      ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V]
        [Fintype V] [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j δ S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0)) :
    ∀ U : Finset E, U ∈ legitTuples inst k →
    ∀ W : Submodule F2 (Space ι),
      W ⊔ (inst.sideCondition U).H = inst.varSpace U →
      W ⊓ (inst.sideCondition U).H = ⊥ →
      ∀ (S : Finset (BlockVertex inst ell k U))
        (F : ∀ v : BlockVertex inst ell k U,
          Finset (BlockColor inst ell k U v)),
        IsSideBlockListAssignment U j δ S F →
        Module.finrank F2 W = n →
        q ≤ k →
        q ≤ n →
        α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (inst.varSpace U))
            (fun Q => if blockLucky U (blockSupportFilter S F) C Q
              then (1 : ℝ) else 0) := by
  intro U hUtuple W hWH hWbot S F hAssign hdim hqk hqn
  have hUcard : U.card = k := card_of_mem_legitTuples hUtuple
  have hU : inst.Legit U := legit_of_mem_legitTuples hUtuple
  have hUB : inst.LegitB U := legitB_of_mem_legitTuples hUtuple
  have hOrd := blockTraceAssignment_isGrassmannListAssignment
    hUcard hU hUB hWH hWbot hAssign
  have hmain := hMainAt (↥W) hdim
    (blockTraceSupport hUcard hU hUB hWH hWbot S)
    (blockTraceAssignment hUcard hU hUB hWH hWbot S F) hOrd
  -- Restate `hmain` with the explicit `Classical.propDecidable` instance used below, so that the
  -- `linarith` calls see syntactically equal atoms.
  replace hmain : α ell ≤ Probability.avg (fun K : GrVertex q W =>
      @ite ℝ (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
        (Classical.propDecidable _) (1 : ℝ) 0) := by
    convert hmain using 2 ; (funext K; congr 1)
  have hfun :
      ∀ K : GrVertex q W,
        @ite ℝ
          (∃ gW : LocalFun W,
            C ≤ conditionalListAgreement
              (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
          (Classical.propDecidable _) (1 : ℝ) 0 ≤
        @ite ℝ (blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0 := by
    intro K
    have hevent :
        (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW) →
          blockLucky U (blockSupportFilter S F) C (blockAmbientVertex K) := by
      intro hE
      let F' := blockSupportFilter S F
      have htrace := blockTraceAssignment_eq_univ_supportFilter
        hUcard hU hUB hWH hWbot S F
      have hE' : ∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F') K gW := by
        simpa [htrace, F'] using hE
      exact blockLucky_of_conditionalListAgreement
        hUcard hU hUB hWH hWbot F' K C hE'
    by_cases hE : ∃ gW : LocalFun W,
        C ≤ conditionalListAgreement
          (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW
    · have hL := hevent hE
      simp [hE, hL]
    · by_cases hL : blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K) <;>
        simp [hE, hL]
  have hK : Nonempty (GrVertex q W) := by
    apply grVertex_nonempty
    rw [hdim]
    exact hqn
  have hfull := blockLucky_avgOn_fullWindow_ge
    hUtuple hqk hWH hWbot hK (blockSupportFilter S F) C
  calc
    α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avg (fun K : GrVertex q W =>
          @ite ℝ
            (∃ gW : LocalFun W,
              C ≤ conditionalListAgreement
                (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
            (Classical.propDecidable _) (1 : ℝ) 0) -
          (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      linarith [hmain]
    _ ≤ Probability.avg (fun K : GrVertex q W =>
        @ite ℝ (blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0) -
        (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      exact sub_le_sub_right (Probability.avg_le_avg hfun) _
    _ ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
        (inst.varSpace U))
      (fun Q => if blockLucky U (blockSupportFilter S F) C Q
        then (1 : ℝ) else 0) := hfull

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- `commonGrassmann_blockLuckyWindow_at_parameters` for all large `ell` and dimensions: the same
`q`, `C` and `α`, fixed before the source instance, give the lucky-probability bound on every
legitimate block. -/
theorem commonGrassmann_blockLuckyWindow_of_parameters
    {inst : ThreeLin ι E} {j k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ} {ell₀ : ℕ}
    (hMainN :
      ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V]
          [Fintype V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
            IsGrassmannListAssignment ell j δ S F →
            α ell ≤ Probability.avg (fun Q : GrVertex q V =>
              if ∃ g : V →ₗ[F2] F2,
                C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0)) :
    ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ U : Finset E, U ∈ legitTuples inst k →
      ∀ W : Submodule F2 (Space ι),
        W ⊔ (inst.sideCondition U).H = inst.varSpace U →
        W ⊓ (inst.sideCondition U).H = ⊥ →
        ∀ (S : Finset (BlockVertex inst ell k U))
          (F : ∀ v : BlockVertex inst ell k U,
            Finset (BlockColor inst ell k U v)),
          IsSideBlockListAssignment U j δ S F →
          Module.finrank F2 W = n →
          q ≤ k →
          q ≤ n →
          α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
            Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (inst.varSpace U))
              (fun Q => if blockLucky U (blockSupportFilter S F) C Q
                then (1 : ℝ) else 0) := by
  intro ell hell
  obtain ⟨n₀, hn₀⟩ := hMainN ell hell
  refine ⟨n₀, ?_⟩
  intro n hn U hUtuple W hWH hWbot S F hAssign hdim hqk hqn
  have hUcard : U.card = k := card_of_mem_legitTuples hUtuple
  have hU : inst.Legit U := legit_of_mem_legitTuples hUtuple
  have hUB : inst.LegitB U := legitB_of_mem_legitTuples hUtuple
  have hOrd := blockTraceAssignment_isGrassmannListAssignment
    hUcard hU hUB hWH hWbot hAssign
  have hmain := hn₀ n hn (↥W) hdim
    (blockTraceSupport hUcard hU hUB hWH hWbot S)
    (blockTraceAssignment hUcard hU hUB hWH hWbot S F) hOrd
  -- Restate `hmain` with the explicit `Classical.propDecidable` instance, as in
  -- `commonGrassmann_blockLuckyWindow_at_parameters`.
  replace hmain : α ell ≤ Probability.avg (fun K : GrVertex q W =>
      @ite ℝ (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
        (Classical.propDecidable _) (1 : ℝ) 0) := by
    convert hmain using 2 ; (funext K; congr 1)
  have hfun :
      ∀ K : GrVertex q W,
        @ite ℝ
          (∃ gW : LocalFun W,
            C ≤ conditionalListAgreement
              (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
          (Classical.propDecidable _) (1 : ℝ) 0 ≤
        @ite ℝ (blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0 := by
    intro K
    have hevent :
        (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW) →
          blockLucky U (blockSupportFilter S F) C (blockAmbientVertex K) := by
      intro hE
      let F' := blockSupportFilter S F
      have htrace := blockTraceAssignment_eq_univ_supportFilter
        hUcard hU hUB hWH hWbot S F
      have hE' : ∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F') K gW := by
        simpa [htrace, F'] using hE
      exact blockLucky_of_conditionalListAgreement
        hUcard hU hUB hWH hWbot F' K C hE'
    by_cases hE : ∃ gW : LocalFun W,
        C ≤ conditionalListAgreement
          (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW
    · have hL := hevent hE
      simp [hE, hL]
    · by_cases hL : blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K) <;>
        simp [hE, hL]
  have hK : Nonempty (GrVertex q W) := by
    apply grVertex_nonempty
    rw [hdim]
    exact hqn
  have hfull := blockLucky_avgOn_fullWindow_ge
    hUtuple hqk hWH hWbot hK (blockSupportFilter S F) C
  calc
    α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avg (fun K : GrVertex q W =>
          @ite ℝ
            (∃ gW : LocalFun W,
              C ≤ conditionalListAgreement
                (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
            (Classical.propDecidable _) (1 : ℝ) 0) -
          (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      linarith [hmain]
    _ ≤ Probability.avg (fun K : GrVertex q W =>
        @ite ℝ (blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0) -
        (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      exact sub_le_sub_right (Probability.avg_le_avg hfun) _
    _ ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
        (inst.varSpace U))
      (fun Q => if blockLucky U (blockSupportFilter S F) C Q
        then (1 : ℝ) else 0) := hfull

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- From `GrassmannMain2`: there are `q`, `C ∈ (0, 1)`, `α` and thresholds such that the lucky
probability on every legitimate KMS block is at least `α ell - 2^(|U| + q) / 2^(3k)`.

As in the paper, `q`, `C` and `α` are chosen once, before the tuple `U` and its side-conditioned
assignment. -/
theorem exists_commonGrassmann_blockLuckyWindow
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {j k : ℕ} {δ : ℝ}
    (hj : 1 ≤ j) (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell ≤ 1) ∧
      ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ U : Finset E, U ∈ legitTuples inst k →
        ∀ W : Submodule F2 (Space ι),
          W ⊔ (inst.sideCondition U).H = inst.varSpace U →
          W ⊓ (inst.sideCondition U).H = ⊥ →
          ∀ (S : Finset (BlockVertex inst ell k U))
            (F : ∀ v : BlockVertex inst ell k U,
              Finset (BlockColor inst ell k U v)),
            IsSideBlockListAssignment U j δ S F →
            Module.finrank F2 W = n →
            q ≤ k →
            q ≤ n →
            α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
              Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
                (inst.varSpace U))
                (fun Q => if blockLucky U (blockSupportFilter S F) C Q
                  then (1 : ℝ) else 0) := by
  classical
  rcases hMain2 j hj δ hδ with
    ⟨q, C, hC0, hC1, α, hα, ell₀, hell₀⟩
  refine ⟨q, C, hC0, hC1, α, hα, ell₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn₀⟩ := hell₀ ell hell
  refine ⟨n₀, ?_⟩
  intro n hn U hUtuple W hWH hWbot S F hAssign hdim hqk hqn
  have hUcard : U.card = k := card_of_mem_legitTuples hUtuple
  have hU : inst.Legit U := legit_of_mem_legitTuples hUtuple
  have hUB : inst.LegitB U := legitB_of_mem_legitTuples hUtuple
  have hOrd := blockTraceAssignment_isGrassmannListAssignment
    hUcard hU hUB hWH hWbot hAssign
  have hmain := hn₀ n hn (↥W) hdim
    (blockTraceSupport hUcard hU hUB hWH hWbot S)
    (blockTraceAssignment hUcard hU hUB hWH hWbot S F) hOrd
  -- Restate `hmain` with the explicit `Classical.propDecidable` instance, as in
  -- `commonGrassmann_blockLuckyWindow_at_parameters`.
  replace hmain : α ell ≤ Probability.avg (fun K : GrVertex q W =>
      @ite ℝ (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
        (Classical.propDecidable _) (1 : ℝ) 0) := by
    convert hmain using 2
  have hfun :
      ∀ K : GrVertex q W,
        @ite ℝ
          (∃ gW : LocalFun W,
            C ≤ conditionalListAgreement
              (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
          (Classical.propDecidable _) (1 : ℝ) 0 ≤
        @ite ℝ (blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0 := by
    intro K
    have hevent :
        (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW) →
          blockLucky U (blockSupportFilter S F) C (blockAmbientVertex K) := by
      intro hE
      let F' := blockSupportFilter S F
      have htrace := blockTraceAssignment_eq_univ_supportFilter
        hUcard hU hUB hWH hWbot S F
      have hE' : ∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F') K gW := by
        simpa [htrace, F'] using hE
      exact blockLucky_of_conditionalListAgreement
        hUcard hU hUB hWH hWbot F' K C hE'
    by_cases hE : ∃ gW : LocalFun W,
        C ≤ conditionalListAgreement
          (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW
    · have hL := hevent hE
      simp [hE, hL]
    · by_cases hL : blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K) <;>
        simp [hE, hL]
  have hK : Nonempty (GrVertex q W) := by
    apply grVertex_nonempty
    rw [hdim]
    exact hqn
  have hfull := blockLucky_avgOn_fullWindow_ge
    hUtuple hqk hWH hWbot hK (blockSupportFilter S F) C
  calc
    α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avg (fun K : GrVertex q W =>
          @ite ℝ
            (∃ gW : LocalFun W,
              C ≤ conditionalListAgreement
                (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
          (Classical.propDecidable _) (1 : ℝ) 0) -
          (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      linarith [hmain]
    _ ≤ Probability.avg (fun K : GrVertex q W =>
        @ite ℝ (blockLucky U (blockSupportFilter S F) C
          (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0) -
        (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      exact sub_le_sub_right (Probability.avg_le_avg hfun) _
    _ ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
        (inst.varSpace U))
      (fun Q => if blockLucky U (blockSupportFilter S F) C Q
        then (1 : ℝ) else 0) := hfull

open Boolean Grassmann
open Classical in
/-- `exists_commonGrassmann_blockLuckyWindow` combined with
`exists_luckySmooth_points_strategy_of_uniformLucky`: there are `q`, `C`, `α` and `ell₀` such that,
for `ell ≥ ell₀`, the numerical conditions of the paper imply that some seed gives points value at
least `d · a · (C/4) · (1 - 2^q / 2^k) · C/(8j)`.

The dimension threshold appears as `∃ n₀ : ℕ, n₀ ≤ 2 * k → …`, an existential over an
implication. As stated, `n₀ = 2 * k + 1` makes that clause hold trivially, so the conclusion after
`ell₀ ≤ ell` carries no information; the intended statement has `n₀ ≤ 2 * k` as a hypothesis on a
threshold fixed before `k`. -/
theorem exists_luckySmooth_points_strategy_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {β : ℝ} {j ell k : ℕ} {δ d a : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (S : ∀ U : Finset E, Finset (BlockVertex inst ell k U))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (hcard : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      (F U v).card ≤ j)
    (hj : 0 < j) (hδ : 0 < δ) (hd : 0 ≤ d)
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hGoodDensity : d * ((legitTuples inst k).card : ℝ) ≤
      (Good.card : ℝ))
    (hAssign : ∀ U ∈ Good,
      IsSideBlockListAssignment U j δ (S U) (F U))
    (hlegit : (legitTuples inst k).Nonempty) :
    ∃ q : ℕ, ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
      (ell₀ ≤ ell →
        ∃ n₀ : ℕ, n₀ ≤ 2 * k →
          (1 ≤ q) →
          (q < ell) →
          (1 ≤ ell) →
          (ell ≤ k) →
          ((2 : ℝ) ^ ell * β ≤ 1 / 8) →
          ((j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) →
          (∀ U ∈ Good,
            (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) +
                2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                  2 ^ (ell + 5)) ≤ C / 2) →
          (0 ≤ a) →
          (∀ U ∈ Good,
            a ≤
              (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1)) →
          ∃ i : Fin (decodedAnswerCount j C),
            d * (a * (C / 4) * (1 - (2 : ℝ) ^ q / 2 ^ k)) *
                (C / (8 * (j : ℝ))) ≤
              pointsValue inst β q k
                (spanAdviceStrategyFirst
                  (fun U Q => blockLuckyStrategyFirst
                    (fun U v => blockSupportFilter (S U) (F U) v) C U Q))
                (spanAdviceStrategySecond
                  (coordinateDecodedAnswerStrategySecond
                    (decodedAnswerCount j C) S F (C / 4) i))) := by
  classical
  rcases exists_commonGrassmann_blockLuckyWindow
      (hMain2 := hMain2) (inst := inst) (j := j) (k := k)
      (δ := δ) hj hδ with
    ⟨q, C, hC0, hC1, α, hα, ell₀, hell₀⟩
  refine ⟨q, C, α, ell₀, hC0, hC1, hα, ?_⟩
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
    have hSrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
      rw [finrank_varSpace hlegitU, hcardU]
    have hHrank : Module.finrank F2 (inst.sideCondition U).H = U.card := by
      change Module.finrank F2 (inst.eqSpace U) = U.card
      exact finrank_eqSpace hlegitU
    have hWHrank := Submodule.finrank_sup_add_finrank_inf_eq
      (W U) (inst.sideCondition U).H
    rw [hWH U, hWbot U, finrank_bot] at hWHrank
    omega
  intro hell
  obtain ⟨n₀, hn₀⟩ := hell₀ ell hell
  refine ⟨n₀, ?_⟩
  intro hnrank hq1 hqell hell1 hellk hβell hden herror ha0 haFormula
  have hqk : q ≤ k := by omega
  have hq2k : q ≤ 2 * k := by omega
  have hblock : ∀ U ∈ Good,
      α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) ≤
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (inst.varSpace U))
          (fun Q => if blockLucky U (blockSupportFilter (S U) (F U)) C Q
            then (1 : ℝ) else 0) := by
    intro U hU
    have hwindow := hn₀ (2 * k) hnrank U (hGood U hU) (W U)
      (hWH U) (hWbot U) (S U) (F U) (hAssign U hU)
      (hWrank U hU) hqk hq2k
    have hcardU : U.card = k := card_of_mem_legitTuples (hGood U hU)
    rw [hcardU] at hwindow
    exact hwindow
  exact exists_luckySmooth_points_strategy_of_uniformLucky
    (inst := inst) (β := β) (j := j) (ell := ell) (q := q) (k := k)
    (C := C) (a := a)
    (b := α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) (d := d)
    hβ0 hβ1 S F hF hcard hj hC0 hC1 hq1 hqell hell1 hellk hβell
    hden Good hGood hd hGoodDensity hblock herror ha0 haFormula hlegit

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- The bound of `fixedBlockAgreement_transverse_ge` for `ambientRestrictedAgreement` with any
second question `V` such that `coordSpace V ≤ varSpace U`. -/
theorem ambientRestrictedAgreement_transverse_ge
    {inst : ThreeLin ι E} {k ell q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (V : Finset ι) (hV : coordSpace V ≤ inst.varSpace U)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hC : C ≤ blockConditionalAgreement U
      (blockSupportFilter (S U) (F U)) Q G)
    (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k) :
    C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) ≤
      Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
        (inst.varSpace U)) (ambientRestrictedAgreement S V F G) := by
  have hfixed := fixedBlockAgreement_transverse_ge
    hU hWH hWbot S F C Q hQvar hQH G hGside hC hC0 hqell hellk
  have hpoint :
      ∀ L : GrVertex ell (Space ι),
        fixedBlockAgreement hU hWH hWbot S F G L ≤
          ambientRestrictedAgreement S V F G L := by
    intro L
    by_cases hL :
        (L : Submodule F2 (Space ι)) ≤ inst.varSpace U ∧
          (L : Submodule F2 (Space ι)) ⊓
            (inst.sideCondition U).H = ⊥
    · exact fixedBlockAgreement_le_ambientRestrictedAgreement
        hU hWH hWbot S V hV F hF G hGside L hL.1 hL.2
    · have hzero :
          fixedBlockAgreement hU hWH hWbot S F G L = 0 := by
        have hL' : ¬
            ((L : Submodule F2 (Space ι)) ≤ inst.varSpace U ∧
              (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥) := by
          simpa [ThreeLin.sideCondition] using hL
        simp [fixedBlockAgreement, hL']
      rw [hzero]
      exact ambientRestrictedAgreement_nonneg S V F G L
  have hmono :
      Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
          (inst.varSpace U)) (fixedBlockAgreement hU hWH hWbot S F G) ≤
        Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
          (inst.varSpace U)) (ambientRestrictedAgreement S V F G) :=
    KMS.avgOn_le_avgOn _ (fun L _ => hpoint L)
  linarith

open Boolean Grassmann
open Classical in
/-- The bound of `fixedBlockAgreement_condDist_ge` for `ambientRestrictedAgreement`: the expectation
under the conditioned covering distribution, after the transverse comparison and smoothness. -/
theorem ambientRestrictedAgreement_condDist_ge
    {inst : ThreeLin ι E} {β : ℝ} {k ell q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : BlockSupport (inst := inst) ell k)
    (V : Finset ι) (hV : coordSpace V ≤ inst.varSpace U)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : blockRestrictedListCovariance S F)
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (G : Space ι →ₗ[F2] F2)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hC : C ≤ blockConditionalAgreement U
      (blockSupportFilter (S U) (F U)) Q G)
    (hC0 : 0 < C) (hqell : q < ell) (hellk : ell ≤ k)
    (hsmooth : Smooth inst β ell k U Q) :
    C - (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) -
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
      wexp (Finset.univ : Finset (GrVertex ell (Space ι)))
        (condDist (coveringDist inst β ell U)
          (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
        (ambientRestrictedAgreement S V F G) := by
  have hAvg := ambientRestrictedAgreement_transverse_ge
    (W := W) hU hWH hWbot S V hV F hF C Q hQvar hQH G hGside hC hC0 hqell hellk
  have htransfer := avgOn_sub_le_wexp_condDist_covering
    (inst := inst) (ell := ell) Q hQvar hqell.le
      (by
        have hlegit := legit_of_mem_legitTuples hU
        have hcard := card_of_mem_legitTuples hU
        rw [finrank_varSpace hlegit, hcard]
        omega)
      hsmooth (ambientRestrictedAgreement S V F G)
      (fun L => by
        rw [abs_le]
        exact ⟨by linarith [ambientRestrictedAgreement_nonneg S V F G L],
          ambientRestrictedAgreement_le_one S V F G L⟩)
  linarith

end OuterPoints
end UniqueGames.KMS
