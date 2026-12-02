import UniqueGames.DKKMS.Soundness.Players
import UniqueGames.KMS.Soundness.RestrictedLists

/-!
# Khot–Minzer–Safra (KMS): the second prover's decoded answers

In the soundness proof, the second prover's answer is chosen from a short list of linear
functionals on `coordSpace V` decoded from the coloring, while the points game expects an answer
vector in the ambient space. This file lifts each decoded functional to an ambient vector
(`coordinateDecodedAnswerSet`), bounds the number of candidates by `8j/C`
(`coordinateDecodedAnswerSet_card_le_eight_mul`), enumerates them by a seed in `Fin N`, and shows
that a uniformly random seed loses at most a factor `1/N`. The main result,
`exists_coordinateDecodedAnswerStrategySecond`, fixes one seed: if every candidate list has at most
`N` elements and every event counted in a lower bound `a` has a compatible candidate, some
deterministic second-prover strategy achieves points value at least `a / N`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open DKKMS
open DKKMS.ThreeLin

open Grassmann Boolean

universe u v

variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {E : Type v} [DecidableEq E] [Fintype E]

/-! ## Local decoded functions as ambient answer candidates -/

/-- The finite set of ambient answer candidates obtained from the list decoded on `coordSpace V`.

When `Q` is not contained in `coordSpace V` the set is empty. Otherwise one ambient vector is
chosen for each decoded local functional; its restriction property is
`coordinateDecodedAnswerSet_mem_of_decoded`. -/
noncomputable def coordinateDecodedAnswerSet
    {inst : ThreeLin ι E} {ell q : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) : Finset (Space ι) := by
  classical
  by_cases hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V
  · let K : GrVertex q (coordSpace V) :=
      windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩
    exact (listDecoded (coordinateRestrictedListAssignment S V F) K C).image
      (fun g => Classical.choose (exists_coordSpaceAnswer_vector g))
  · exact ∅

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- The ambient candidate set is no larger than the decoded local-function set. -/
theorem coordinateDecodedAnswerSet_card_le
    {inst : ThreeLin ι E} {ell q : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V) :
    (coordinateDecodedAnswerSet S V F C Q).card ≤
      (listDecoded (coordinateRestrictedListAssignment S V F)
        (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) C).card := by
  simp only [coordinateDecodedAnswerSet, dite_eq_left hQV]
  exact Finset.card_image_le

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- Every decoded local functional has an ambient representative in the candidate set. -/
theorem coordinateDecodedAnswerSet_mem_of_decoded
    {inst : ThreeLin ι E} {ell q : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V)
    (g : LocalFun (coordSpace V))
    (hg : g ∈ listDecoded (coordinateRestrictedListAssignment S V F)
      (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) C) :
    ∃ b ∈ coordinateDecodedAnswerSet S V F C Q,
      globalRes (dotFun b) (coordSpace V) = g := by
  let b : Space ι := Classical.choose (exists_coordSpaceAnswer_vector g)
  have hb : globalRes (dotFun b) (coordSpace V) = g :=
    Classical.choose_spec (exists_coordSpaceAnswer_vector g)
  refine ⟨b, ?_, hb⟩
  simp only [coordinateDecodedAnswerSet, dite_eq_left hQV]
  exact Finset.mem_image.mpr ⟨g, hg, rfl⟩

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- A decoded restriction of a global functional gives a compatible ambient candidate. -/
theorem coordinateDecodedAnswerSet_mem_of_globalRes
    {inst : ThreeLin ι E} {ell q : ℕ}
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V)
    (G : Space ι →ₗ[F2] F2)
    (hG : globalRes G (coordSpace V) ∈
      listDecoded (coordinateRestrictedListAssignment S V F)
        (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) C) :
    ∃ b ∈ coordinateDecodedAnswerSet S V F C Q,
      globalRes (dotFun b) (coordSpace V) =
        globalRes G (coordSpace V) := by
  exact coordinateDecodedAnswerSet_mem_of_decoded S V F C Q hQV
    (globalRes G (coordSpace V)) hG

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- A decoded restriction of the first answer supplies a verifier-compatible
ambient second answer. -/
theorem coordinateDecodedAnswerSet_exists_pointsAccepts_of_decoded
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (Q : GrVertex q (Space ι))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (a : Space ι)
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V)
    (hdecoded : globalRes (dotFun a) (coordSpace V) ∈
      listDecoded (coordinateRestrictedListAssignment S V F)
        (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) C)
    (hsat : ∀ e ∈ U, inst.Satisfies a e) :
    ∃ b ∈ coordinateDecodedAnswerSet S V F C Q,
      pointsAccepts inst U V a b := by
  obtain ⟨b, hb, hEq⟩ := coordinateDecodedAnswerSet_mem_of_globalRes
    S V F C Q hQV (dotFun a) hdecoded
  refine ⟨b, hb, ?_⟩
  exact pointsAccepts_of_globalRes_eq hEq.symm hsat

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- On a lucky span `Q ≤ coordSpace V` of a legitimate tuple `U`: if the restriction to
`coordSpace V` of the first prover's answer `a` is in the decoded list, then some decoded candidate
`b` is compatible with `a` (`pointsAccepts inst U V a b`). -/
theorem blockLuckyAnswer_exists_decoded_pointsAccepts
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (Q : GrVertex q (Space ι))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (hU : inst.Legit U)
    (hQ : blockLucky U (F U) C Q)
    (hQV : (Q : Submodule F2 (Space ι)) ≤ coordSpace V) :
    let a := blockLuckyAnswer U (F U) C Q hQ
    globalRes (dotFun a) (coordSpace V) ∈
        listDecoded (coordinateRestrictedListAssignment S V F)
          (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) C →
      ∃ b ∈ coordinateDecodedAnswerSet S V F C Q,
        pointsAccepts inst U V a b := by
  dsimp
  intro hdecoded
  apply coordinateDecodedAnswerSet_exists_pointsAccepts_of_decoded
    U S V Q F C (blockLuckyAnswer U (F U) C Q hQ) hQV hdecoded
  exact satisfies_of_blockGlobalRespects hU
    (blockLuckyAnswer_spec U (F U) C Q hQ).1

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- When `Q ≤ coordSpace V`, `q ≤ ell ≤ dim (coordSpace V)` and `j · 2^{-(ell - q)} ≤ C² / 8`, the
candidate set has at most `8j/C` elements (the list-decoding bound of the paper). -/
theorem coordinateDecodedAnswerSet_card_le_eight_mul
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
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 8) :
    (coordinateDecodedAnswerSet S V F C Q).card ≤ (8 * (j : ℝ)) / C := by
  have hset := coordinateDecodedAnswerSet_card_le S V F C Q hQV
  have hdecoded := listDecoded_card_le_eight_mul hqell hell
    (coordinateRestrictedListAssignment S V F) (windowPull (coordSpace V)
      ⟨Q, bot_le, hQV⟩) j C
    (fun L => coordinateRestrictedListAssignment_card_le V S F
      (fun U v _ => hcard U v) L) hC hden
  have hset' :
      ((coordinateDecodedAnswerSet S V F C Q).card : ℝ) ≤
        ((listDecoded (coordinateRestrictedListAssignment S V F)
          (windowPull (coordSpace V) ⟨Q, bot_le, hQV⟩) C).card : ℝ) := by
    exact_mod_cast hset
  exact hset'.trans hdecoded

/-! ## The finite second-prover seed -/

/-- Enumerate a finite set by a seed in `Fin N`; seeds beyond the cardinality of the set give `0`. -/
noncomputable def finsetAnswerEnum {α : Type*} [Zero α]
    (S : Finset α) (N : ℕ) : Fin N → α :=
  fun i => if hi : (i : ℕ) < S.card then
    ((Finset.equivFinOfCardEq (s := S) rfl).symm ⟨(i : ℕ), hi⟩ : α)
  else 0

/-- Every member of a finite candidate set occurs in its padded enumeration. -/
theorem finsetAnswerEnum_hit {α : Type*} [Zero α]
    (S : Finset α) {N : ℕ} (hS : S.card ≤ N)
    (b : α) (hb : b ∈ S) :
    ∃ i : Fin N, finsetAnswerEnum S N i = b := by
  let e : S ≃ Fin S.card := Finset.equivFinOfCardEq (s := S) rfl
  let i : Fin N :=
    ⟨(e ⟨b, hb⟩ : Fin S.card).val,
      lt_of_lt_of_le (e ⟨b, hb⟩).isLt hS⟩
  refine ⟨i, ?_⟩
  have hi : (i : ℕ) < S.card := (e ⟨b, hb⟩).isLt
  unfold finsetAnswerEnum
  rw [dite_eq_left hi]
  have hindex : (⟨(i : ℕ), hi⟩ : Fin S.card) = e ⟨b, hb⟩ := by
    rfl
  rw [hindex, e.symm_apply_apply]

/-- The decoded ambient candidates, padded to a fixed finite seed type. -/
noncomputable def coordinateDecodedAnswerEnum
    {inst : ThreeLin ι E} {ell q : ℕ} (N : ℕ)
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) : Fin N → Space ι :=
  finsetAnswerEnum (coordinateDecodedAnswerSet S V F C Q) N

omit [DecidableEq E] [Fintype E] in
/-- A decoded candidate is selected by some seed in the fixed enumeration. -/
theorem coordinateDecodedAnswerEnum_hit
    {inst : ThreeLin ι E} {ell q : ℕ} (N : ℕ)
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hcard : (coordinateDecodedAnswerSet S V F C Q).card ≤ N)
    (b : Space ι) (hb : b ∈ coordinateDecodedAnswerSet S V F C Q) :
    ∃ i : Fin N, coordinateDecodedAnswerEnum N S V F C Q i = b := by
  exact finsetAnswerEnum_hit (coordinateDecodedAnswerSet S V F C Q) hcard b hb

omit [DecidableEq E] [Fintype E] in
/-- Uniformly choosing the finite seed hits any prescribed decoded candidate with
probability at least `1/N`, the paper's list-selection factor. -/
theorem coordinateDecodedAnswerEnum_hit_avg
    {inst : ThreeLin ι E} {ell q : ℕ} (N : ℕ)
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hcard : (coordinateDecodedAnswerSet S V F C Q).card ≤ N)
    (b : Space ι)
    (hb : b ∈ coordinateDecodedAnswerSet S V F C Q) :
    (N : ℝ)⁻¹ ≤ Probability.avg (fun i : Fin N =>
      if coordinateDecodedAnswerEnum N S V F C Q i = b then (1 : ℝ) else 0) := by
  classical
  have h := DKKMS.inv_le_avg_indicator
    (coordinateDecodedAnswerEnum N S V F C Q) b
    (coordinateDecodedAnswerEnum_hit N S V F C Q hcard b hb)
  convert h using 1
  apply congrArg Probability.avg
  funext i
  by_cases hi : coordinateDecodedAnswerEnum N S V F C Q i = b <;> simp [hi]

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- If one decoded candidate is verifier-compatible, uniform seed selection
retains the corresponding `1/N` acceptance probability. -/
theorem coordinateDecodedAnswerEnum_pointsAccepts_hit_avg
    {inst : ThreeLin ι E} {ell q : ℕ} (N : ℕ) (U : Finset E)
    (S : BlockSupport (inst := inst) ell k) (V : Finset ι)
    (Q : GrVertex q (Space ι))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (hcard : (coordinateDecodedAnswerSet S V F C Q).card ≤ N)
    (hwin : ∃ b ∈ coordinateDecodedAnswerSet S V F C Q,
      pointsAccepts inst U V (s₁ U Q) b) :
    (N : ℝ)⁻¹ ≤ Probability.avg (fun i : Fin N =>
      if pointsAccepts inst U V (s₁ U Q)
          (coordinateDecodedAnswerEnum N S V F C Q i) then (1 : ℝ) else 0) := by
  classical
  rcases hwin with ⟨b, hb, haccept⟩
  calc
    (N : ℝ)⁻¹ ≤ Probability.avg (fun i : Fin N =>
        if coordinateDecodedAnswerEnum N S V F C Q i = b then (1 : ℝ) else 0) :=
      coordinateDecodedAnswerEnum_hit_avg N S V F C Q hcard b hb
    _ ≤ Probability.avg (fun i : Fin N =>
        if pointsAccepts inst U V (s₁ U Q)
            (coordinateDecodedAnswerEnum N S V F C Q i) then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro i
      by_cases hi : coordinateDecodedAnswerEnum N S V F C Q i = b
      · simp [hi, haccept]
      · by_cases hacc : pointsAccepts inst U V (s₁ U Q)
            (coordinateDecodedAnswerEnum N S V F C Q i) <;>
          simp [hi, hacc]

/-- The seed size `⌊8j/C⌋`, the list-decoding bound rounded down. -/
noncomputable def decodedAnswerCount (j : ℕ) (C : ℝ) : ℕ :=
  Nat.floor (8 * (j : ℝ) / C)

theorem decodedAnswerCount_pos {j : ℕ} {C : ℝ}
    (hB : 1 ≤ 8 * (j : ℝ) / C) : 0 < decodedAnswerCount j C := by
  unfold decodedAnswerCount
  exact Nat.floor_pos.2 hB

/-- If `1 ≤ 8j/C`, then `C/(8j) ≤ 1/⌊8j/C⌋`: the rounded seed still gives hit probability at
least `C/(8j)`. -/
theorem inv_decodedAnswerCount_ge {j : ℕ} {C : ℝ}
    (hj : 0 < j) (hC : 0 < C)
    (hB : 1 ≤ 8 * (j : ℝ) / C) :
    C / (8 * (j : ℝ)) ≤ (decodedAnswerCount j C : ℝ)⁻¹ := by
  have hN : 0 < decodedAnswerCount j C := decodedAnswerCount_pos hB
  have hNr : (0 : ℝ) < decodedAnswerCount j C := by
    exact_mod_cast hN
  have hBr : 0 ≤ 8 * (j : ℝ) / C :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans hB
  have hfloor : (decodedAnswerCount j C : ℝ) ≤
      8 * (j : ℝ) / C := by
    unfold decodedAnswerCount
    exact Nat.floor_le hBr
  have hinv := one_div_le_one_div_of_le hNr hfloor
  calc
    C / (8 * (j : ℝ)) = (8 * (j : ℝ) / C)⁻¹ := by
      field_simp [ne_of_gt hC, ne_of_gt (show (0 : ℝ) < 8 * (j : ℝ) by positivity)]
    _ ≤ (decodedAnswerCount j C : ℝ)⁻¹ := by
      simpa [one_div] using hinv

omit [DecidableEq E] [Fintype E] in
/-- Under the hypotheses of `coordinateDecodedAnswerSet_card_le_eight_mul`, the candidate set has at
most `decodedAnswerCount j C = ⌊8j/C⌋` elements, since its cardinality is an integer at most
`8j/C`. -/
theorem coordinateDecodedAnswerSet_card_le_decodedAnswerCount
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
    (hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 8) :
    (coordinateDecodedAnswerSet S V F C Q).card ≤ decodedAnswerCount j C := by
  have hbound := coordinateDecodedAnswerSet_card_le_eight_mul S V F C Q j
    hcard hC hQV hell hqell hden
  have hbound' :
      ((coordinateDecodedAnswerSet S V F C Q).card : ℝ) ≤
      8 * (j : ℝ) / C := by
    exact_mod_cast hbound
  exact Nat.le_floor hbound'

/-! ## Exchanging the finite second-prover seed -/

open Classical in
/-- Averaging over a finite seed commutes with the points-game expectation.

This is the step of the paper in which the second prover is randomized: the seed average is moved
inside the averages over `U`, the restriction and the advice. -/
theorem pointsExp_avg_seed_comm
    {inst : ThreeLin ι E} {q k N : ℕ} (hN : 0 < N)
    (f : Fin N → Finset E → Finset ι → Advice ι q → ℝ) :
    Probability.avg (fun i : Fin N =>
      pointsExp inst β q k (f i)) =
      pointsExp inst β q k (fun U V x =>
        Probability.avg (fun i : Fin N => f i U V x)) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold pointsExp
  rw [DKKMS.avg_avgOn_comm]
  apply congrArg (Probability.avgOn (legitTuples inst k))
  funext U
  rw [DKKMS.avg_wexp_comm]
  apply congrArg
    (wexp (restrictionFinset inst U) (restrictionWeight inst β U))
  funext p
  dsimp
  unfold adviceAvg
  exact Probability.avg_avg_comm _

open Grassmann Boolean
open Classical in
/-- The points-model expectation is homogeneous in its acceptance integrand. -/
theorem pointsExp_const_mul
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} (c : ℝ)
    (f : Finset E → Finset ι → Advice ι q → ℝ) :
    pointsExp inst β q k (fun U V x => c * f U V x) =
      c * pointsExp inst β q k f := by
  unfold pointsExp
  have hadvice (U : Finset E) (p : ∀ e ∈ U, Option ι) :
      adviceAvg q (pointVariables inst U p)
          (fun x => c * f U (pointVariables inst U p) (liftAdvice x)) =
        c * adviceAvg q (pointVariables inst U p)
          (fun x => f U (pointVariables inst U p) (liftAdvice x)) := by
    unfold adviceAvg
    exact Probability.avg_mul_left c _
  have hinner :
      (fun U : Finset E =>
        wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
          adviceAvg q (pointVariables inst U p)
            (fun x => c * f U (pointVariables inst U p) (liftAdvice x)))) =
      (fun U : Finset E => c *
        wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
          adviceAvg q (pointVariables inst U p)
            (fun x => f U (pointVariables inst U p) (liftAdvice x)))) := by
    funext U
    rw [show (fun p => adviceAvg q (pointVariables inst U p)
          (fun x => c * f U (pointVariables inst U p) (liftAdvice x))) =
        (fun p => c * adviceAvg q (pointVariables inst U p)
          (fun x => f U (pointVariables inst U p) (liftAdvice x))) by
      funext p
      exact hadvice U p]
    exact DKKMS.wexp_const_mul _ _ _ _
  rw [hinner]
  exact DKKMS.avgOn_const_mul _ _ _

/-! ## The paper's finite second-prover strategy -/

/-- The `i`-th deterministic second-prover answer in the finite decoded list. -/
noncomputable def coordinateDecodedAnswerStrategySecond
    {inst : ThreeLin ι E} {ell q : ℕ} (N : ℕ)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) (C : ℝ) (i : Fin N)
    (V : Finset ι) (Q : GrVertex q (Space ι)) : Space ι :=
  coordinateDecodedAnswerEnum N S V F C Q i

/-- Derandomizing the seed: if every decoded candidate set for an event `P` has at most `N`
elements, every event `P U V Q` has a candidate compatible with the first prover's answer, and
`a ≤ spanEventExp inst β q k P`, then some seed `i : Fin N` gives a deterministic second-prover
strategy with points value at least `a / N`.

The proof exchanges the seed average with the points-game expectation
(`pointsExp_avg_seed_comm`) and then picks a seed whose value is at least the average. -/
theorem exists_coordinateDecodedAnswerStrategySecond
    {inst : ThreeLin ι E} {ell q k N : ℕ} {β C a : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hN : 0 < N)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hcard : ∀ U : Finset E, ∀ V : Finset ι,
      ∀ Q : GrVertex q (Space ι), P U V Q →
        (coordinateDecodedAnswerSet S V F C Q).card ≤ N)
    (hwin : ∀ U : Finset E, ∀ V : Finset ι,
      ∀ Q : GrVertex q (Space ι), P U V Q →
        ∃ b ∈ coordinateDecodedAnswerSet S V F C Q,
          pointsAccepts inst U V (s₁ U Q) b)
    (ha : a ≤ spanEventExp inst β q k P) :
    ∃ i : Fin N,
      a / (N : ℝ) ≤
        pointsValue inst β q k (spanAdviceStrategyFirst s₁)
          (spanAdviceStrategySecond
            (coordinateDecodedAnswerStrategySecond N S F C i)) := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let c : ℝ := (N : ℝ)⁻¹
  let Pᵢ : Fin N → Finset E → Finset ι → GrVertex q (Space ι) → Prop :=
    fun i U V Q =>
      P U V Q ∧ pointsAccepts inst U V (s₁ U Q)
        (coordinateDecodedAnswerStrategySecond N S F C i V Q)
  have hpoint : ∀ U V (x : Advice ι q),
      c * (if hx : LinearIndependent F2 x then
          if P U V (adviceVertex x hx) then (1 : ℝ) else 0
        else 0) ≤
        Probability.avg (fun i : Fin N =>
          if hx : LinearIndependent F2 x then
            @ite ℝ (Pᵢ i U V (adviceVertex x hx))
              (Classical.propDecidable _) (1 : ℝ) 0
          else 0) := by
    intro U V x
    by_cases hx : LinearIndependent F2 x
    · let Q := adviceVertex x hx
      by_cases hP : P U V Q
      · obtain ⟨b, hb, haccept⟩ := hwin U V Q hP
        have hhit := coordinateDecodedAnswerEnum_pointsAccepts_hit_avg
          N U S V Q F C s₁ (hcard U V Q hP) ⟨b, hb, haccept⟩
        have hhit' : c ≤ Probability.avg (fun i : Fin N =>
            if pointsAccepts inst U V (s₁ U Q)
                (coordinateDecodedAnswerStrategySecond N S F C i V Q)
            then (1 : ℝ) else 0) := by
          dsimp [c, coordinateDecodedAnswerStrategySecond]
          exact hhit
        simpa [hx, hP, Pᵢ, Q] using hhit'
      · have hnonneg : 0 ≤ Probability.avg (fun i : Fin N =>
          @ite ℝ (Pᵢ i U V Q) (Classical.propDecidable _) (1 : ℝ) 0) := by
          apply Probability.avg_nonneg
          intro i
          split <;> norm_num
        simp [hx, hP, Pᵢ, Q, c]
    · simp [hx]
  have hmon :
      pointsExp inst β q k (fun U V x => c *
          (if hx : LinearIndependent F2 x then
            if P U V (adviceVertex x hx) then (1 : ℝ) else 0
          else 0)) ≤
        pointsExp inst β q k (fun U V x =>
          Probability.avg (fun i : Fin N =>
            if hx : LinearIndependent F2 x then
              @ite ℝ (Pᵢ i U V (adviceVertex x hx))
                (Classical.propDecidable _) (1 : ℝ) 0
            else 0)) := by
    exact pointsExp_le_pointsExp inst β q k hβ0 hβ1 _ _ hpoint
  have hcomm :
      Probability.avg (fun i : Fin N => spanEventExp inst β q k (Pᵢ i)) =
        pointsExp inst β q k (fun U V x =>
          Probability.avg (fun i : Fin N =>
            if hx : LinearIndependent F2 x then
              @ite ℝ (Pᵢ i U V (adviceVertex x hx))
                (Classical.propDecidable _) (1 : ℝ) 0
            else 0)) := by
    unfold spanEventExp
    exact pointsExp_avg_seed_comm (inst := inst) (β := β)
      (q := q) (k := k) hN
      (fun i U V x =>
        if hx : LinearIndependent F2 x then
          @ite ℝ (Pᵢ i U V (adviceVertex x hx))
            (Classical.propDecidable _) (1 : ℝ) 0
        else 0)
  have hseed : c * spanEventExp inst β q k P ≤
      Probability.avg (fun i : Fin N => spanEventExp inst β q k (Pᵢ i)) := by
    calc
      c * spanEventExp inst β q k P =
          pointsExp inst β q k (fun U V x => c *
            (if hx : LinearIndependent F2 x then
              if P U V (adviceVertex x hx) then (1 : ℝ) else 0
            else 0)) := by
        symm
        exact pointsExp_const_mul c
          (fun U V x =>
            if hx : LinearIndependent F2 x then
              if P U V (adviceVertex x hx) then (1 : ℝ) else 0
            else 0)
      _ ≤ pointsExp inst β q k (fun U V x =>
          Probability.avg (fun i : Fin N =>
            if hx : LinearIndependent F2 x then
              @ite ℝ (Pᵢ i U V (adviceVertex x hx))
                (Classical.propDecidable _) (1 : ℝ) 0
            else 0)) := hmon
      _ = Probability.avg (fun i : Fin N => spanEventExp inst β q k (Pᵢ i)) :=
        hcomm.symm
  have hseed' : a / (N : ℝ) ≤
      Probability.avg (fun i : Fin N => spanEventExp inst β q k (Pᵢ i)) := by
    have hca : 0 ≤ c := by
      dsimp [c]
      positivity
    have ha' : c * a ≤ c * spanEventExp inst β q k P :=
      mul_le_mul_of_nonneg_left ha hca
    have hac : a / (N : ℝ) = c * a := by
      dsimp [c]
      field_simp
    rw [hac]
    exact ha'.trans hseed
  have hvalues :
      Probability.avg (fun i : Fin N => spanEventExp inst β q k (Pᵢ i)) ≤
        Probability.avg (fun i : Fin N =>
          pointsValue inst β q k (spanAdviceStrategyFirst s₁)
            (spanAdviceStrategySecond
              (coordinateDecodedAnswerStrategySecond N S F C i))) := by
    apply Probability.avg_le_avg
    intro i
    apply spanEventExp_le_pointsValue hβ0 hβ1
      (s₁ := s₁)
      (s₂ := coordinateDecodedAnswerStrategySecond N S F C i)
      (P := Pᵢ i)
    intro U V Q hPᵢ
    exact hPᵢ.2
  let value : Fin N → ℝ := fun i =>
    pointsValue inst β q k (spanAdviceStrategyFirst s₁)
      (spanAdviceStrategySecond
        (coordinateDecodedAnswerStrategySecond N S F C i))
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image (s := (Finset.univ : Finset (Fin N)))
      (f := value) (by simp)
  have hi : Probability.avg value ≤ value i := by
    rw [Probability.avg_fin_eq_sum_div]
    have hsum : (Finset.univ.sum value) ≤
        (Finset.univ.sum (fun _j : Fin N => value i)) := by
      refine Finset.sum_le_sum ?_
      intro j _
      exact hmax j (by simp)
    calc
      (Finset.univ.sum value) / (N : ℝ) ≤
          (Finset.univ.sum (fun _j : Fin N => value i)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)
      _ = value i := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_fin]
        field_simp [ne_of_gt hN]
  refine ⟨i, ?_⟩
  exact hseed'.trans (hvalues.trans hi)

end OuterPoints
end UniqueGames.KMS
