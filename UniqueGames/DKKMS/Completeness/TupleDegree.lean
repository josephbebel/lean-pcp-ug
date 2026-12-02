import UniqueGames.DKKMS.Statements

/-!
# The tuple-degree estimate

The completeness lemma of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* (Lemma (Completeness), Section 5.1), bounds the completeness loss by
`(Σ_{e ∈ Eq'} deg e)/|𝒰|` (`completeness_fraction`), where `deg(e)` counts the legitimate
`k`-tuples containing `e`.  The paper writes this as `kε`, which is what it is when the degrees are
all equal: `sum_tupleDeg` gives `Σ_{e ∈ E} deg e = k|𝒰|`, so the average degree is exactly
`k|𝒰|/|E|` and a set `Eq'` of size `ε|E|` contributes `εk|𝒰|`.

Degrees are *not* equal for a general instance (legitimacy biases which tuples exist), so this
file proves the estimate that replaces equality: no equation lies in more than `227` times the
average number of tuples (`tupleDeg_mul_card_le`, `exists_tupleDeg_bound`).  This is the slack the
paper absorbs when it drops the illegitimate tuples.

The proof is a swap and a double count.  Fix `e` and a legitimate tuple `U ∋ e`; any equation `e'`
blocked by none of `U`'s other members can replace `e`, and for fixed `e'` that swap is injective,
so it witnesses `deg(e')` from below.  Summing over `e'` counts the same pairs the other way:

    deg(e) · (|E| − 226(k−1))  ≤  Σ_{e'} deg(e')  =  k|𝒰| ,

and `deg(e) ≤ |𝒰|` absorbs the correction, giving `C = 227` with no largeness assumption on
`|E|`; the `O(k²/|X|)` shape the paper suggests is not needed.

The constant does not depend on the instance, which is what the reduction requires: it must fix
`ε₀` before seeing the instance.  Uniformity comes from `IsRegular.degree` (every variable lies in
exactly five equations), and the constant is `227` rather than `17` because `LegitB` blocks by
two-step reachability where `Legit` blocks by one.
-/

noncomputable section

namespace UniqueGames.DKKMS



open scoped BigOperators

/-! ## The equations blocked by one equation

Adding an equation `e'` to a legitimate tuple can fail for two reasons: `e'` may share a variable
with a member `f` (breaking `Legit`), or a variable of `e'` may co-occur with a variable of `f`
inside some third equation (breaking `LegitB`).  Both are captured by `blockedBy f`, which is
small, uniformly in the instance, because every variable lies in exactly five equations.

Sharing a variable is a special case of co-occurring (take the third equation to be `e'` itself),
so one set covers both failures.
-/

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E}

open Classical in
/-- The equations using a given variable. -/
def eqsOf (inst : ThreeLin ι E) (i : ι) : Finset E :=
  Finset.univ.filter fun e => i ∈ inst.vars e

omit [Fintype ι] [DecidableEq E] in
open Classical in
@[simp] theorem mem_eqsOf {i : ι} {e : E} : e ∈ eqsOf inst i ↔ i ∈ inst.vars e := by
  rw [eqsOf, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- **The equations blocked by `f`**: those reachable from a variable of `f` by passing through a
common equation. -/
def blockedBy (inst : ThreeLin ι E) (f : E) : Finset E :=
  insert f ((inst.vars f).biUnion fun y =>
    (eqsOf inst y).biUnion fun g => (inst.vars g).biUnion fun x => eqsOf inst x)

omit [Fintype ι] in
open Classical in
/-- **The blocked set is small**, uniformly in the instance: three variables, each in five
equations, each with three variables, each in five equations — plus `f` itself. -/
theorem card_blockedBy_le (hdeg : ∀ i : ι, (eqsOf inst i).card = 5) (f : E) :
    (blockedBy inst f).card ≤ 226 := by
  classical
  refine le_trans (Finset.card_insert_le _ _) ?_
  have hb : ((inst.vars f).biUnion fun y =>
      (eqsOf inst y).biUnion fun g => (inst.vars g).biUnion fun x => eqsOf inst x).card ≤ 225 := by
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ y ∈ inst.vars f,
        ((eqsOf inst y).biUnion fun g => (inst.vars g).biUnion fun x => eqsOf inst x).card ≤ 75 := by
      intro y _
      refine le_trans Finset.card_biUnion_le ?_
      have hterm2 : ∀ g ∈ eqsOf inst y,
          ((inst.vars g).biUnion fun x => eqsOf inst x).card ≤ 15 := by
        intro g _
        refine le_trans Finset.card_biUnion_le ?_
        calc ∑ x ∈ inst.vars g, (eqsOf inst x).card
            = ∑ _x ∈ inst.vars g, 5 := Finset.sum_congr rfl fun x _ => hdeg x
          _ = 15 := by rw [Finset.sum_const, inst.card_vars g]; norm_num
          _ ≤ 15 := le_rfl
      calc ∑ g ∈ eqsOf inst y, ((inst.vars g).biUnion fun x => eqsOf inst x).card
          ≤ ∑ _g ∈ eqsOf inst y, 15 := Finset.sum_le_sum hterm2
        _ = 75 := by rw [Finset.sum_const, hdeg y]; norm_num
    calc ∑ y ∈ inst.vars f,
          ((eqsOf inst y).biUnion fun g => (inst.vars g).biUnion fun x => eqsOf inst x).card
        ≤ ∑ _y ∈ inst.vars f, 75 := Finset.sum_le_sum hterm
      _ = 225 := by rw [Finset.sum_const, inst.card_vars f]; norm_num
  omega

omit [Fintype ι] in
open Classical in
/-- **Outside the blocked set an equation is compatible with `f`.**  Both failure modes are
covered: a shared variable is the case `g = e'`. -/
theorem disjoint_and_no_cooccur_of_notMem_blockedBy {f e' : E} (h : e' ∉ blockedBy inst f) :
    Disjoint (inst.vars e') (inst.vars f) ∧
      ∀ x ∈ inst.vars e', ∀ y ∈ inst.vars f, ∀ g : E, x ∈ inst.vars g → y ∈ inst.vars g →
        False := by
  classical
  have hco : ∀ x ∈ inst.vars e', ∀ y ∈ inst.vars f, ∀ g : E, x ∈ inst.vars g →
      y ∈ inst.vars g → False := by
    intro x hx y hy g hxg hyg
    refine h (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_biUnion.2 ⟨g, mem_eqsOf.2 hyg,
      Finset.mem_biUnion.2 ⟨x, hxg, mem_eqsOf.2 hx⟩⟩⟩
  refine ⟨?_, hco⟩
  rw [Finset.disjoint_left]
  intro i hi hif
  exact hco i hi i hif e' hi hi

omit [Fintype ι] in
open Classical in
theorem ne_of_notMem_blockedBy {f e' : E} (h : e' ∉ blockedBy inst f) : e' ≠ f := by
  intro hc
  exact h (by rw [hc]; exact Finset.mem_insert_self _ _)

/-! ## The swap, and the double count

Fix `e` and a legitimate tuple `U ∋ e`.  Any equation `e'` outside the blocked sets of `U`'s other
members can replace `e`, giving another legitimate tuple — this time containing `e'`.  For fixed
`e'` the swap is injective, so it exhibits `deg(e')` as at least the number of `U ∋ e` for which
`e'` is available.

Summing over `e'` counts the same pairs the other way and gives
`deg(e) · (|E| − 226(k−1)) ≤ Σ_{e'} deg(e') = k|𝒰|`, whence the estimate with `C = 227`.  The
inequality is arranged additively below so that no truncated subtraction appears.
-/

open Classical in
/-- The equations available to replace `e` in `U`: those blocked by no other member. -/
def available (inst : ThreeLin ι E) (U : Finset E) (e : E) : Finset E :=
  Finset.univ.filter fun e' => e' ∉ (U.erase e).biUnion (blockedBy inst)

omit [Fintype ι] in
open Classical in
/-- **Few equations are unavailable.**  Each of the `k-1` other members blocks at most `226`. -/
theorem card_compl_available_le (hdeg : ∀ i : ι, (eqsOf inst i).card = 5) {U : Finset E} {k : ℕ}
    (hcard : U.card = k) (he : e ∈ U) :
    Fintype.card E ≤ (available inst U e).card + 226 * (k - 1) := by
  classical
  have hbi : ((U.erase e).biUnion (blockedBy inst)).card ≤ 226 * (k - 1) := by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ f ∈ U.erase e, (blockedBy inst f).card
        ≤ ∑ _f ∈ U.erase e, 226 := Finset.sum_le_sum fun f _ => card_blockedBy_le hdeg f
      _ = (U.erase e).card * 226 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 226 * (k - 1) := by rw [Finset.card_erase_of_mem he, hcard, mul_comm]
  have hsplit : ((Finset.univ : Finset E).filter fun e' =>
        e' ∈ (U.erase e).biUnion (blockedBy inst)).card + (available inst U e).card
      = Fintype.card E :=
    Finset.card_filter_add_card_filter_not _
  have hle : ((Finset.univ : Finset E).filter fun e' =>
      e' ∈ (U.erase e).biUnion (blockedBy inst)).card
      ≤ ((U.erase e).biUnion (blockedBy inst)).card :=
    Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  omega

omit [Fintype ι] in
open Classical in
/-- **The swap lands in `𝒰`.**  Replacing `e` by an available `e'` keeps the tuple legitimate:
`Legit` because `e'` shares no variable with the others, `LegitB` because no variable of `e'`
co-occurs with one of theirs. -/
theorem swap_mem_legitTuples {U : Finset E} {k : ℕ} (hU : U ∈ legitTuples inst k) (he : e ∈ U)
    {e' : E} (havail : e' ∈ available inst U e) :
    insert e' (U.erase e) ∈ legitTuples inst k := by
  classical
  obtain ⟨hcard, hleg, hlegB⟩ := mem_legitTuples.1 hU
  have hnot : ∀ f ∈ U.erase e, e' ∉ blockedBy inst f := by
    intro f hf hmem
    exact (Finset.mem_filter.1 havail).2 (Finset.mem_biUnion.2 ⟨f, hf, hmem⟩)
  have hne' : e' ∉ U.erase e := by
    intro hmem
    exact hnot e' hmem (Finset.mem_insert_self _ _)
  refine mem_legitTuples.2 ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hne', Finset.card_erase_of_mem he, hcard]
    have : 1 ≤ k := by
      rw [← hcard]
      exact Finset.card_pos.2 ⟨e, he⟩
    omega
  · -- `Legit`
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact (disjoint_and_no_cooccur_of_notMem_blockedBy (hnot b hb')).1
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact ((disjoint_and_no_cooccur_of_notMem_blockedBy (hnot a ha')).1).symm
      · exact hleg a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
  · -- `LegitB`
    intro a ha b hb hab x hx y hy g hxg hyg
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact hab rfl
      · exact (disjoint_and_no_cooccur_of_notMem_blockedBy (hnot b hb')).2 x hx y hy g hxg hyg
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact (disjoint_and_no_cooccur_of_notMem_blockedBy (hnot a ha')).2 y hy x hx g hyg hxg
      · exact hlegB a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
          x hx y hy g hxg hyg

omit [Fintype ι] in
open Classical in
/-- The number of legitimate tuples `U ∋ e` for which `e'` is available is at most `deg(e')`:
the swap `U ↦ insert e' (U.erase e)` is injective, with inverse `V ↦ insert e (V.erase e')`. -/
theorem tupleDeg_ge_card_filter_available {k : ℕ} (e e' : E) :
    (((legitTuples inst k).filter fun U => e ∈ U ∧ e' ∈ available inst U e).card)
      ≤ tupleDeg inst k e' := by
  classical
  rw [tupleDeg]
  refine Finset.card_le_card_of_injOn (fun U => insert e' (U.erase e)) ?_ ?_
  · intro U hU
    obtain ⟨hUmem, he, havail⟩ := Finset.mem_filter.1 hU
    exact Finset.mem_filter.2
      ⟨swap_mem_legitTuples hUmem he havail, Finset.mem_insert_self _ _⟩
  · intro U hU V hV hUV
    obtain ⟨-, heU, havU⟩ := Finset.mem_filter.1 hU
    obtain ⟨-, heV, havV⟩ := Finset.mem_filter.1 hV
    have hnU : e' ∉ U.erase e := fun hmem =>
      (Finset.mem_filter.1 havU).2 (Finset.mem_biUnion.2 ⟨e', hmem,
        Finset.mem_insert_self _ _⟩)
    have hnV : e' ∉ V.erase e := fun hmem =>
      (Finset.mem_filter.1 havV).2 (Finset.mem_biUnion.2 ⟨e', hmem,
        Finset.mem_insert_self _ _⟩)
    have herase : U.erase e = V.erase e := by
      have := congrArg (fun s => Finset.erase s e') hUV
      simpa [Finset.erase_insert hnU, Finset.erase_insert hnV] using this
    calc U = insert e (U.erase e) := (Finset.insert_erase heU).symm
      _ = insert e (V.erase e) := by rw [herase]
      _ = V := Finset.insert_erase heV

open Classical in
/-- Reading a cardinality as a sum of indicators over the whole type. -/
theorem card_eq_sum_indicator (s : Finset E) :
    s.card = ∑ e' : E, if e' ∈ s then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  congr 1
  ext x
  simp

omit [Fintype ι] in
open Classical in
/-- **The tuple-degree estimate, in `ℕ`.**  `deg(e)·|E| ≤ 227·k·|𝒰|`. -/
theorem tupleDeg_mul_card_le (hdeg : ∀ i : ι, (eqsOf inst i).card = 5) (k : ℕ) (e : E) :
    tupleDeg inst k e * Fintype.card E ≤ 227 * k * (legitTuples inst k).card := by
  classical
  set T := (legitTuples inst k).filter fun U => e ∈ U with hT
  set N := (legitTuples inst k).card with hN
  have hTle : T.card ≤ N := Finset.card_le_card (Finset.filter_subset _ _)
  -- every tuple through `e` has many available replacements
  have hstep : ∀ U ∈ T, Fintype.card E ≤ (available inst U e).card + 226 * (k - 1) := by
    intro U hU
    obtain ⟨hUmem, heU⟩ := Finset.mem_filter.1 hU
    exact card_compl_available_le hdeg (card_of_mem_legitTuples hUmem) heU
  have hsum1 : T.card * Fintype.card E
      ≤ (∑ U ∈ T, (available inst U e).card) + T.card * (226 * (k - 1)) := by
    calc T.card * Fintype.card E = ∑ _U ∈ T, Fintype.card E := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ U ∈ T, ((available inst U e).card + 226 * (k - 1)) := Finset.sum_le_sum hstep
      _ = (∑ U ∈ T, (available inst U e).card) + T.card * (226 * (k - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  -- count the same pairs the other way
  have hswap : ∑ U ∈ T, (available inst U e).card
      = ∑ e' : E, (T.filter fun U => e' ∈ available inst U e).card := by
    calc ∑ U ∈ T, (available inst U e).card
        = ∑ U ∈ T, ∑ e' : E, if e' ∈ available inst U e then 1 else 0 :=
          Finset.sum_congr rfl fun U _ => card_eq_sum_indicator _
      _ = ∑ e' : E, ∑ U ∈ T, if e' ∈ available inst U e then 1 else 0 := Finset.sum_comm
      _ = ∑ e' : E, (T.filter fun U => e' ∈ available inst U e).card :=
          Finset.sum_congr rfl fun e' _ => (Finset.card_filter _ _).symm
  -- and each of those is a lower bound for a degree
  have hbound : ∑ e' : E, (T.filter fun U => e' ∈ available inst U e).card
      ≤ ∑ e' : E, tupleDeg inst k e' := by
    refine Finset.sum_le_sum fun e' _ => ?_
    refine le_trans (le_of_eq ?_) (tupleDeg_ge_card_filter_available e e')
    rw [hT, Finset.filter_filter]
  rw [sum_tupleDeg] at hbound
  calc T.card * Fintype.card E
      ≤ (∑ U ∈ T, (available inst U e).card) + T.card * (226 * (k - 1)) := hsum1
    _ ≤ k * N + T.card * (226 * (k - 1)) := by
        rw [hswap]
        exact Nat.add_le_add_right hbound _
    _ ≤ k * N + N * (226 * k) := by
        refine Nat.add_le_add_left (Nat.mul_le_mul hTle (Nat.mul_le_mul_left _ ?_)) _
        omega
    _ = 227 * k * N := by ring

end ThreeLin

/-- **The tuple-degree estimate.**  In every regular instance `deg(e) · |E| ≤ 227 · k · |𝒰|` —
no equation lies in more than `227` times the average number of legitimate tuples.

Stated with an existential constant because that is all the reduction needs, and because the
particular value `227` is an artifact of the blocked-set bound rather than anything sharp. -/
theorem exists_tupleDeg_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : BundledThreeLin, ∀ e : Fin I.m,
      (ThreeLin.tupleDeg I.inst k e : ℝ) * (I.m : ℝ)
        ≤ C * k * ((ThreeLin.legitTuples I.inst k).card : ℝ) := by
  classical
  refine ⟨227, by norm_num, fun I e => ?_⟩
  have hdeg : ∀ i : Fin I.n, (ThreeLin.eqsOf I.inst i).card = 5 := by
    intro i
    simpa [ThreeLin.eqsOf] using I.regular.degree i
  have h := ThreeLin.tupleDeg_mul_card_le hdeg k e
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end UniqueGames.DKKMS
