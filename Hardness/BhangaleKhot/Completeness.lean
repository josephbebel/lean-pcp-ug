import Hardness.BhangaleKhot.SplitGame
import Hardness.BhangaleKhot.StrongValue
import UniqueGames.DKKMS.MainResult.Section53

/-!
# Bhangale–Khot §3.4: completeness of the split game

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), §3.4, Lemma 3.12:

> If the 3-Lin instance is `(1-ε)`-satisfiable, then `sval(UG_fol) ≥ ½ (1 - δ)`.

The assignment is the completeness assignment of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
split: the `B` side is unchanged, and the copy `𝒞_{x,b}` gets the class label
`σ_𝒞 = ⟪α,·⟫|_{R_𝒞}` whenever that label is legal there, i.e. `σ_𝒞(x) = b` (otherwise any legal
label; those copies are not counted).

* `splitCompletenessAssignment` — the assignment.
* `fullySat_splitCompletenessAssignment` — a copy `𝒞_{x,b}` with `σ_𝒞(x) = b` and `𝒞` not deleted
  (`ClassUnassignable`) is fully satisfied: every split edge at it comes from a folded edge with
  left endpoint `𝒞`, which the folded completeness assignment satisfies.
* `sum_indicator_bit` / `splitMass_good_eq` — for each `y` exactly one of the two bits is the
  value `σ_𝒞(x)`, so the good copies carry exactly half the folded mass of the undeleted classes.
* `splitGame_completeness` — `½ (1 - loss) ≤ sval`, with the loss of `ThreeLin.exists_removal`.
* `splitGame_completeness_of_degBound` — the same with the loss in the shape `εCk/goodMass`.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin UniqueGames.ConstantRegime Module

open scoped BigOperators
open Boolean Grassmann

/-- Every nonzero vector of a subspace takes any prescribed value under some local function. -/
theorem exists_localFun_apply_eq {V : Type*} [AddCommGroup V] [Module F2 V] {S : Submodule F2 V}
    {v : S} (hv : v ≠ 0) (t : F2) : ∃ σ : LocalFun S, σ v = t := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F2 hv
  exact ⟨t • f, by simp [hf]⟩

/-- Exactly one bit `b` has `bitF2 b = t`. -/
theorem sum_indicator_bit (t : F2) :
    ∑ b : Bool, (if t = bitF2 b then (1 : ℝ) else 0) = 1 := by
  obtain ⟨b, rfl⟩ := bitF2_surjective t
  cases b <;> simp [bitF2_injective.eq_iff]

section Game

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

instance splitLabel_nonempty {hthin : inst.PairwiseThin} (s : SplitVertex hthin k ell) :
    Nonempty (SplitLabel s) := by
  obtain ⟨σ, hσ⟩ := exists_localFun_apply_eq s.2.1.2 (bitF2 s.2.2)
  exact ⟨⟨σ, hσ⟩⟩

/-- The class label `σ_𝒞 = ⟪α,·⟫|_{R_𝒞}` of the DKKMS completeness assignment. -/
abbrev classLabel (hthin : inst.PairwiseThin) (α : Space ι) (c : FoldedVertex hthin k ell) :
    LocalFun c.repSpace :=
  globalRes (dotFun α) c.repSpace

open Boolean
open Classical in
/-- **The split completeness assignment.**  `𝒞_{x,b}` gets `σ_𝒞` when `σ_𝒞(x) = b`, and an
arbitrary legal label otherwise; the `B` side is the folded completeness assignment's. -/
def splitCompletenessAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (hell1 : 1 ≤ ell)
    (α : Space ι) : (splitGame hthin β h0 h1 hne hell hlk hell1).Assignment where
  labelA s :=
    if h : classLabel hthin α s.1 s.2.1.1 = bitF2 s.2.2 then ⟨classLabel hthin α s.1, h⟩
    else Classical.choice inferInstance
  labelB b := (completenessAssignment hthin h0 h1 hne hell hlk α).labelB b

variable {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k} {hell1 : 1 ≤ ell}

theorem splitCompletenessAssignment_labelA_of_eq {α : Space ι} {s : SplitVertex hthin k ell}
    (h : classLabel hthin α s.1 s.2.1.1 = bitF2 s.2.2) :
    ((splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α).labelA s).1
      = classLabel hthin α s.1 := by
  classical
  unfold splitCompletenessAssignment
  dsimp only
  exact congrArg Subtype.val (dite_cond_eq_true (eq_true h))

/-- A split edge whose left copy is good is satisfied. -/
theorem satisfies_split_of_good {α : Space ι} (e : SplitEdge hthin ell k)
    (he : e ∈ (splitGame hthin β h0 h1 hne hell hlk hell1).edges)
    (hnot : ¬ ClassUnassignable inst α (splitLeft e).1)
    (hbit : classLabel hthin α (splitLeft e).1 (splitLeft e).2.1.1 = bitF2 (splitLeft e).2.2) :
    (splitGame hthin β h0 h1 hne hell hlk hell1).Satisfies
      (splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α) e := by
  have hx : e.1 ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges := (Finset.mem_sigma.1 he).1
  have hsat := (exists_removal hthin h0 h1 hne hell hlk α).2 e.1 hx hnot
  have hsat' : (foldedEdgeOf hthin e.1.2).projection (classLabel hthin α (splitLeft e).1)
      = (completenessAssignment hthin h0 h1 hne hell hlk α).labelB (bVertexOf e.1.2) :=
    (FoldedEdge.accepts_iff _ _ _).1 hsat
  change (foldedEdgeOf hthin e.1.2).projection
      ((splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α).labelA (splitLeft e)).1
    = (completenessAssignment hthin h0 h1 hne hell hlk α).labelB (bVertexOf e.1.2)
  rw [splitCompletenessAssignment_labelA_of_eq hbit]
  exact hsat'

/-- **Good copies are fully satisfied.**  If the class of the copy `s = 𝒞_{x,b}` is not
deleted and `σ_𝒞(x) = b`, the split completeness assignment satisfies every split edge at `s`. -/
theorem fullySat_splitCompletenessAssignment {α : Space ι} (s : SplitVertex hthin k ell)
    (hnot : ¬ ClassUnassignable inst α s.1)
    (hbit : classLabel hthin α s.1 s.2.1.1 = bitF2 s.2.2) :
    WeightedGame.FullySat (splitGame hthin β h0 h1 hne hell hlk hell1)
      (splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α) s := by
  intro e he hl _
  change splitLeft e = s at hl
  subst hl
  exact satisfies_split_of_good e he hnot hbit

/-! ## The half-mass count -/

/-- A split edge is good when the class `𝒞` of its left copy `𝒞_{x,b}` is not deleted
(`¬ ClassUnassignable`) and `σ_𝒞(x) = b`. -/
def GoodSplit (hthin : inst.PairwiseThin) (α : Space ι) (e : SplitEdge hthin ell k) : Prop :=
  ¬ ClassUnassignable inst α (splitLeft e).1 ∧
    classLabel hthin α (splitLeft e).1 (splitLeft e).2.1.1 = bitF2 (splitLeft e).2.2

omit [Module.Finite F2 (Space ι)] in
/-- For a fixed good edge, the indicator `σ_𝒞(x) = b` sums to `|Y_x|` over `Y_x × {0,1}`. -/
theorem sum_bit_indicator_eq_card (α : Space ι) (x : GoodEdge inst ell k) :
    ∑ p : {y // y ∈ (goodEdgeGeom hthin x).Y} × Bool,
      (if classLabel hthin α (foldedEdgeOf hthin x.2).left
          ⟨(goodEdgeGeom hthin x).xOf p.1.1, (goodEdgeGeom hthin x).xOf_mem _⟩ = bitF2 p.2
        then (1 : ℝ) else 0)
      = ((goodEdgeGeom hthin x).Y.card : ℝ) := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun y _ => sum_indicator_bit _).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

open Classical in
/-- The split mass at one good edge `x` of the good copies is half the folded weight of `x`
when its class is undeleted, and `0` otherwise. -/
theorem sum_weight_goodSplit_fiber (α : Space ι) (x : GoodEdge inst ell k) :
    ∑ p : {y // y ∈ (goodEdgeGeom hthin x).Y} × Bool,
      (splitGame hthin β h0 h1 hne hell hlk hell1).weight ⟨x, p⟩
        * (if GoodSplit hthin α ⟨x, p⟩ then (1 : ℝ) else 0)
      = (foldedGame hthin β h0 h1 hne hell hlk).weight x
        * (if ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x)
            then (0 : ℝ) else 1) / 2 := by
  have hY : ((goodEdgeGeom hthin x).Y.card : ℝ) ≠ 0 := by
    have := ((goodEdgeGeom hthin x).Y_nonempty
      (edgeGeom_codim (foldedEdgeOf hthin x.2) hell1)).card_pos
    exact_mod_cast this.ne'
  have hfac : ∀ p : {y // y ∈ (goodEdgeGeom hthin x).Y} × Bool,
      (splitGame hthin β h0 h1 hne hell hlk hell1).weight ⟨x, p⟩
        * (if GoodSplit hthin α ⟨x, p⟩ then (1 : ℝ) else 0)
      = ((foldedGame hthin β h0 h1 hne hell hlk).weight x
          * (if ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x)
            then (0 : ℝ) else 1) / (2 * ((goodEdgeGeom hthin x).Y.card : ℝ)))
        * (if classLabel hthin α (foldedEdgeOf hthin x.2).left
            ⟨(goodEdgeGeom hthin x).xOf p.1.1, (goodEdgeGeom hthin x).xOf_mem _⟩ = bitF2 p.2
          then (1 : ℝ) else 0) := by
    intro p
    rw [splitGame_weight]
    unfold GoodSplit
    by_cases hc : ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x)
    · have hc' : ClassUnassignable inst α (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).1 := hc
      simp only [hc', hc, not_true_eq_false, false_and, if_false, if_true]
      ring
    · have hc' : ¬ ClassUnassignable inst α (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).1 := hc
      simp only [hc', hc, not_false_eq_true, true_and, if_false]
      by_cases hb : classLabel hthin α (foldedEdgeOf hthin x.2).left
            ⟨(goodEdgeGeom hthin x).xOf p.1.1, (goodEdgeGeom hthin x).xOf_mem _⟩ = bitF2 p.2
      · have hb' : classLabel hthin α (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).1
            (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).2.1.1
            = bitF2 (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).2.2 := hb
        simp only [hb, hb', if_true]
        ring
      · have hb' : ¬ classLabel hthin α (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).1
            (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).2.1.1
            = bitF2 (splitLeft (⟨x, p⟩ : SplitEdge hthin ell k)).2.2 := hb
        simp only [hb, hb', if_false]
        ring
  rw [Finset.sum_congr rfl fun p _ => hfac p, ← Finset.mul_sum, sum_bit_indicator_eq_card]
  field_simp

/-- Splitting `w · [¬p]` as `w - [p] w`. -/
theorem mul_ite_not_eq_sub (w : ℝ) (p : Prop) [Decidable p] :
    w * (if p then (0 : ℝ) else 1) = w - (if p then w else 0) := by
  split_ifs <;> ring

open Classical in
/-- **The half-mass identity.**  The good copies carry half the folded mass of the undeleted
classes. -/
theorem splitMass_good_eq (α : Space ι) :
    ∑ e ∈ (splitGame hthin β h0 h1 hne hell hlk hell1).edges,
      (splitGame hthin β h0 h1 hne hell hlk hell1).weight e
        * (if GoodSplit hthin α e then (1 : ℝ) else 0)
      = (1 - ∑ x ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges.filter fun x =>
            ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x),
          (foldedGame hthin β h0 h1 hne hell hlk).weight x) / 2 := by
  rw [splitGame_edges, Finset.sum_sigma]
  simp only [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun x _ => sum_weight_goodSplit_fiber (hell1 := hell1) α x,
    ← Finset.sum_div]
  congr 1
  simp only [mul_ite_not_eq_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  exact (foldedGame hthin β h0 h1 hne hell hlk).weight_total

open Classical in
/-- `sval` dominates the mass of the good copies. -/
theorem splitMass_good_le_strongValue (α : Space ι) :
    ∑ e ∈ (splitGame hthin β h0 h1 hne hell hlk hell1).edges,
      (splitGame hthin β h0 h1 hne hell hlk hell1).weight e
        * (if GoodSplit hthin α e then (1 : ℝ) else 0)
      ≤ WeightedGame.strongValue (splitGame hthin β h0 h1 hne hell hlk hell1)
          (splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α) := by
  unfold WeightedGame.strongValue wexp
  refine Finset.sum_le_sum fun e he => ?_
  refine mul_le_mul_of_nonneg_left ?_
    ((splitGame hthin β h0 h1 hne hell hlk hell1).weight_nonneg e he)
  dsimp only
  by_cases hg : GoodSplit hthin α e
  · have hf : WeightedGame.FullySat (splitGame hthin β h0 h1 hne hell hlk hell1)
        (splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α)
        ((splitGame hthin β h0 h1 hne hell hlk hell1).left e) :=
      fullySat_splitCompletenessAssignment (splitLeft e) hg.1 hg.2
    rw [if_pos hg, if_pos hf]
  · rw [if_neg hg]
    split_ifs <;> norm_num

/-- **Bhangale–Khot Lemma 3.12.**  The split completeness assignment has strong value at least
`(1 - loss) / 2`, where `loss = (∑_{e unsatisfied by α} tupleDeg e) / (|legitTuples| · goodMass)`
is the removal bound of `ThreeLin.exists_removal`. -/
theorem splitGame_completeness (α : Space ι) :
    (1 - (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
        / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k)) / 2
      ≤ WeightedGame.strongValue (splitGame hthin β h0 h1 hne hell hlk hell1)
          (splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α) := by
  classical
  refine le_trans ?_ (splitMass_good_le_strongValue α)
  rw [splitMass_good_eq]
  have := (exists_removal hthin h0 h1 hne hell hlk α).1
  linarith

/-- **Lemma 3.12 with the loss in the paper's shape**: under `1 - ε ≤ satFrac α`
and the tuple-degree bound, `½ (1 - εCk/goodMass) ≤ sval`. -/
theorem splitGame_completeness_of_degBound {ε C : ℝ} {α : Space ι}
    (hsat : 1 - ε ≤ inst.satFrac α) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hdeg : ∀ e : E, (tupleDeg inst k e : ℝ) * (Fintype.card E : ℝ)
      ≤ C * k * ((legitTuples inst k).card : ℝ)) :
    (1 - ε * C * k / goodMass inst β ell k) / 2
      ≤ WeightedGame.strongValue (splitGame hthin β h0 h1 hne hell hlk hell1)
          (splitCompletenessAssignment hthin h0 h1 hne hell hlk hell1 α) := by
  have hpos : 0 < goodMass inst β ell k := goodMass_pos h0 h1 hne hell hlk
  refine le_trans ?_ (splitGame_completeness α)
  linarith [completeness_loss_le (β := β) (ell := ell) hne hsat hε hC hpos hdeg]

end Game

end Hardness.BhangaleKhot
