import Probability.FDist.Partition
import Games.General.Biregular
import Games.General.Robust

/-!
# The rectangle-partition bound

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, the proof of Lemma C.1.

This file isolates the combinatorial core of "parallel repetition from robustness", stated for a
single game rather than for a coordinate of `G^k`.

Fix a `(δ, ε)`-robust bi-regular game `G` on `(X, Y)`.  Suppose the two provers, before answering
the coordinate under consideration, have already committed to *labels*: an element of a finite
type `P` determined by Alice's question alone, and an element of `Q` determined by Bob's question
alone.  Let `acc : P → Q → Prop` be any predicate on label pairs (in the application: "the labels
satisfy all the earlier constraints").

The fibres of `f : X → P` and `g : Y → Q` cut the question space into `|P| · |Q|` rectangles, and
`acc` is constant on each.  Robustness controls every *large* rectangle; bi-regularity says every
*small* rectangle is light.  Summing gives (`prob_acc_and_wins_le`)

`Pr[acc ∧ win] ≤ (val G + ε) · Pr[acc] + δ · |P| · |Q|`,

which is the recursion step of the repetition induction.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {X Y A B P Q : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- The fibre `f⁻¹(p)`, as a `Finset`. -/
def fibre (f : X → P) (p : P) : Finset X :=
  Finset.univ.filter fun x => f x = p

omit [Fintype P] in
@[simp]
theorem mem_fibre {f : X → P} {p : P} {x : X} : x ∈ fibre f p ↔ f x = p := by
  simp [fibre]

/-- The label statistic of a question pair. -/
def labelPair (f : X → P) (g : Y → Q) : X × Y → P × Q :=
  fun z => (f z.1, g z.2)

omit [Fintype P] [Fintype Q] in
theorem labelPair_eq_iff (f : X → P) (g : Y → Q) (z : X × Y) (pq : P × Q) :
    labelPair f g z = pq ↔ Game.rectEvent (fibre f pq.1) (fibre g pq.2) z := by
  simp [labelPair, Game.rectEvent, Prod.ext_iff]

variable (G : Games.Game X Y A B)

omit [Fintype P] [Fintype Q] in
/-- The joint mass of "the label pair is `pq`" is the mass of the corresponding fibre
rectangle. -/
theorem prob_labelPair_eq (f : X → P) (g : Y → Q) (pq : P × Q) :
    G.q.prob (fun z => labelPair f g z = pq) =
      G.rectMass (fibre f pq.1) (fibre g pq.2) := by
  classical
  exact FDist.prob_congr G.q (labelPair_eq_iff f g · pq)

omit [Fintype P] [Fintype Q] in
/-- The joint mass of "the label pair is `pq` and the provers win" is the win-mass of the
corresponding fibre rectangle. -/
theorem prob_labelPair_eq_and_wins (f : X → P) (g : Y → Q) (pq : P × Q)
    (σ : Strategy X Y A B) :
    G.q.prob (fun z => labelPair f g z = pq ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) =
      G.q.prob (fun z =>
        Game.rectEvent (fibre f pq.1) (fibre g pq.2) z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) := by
  classical
  exact FDist.prob_congr G.q (fun z => and_congr_left' (labelPair_eq_iff f g z pq))

/-! ## Rectangle control

The per-rectangle case split below uses the `(δ, ε)`-robustness/bi-regularity hypotheses in
exactly two ways: *large* rectangles have controlled value, and *small* rectangles carry little
mass.  Nothing else about largeness matters, so that pair of facts is isolated as
`IsRectControlled` and everything below is proved from it.

The other largeness notion in the literature, Moshkovitz's, calls a rectangle large when its
edge mass is at least `δ` rather than when both sides have density at least `δ` (see
`Games.BVY.IsHeavyRect`).  It satisfies `IsRectControlled` directly (`isRectControlled_of_heavy`),
so the repetition theorem holds for it too, without bi-regularity. -/

/-- **Rectangle control**, the hypothesis of the rectangle-partition bound.

A largeness predicate on rectangles for which large rectangles of positive mass have conditioned
value at most `v` and the other rectangles carry mass at most `δ`. -/
structure IsRectControlled (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (large : Finset X → Finset Y → Prop) (v δ : ℝ) : Prop where
  /-- The controlling value is nonnegative; this is needed to discard a small rectangle's
  contribution. -/
  bound_nonneg : 0 ≤ v
  /-- Large rectangles have value at most `v`. -/
  controlled : ∀ (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0),
    large S T → (G.onRect S T h).value ≤ v
  /-- Small rectangles carry mass at most `δ`. -/
  light : ∀ (S : Finset X) (T : Finset Y), ¬ large S T → G.rectMass S T ≤ δ

omit [Fintype P] [Fintype Q] in
/-- `(δ, ε)`-robustness together with bi-regularity is a rectangle control with value
`G.value + ε` and light mass `δ`, where a rectangle is large when both of its sides have density
at least `δ` (BSVV's notion). -/
theorem isRectControlled_of_robust [Nonempty A] [Nonempty B] {δ ε : ℝ} (hε : 0 ≤ ε)
    (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε) :
    IsRectControlled G (Game.IsLargeRect (X := X) (Y := Y) δ) (G.value + ε) δ where
  bound_nonneg := by have := G.value_nonneg; linarith
  controlled := fun S T h hlarge => hrob S T h hlarge
  light := fun S T hsmall => (hbi.rectMass_lt hsmall).le

omit [Fintype P] [Fintype Q] in
/-- **Robustness on heavy rectangles is a rectangle control**, with largeness measured by the
rectangle's edge mass (Moshkovitz; `Games.BVY.IsRobustOnHeavy`): if every rectangle of mass at
least `δ` has conditioned value at most `v`, then `G` is rectangle-controlled with value `v` and
light mass `δ`.  No bi-regularity is needed: a rectangle that is not `δ`-heavy has mass below `δ`
by definition. -/
theorem isRectControlled_of_heavy [Nonempty A] [Nonempty B] {δ v : ℝ} (hv : 0 ≤ v)
    (hheavy : ∀ (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0),
      δ ≤ G.rectMass S T → (G.onRect S T h).value ≤ v) :
    IsRectControlled G (fun S T => δ ≤ G.rectMass S T) v δ where
  bound_nonneg := hv
  controlled := hheavy
  light := fun _ _ hsmall => le_of_not_ge hsmall

/-! ## Per-rectangle bound -/

omit [Fintype P] [Fintype Q] in
/-- The win-mass of a controlled rectangle is at most `v` times its mass.

No positivity hypothesis on the rectangle is needed: if it is null then both sides vanish. -/
theorem winMass_le_of_control [Nonempty A] [Nonempty B]
    {large : Finset X → Finset Y → Prop} {v δ : ℝ}
    (hctl : IsRectControlled G large v δ)
    {S : Finset X} {T : Finset Y} (hlarge : large S T) (σ : Strategy X Y A B) :
    G.q.prob (fun z => Game.rectEvent S T z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      v * G.rectMass S T := by
  classical
  by_cases h : G.rectMassNNReal S T = 0
  · have hzero : G.rectMass S T = 0 := by rw [Game.rectMass_eq_coe, h]; simp
    have hle := G.winMass_le_rectMass S T σ
    rw [hzero] at hle ⊢
    simpa using hle
  · have hval : (G.onRect S T h).winProb σ ≤ v :=
      le_trans (Game.strategyValue_le_value _ σ) (hctl.controlled S T h hlarge)
    have hmass : 0 ≤ G.rectMass S T := G.rectMass_nonneg S T
    calc
      G.q.prob (fun z => Game.rectEvent S T z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2))
          = G.rectMass S T * (G.onRect S T h).winProb σ :=
            (G.rectMass_mul_winProb_onRect S T h σ).symm
      _ ≤ G.rectMass S T * v := mul_le_mul_of_nonneg_left hval hmass
      _ = v * G.rectMass S T := mul_comm _ _

omit [Fintype P] [Fintype Q] in
/-- **One rectangle.**  For an accepting label pair, the win-mass of its fibre rectangle is at
most `v` times the rectangle's mass, plus `δ`.

The two cases are: a *large* rectangle, controlled by hypothesis; a *small* rectangle, whose
whole mass is at most `δ`. -/
theorem winMass_fibre_le_of_control [Nonempty A] [Nonempty B]
    {large : Finset X → Finset Y → Prop} {v δ : ℝ} (hδ : 0 ≤ δ)
    (hctl : IsRectControlled G large v δ)
    (f : X → P) (g : Y → Q) (pq : P × Q) (σ : Strategy X Y A B) :
    G.q.prob (fun z =>
        Game.rectEvent (fibre f pq.1) (fibre g pq.2) z ∧
          G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      v * G.rectMass (fibre f pq.1) (fibre g pq.2) + δ := by
  classical
  set S := fibre f pq.1 with hS
  set T := fibre g pq.2 with hT
  by_cases hlarge : large S T
  · have := winMass_le_of_control G hctl hlarge σ
    linarith
  · have hsmall : G.rectMass S T ≤ δ := hctl.light S T hlarge
    have hle := G.winMass_le_rectMass S T σ
    have hnonneg : 0 ≤ v * G.rectMass S T :=
      mul_nonneg hctl.bound_nonneg (G.rectMass_nonneg S T)
    linarith

omit [Fintype P] [Fintype Q] in
/-- The per-rectangle bound for a `(δ, ε)`-robust bi-regular game, with `v = val(G) + ε`. -/
theorem winMass_fibre_le [Nonempty A] [Nonempty B] {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε)
    (f : X → P) (g : Y → Q) (pq : P × Q) (σ : Strategy X Y A B) :
    G.q.prob (fun z =>
        Game.rectEvent (fibre f pq.1) (fibre g pq.2) z ∧
          G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      (G.value + ε) * G.rectMass (fibre f pq.1) (fibre g pq.2) + δ :=
  winMass_fibre_le_of_control G hδ (isRectControlled_of_robust G hε hbi hrob) f g pq σ

/-! ## Summing over the partition -/

/-- **The rectangle-partition bound.**

`Pr[acc(f x, g y) ∧ the provers win] ≤ v · Pr[acc(f x, g y)] + δ · |P| · |Q|`

for any rectangle-controlled game `G`, any label statistics `f, g` of the two questions, and any
predicate `acc` on label pairs. -/
theorem prob_acc_and_wins_le_of_control [Nonempty A] [Nonempty B]
    {large : Finset X → Finset Y → Prop} {v δ : ℝ} (hδ : 0 ≤ δ)
    (hctl : IsRectControlled G large v δ)
    (f : X → P) (g : Y → Q) (acc : P → Q → Prop) [DecidableRel acc]
    (σ : Strategy X Y A B) :
    G.q.prob (fun z => acc (f z.1) (g z.2) ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      v * G.q.prob (fun z => acc (f z.1) (g z.2)) +
        δ * (Fintype.card P * Fintype.card Q) := by
  classical
  -- Abbreviations for the win-mass and the mass of the fibre rectangle indexed by `pq`.
  set u : P × Q → ℝ := fun pq =>
    G.q.prob (fun z =>
      Game.rectEvent (fibre f pq.1) (fibre g pq.2) z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2))
    with hu
  set m : P × Q → ℝ := fun pq => G.rectMass (fibre f pq.1) (fibre g pq.2) with hm
  set acceptSet : Finset (P × Q) := Finset.univ.filter fun pq => acc pq.1 pq.2 with hacceptSet
  -- Decompose both probabilities along the fibres of the label statistic.
  have hsplitWin :
      G.q.prob (fun z => acc (f z.1) (g z.2) ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) =
        ∑ pq ∈ acceptSet, u pq := by
    rw [FDist.prob_split G.q (labelPair f g)]
    rw [hacceptSet, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro pq _hpq
    by_cases hacc : acc pq.1 pq.2
    · have hcongr :
          G.q.prob (fun z => labelPair f g z = pq ∧
              (acc (f z.1) (g z.2) ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2))) =
            G.q.prob (fun z => labelPair f g z = pq ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) := by
        refine FDist.prob_congr G.q ?_
        intro z
        constructor
        · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨h1, ?_, h3⟩
          have : (f z.1, g z.2) = pq := h1
          rw [show f z.1 = pq.1 from congrArg Prod.fst this,
            show g z.2 = pq.2 from congrArg Prod.snd this]
          exact hacc
      rw [hcongr, prob_labelPair_eq_and_wins G f g pq σ, ite_eq_left hacc]
    · have hempty :
          G.q.prob (fun z => labelPair f g z = pq ∧
              (acc (f z.1) (g z.2) ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2))) = 0 := by
        rw [FDist.prob_congr G.q (F := fun _ : X × Y => False) ?_]
        · exact FDist.prob_of_false G.q
        · intro z
          constructor
          · rintro ⟨h1, h2, -⟩
            have : (f z.1, g z.2) = pq := h1
            rw [show f z.1 = pq.1 from congrArg Prod.fst this,
              show g z.2 = pq.2 from congrArg Prod.snd this] at h2
            exact hacc h2
          · exact False.elim
      rw [hempty, ite_eq_right hacc]
  have hsplitAcc :
      G.q.prob (fun z => acc (f z.1) (g z.2)) = ∑ pq ∈ acceptSet, m pq := by
    rw [FDist.prob_split G.q (labelPair f g)]
    rw [hacceptSet, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro pq _hpq
    by_cases hacc : acc pq.1 pq.2
    · have hcongr :
          G.q.prob (fun z => labelPair f g z = pq ∧ acc (f z.1) (g z.2)) =
            G.q.prob (fun z => labelPair f g z = pq) := by
        refine FDist.prob_congr G.q ?_
        intro z
        constructor
        · rintro ⟨h1, -⟩; exact h1
        · intro h1
          refine ⟨h1, ?_⟩
          have : (f z.1, g z.2) = pq := h1
          rw [show f z.1 = pq.1 from congrArg Prod.fst this,
            show g z.2 = pq.2 from congrArg Prod.snd this]
          exact hacc
      rw [hcongr, prob_labelPair_eq G f g pq, ite_eq_left hacc]
    · have hempty :
          G.q.prob (fun z => labelPair f g z = pq ∧ acc (f z.1) (g z.2)) = 0 := by
        rw [FDist.prob_congr G.q (F := fun _ : X × Y => False) ?_]
        · exact FDist.prob_of_false G.q
        · intro z
          constructor
          · rintro ⟨h1, h2⟩
            have : (f z.1, g z.2) = pq := h1
            rw [show f z.1 = pq.1 from congrArg Prod.fst this,
              show g z.2 = pq.2 from congrArg Prod.snd this] at h2
            exact hacc h2
          · exact False.elim
      rw [hempty, ite_eq_right hacc]
  -- Bound each accepting rectangle separately, then sum.
  have hterm : ∀ pq ∈ acceptSet, u pq ≤ v * m pq + δ := by
    intro pq _hpq
    exact winMass_fibre_le_of_control G hδ hctl f g pq σ
  have hsum : ∑ pq ∈ acceptSet, u pq ≤ ∑ pq ∈ acceptSet, (v * m pq + δ) :=
    Finset.sum_le_sum hterm
  have hexpand :
      ∑ pq ∈ acceptSet, (v * m pq + δ) =
        v * (∑ pq ∈ acceptSet, m pq) + acceptSet.card * δ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (acceptSet.card : ℝ) ≤ (Fintype.card P * Fintype.card Q : ℕ) := by
    have h1 : acceptSet.card ≤ Fintype.card (P × Q) := by
      simpa [hacceptSet] using
        (Finset.card_le_card (Finset.filter_subset (fun pq : P × Q => acc pq.1 pq.2)
          Finset.univ)).trans_eq (Finset.card_univ)
    simpa [Fintype.card_prod] using (Nat.cast_le (α := ℝ)).mpr h1
  rw [hsplitWin, hsplitAcc]
  have hδcard : (acceptSet.card : ℝ) * δ ≤ δ * (Fintype.card P * Fintype.card Q) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hδ
  calc
    ∑ pq ∈ acceptSet, u pq
        ≤ v * (∑ pq ∈ acceptSet, m pq) + acceptSet.card * δ := by
          rw [← hexpand]; exact hsum
    _ ≤ v * (∑ pq ∈ acceptSet, m pq) +
          δ * (Fintype.card P * Fintype.card Q) := by linarith

/-- **The rectangle-partition bound for a `(δ, ε)`-robust bi-regular game**, `0 ≤ δ, ε`:
`Pr[acc(f x, g y) ∧ the provers win] ≤ (val(G) + ε) · Pr[acc(f x, g y)] + δ · |P| · |Q|`. -/
theorem prob_acc_and_wins_le [Nonempty A] [Nonempty B] {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε)
    (f : X → P) (g : Y → Q) (acc : P → Q → Prop) [DecidableRel acc]
    (σ : Strategy X Y A B) :
    G.q.prob (fun z => acc (f z.1) (g z.2) ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      (G.value + ε) * G.q.prob (fun z => acc (f z.1) (g z.2)) +
        δ * (Fintype.card P * Fintype.card Q) :=
  prob_acc_and_wins_le_of_control G hδ (isRectControlled_of_robust G hε hbi hrob) f g acc σ

end

end Games.Fortification
