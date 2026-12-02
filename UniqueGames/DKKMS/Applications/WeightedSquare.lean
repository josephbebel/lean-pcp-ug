import UniqueGames.DKKMS.Applications.Square

/-!
# The weighted common-alphabet square

In the paper of Dinur, Khot, Kindler, Minzer and Safra (DKKMS), the common-alphabet 2-to-2
theorem that precedes the Unique Games corollary (completeness `1/2`) samples two source
constraints incident on the same right vertex.  For a weighted game, the first edge retains its
source weight and the second is drawn from the source distribution conditioned on that right
vertex. This file proves that the resulting ordered-pair distribution is normalized and that both
edge marginals are exactly the original weighted distribution. It then builds the weighted square
game (`squareGame`), whose constraints are 2-to-2, proves its completeness (value `v` gives value
at least `2v - 1`) and soundness (by conditional column maximization), and composes it with the
padding of the paper's Appendix to obtain a Unique Game (`paddedSquareGame`).
-/

noncomputable section

namespace UniqueGames.DKKMS.WeightedTwoToOneSquare

open Classical
open scoped BigOperators

variable {A B Ed LA LB : Type*}
variable [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB]

/-- The source edges incident on a fixed right vertex. -/
def incident (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (b : B) : Finset Ed :=
  G.edges.filter fun e => G.right e = b

/-- An ordered pair of live source edges with a common right endpoint. -/
abbrev SquareEdge (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) :=
  Σ e : ↑G.edges, ↑(incident G (G.right e.1))

/-- The total source weight incident on a right vertex. -/
def rightMass (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (b : B) : ℝ :=
  ∑ e ∈ incident G b, G.weight e

/-- The conditional ordered-pair weight `w(e₁) w(e₂) / μ(right(e₁))`. -/
def pairWeight (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (p : SquareEdge G) : ℝ :=
  G.weight p.1.1 * G.weight p.2.1 / rightMass G (G.right p.1.1)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem incident_nonempty (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (e : ↑G.edges) : (incident G (G.right e.1)).Nonempty :=
  ⟨e.1, Finset.mem_filter.2 ⟨e.2, rfl⟩⟩

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem rightMass_nonneg (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (b : B) :
    0 ≤ rightMass G b := by
  exact Finset.sum_nonneg fun e he => G.weight_nonneg e (Finset.mem_filter.1 he).1

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem weight_le_rightMass (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (e : Ed) (he : e ∈ G.edges) : G.weight e ≤ rightMass G (G.right e) := by
  apply Finset.single_le_sum
  · intro e' he'
    exact G.weight_nonneg e' (Finset.mem_filter.1 he').1
  · exact Finset.mem_filter.2 ⟨he, rfl⟩

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem rightMass_ne_zero_of_weight_ne_zero
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (e : Ed) (he : e ∈ G.edges) (hw : G.weight e ≠ 0) : rightMass G (G.right e) ≠ 0 := by
  have hwpos : 0 < G.weight e := lt_of_le_of_ne (G.weight_nonneg e he) (Ne.symm hw)
  exact ne_of_gt (hwpos.trans_le (weight_le_rightMass G e he))

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The first edge marginal of the conditional pair distribution is the source distribution. -/
theorem sum_pairWeight_fst (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (F : Ed → ℝ) :
    ∑ p : SquareEdge G, pairWeight G p * F p.1.1 =
      ∑ e ∈ G.edges, G.weight e * F e := by
  rw [Fintype.sum_sigma]
  change (∑ e : ↑G.edges, ∑ e' : ↑(incident G (G.right e.1)),
      G.weight e.1 * G.weight e'.1 / rightMass G (G.right e.1) * F e.1) = _
  calc
    _ = ∑ e ∈ G.edges, ∑ e' : ↑(incident G (G.right e)),
        G.weight e * G.weight e'.1 / rightMass G (G.right e) * F e :=
      Finset.sum_coe_sort G.edges _
    _ = ∑ e ∈ G.edges, ∑ e' ∈ incident G (G.right e),
        G.weight e * G.weight e' / rightMass G (G.right e) * F e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact Finset.sum_coe_sort (incident G (G.right e))
        (fun e' => G.weight e * G.weight e' / rightMass G (G.right e) * F e)
    _ = _ := by
      refine Finset.sum_congr rfl fun e he => ?_
      by_cases hw : G.weight e = 0
      · simp [hw]
      · have hm := rightMass_ne_zero_of_weight_ne_zero G e he hw
        calc
          (∑ e' ∈ incident G (G.right e),
              G.weight e * G.weight e' / rightMass G (G.right e) * F e) =
              (G.weight e * F e / rightMass G (G.right e)) *
                ∑ e' ∈ incident G (G.right e), G.weight e' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e' _ => ?_
            ring
          _ = G.weight e * F e := by
            rw [show (∑ e' ∈ incident G (G.right e), G.weight e') =
              rightMass G (G.right e) from rfl]
            field_simp

/-- Swap the two source edges in a same-right ordered pair. -/
def swapSquareEdgeFun (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (p : SquareEdge G) : SquareEdge G :=
  let hsecond := Finset.mem_filter.1 p.2.2
  ⟨⟨p.2.1, hsecond.1⟩,
    ⟨p.1.1, Finset.mem_filter.2 ⟨p.1.2, hsecond.2.symm⟩⟩⟩

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem swapSquareEdgeFun_involutive
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) :
    Function.Involutive (swapSquareEdgeFun G) := by
  rintro ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  rfl

/-- `swapSquareEdgeFun` as an involutive permutation of the same-right ordered pairs. -/
def swapSquareEdge (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) :
    Equiv.Perm (SquareEdge G) where
  toFun := swapSquareEdgeFun G
  invFun := swapSquareEdgeFun G
  left_inv := swapSquareEdgeFun_involutive G
  right_inv := swapSquareEdgeFun_involutive G

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
@[simp] theorem swapSquareEdge_fst
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (p : SquareEdge G) :
    (swapSquareEdge G p).1.1 = p.2.1 := rfl

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
@[simp] theorem swapSquareEdge_snd
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (p : SquareEdge G) :
    (swapSquareEdge G p).2.1 = p.1.1 := rfl

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem pairWeight_swap (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (p : SquareEdge G) : pairWeight G (swapSquareEdge G p) = pairWeight G p := by
  change G.weight p.2.1 * G.weight p.1.1 / rightMass G (G.right p.2.1) =
    G.weight p.1.1 * G.weight p.2.1 / rightMass G (G.right p.1.1)
  have hr : G.right p.2.1 = G.right p.1.1 := (Finset.mem_filter.1 p.2.2).2
  rw [hr]
  ring

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The second edge marginal is also the source distribution. -/
theorem sum_pairWeight_snd (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (F : Ed → ℝ) :
    ∑ p : SquareEdge G, pairWeight G p * F p.2.1 =
      ∑ e ∈ G.edges, G.weight e * F e := by
  rw [← sum_pairWeight_fst G F]
  symm
  exact Fintype.sum_equiv (swapSquareEdge G)
    (fun p => pairWeight G p * F p.1.1)
    (fun p => pairWeight G p * F p.2.1)
    (fun p => by rw [pairWeight_swap, swapSquareEdge_snd])

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem pairWeight_nonneg (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (p : SquareEdge G) : 0 ≤ pairWeight G p := by
  exact div_nonneg
    (mul_nonneg (G.weight_nonneg p.1.1 p.1.2)
      (G.weight_nonneg p.2.1 (Finset.mem_filter.1 p.2.2).1))
    (rightMass_nonneg G _)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The conditional same-right pair weights form a probability distribution. -/
theorem sum_pairWeight (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) :
    ∑ p : SquareEdge G, pairWeight G p = 1 := by
  have h := sum_pairWeight_fst G (fun _ => (1 : ℝ))
  simpa only [mul_one, G.weight_total] using h

/-! ## The squared 2-to-2 game -/

/-- The total projection represented by a live source edge. -/
def edgeMap (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (e : Ed) (he : e ∈ G.edges) : LA → LB :=
  Classical.choose (hG e he)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem accepts_iff_edgeMap (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (e : Ed) (he : e ∈ G.edges) (x : LA) (y : LB) :
    G.accepts e x y ↔ edgeMap G hG e he x = y :=
  (Classical.choose_spec (hG e he)).1 x y

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LB]
    [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] in
theorem edgeMap_fiber_card (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (e : Ed) (he : e ∈ G.edges) (y : LB) :
    (Finset.univ.filter fun x => edgeMap G hG e he x = y).card = 2 := by
  have hcard := (Classical.choose_spec (hG e he)).2 y
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard

/-- The weighted right-vertex square.  Its two vertex sides are copies of the old left side. -/
def squareGame (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) :
    WeightedGame A A (SquareEdge G) (fun _ => LA) (fun _ => LA) where
  edges := Finset.univ
  weight := pairWeight G
  left p := G.left p.1.1
  right p := G.left p.2.1
  accepts p x y := edgeMap G hG p.1.1 p.1.2 x =
    edgeMap G hG p.2.1 (Finset.mem_filter.1 p.2.2).1 y
  weight_nonneg p _ := pairWeight_nonneg G p
  weight_total := by simpa using sum_pairWeight G

/-- The two fibrewise matchings of one squared constraint. -/
def squareMatching (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (p : SquareEdge G) : Fin 2 → Equiv.Perm LA :=
  TwoToOneSquare.fiberMatching
    (edgeMap G hG p.1.1 p.1.2)
    (edgeMap G hG p.2.1 (Finset.mem_filter.1 p.2.2).1)
    (edgeMap_fiber_card G hG p.1.1 p.1.2)
    (edgeMap_fiber_card G hG p.2.1 (Finset.mem_filter.1 p.2.2).1)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] in
theorem squareMatching_spec (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (p : SquareEdge G) (x y : LA) :
    (squareGame G hG).accepts p x y ↔ ∃ i, squareMatching G hG p i x = y := by
  exact TwoToOneSquare.exists_fiberMatching_iff
    (edgeMap G hG p.1.1 p.1.2)
    (edgeMap G hG p.2.1 (Finset.mem_filter.1 p.2.2).1)
    (edgeMap_fiber_card G hG p.1.1 p.1.2)
    (edgeMap_fiber_card G hG p.2.1 (Finset.mem_filter.1 p.2.2).1) x y

/-- Every weighted squared constraint is the union of two perfect matchings. -/
def squareGame_twoToTwoSplit (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) : (squareGame G hG).TwoToTwoSplit where
  matching := squareMatching G hG
  accepts_iff := squareMatching_spec G hG

/-! ## Completeness -/

/-- Use the source left labels on both copies of the left vertex set. -/
def squareAssignment (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : G.Assignment) : (squareGame G hG).Assignment where
  labelA := c.labelA
  labelB := c.labelA

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem squareSatisfies_of_both
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (hG : G.IsDTo1 2)
    (c : G.Assignment) (p : SquareEdge G)
    (hfirst : G.Satisfies c p.1.1) (hsecond : G.Satisfies c p.2.1) :
    (squareGame G hG).Satisfies (squareAssignment G hG c) p := by
  change edgeMap G hG p.1.1 p.1.2 (c.labelA (G.left p.1.1)) =
    edgeMap G hG p.2.1 (Finset.mem_filter.1 p.2.2).1 (c.labelA (G.left p.2.1))
  have h₁ := (accepts_iff_edgeMap G hG p.1.1 p.1.2 _ _).1 hfirst
  have h₂ := (accepts_iff_edgeMap G hG p.2.1 (Finset.mem_filter.1 p.2.2).1 _ _).1 hsecond
  have hr : G.right p.2.1 = G.right p.1.1 := (Finset.mem_filter.1 p.2.2).2
  exact h₁.trans (h₂.trans (congrArg c.labelB hr)).symm

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
open Classical in
theorem squareIndicator_lower
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (hG : G.IsDTo1 2)
    (c : G.Assignment) (p : SquareEdge G) :
    (if G.Satisfies c p.1.1 then (1 : ℝ) else 0) +
        (if G.Satisfies c p.2.1 then (1 : ℝ) else 0) - 1 ≤
      (if (squareGame G hG).Satisfies (squareAssignment G hG c) p then (1 : ℝ) else 0) := by
  by_cases hfirst : G.Satisfies c p.1.1
  · by_cases hsecond : G.Satisfies c p.2.1
    · rw [ite_eq_left hfirst, ite_eq_left hsecond,
        ite_eq_left (squareSatisfies_of_both G hG c p hfirst hsecond)]
      norm_num
    · rw [ite_eq_left hfirst, ite_eq_right hsecond]
      split <;> norm_num
  · by_cases hsecond : G.Satisfies c p.2.1
    · rw [ite_eq_right hfirst, ite_eq_left hsecond]
      split <;> norm_num
    · rw [ite_eq_right hfirst, ite_eq_right hsecond]
      split <;> norm_num

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- Weighted square completeness: source value `v` gives square value at least `2v - 1`. -/
theorem squareGame_value_ge
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (hG : G.IsDTo1 2)
    (c : G.Assignment) :
    2 * G.value c - 1 ≤ (squareGame G hG).value (squareAssignment G hG c) := by
  classical
  rw [WeightedGame.value, WeightedGame.value, wexp, wexp]
  let I : Ed → ℝ := fun e => if G.Satisfies c e then 1 else 0
  let J : SquareEdge G → ℝ := fun p =>
    if (squareGame G hG).Satisfies (squareAssignment G hG c) p then 1 else 0
  have hfst := sum_pairWeight_fst G I
  have hsnd := sum_pairWeight_snd G I
  have htotal := sum_pairWeight G
  change 2 * (∑ e ∈ G.edges, G.weight e * I e) - 1 ≤
    ∑ p : SquareEdge G, pairWeight G p * J p
  calc
    2 * (∑ e ∈ G.edges, G.weight e * I e) - 1 =
        (∑ p : SquareEdge G, pairWeight G p * I p.1.1) +
          (∑ p : SquareEdge G, pairWeight G p * I p.2.1) -
            ∑ p : SquareEdge G, pairWeight G p := by
      rw [hfst, hsnd, htotal]
      ring
    _ = ∑ p : SquareEdge G, pairWeight G p * (I p.1.1 + I p.2.1 - 1) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    _ ≤ ∑ p : SquareEdge G, pairWeight G p * J p := by
      refine Finset.sum_le_sum fun p _ => ?_
      exact mul_le_mul_of_nonneg_left (squareIndicator_lower G hG c p)
        (pairWeight_nonneg G p)

/-! ## Soundness by weighted conditional column maximization -/

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- A weighted probability game has at least one live edge. -/
theorem edges_nonempty (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) :
    G.edges.Nonempty := by
  by_contra h
  have hempty : G.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have htotal := G.weight_total
  rw [hempty] at htotal
  simp at htotal

open Classical in
/-- Cross-acceptance indicator for two source edges, using the two sides of a square assignment. -/
def crossIndicator (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) (e₁ e₂ : Ed) : ℝ :=
  if ∃ z, G.accepts e₁ (c.labelA (G.left e₁)) z ∧
      G.accepts e₂ (c.labelB (G.left e₂)) z then 1 else 0

/-- The weighted cross-agreement column of one candidate second edge. -/
def columnSum (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) (b : B) (e₂ : Ed) : ℝ :=
  ∑ e₁ ∈ incident G b, G.weight e₁ * crossIndicator G hG c e₁ e₂

/-- An incident second edge whose weighted cross-agreement column is maximal. -/
def bestSecond (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment)
    (b : B) (hb : (incident G b).Nonempty) : Ed :=
  Classical.choose <| Finset.exists_max_image (incident G b) (columnSum G hG c b) hb

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem bestSecond_mem (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment)
    (b : B) (hb : (incident G b).Nonempty) : bestSecond G hG c b hb ∈ incident G b :=
  (Classical.choose_spec <| Finset.exists_max_image
    (incident G b) (columnSum G hG c b) hb).1

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem columnSum_le_bestSecond
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment)
    (b : B) (hb : (incident G b).Nonempty) (e : Ed) (he : e ∈ incident G b) :
    columnSum G hG c b e ≤ columnSum G hG c b (bestSecond G hG c b hb) :=
  (Classical.choose_spec <| Finset.exists_max_image
    (incident G b) (columnSum G hG c b) hb).2 e he

/-- The maximizing second edge at the right endpoint of a live source edge. -/
def bestForEdge (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) (e : ↑G.edges) : Ed :=
  bestSecond G hG c (G.right e.1) (incident_nonempty G e)

/-- Decode the old right label through the maximizing incident projection. -/
def decodedRight [Nonempty LB] (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) (b : B) : LB :=
  if hb : (incident G b).Nonempty then
    let e := bestSecond G hG c b hb
    edgeMap G hG e (Finset.mem_filter.1 (bestSecond_mem G hG c b hb)).1
      (c.labelB (G.left e))
  else Classical.choice inferInstance

/-- The source assignment decoded from a square assignment. -/
def decodedAssignment [Nonempty LB]
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) : G.Assignment where
  labelA := c.labelA
  labelB := decodedRight G hG c

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem decoded_satisfies_iff_cross [Nonempty LB]
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) (b : B)
    (hb : (incident G b).Nonempty) (e₁ : Ed) (he₁ : e₁ ∈ incident G b) :
    G.Satisfies (decodedAssignment G hG c) e₁ ↔
      ∃ z, G.accepts e₁ (c.labelA (G.left e₁)) z ∧
        G.accepts (bestSecond G hG c b hb)
          (c.labelB (G.left (bestSecond G hG c b hb))) z := by
  let e₂ := bestSecond G hG c b hb
  have he₁E : e₁ ∈ G.edges := (Finset.mem_filter.1 he₁).1
  have he₂E : e₂ ∈ G.edges := (Finset.mem_filter.1 (bestSecond_mem G hG c b hb)).1
  change G.accepts e₁ (c.labelA (G.left e₁)) (decodedRight G hG c (G.right e₁)) ↔ _
  have he₁b : G.right e₁ = b := (Finset.mem_filter.1 he₁).2
  rw [he₁b, decodedRight, dite_eq_left hb, accepts_iff_edgeMap G hG e₁ he₁E]
  constructor
  · intro heq
    refine ⟨edgeMap G hG e₂ he₂E (c.labelB (G.left e₂)), ?_, ?_⟩
    · exact (accepts_iff_edgeMap G hG e₁ he₁E _ _).2 heq
    · exact (accepts_iff_edgeMap G hG e₂ he₂E _ _).2 rfl
  · rintro ⟨z, hz₁, hz₂⟩
    have h₁ := (accepts_iff_edgeMap G hG e₁ he₁E _ _).1 hz₁
    have h₂ := (accepts_iff_edgeMap G hG e₂ he₂E _ _).1 hz₂
    exact h₁.trans h₂.symm

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
open Classical in
theorem squareGame_value_eq_crossSum
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) :
    (squareGame G hG).value c =
      ∑ p : SquareEdge G, pairWeight G p * crossIndicator G hG c p.1.1 p.2.1 := by
  rw [WeightedGame.value, wexp]
  change (∑ p : SquareEdge G, pairWeight G p *
      if (squareGame G hG).Satisfies c p then 1 else 0) = _
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [crossIndicator]
  have hiff : (squareGame G hG).Satisfies c p ↔
      ∃ z, G.accepts p.1.1 (c.labelA (G.left p.1.1)) z ∧
        G.accepts p.2.1 (c.labelB (G.left p.2.1)) z := by
    change edgeMap G hG p.1.1 p.1.2 (c.labelA (G.left p.1.1)) =
        edgeMap G hG p.2.1 (Finset.mem_filter.1 p.2.2).1
          (c.labelB (G.left p.2.1)) ↔ _
    constructor
    · intro heq
      refine ⟨edgeMap G hG p.1.1 p.1.2 (c.labelA (G.left p.1.1)), ?_, ?_⟩
      · exact (accepts_iff_edgeMap G hG p.1.1 p.1.2 _ _).2 rfl
      · exact (accepts_iff_edgeMap G hG p.2.1
          (Finset.mem_filter.1 p.2.2).1 _ _).2 heq.symm
    · rintro ⟨z, hz₁, hz₂⟩
      exact ((accepts_iff_edgeMap G hG p.1.1 p.1.2 _ _).1 hz₁).trans
        ((accepts_iff_edgeMap G hG p.2.1
          (Finset.mem_filter.1 p.2.2).1 _ _).1 hz₂).symm
  by_cases hs : (squareGame G hG).Satisfies c p
  · rw [ite_eq_left hs, ite_eq_left (hiff.1 hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun hc => hs (hiff.2 hc))]

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
open Classical in
/-- Reorient the symmetric pair distribution so the candidate edge is the outer variable. -/
theorem sum_crossIndicator_swap
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) :
    (∑ p : SquareEdge G, pairWeight G p * crossIndicator G hG c p.1.1 p.2.1) =
      ∑ p : SquareEdge G, pairWeight G p * crossIndicator G hG c p.2.1 p.1.1 := by
  exact Fintype.sum_equiv (swapSquareEdge G)
    (fun p => pairWeight G p * crossIndicator G hG c p.1.1 p.2.1)
    (fun p => pairWeight G p * crossIndicator G hG c p.2.1 p.1.1)
    (fun p => by simp only [pairWeight_swap]; rfl)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
open Classical in
/-- Expand the square value into weighted conditional cross-agreement columns. -/
theorem squareGame_value_eq_columns
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) :
    (squareGame G hG).value c =
      ∑ e₂ : ↑G.edges, G.weight e₂.1 / rightMass G (G.right e₂.1) *
        columnSum G hG c (G.right e₂.1) e₂.1 := by
  rw [squareGame_value_eq_crossSum, sum_crossIndicator_swap, Fintype.sum_sigma]
  change (∑ e₂ : ↑G.edges, ∑ e₁ : ↑(incident G (G.right e₂.1)),
      G.weight e₂.1 * G.weight e₁.1 / rightMass G (G.right e₂.1) *
        crossIndicator G hG c e₁.1 e₂.1) = _
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  calc
    (∑ e₁ : ↑(incident G (G.right e₂.1)),
        G.weight e₂.1 * G.weight e₁.1 / rightMass G (G.right e₂.1) *
          crossIndicator G hG c e₁.1 e₂.1) =
        G.weight e₂.1 / rightMass G (G.right e₂.1) *
          ∑ e₁ : ↑(incident G (G.right e₂.1)),
            G.weight e₁.1 * crossIndicator G hG c e₁.1 e₂.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      ring
    _ = G.weight e₂.1 / rightMass G (G.right e₂.1) *
        columnSum G hG c (G.right e₂.1) e₂.1 := by
      rw [columnSum]
      congr 1
      exact Finset.sum_coe_sort (incident G (G.right e₂.1))
        (fun e₁ => G.weight e₁ * crossIndicator G hG c e₁ e₂.1)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
open Classical in
theorem bestColumn_eq_decodedIncidentSum [Nonempty LB]
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) (b : B)
    (hb : (incident G b).Nonempty) :
    columnSum G hG c b (bestSecond G hG c b hb) =
      ∑ e ∈ incident G b, G.weight e *
        if G.Satisfies (decodedAssignment G hG c) e then 1 else 0 := by
  rw [columnSum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [crossIndicator]
  have hiff := decoded_satisfies_iff_cross G hG c b hb e he
  by_cases hs : G.Satisfies (decodedAssignment G hG c) e
  · rw [ite_eq_left hs, ite_eq_left (hiff.1 hs)]
  · rw [ite_eq_right hs, ite_eq_right]
    exact fun hc => hs (hiff.2 hc)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
open Classical in
/-- Averaging the maximum columns with the conditional weights gives the decoded source value. -/
theorem bestColumnAverage_eq_decodedValue [Nonempty LB]
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) :
    (∑ e₂ : ↑G.edges, G.weight e₂.1 / rightMass G (G.right e₂.1) *
      columnSum G hG c (G.right e₂.1) (bestForEdge G hG c e₂)) =
        G.value (decodedAssignment G hG c) := by
  let I : Ed → ℝ := fun e => if G.Satisfies (decodedAssignment G hG c) e then 1 else 0
  rw [WeightedGame.value, wexp, ← sum_pairWeight_snd G I, Fintype.sum_sigma]
  change (∑ e₂ : ↑G.edges, G.weight e₂.1 / rightMass G (G.right e₂.1) *
      columnSum G hG c (G.right e₂.1) (bestForEdge G hG c e₂)) =
    ∑ e₂ : ↑G.edges, ∑ e₁ : ↑(incident G (G.right e₂.1)),
      G.weight e₂.1 * G.weight e₁.1 / rightMass G (G.right e₂.1) * I e₁.1
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [bestForEdge, bestColumn_eq_decodedIncidentSum G hG c (G.right e₂.1)
    (incident_nonempty G e₂)]
  change G.weight e₂.1 / rightMass G (G.right e₂.1) *
      (∑ e₁ ∈ incident G (G.right e₂.1), G.weight e₁ * I e₁) = _
  rw [show (∑ e₁ ∈ incident G (G.right e₂.1), G.weight e₁ * I e₁) =
      ∑ e₁ : ↑(incident G (G.right e₂.1)), G.weight e₁.1 * I e₁.1 from
    (Finset.sum_coe_sort (incident G (G.right e₂.1)) _).symm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  ring

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- Conditional column maximization decodes a source assignment of at least the square value. -/
theorem squareGame_value_le_decoded [Nonempty LB]
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) :
    (squareGame G hG).value c ≤ G.value (decodedAssignment G hG c) := by
  rw [squareGame_value_eq_columns, ← bestColumnAverage_eq_decodedValue G hG c]
  refine Finset.sum_le_sum fun e₂ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · rw [bestForEdge]
    exact columnSum_le_bestSecond G hG c (G.right e₂.1) (incident_nonempty G e₂) e₂.1
      (Finset.mem_filter.2 ⟨e₂.2, rfl⟩)
  · exact div_nonneg (G.weight_nonneg e₂.1 e₂.2) (rightMass_nonneg G _)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- Every square assignment decodes to a source assignment of at least the same value. -/
theorem exists_sourceAssignment_value_ge
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (c : (squareGame G hG).Assignment) :
    ∃ d : G.Assignment, (squareGame G hG).value c ≤ G.value d := by
  classical
  let e : ↑G.edges := ⟨Classical.choose (edges_nonempty G),
    Classical.choose_spec (edges_nonempty G)⟩
  let _ : Nonempty LB := ⟨edgeMap G hG e.1 e.2 (c.labelA (G.left e.1))⟩
  exact ⟨decodedAssignment G hG c, squareGame_value_le_decoded G hG c⟩

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- A source soundness upper bound transfers unchanged to the weighted right-vertex square. -/
theorem squareGame_soundness
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (ε : ℝ) (hNo : ∀ d : G.Assignment, G.value d ≤ ε) :
    ∀ c : (squareGame G hG).Assignment, (squareGame G hG).value c ≤ ε := by
  intro c
  obtain ⟨d, hd⟩ := exists_sourceAssignment_value_ge G hG c
  exact hd.trans (hNo d)

/-! ## The complete weighted Appendix conversion -/

/-- The weighted Appendix conversion: square the game, split each squared constraint into its two
matchings, and add satisfiable mass with padding parameter `2 * δ`, matching the doubled
completeness loss of the square. -/
def paddedSquareGame (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (δ : ℝ) (hδ : 0 ≤ δ) :=
  WeightedGame.TwoToTwoSplit.paddedSplitGame
    (squareGame G hG) (squareGame_twoToTwoSplit G hG)
    (2 * δ) (mul_nonneg (by norm_num) hδ)

omit [Fintype A] [Fintype B] [Fintype LB]
    [Fintype Ed] [DecidableEq A] [DecidableEq LA] in
/-- Source completeness `1 - δ` gives the padded Unique Game value at least one half. -/
theorem paddedSquareGame_completeness
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (δ : ℝ) (hδ : 0 ≤ δ) (c : G.Assignment)
    (hc : 1 - δ ≤ G.value c) :
    ∃ c' : (paddedSquareGame G hG δ hδ).Assignment,
      1 / 2 ≤ (paddedSquareGame G hG δ hδ).value c' := by
  have hs : 1 - 2 * δ ≤ (squareGame G hG).value (squareAssignment G hG c) := by
    linarith [squareGame_value_ge G hG c]
  exact WeightedGame.TwoToTwoSplit.paddedSplitGame_completeness
    (squareGame G hG) (squareGame_twoToTwoSplit G hG) (2 * δ)
      (mul_nonneg (by norm_num) hδ) (squareAssignment G hG c)
      (c.labelA (G.left (Classical.choose (edges_nonempty G)))) hs

omit [Fintype A] [Fintype B] [Fintype Ed] [DecidableEq A] [DecidableEq LA] in
/-- Source soundness `δ` gives the padded Unique Game soundness at most `6 * δ`: the square has
soundness `δ ≤ 2δ`, and the padding at parameter `2δ` costs a factor three. -/
theorem paddedSquareGame_soundness
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (δ : ℝ) (hδ : 0 ≤ δ)
    (hNo : ∀ d : G.Assignment, G.value d ≤ δ) :
    ∀ c' : (paddedSquareGame G hG δ hδ).Assignment,
      (paddedSquareGame G hG δ hδ).value c' ≤ 6 * δ := by
  intro c'
  have hs : ∀ cs : (squareGame G hG).Assignment, (squareGame G hG).value cs ≤ 2 * δ := by
    intro cs
    exact (squareGame_soundness G hG δ hNo cs).trans (by linarith)
  have hp := WeightedGame.TwoToTwoSplit.paddedSplitGame_soundness
    (squareGame G hG) (squareGame_twoToTwoSplit G hG) (2 * δ)
      (mul_nonneg (by norm_num) hδ) hs c'
  change (paddedSquareGame G hG δ hδ).value c' ≤ 6 * δ
  calc
    _ ≤ 3 * (2 * δ) := hp
    _ = 6 * δ := by ring

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LB]
    [DecidableEq A] [DecidableEq LA] in
/-- The output of the complete weighted Appendix conversion is a Unique Game. -/
theorem paddedSquareGame_isUniqueGame
    (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (δ : ℝ) (hδ : 0 ≤ δ) :
    (paddedSquareGame G hG δ hδ).IsUniqueGame :=
  WeightedGame.TwoToTwoSplit.paddedSplitGame_isUniqueGame
    (squareGame G hG) (squareGame_twoToTwoSplit G hG) (2 * δ)
      (mul_nonneg (by norm_num) hδ)

end UniqueGames.DKKMS.WeightedTwoToOneSquare
