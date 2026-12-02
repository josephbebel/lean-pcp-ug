import UniqueGames.DKKMS.Applications.UniqueSplit

/-!
# The constraint in the right-vertex square is 2-to-2

In the paper of Dinur, Khot, Kindler, Minzer and Safra (DKKMS), the common-alphabet 2-to-2 theorem
that precedes the Unique Games corollary (completeness `1/2`) squares a bipartite 2-to-1 game
around its right vertices.  For two incident constraints `f,g : Σ_A → Σ_B`, the squared constraint
accepts `(x,y)` exactly when `f x = g y`.

This file proves the finite-fibre step behind that construction.  Enumerate every two-element
fibre of `f` and `g` by `Fin 2`.  One perfect matching pairs equal indices and the other pairs
swapped indices.  Their union is exactly `f x = g y`. It then builds the weighted square game
(`squareGame`), proves its completeness and soundness, and composes it with the padding of the
paper's Appendix to obtain a Unique Game (`paddedSquareGame`).
-/

noncomputable section

namespace UniqueGames.DKKMS.TwoToOneSquare
open Games

open Classical

variable {LA LB : Type*} [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]

/-- A chosen enumeration by `Fin 2` of every fibre of a 2-to-1 map. -/
def fiberEquiv (f : LA → LB) (hf : ∀ b, (Finset.univ.filter fun x => f x = b).card = 2)
    (b : LB) : {x : LA // f x = b} ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    exact hf b)

/-- Decompose a type into the sigma type of the fibres of a map. -/
def fiberSigmaEquiv (f : LA → LB) : LA ≃ Σ b, {x : LA // f x = b} where
  toFun x := ⟨f x, ⟨x, rfl⟩⟩
  invFun z := z.2.1
  left_inv x := rfl
  right_inv z := by
    rcases z with ⟨b, x, hx⟩
    subst b
    rfl

/-- Matching zero preserves the fibre index; matching one swaps the two indices. -/
def finTwoPerm (i : Fin 2) : Equiv.Perm (Fin 2) :=
  if i = 0 then Equiv.refl _ else Equiv.swap 0 1

/-- **The two matchings assembled from *given* fibre enumerations.**

`fiberEquiv` is `Fintype.equivFinOfCardEq`, i.e. `Classical.choice`, so `fiberMatching` below is not
something a program can evaluate.  The construction needs only that each fibre has some
enumeration, so the enumerations are parameters here and `fiberMatching` is the instance at the
chosen ones.

A computable implementation can supply the increasing enumeration instead (`Finset.orderIsoOfFin`
when `LA` is linearly ordered), which it reproduces by a sorted scan. -/
def fiberMatchingWith (f g : LA → LB)
    (eF : ∀ b, {x : LA // f x = b} ≃ Fin 2) (eG : ∀ b, {x : LA // g x = b} ≃ Fin 2)
    (i : Fin 2) : Equiv.Perm LA :=
  (fiberSigmaEquiv f).trans <|
    (Equiv.sigmaCongrRight fun b =>
      (eF b).trans ((finTwoPerm i).trans (eG b).symm)).trans <|
    (fiberSigmaEquiv g).symm

omit [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB] in
/-- Each fibre matching preserves the projected right label, whatever the enumerations. -/
theorem map_fiberMatchingWith (f g : LA → LB)
    (eF : ∀ b, {x : LA // f x = b} ≃ Fin 2) (eG : ∀ b, {x : LA // g x = b} ≃ Fin 2)
    (i : Fin 2) (x : LA) : g (fiberMatchingWith f g eF eG i x) = f x :=
  ((eG (f x)).symm (finTwoPerm i (eF (f x) ⟨x, rfl⟩))).property

/-- The two global perfect matchings obtained by assembling the fibrewise pairings. -/
def fiberMatching (f g : LA → LB)
    (hf : ∀ b, (Finset.univ.filter fun x => f x = b).card = 2)
    (hg : ∀ b, (Finset.univ.filter fun x => g x = b).card = 2)
    (i : Fin 2) : Equiv.Perm LA :=
  fiberMatchingWith f g (fiberEquiv f hf) (fiberEquiv g hg) i

omit [Fintype LB] [DecidableEq LA] in
/-- Each fibre matching preserves the projected right label. -/
theorem map_fiberMatching (f g : LA → LB)
    (hf : ∀ b, (Finset.univ.filter fun x => f x = b).card = 2)
    (hg : ∀ b, (Finset.univ.filter fun x => g x = b).card = 2)
    (i : Fin 2) (x : LA) : g (fiberMatching f g hf hg i x) = f x :=
  map_fiberMatchingWith f g (fiberEquiv f hf) (fiberEquiv g hg) i x

/-- The identity and swap permutations connect every ordered pair in `Fin 2`. -/
theorem exists_finTwoPerm (a b : Fin 2) : ∃ i, finTwoPerm i a = b := by
  fin_cases a <;> fin_cases b
  · exact ⟨0, by simp [finTwoPerm]⟩
  · exact ⟨1, by simp [finTwoPerm]⟩
  · exact ⟨1, by simp [finTwoPerm]⟩
  · exact ⟨0, by simp [finTwoPerm]⟩

omit [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB] in
/-- **Two labels have the same projection exactly when one of the two fibre matchings pairs them**,
whatever the fibre enumerations.  The proof uses only that each `eF b`, `eG b` is a bijection onto
`Fin 2`, together with `exists_finTwoPerm` — never which bijection. -/
theorem exists_fiberMatchingWith_iff (f g : LA → LB)
    (eF : ∀ b, {x : LA // f x = b} ≃ Fin 2) (eG : ∀ b, {x : LA // g x = b} ≃ Fin 2)
    (x y : LA) : f x = g y ↔ ∃ i, fiberMatchingWith f g eF eG i x = y := by
  constructor
  · intro hxy
    let a := eF (f x) ⟨x, rfl⟩
    let y' : {y : LA // g y = f x} := ⟨y, hxy.symm⟩
    let b := eG (f x) y'
    obtain ⟨i, hi⟩ := exists_finTwoPerm a b
    refine ⟨i, ?_⟩
    change (((eG (f x)).symm (finTwoPerm i a)).1) = y
    have hsub : (eG (f x)).symm (finTwoPerm i a) = y' := by
      apply (eG (f x)).injective
      simpa [b] using hi
    exact congrArg Subtype.val hsub
  · rintro ⟨i, hi⟩
    calc
      f x = g (fiberMatchingWith f g eF eG i x) := (map_fiberMatchingWith f g eF eG i x).symm
      _ = g y := congrArg g hi

omit [Fintype LB] [DecidableEq LA] in
/-- Two labels have the same projection exactly when one of the two fibre matchings pairs them. -/
theorem exists_fiberMatching_iff (f g : LA → LB)
    (hf : ∀ b, (Finset.univ.filter fun x => f x = b).card = 2)
    (hg : ∀ b, (Finset.univ.filter fun x => g x = b).card = 2)
    (x y : LA) : f x = g y ↔ ∃ i, fiberMatching f g hf hg i x = y :=
  exists_fiberMatchingWith_iff f g (fiberEquiv f hf) (fiberEquiv g hg) x y

omit [Fintype LB] [DecidableEq LA] in
/-- **The per-edge-pair 2-to-2 decomposition.**  Composing two 2-to-1 constraints through their
common right label produces the union of two perfect matchings on the left alphabet. -/
theorem exists_matching_of_two_dTo1Constraints
    (π ρ : Finset (LA × LB))
    (hπ : LabelCover.IsDTo1Constraint 2 π)
    (hρ : LabelCover.IsDTo1Constraint 2 ρ) :
    ∃ matching : Fin 2 → Equiv.Perm LA, ∀ x y,
      (∃ b, (x, b) ∈ π ∧ (y, b) ∈ ρ) ↔ ∃ i, matching i x = y := by
  obtain ⟨f, hfgraph, hfcard⟩ := hπ
  obtain ⟨g, hggraph, hgcard⟩ := hρ
  refine ⟨fiberMatching f g hfcard hgcard, fun x y => ?_⟩
  calc
    (∃ b, (x, b) ∈ π ∧ (y, b) ∈ ρ) ↔ f x = g y := by
      constructor
      · rintro ⟨b, hxb, hyb⟩
        exact (hfgraph x b).1 hxb |>.trans ((hggraph y b).1 hyb).symm
      · intro hxy
        exact ⟨g y, (hfgraph x (g y)).2 hxy, (hggraph y (g y)).2 rfl⟩
    _ ↔ ∃ i, fiberMatching f g hfcard hgcard i x = y :=
      exists_fiberMatching_iff f g hfcard hgcard x y

/-! ## The same-right incident-edge pair distribution -/

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The source edges incident on a fixed right vertex. -/
def incident (G : LabelCover A B LA LB) (b : B) : Finset (A × B) :=
  G.edges.filter fun e => e.2 = b

/-- An edge of the right-vertex square: a source edge followed by a uniformly selected second
source edge incident on the same right vertex. -/
abbrev SquareEdge (G : LabelCover A B LA LB) :=
  Σ e : ↑G.edges, ↑(incident G e.1.2)

/-- Sampling weight for an ordered same-right pair: first edge uniform, second edge conditionally
uniform in its right-vertex fibre. -/
def pairWeight (G : LabelCover A B LA LB) (p : SquareEdge G) : ℝ :=
  (G.edges.card : ℝ)⁻¹ * ((incident G p.1.1.2).card : ℝ)⁻¹

theorem incident_nonempty (G : LabelCover A B LA LB) (e : ↑G.edges) :
    (incident G e.1.2).Nonempty := by
  exact ⟨e.1, Finset.mem_filter.2 ⟨e.2, rfl⟩⟩

/-- The first edge marginal of the square distribution is the original uniform edge
distribution. -/
theorem sum_pairWeight_fst (G : LabelCover A B LA LB) (F : A × B → ℝ) :
    ∑ p : SquareEdge G, pairWeight G p * F p.1.1 =
      ∑ e ∈ G.edges, (G.edges.card : ℝ)⁻¹ * F e := by
  rw [Fintype.sum_sigma]
  change (∑ e : ↑G.edges, ∑ _e' : ↑(incident G e.1.2),
      (G.edges.card : ℝ)⁻¹ * ((incident G e.1.2).card : ℝ)⁻¹ * F e.1) = _
  calc
    _ = ∑ e ∈ G.edges, ∑ _e' : ↑(incident G e.2),
        (G.edges.card : ℝ)⁻¹ * ((incident G e.2).card : ℝ)⁻¹ * F e :=
      Finset.sum_coe_sort G.edges _
    _ = _ := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hi : ((incident G e.2).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.2 (incident_nonempty G ⟨e, he⟩)
      field_simp

/-- Swap the two incident source edges. -/
def swapSquareEdgeFun (G : LabelCover A B LA LB) (p : SquareEdge G) : SquareEdge G :=
  let hsecond := Finset.mem_filter.1 p.2.2
  ⟨⟨p.2.1, hsecond.1⟩,
    ⟨p.1.1, Finset.mem_filter.2 ⟨p.1.2, hsecond.2.symm⟩⟩⟩

theorem swapSquareEdgeFun_involutive (G : LabelCover A B LA LB) :
    Function.Involutive (swapSquareEdgeFun G) := by
  rintro ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  rfl

/-- `swapSquareEdgeFun` as an involutive permutation of the incident-edge pairs. -/
def swapSquareEdge (G : LabelCover A B LA LB) : Equiv.Perm (SquareEdge G) where
  toFun := swapSquareEdgeFun G
  invFun := swapSquareEdgeFun G
  left_inv := swapSquareEdgeFun_involutive G
  right_inv := swapSquareEdgeFun_involutive G

@[simp] theorem swapSquareEdge_fst (G : LabelCover A B LA LB) (p : SquareEdge G) :
    (swapSquareEdge G p).1.1 = p.2.1 := by
  rfl

@[simp] theorem swapSquareEdge_snd (G : LabelCover A B LA LB) (p : SquareEdge G) :
    (swapSquareEdge G p).2.1 = p.1.1 := by
  rfl

theorem pairWeight_swap (G : LabelCover A B LA LB) (p : SquareEdge G) :
    pairWeight G (swapSquareEdge G p) = pairWeight G p := by
  rw [pairWeight, pairWeight, swapSquareEdge_fst]
  have hr : p.2.1.2 = p.1.1.2 := (Finset.mem_filter.1 p.2.2).2
  rw [hr]

/-- The second edge marginal is also the original uniform edge distribution. -/
theorem sum_pairWeight_snd (G : LabelCover A B LA LB) (F : A × B → ℝ) :
    ∑ p : SquareEdge G, pairWeight G p * F p.2.1 =
      ∑ e ∈ G.edges, (G.edges.card : ℝ)⁻¹ * F e := by
  rw [← sum_pairWeight_fst G F]
  symm
  exact Fintype.sum_equiv (swapSquareEdge G)
    (fun p => pairWeight G p * F p.1.1)
    (fun p => pairWeight G p * F p.2.1)
    (fun p => by rw [pairWeight_swap, swapSquareEdge_snd])

theorem pairWeight_nonneg (G : LabelCover A B LA LB) (p : SquareEdge G) :
    0 ≤ pairWeight G p := by
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- The same-right pair weights form a probability distribution. -/
theorem sum_pairWeight (G : LabelCover A B LA LB) :
    ∑ p : SquareEdge G, pairWeight G p = 1 := by
  have h := sum_pairWeight_fst G (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  have hE : (G.edges.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.2 G.edges_nonempty
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-! ## The weighted common-alphabet square game -/

/-- The right-vertex square of a bipartite Label Cover instance.  Its two vertex sides are copies
of the old left side, and an ordered pair of same-right source edges accepts when the two chosen
left labels project to a common old right label. -/
def squareGame (G : LabelCover A B LA LB) :
    WeightedGame A A (SquareEdge G) (fun _ => LA) (fun _ => LA) where
  edges := Finset.univ
  weight := pairWeight G
  left p := p.1.1.1
  right p := p.2.1.1
  accepts p x y := ∃ b, (x, b) ∈ G.constraint p.1.1 ∧ (y, b) ∈ G.constraint p.2.1
  weight_nonneg p _ := pairWeight_nonneg G p
  weight_total := by
    simpa using sum_pairWeight G

/-- The two perfect matchings chosen for one squared edge. -/
def squareMatching (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (p : SquareEdge G) : Fin 2 → Equiv.Perm LA :=
  Classical.choose <| exists_matching_of_two_dTo1Constraints
    (G.constraint p.1.1) (G.constraint p.2.1)
    (hG p.1.1 p.1.2)
    (hG p.2.1 (Finset.mem_filter.1 p.2.2).1)

theorem squareMatching_spec (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (p : SquareEdge G) (x y : LA) :
    (∃ b, (x, b) ∈ G.constraint p.1.1 ∧ (y, b) ∈ G.constraint p.2.1) ↔
      ∃ i, squareMatching G hG p i x = y := by
  exact (Classical.choose_spec <| exists_matching_of_two_dTo1Constraints
    (G.constraint p.1.1) (G.constraint p.2.1)
    (hG p.1.1 p.1.2)
    (hG p.2.1 (Finset.mem_filter.1 p.2.2).1)) x y

/-- Every constraint in the right-vertex square is the union of two perfect matchings. -/
def squareGame_twoToTwoSplit (G : LabelCover A B LA LB) (hG : G.IsDTo1 2) :
    (squareGame G).TwoToTwoSplit where
  matching := squareMatching G hG
  accepts_iff := squareMatching_spec G hG

/-! ## Completeness of the square -/

/-- Use the old left labels on both copies of the left vertex set. -/
def squareAssignment (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    (squareGame G).Assignment where
  labelA := c.labelA
  labelB := c.labelA

theorem squareSatisfies_of_both (G : LabelCover A B LA LB) (c : LabelCover.Assignment G)
    (p : SquareEdge G) (hfirst : G.satisfies c p.1.1) (hsecond : G.satisfies c p.2.1) :
    (squareGame G).Satisfies (squareAssignment G c) p := by
  change ∃ b, (c.labelA p.1.1.1, b) ∈ G.constraint p.1.1 ∧
    (c.labelA p.2.1.1, b) ∈ G.constraint p.2.1
  refine ⟨c.labelB p.1.1.2, hfirst, ?_⟩
  have hr : p.2.1.2 = p.1.1.2 := (Finset.mem_filter.1 p.2.2).2
  simpa [LabelCover.satisfies, hr] using hsecond

open Classical in
/-- Uniform `Games.LabelCover.value` written as the edge-indicator sum used by the two marginal
identities. -/
theorem labelCover_value_eq_sum_inv (G : LabelCover A B LA LB)
    (c : LabelCover.Assignment G) :
    G.value c = ∑ e ∈ G.edges, (G.edges.card : ℝ)⁻¹ *
      (if G.satisfies c e then 1 else 0) := by
  rw [LabelCover.value, LabelCover.numSatisfied, div_eq_inv_mul, ← Finset.mul_sum]
  rw [Finset.sum_boole]

open Classical in
theorem squareIndicator_lower (G : LabelCover A B LA LB) (c : LabelCover.Assignment G)
    (p : SquareEdge G) :
    (if G.satisfies c p.1.1 then (1 : ℝ) else 0) +
        (if G.satisfies c p.2.1 then (1 : ℝ) else 0) - 1 ≤
      (if (squareGame G).Satisfies (squareAssignment G c) p then (1 : ℝ) else 0) := by
  by_cases hfirst : G.satisfies c p.1.1
  · by_cases hsecond : G.satisfies c p.2.1
    · have hsquare := squareSatisfies_of_both G c p hfirst hsecond
      rw [ite_eq_left hfirst, ite_eq_left hsecond, ite_eq_left hsquare]
      norm_num
    · rw [ite_eq_left hfirst, ite_eq_right hsecond]
      split <;> norm_num
  · by_cases hsecond : G.satisfies c p.2.1
    · rw [ite_eq_right hfirst, ite_eq_left hsecond]
      split <;> norm_num
    · rw [ite_eq_right hfirst, ite_eq_right hsecond]
      split <;> norm_num

/-- **Completeness of the right-vertex square.**  A source assignment of value `v` gives a
square assignment of value at least `2 * v - 1`, hence `1 - ε` becomes `1 - 2 * ε`. -/
theorem squareGame_value_ge (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    2 * G.value c - 1 ≤ (squareGame G).value (squareAssignment G c) := by
  classical
  rw [labelCover_value_eq_sum_inv, WeightedGame.value, wexp]
  simp only [squareGame]
  let I : A × B → ℝ := fun e => if G.satisfies c e then 1 else 0
  let J : SquareEdge G → ℝ := fun p =>
    if (squareGame G).Satisfies (squareAssignment G c) p then 1 else 0
  have hfst := sum_pairWeight_fst G I
  have hsnd := sum_pairWeight_snd G I
  have htotal := sum_pairWeight G
  calc
    2 * (∑ e ∈ G.edges, (G.edges.card : ℝ)⁻¹ * I e) - 1 =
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
      exact mul_le_mul_of_nonneg_left (squareIndicator_lower G c p) (pairWeight_nonneg G p)

/-! ## Soundness by conditional column maximization -/

/-- The functional map represented by one source 2-to-1 constraint. -/
def edgeMap (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (e : A × B) (he : e ∈ G.edges) : LA → LB :=
  Classical.choose (hG e he)

theorem mem_constraint_iff_edgeMap (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (e : A × B) (he : e ∈ G.edges) (x : LA) (y : LB) :
    (x, y) ∈ G.constraint e ↔ edgeMap G hG e he x = y := by
  exact (Classical.choose_spec (hG e he)).1 x y

open Classical in
/-- Cross-acceptance indicator for two same-right source edges, using the two sides of a square
assignment. -/
def crossIndicator (G : LabelCover A B LA LB) (c : (squareGame G).Assignment)
    (e₁ e₂ : A × B) : ℝ :=
  if ∃ z, (c.labelA e₁.1, z) ∈ G.constraint e₁ ∧
      (c.labelB e₂.1, z) ∈ G.constraint e₂ then 1 else 0

/-- The unnormalized cross-agreement column of one candidate second edge. -/
def columnSum (G : LabelCover A B LA LB) (c : (squareGame G).Assignment)
    (b : B) (e₂ : A × B) : ℝ :=
  ∑ e₁ ∈ incident G b, crossIndicator G c e₁ e₂

/-- An incident second edge whose cross-agreement column is maximal. -/
def bestSecond (G : LabelCover A B LA LB) (c : (squareGame G).Assignment)
    (b : B) (hb : (incident G b).Nonempty) : A × B :=
  Classical.choose <| Finset.exists_max_image (incident G b) (columnSum G c b) hb

theorem bestSecond_mem (G : LabelCover A B LA LB) (c : (squareGame G).Assignment)
    (b : B) (hb : (incident G b).Nonempty) : bestSecond G c b hb ∈ incident G b :=
  (Classical.choose_spec <| Finset.exists_max_image
    (incident G b) (columnSum G c b) hb).1

theorem columnSum_le_bestSecond (G : LabelCover A B LA LB) (c : (squareGame G).Assignment)
    (b : B) (hb : (incident G b).Nonempty) (e : A × B) (he : e ∈ incident G b) :
    columnSum G c b e ≤ columnSum G c b (bestSecond G c b hb) :=
  (Classical.choose_spec <| Finset.exists_max_image
    (incident G b) (columnSum G c b) hb).2 e he

/-- The maximizing second edge at the right endpoint of a given source edge. -/
def bestForEdge (G : LabelCover A B LA LB) (c : (squareGame G).Assignment)
    (e : ↑G.edges) : A × B :=
  bestSecond G c e.1.2 (incident_nonempty G e)

/-- Decode the old right label through the maximizing second edge.  Isolated right vertices use
an arbitrary label and never contribute to the edge value. -/
def decodedRight [Nonempty LB] (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (c : (squareGame G).Assignment) (b : B) : LB :=
  if hb : (incident G b).Nonempty then
    let e := bestSecond G c b hb
    edgeMap G hG e (Finset.mem_filter.1 (bestSecond_mem G c b hb)).1 (c.labelB e.1)
  else Classical.choice inferInstance

/-- The source assignment decoded from a square assignment. -/
def decodedAssignment [Nonempty LB] (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (c : (squareGame G).Assignment) : LabelCover.Assignment G where
  labelA := c.labelA
  labelB := decodedRight G hG c

theorem decoded_satisfies_iff_cross [Nonempty LB] (G : LabelCover A B LA LB)
    (hG : G.IsDTo1 2) (c : (squareGame G).Assignment) (b : B)
    (hb : (incident G b).Nonempty) (e₁ : A × B) (he₁ : e₁ ∈ incident G b) :
    G.satisfies (decodedAssignment G hG c) e₁ ↔
      ∃ z, (c.labelA e₁.1, z) ∈ G.constraint e₁ ∧
        (c.labelB (bestSecond G c b hb).1, z) ∈
          G.constraint (bestSecond G c b hb) := by
  let e₂ := bestSecond G c b hb
  have he₁E : e₁ ∈ G.edges := (Finset.mem_filter.1 he₁).1
  have he₂E : e₂ ∈ G.edges := (Finset.mem_filter.1 (bestSecond_mem G c b hb)).1
  change (c.labelA e₁.1, decodedRight G hG c e₁.2) ∈ G.constraint e₁ ↔ _
  have he₁b : e₁.2 = b := (Finset.mem_filter.1 he₁).2
  rw [he₁b, decodedRight, dite_eq_left hb, mem_constraint_iff_edgeMap G hG e₁ he₁E]
  constructor
  · intro heq
    refine ⟨edgeMap G hG e₂ he₂E (c.labelB e₂.1), ?_, ?_⟩
    · exact (mem_constraint_iff_edgeMap G hG e₁ he₁E _ _).2 heq
    · exact (mem_constraint_iff_edgeMap G hG e₂ he₂E _ _).2 rfl
  · rintro ⟨z, hz₁, hz₂⟩
    have h₁ := (mem_constraint_iff_edgeMap G hG e₁ he₁E _ _).1 hz₁
    have h₂ := (mem_constraint_iff_edgeMap G hG e₂ he₂E _ _).1 hz₂
    exact h₁.trans h₂.symm

open Classical in
theorem squareGame_value_eq_crossSum (G : LabelCover A B LA LB)
    (c : (squareGame G).Assignment) :
    (squareGame G).value c =
      ∑ p : SquareEdge G, pairWeight G p * crossIndicator G c p.1.1 p.2.1 := by
  rw [WeightedGame.value, wexp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [crossIndicator]
  by_cases h : (squareGame G).Satisfies c p
  · have hp : ∃ z, (c.labelA p.1.1.1, z) ∈ G.constraint p.1.1 ∧
        (c.labelB p.2.1.1, z) ∈ G.constraint p.2.1 := by
      change ∃ z, (c.labelA p.1.1.1, z) ∈ G.constraint p.1.1 ∧
        (c.labelB p.2.1.1, z) ∈ G.constraint p.2.1 at h
      exact h
    rw [ite_eq_left h, ite_eq_left hp]
    rfl
  · have hp : ¬ ∃ z, (c.labelA p.1.1.1, z) ∈ G.constraint p.1.1 ∧
        (c.labelB p.2.1.1, z) ∈ G.constraint p.2.1 := by
      change ¬ ∃ z, (c.labelA p.1.1.1, z) ∈ G.constraint p.1.1 ∧
        (c.labelB p.2.1.1, z) ∈ G.constraint p.2.1 at h
      exact h
    rw [ite_eq_right h, ite_eq_right hp]
    rfl

open Classical in
/-- Reorient the symmetric same-right pair distribution so the candidate second edge is the
outer summation variable. -/
theorem sum_crossIndicator_swap (G : LabelCover A B LA LB)
    (c : (squareGame G).Assignment) :
    (∑ p : SquareEdge G, pairWeight G p * crossIndicator G c p.1.1 p.2.1) =
      ∑ p : SquareEdge G, pairWeight G p * crossIndicator G c p.2.1 p.1.1 := by
  exact Fintype.sum_equiv (swapSquareEdge G)
    (fun p => pairWeight G p * crossIndicator G c p.1.1 p.2.1)
    (fun p => pairWeight G p * crossIndicator G c p.2.1 p.1.1)
    (fun p => by
      simp only [pairWeight_swap]
      rfl)

open Classical in
/-- Expand the square value into conditional cross-agreement columns. -/
theorem squareGame_value_eq_columns (G : LabelCover A B LA LB)
    (c : (squareGame G).Assignment) :
    (squareGame G).value c =
      ∑ e₂ : ↑G.edges, (G.edges.card : ℝ)⁻¹ *
        ((incident G e₂.1.2).card : ℝ)⁻¹ * columnSum G c e₂.1.2 e₂.1 := by
  rw [squareGame_value_eq_crossSum, sum_crossIndicator_swap, Fintype.sum_sigma]
  change (∑ e₂ : ↑G.edges, ∑ e₁ : ↑(incident G e₂.1.2),
      (G.edges.card : ℝ)⁻¹ * ((incident G e₂.1.2).card : ℝ)⁻¹ *
        crossIndicator G c e₁.1 e₂.1) = _
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [columnSum, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (incident G e₂.1.2)
    (fun e₁ : A × B => crossIndicator G c e₁ e₂.1)

open Classical in
/-- The maximizing cross-agreement column at a right vertex counts exactly the incident source
edges satisfied by the decoded assignment. -/
theorem bestColumn_eq_decodedIncidentSum [Nonempty LB] (G : LabelCover A B LA LB)
    (hG : G.IsDTo1 2) (c : (squareGame G).Assignment) (b : B)
    (hb : (incident G b).Nonempty) :
    columnSum G c b (bestSecond G c b hb) =
      ∑ e ∈ incident G b, if G.satisfies (decodedAssignment G hG c) e then 1 else 0 := by
  rw [columnSum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [crossIndicator]
  have hiff := decoded_satisfies_iff_cross G hG c b hb e he
  by_cases hs : G.satisfies (decodedAssignment G hG c) e
  · rw [ite_eq_left hs, ite_eq_left (hiff.1 hs)]
  · rw [ite_eq_right hs, ite_eq_right]
    exact fun hc => hs (hiff.2 hc)

open Classical in
/-- Averaging the maximizing columns with the square distribution's degree normalization gives
the value of the decoded source assignment. -/
theorem bestColumnAverage_eq_decodedValue [Nonempty LB] (G : LabelCover A B LA LB)
    (hG : G.IsDTo1 2) (c : (squareGame G).Assignment) :
    (∑ e₂ : ↑G.edges, (G.edges.card : ℝ)⁻¹ * ((incident G e₂.1.2).card : ℝ)⁻¹ *
      columnSum G c e₂.1.2 (bestForEdge G c e₂)) =
        G.value (decodedAssignment G hG c) := by
  let I : A × B → ℝ := fun e =>
    if G.satisfies (decodedAssignment G hG c) e then 1 else 0
  rw [labelCover_value_eq_sum_inv, ← sum_pairWeight_snd G I, Fintype.sum_sigma]
  change (∑ e₂ : ↑G.edges, (G.edges.card : ℝ)⁻¹ * ((incident G e₂.1.2).card : ℝ)⁻¹ *
      columnSum G c e₂.1.2 (bestForEdge G c e₂)) =
    ∑ e₂ : ↑G.edges, ∑ e₁ : ↑(incident G e₂.1.2),
      (G.edges.card : ℝ)⁻¹ * ((incident G e₂.1.2).card : ℝ)⁻¹ * I e₁.1
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [bestForEdge, bestColumn_eq_decodedIncidentSum G hG c e₂.1.2
    (incident_nonempty G e₂), ← Finset.mul_sum]
  congr 1
  change (∑ e ∈ incident G e₂.1.2, I e) = ∑ e : ↑(incident G e₂.1.2), I e.1
  exact (Finset.sum_coe_sort (incident G e₂.1.2) I).symm

/-- **Soundness of the right-vertex square when the old right alphabet is inhabited.**  Conditional
column maximization decodes a source assignment whose value is at least the square value. -/
theorem squareGame_value_le_decoded [Nonempty LB] (G : LabelCover A B LA LB)
    (hG : G.IsDTo1 2) (c : (squareGame G).Assignment) :
    (squareGame G).value c ≤ G.value (decodedAssignment G hG c) := by
  rw [squareGame_value_eq_columns, ← bestColumnAverage_eq_decodedValue G hG c]
  refine Finset.sum_le_sum fun e₂ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · rw [bestForEdge]
    exact columnSum_le_bestSecond G c e₂.1.2 (incident_nonempty G e₂) e₂.1
      (Finset.mem_filter.2 ⟨e₂.2, rfl⟩)
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **Square soundness, without an alphabet-inhabitation assumption.**  Every square assignment
decodes to a source assignment of at least the same value.  A source edge and its 2-to-1 map
supply an old right label when constructing the decoder. -/
theorem exists_sourceAssignment_value_ge (G : LabelCover A B LA LB)
    (hG : G.IsDTo1 2) (c : (squareGame G).Assignment) :
    ∃ d : LabelCover.Assignment G, (squareGame G).value c ≤ G.value d := by
  classical
  let e : ↑G.edges := ⟨Classical.choose G.edges_nonempty,
    Classical.choose_spec G.edges_nonempty⟩
  let _ : Nonempty LB := ⟨edgeMap G hG e.1 e.2 (c.labelA e.1.1)⟩
  exact ⟨decodedAssignment G hG c, squareGame_value_le_decoded G hG c⟩

/-- A soundness upper bound for the source Label Cover instance transfers unchanged to its
right-vertex square. -/
theorem squareGame_soundness (G : LabelCover A B LA LB) (hG : G.IsDTo1 2) (ε : ℝ)
    (hNo : ∀ d : LabelCover.Assignment G, G.value d ≤ ε) :
    ∀ c : (squareGame G).Assignment, (squareGame G).value c ≤ ε := by
  intro c
  obtain ⟨d, hd⟩ := exists_sourceAssignment_value_ge G hG c
  exact hd.trans (hNo d)

/-! ## The complete Appendix conversion to a Unique Game -/

/-- Square a 2-to-1 Label Cover instance, split each resulting 2-to-2 constraint into its two
matchings, and add the Appendix's satisfiable mass.  The padding parameter is `2 * δ`, matching
the square's doubled completeness loss. -/
def paddedSquareGame (G : LabelCover A B LA LB) (hG : G.IsDTo1 2) (δ : ℝ) (hδ : 0 ≤ δ) :=
  WeightedGame.TwoToTwoSplit.paddedSplitGame (squareGame G) (squareGame_twoToTwoSplit G hG)
    (2 * δ) (mul_nonneg (by norm_num) hδ)

/-- Completeness of the composed square, split, and padding conversion. -/
theorem paddedSquareGame_completeness (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (c : LabelCover.Assignment G) (hc : 1 - δ ≤ G.value c) :
    ∃ c' : (paddedSquareGame G hG δ hδ).Assignment,
      1 / 2 ≤ (paddedSquareGame G hG δ hδ).value c' := by
  classical
  let e : ↑G.edges := ⟨Classical.choose G.edges_nonempty,
    Classical.choose_spec G.edges_nonempty⟩
  have hs : 1 - 2 * δ ≤ (squareGame G).value (squareAssignment G c) := by
    linarith [squareGame_value_ge G c]
  exact WeightedGame.TwoToTwoSplit.paddedSplitGame_completeness
    (squareGame G) (squareGame_twoToTwoSplit G hG) (2 * δ)
      (mul_nonneg (by norm_num) hδ) (squareAssignment G c) (c.labelA e.1.1) hs

/-- Soundness of the composed conversion.  The padding parameter forced by completeness is
`2 * δ`, so the Appendix's factor three gives the final bound `6 * δ`. -/
theorem paddedSquareGame_soundness (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hNo : ∀ d : LabelCover.Assignment G, G.value d ≤ δ) :
    ∀ c' : (paddedSquareGame G hG δ hδ).Assignment,
      (paddedSquareGame G hG δ hδ).value c' ≤ 6 * δ := by
  intro c'
  have hs : ∀ cs : (squareGame G).Assignment, (squareGame G).value cs ≤ 2 * δ := by
    intro cs
    exact (squareGame_soundness G hG δ hNo cs).trans (by linarith)
  have hp := WeightedGame.TwoToTwoSplit.paddedSplitGame_soundness
    (squareGame G) (squareGame_twoToTwoSplit G hG) (2 * δ)
      (mul_nonneg (by norm_num) hδ) hs c'
  change (paddedSquareGame G hG δ hδ).value c' ≤ 6 * δ
  calc
    _ ≤ 3 * (2 * δ) := hp
    _ = 6 * δ := by ring

/-- The output of the composed Appendix conversion is a Unique Game. -/
theorem paddedSquareGame_isUniqueGame (G : LabelCover A B LA LB) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) : (paddedSquareGame G hG δ hδ).IsUniqueGame := by
  exact WeightedGame.TwoToTwoSplit.paddedSplitGame_isUniqueGame
    (squareGame G) (squareGame_twoToTwoSplit G hG) (2 * δ)
      (mul_nonneg (by norm_num) hδ)

end UniqueGames.DKKMS.TwoToOneSquare
