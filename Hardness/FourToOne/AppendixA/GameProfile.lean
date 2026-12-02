import Hardness.FourToOne.AppendixA.RepeatedGame
import Games.Rao.Theorem4
import Games.Projection.Completeness
import Probability.FDist.Uniform

/-! The combinatorial profile of the parallel repetition in Theorem A.2. -/

namespace Hardness.FourToOne.TheoremA2Slice

open Probability Games

variable {X Y A B : Type*}

/-! ## Uniform questions on a finite edge set -/

/-- `q` is the uniform distribution on the finite edge set `E`.  Definitionally the same
predicate as `Hardness.FourToOne.IsUniformOn`. -/
def UniformQuestions [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (q : FDist (X × Y)) (E : Finset (X × Y)) : Prop :=
  ∀ xy, q.p xy = if xy ∈ E then (E.card : NNReal)⁻¹ else 0

theorem uniformQuestions_iff [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (q : FDist (X × Y)) (E : Finset (X × Y)) :
    UniformQuestions q E ↔ ∀ xy, q.p xy = if xy ∈ E then (E.card : NNReal)⁻¹ else 0 := Iff.rfl

/-! ## The edge set of a repeated game -/

/-- The mass the repeated question distribution puts on a question pair is the product of the
masses of its coordinates: the repetition is i.i.d., and the map from raw question vectors to
pairs of prover views is a bijection. -/
theorem parallelRepeat_q_apply [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (u : ℕ) (xs : Fin u → X) (ys : Fin u → Y) :
    (G.parallelRepeat u).q.p (xs, ys) = ∏ i, G.q.p (xs i, ys i) := by
  classical
  show ((FDist.iid G.q u).map fun q => (ProjectionGame.qx q, ProjectionGame.qy q)).p (xs, ys) = _
  rw [FDist.map_apply, FDist.probNNReal]
  have hiff : ∀ q : Fin u → X × Y,
      ((ProjectionGame.qx q, ProjectionGame.qy q) = (xs, ys)) ↔ q = fun i => (xs i, ys i) := by
    intro q
    constructor
    · intro h
      funext i
      exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
    · rintro rfl; rfl
  simp only [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (fun i => (xs i, ys i))
    (fun q : Fin u → X × Y => (FDist.iid G.q u).p q), ite_eq_left (Finset.mem_univ _),
    FDist.iid_apply_pointwise]

/-- **Uniform questions survive repetition.**  If the base game asks a uniformly random edge, so
does the `u`-fold repetition — uniformly on `repeatEdges E u`.  This is what lets
`Hardness.FourToOne.projectionGame_value_eq_val` be applied to a repeated game. -/
theorem uniformQuestions_parallelRepeat [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y]
    {G : ProjectionGame X Y A B} {E : Finset (X × Y)} (hq : UniformQuestions G.q E) (u : ℕ) :
    UniformQuestions (G.parallelRepeat u).q (repeatEdges E u) := by
  classical
  rintro ⟨xs, ys⟩
  rw [parallelRepeat_q_apply, card_repeatEdges]
  by_cases hmem : ∀ i, (xs i, ys i) ∈ E
  · rw [ite_eq_left (mem_repeatEdges.2 hmem)]
    have : ∀ i : Fin u, G.q.p (xs i, ys i) = (E.card : NNReal)⁻¹ := by
      intro i; rw [hq, ite_eq_left (hmem i)]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, inv_pow]
  · rw [ite_eq_right (fun hc => hmem (mem_repeatEdges.1 hc))]
    obtain ⟨i, hi⟩ := not_forall.1 hmem
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hq, ite_eq_right hi]

/-! ## Degrees and alphabets multiply -/

/-- `(d₀, d₁)`-biregularity of an edge set, in the shape
`Hardness.FourToOne.AppendixA.IsBiregularGame` uses. -/
def IsBiregularOn [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) (d₀ d₁ : ℕ) : Prop :=
  (∀ x : X, (E.filter fun e => e.1 = x).card = d₀) ∧
  (∀ y : Y, (E.filter fun e => e.2 = y).card = d₁)

/-- **Degrees multiply under repetition.** -/
theorem biregular_repeatEdges [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : Finset (X × Y)} {d₀ d₁ : ℕ} (h : IsBiregularOn E d₀ d₁) (u : ℕ) :
    IsBiregularOn (repeatEdges E u) (d₀ ^ u) (d₁ ^ u) := by
  classical
  constructor
  · intro xs
    have hbij : ((repeatEdges E u).filter fun p => p.1 = xs).card
        = (Fintype.piFinset fun i : Fin u => E.filter fun e => e.1 = xs i).card := by
      refine Finset.card_bij' (fun p _ => fun i => (p.1 i, p.2 i))
        (fun f _ => (xs, fun i => (f i).2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_filter.2 ⟨mem_repeatEdges.1 hp.1 i, by rw [hp.2]⟩
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        refine Finset.mem_filter.2 ⟨mem_repeatEdges.2 fun i => ?_, rfl⟩
        obtain ⟨hmem, hfst⟩ := Finset.mem_filter.1 (hf i)
        show (xs i, (f i).2) ∈ E
        rw [← hfst]
        exact hmem
      · intro p hp
        rw [Finset.mem_filter] at hp
        show (xs, p.2) = p
        exact Prod.ext hp.2.symm rfl
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        funext i
        obtain ⟨-, hfst⟩ := Finset.mem_filter.1 (hf i)
        exact Prod.ext hfst.symm rfl
    rw [hbij, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl fun i _ => h.1 (xs i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro ys
    have hbij : ((repeatEdges E u).filter fun p => p.2 = ys).card
        = (Fintype.piFinset fun i : Fin u => E.filter fun e => e.2 = ys i).card := by
      refine Finset.card_bij' (fun p _ => fun i => (p.1 i, p.2 i))
        (fun f _ => (fun i => (f i).1, ys)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_filter.2 ⟨mem_repeatEdges.1 hp.1 i, by rw [hp.2]⟩
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        refine Finset.mem_filter.2 ⟨mem_repeatEdges.2 fun i => ?_, rfl⟩
        obtain ⟨hmem, hsnd⟩ := Finset.mem_filter.1 (hf i)
        show ((f i).1, ys i) ∈ E
        rw [← hsnd]
        exact hmem
      · intro p hp
        rw [Finset.mem_filter] at hp
        show (p.1, ys) = p
        exact Prod.ext rfl hp.2.symm
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        funext i
        obtain ⟨-, hsnd⟩ := Finset.mem_filter.1 (hf i)
        exact Prod.ext rfl hsnd.symm
    rw [hbij, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl fun i _ => h.2 (ys i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- **Alphabets multiply under repetition.** -/
theorem card_repeatAlphabet (A : Type*) [Fintype A] (u : ℕ) :
    Fintype.card (Fin u → A) = Fintype.card A ^ u := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-! ## Values: completeness survives, soundness decays -/

/-- **Perfect completeness survives repetition.**  Playing an optimal single-game strategy
independently in every coordinate wins every coordinate. -/
theorem value_parallelRepeat_eq_one [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {G : ProjectionGame X Y A B} (h : G.value = 1) (u : ℕ) :
    (G.parallelRepeat u).value = 1 := by
  refine le_antisymm (ProjectionGame.value_le_one _) ?_
  have hpow := G.value_pow_le_parallelRepeat_value u
  rwa [h, one_pow] at hpow

/-! ## The slice -/

/-- **The parallel-repetition slice of Theorem A.2.**

For an arbitrary base projection game asking a uniformly random edge of a `(d₀, d₁)`-biregular
edge set, the `u`-fold repetition again asks a uniformly random edge, of a `(d₀^u, d₁^u)`-biregular
edge set, over alphabets of sizes `|A|^u` and `|B|^u`; perfect completeness survives, and a
constant soundness gap decays exponentially by Rao's theorem.

Instantiated at the base profile `(d₀, d₁, |A|, |B|) = (3, 5, 7, 2)` this is exactly the
degree/alphabet/value profile Theorem A.2 asserts at level `u`; what it does *not* supply is the
base game's gap (`gapMax3Sat5_npHard`, external) or the polynomial-time map
(`exists_repeatedGameEncoder_mem_FP`). -/
theorem theoremA2_profile :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
        [Nonempty A] [Nonempty B],
        ∀ (G : ProjectionGame X Y A B) (E : Finset (X × Y)) (d₀ d₁ u : ℕ) {ε : ℝ},
          E.Nonempty → UniformQuestions G.q E → IsBiregularOn E d₀ d₁ → 0 < ε →
            (repeatEdges E u).Nonempty ∧
            UniformQuestions (G.parallelRepeat u).q (repeatEdges E u) ∧
            IsBiregularOn (repeatEdges E u) (d₀ ^ u) (d₁ ^ u) ∧
            Fintype.card (Fin u → A) = Fintype.card A ^ u ∧
            Fintype.card (Fin u → B) = Fintype.card B ^ u ∧
            (G.value = 1 → (G.parallelRepeat u).value = 1) ∧
            (G.value ≤ 1 - ε →
              (G.parallelRepeat u).value ≤ (1 - ε / 2) ^ ⌊α * ε * (u : ℝ)⌋₊) := by
  obtain ⟨α, hα, hrao⟩ := Games.Rao.raoTheorem4_projection_floorExponent
  refine ⟨α, hα, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G E d₀ d₁ u ε hE hq hbi hε
  exact ⟨repeatEdges_nonempty hE u, uniformQuestions_parallelRepeat hq u,
    biregular_repeatEdges hbi u, card_repeatAlphabet A u, card_repeatAlphabet B u,
    fun h => value_parallelRepeat_eq_one h u, fun h => hrao G u hε h⟩

/-- The shape of the base game: a `(3,5)`-biregular projection label cover with alphabets of
sizes `7` and `2`.  Structurally the `u = 1` case of
`Hardness.FourToOne.AppendixA.IsTheoremA2Instance`, restated here because
`HypergraphCore` imports this file. -/
def IsBaseGameShape (G : UniqueGames.DKKMS.BundledGame) : Prop :=
  G.sA = 7 ∧ G.sB = 2 ∧
    (∀ e ∈ G.game.edges,
      ∃ f : Fin G.sA → Fin G.sB, ∀ a b, (a, b) ∈ G.game.constraint e ↔ f a = b) ∧
    IsBiregularOn G.game.edges 3 5

/-! ### Biregularity under relabelling

Two transports of `IsBiregularOn`, needed to move the repeated edge set — which lives on
`(Fin u → Fin nA) × (Fin u → Fin nB)` — onto the `Fin (nA ^ u) × Fin (nB ^ u)` that
`UniqueGames.DKKMS.BundledGame` requires. -/

/-- The complete bipartite edge set is biregular, with each side's degree the *other* side's
size. -/
theorem isBiregularOn_univ (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    IsBiregularOn (Finset.univ : Finset (X × Y)) (Fintype.card Y) (Fintype.card X) := by
  classical
  constructor
  · intro x
    have hb : ((Finset.univ : Finset (X × Y)).filter fun e => e.1 = x).card
        = (Finset.univ : Finset Y).card := by
      refine Finset.card_bij' (fun e _ => e.2) (fun y _ => (x, y)) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ _
      · intro y _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · intro e he; exact Prod.ext (Finset.mem_filter.1 he).2.symm rfl
      · intro y _; rfl
    rw [hb, Finset.card_univ]
  · intro y
    have hb : ((Finset.univ : Finset (X × Y)).filter fun e => e.2 = y).card
        = (Finset.univ : Finset X).card := by
      refine Finset.card_bij' (fun e _ => e.1) (fun x _ => (x, y)) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · intro e he; exact Prod.ext rfl (Finset.mem_filter.1 he).2.symm
      · intro x _; rfl
    rw [hb, Finset.card_univ]

/-- Swapping the two sides swaps the two degrees. -/
theorem isBiregularOn_image_swap {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {E : Finset (X × Y)} {d₀ d₁ : ℕ} (h : IsBiregularOn E d₀ d₁) :
    IsBiregularOn (E.image Prod.swap) d₁ d₀ := by
  classical
  constructor
  · intro y
    have hb : ((E.image Prod.swap).filter fun e => e.1 = y).card
        = (E.filter fun e => e.2 = y).card := by
      refine Finset.card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨Games.LabelCover.mem_image_swap.1 hm, hf⟩
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2
          ⟨Games.LabelCover.mem_image_swap.2 (by rwa [Prod.swap_swap]), hf⟩
      · intro e _; exact Prod.swap_swap e
      · intro e _; exact Prod.swap_swap e
    rw [hb, h.2]
  · intro x
    have hb : ((E.image Prod.swap).filter fun e => e.2 = x).card
        = (E.filter fun e => e.1 = x).card := by
      refine Finset.card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨Games.LabelCover.mem_image_swap.1 hm, hf⟩
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2
          ⟨Games.LabelCover.mem_image_swap.2 (by rwa [Prod.swap_swap]), hf⟩
      · intro e _; exact Prod.swap_swap e
      · intro e _; exact Prod.swap_swap e
    rw [hb, h.1]

/-- Relabelling the two vertex sides along equivalences leaves both degrees alone. -/
theorem isBiregularOn_image_equivProd {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X']
    [Fintype Y'] [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    (eX : X ≃ X') (eY : Y ≃ Y') {E : Finset (X × Y)} {d₀ d₁ : ℕ}
    (h : IsBiregularOn E d₀ d₁) :
    IsBiregularOn (E.image fun e => (eX e.1, eY e.2)) d₀ d₁ := by
  classical
  constructor
  · intro x'
    have hb : ((E.image fun e => (eX e.1, eY e.2)).filter fun e => e.1 = x').card
        = (E.filter fun e => e.1 = eX.symm x').card := by
      refine Finset.card_bij' (fun e _ => (eX.symm e.1, eY.symm e.2))
        (fun e _ => (eX e.1, eY e.2)) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2
          ⟨Games.LabelCover.mem_image_equivProd eX eY |>.1 hm, by rw [hf]⟩
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        refine Finset.mem_filter.2 ⟨Games.LabelCover.mem_image_equivProd eX eY |>.2 (by simpa using hm),
          ?_⟩
        show eX e.1 = x'
        rw [hf, Equiv.apply_symm_apply]
      · intro e _
        exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
      · intro e _
        exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    rw [hb, h.1]
  · intro y'
    have hb : ((E.image fun e => (eX e.1, eY e.2)).filter fun e => e.2 = y').card
        = (E.filter fun e => e.2 = eY.symm y').card := by
      refine Finset.card_bij' (fun e _ => (eX.symm e.1, eY.symm e.2))
        (fun e _ => (eX e.1, eY e.2)) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2
          ⟨Games.LabelCover.mem_image_equivProd eX eY |>.1 hm, by rw [hf]⟩
      · intro e he
        obtain ⟨hm, hf⟩ := Finset.mem_filter.1 he
        refine Finset.mem_filter.2 ⟨Games.LabelCover.mem_image_equivProd eX eY |>.2 (by simpa using hm),
          ?_⟩
        show eY e.2 = y'
        rw [hf, Equiv.apply_symm_apply]
      · intro e _
        exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
      · intro e _
        exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    rw [hb, h.2]

/-! ### The repeated game, as a `BundledGame`

The `u`-fold repetition is purely combinatorial at the label-cover level — no `ProjectionGame` is
needed to write it down.  Edges are tuples that are edges in every coordinate; a label pair
satisfies a tuple edge when it satisfies the base constraint in every coordinate. -/

/-- **The profile of the repeated game**: alphabets `7^u` and `2^u`
and a `(3^u, 5^u)`-biregular edge set.  This is pure mathematics; it is *not* what the machine
obligation below has to supply. -/
theorem repeatBundled_profile {G : UniqueGames.DKKMS.BundledGame} (h : IsBaseGameShape G) (u : ℕ) :
    (repeatBundled G u).sA = 7 ^ u ∧ (repeatBundled G u).sB = 2 ^ u ∧
      IsBiregularOn (repeatBundled G u).game.edges (3 ^ u) (5 ^ u) := by
  refine ⟨by rw [repeatBundled_sA, h.1], by rw [repeatBundled_sB, h.2.1], ?_⟩
  rw [repeatBundled_edges]
  exact isBiregularOn_image_equivProd _ _ (biregular_repeatEdges h.2.2.2 u)

end Hardness.FourToOne.TheoremA2Slice
