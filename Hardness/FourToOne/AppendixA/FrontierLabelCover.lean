import Hardness.FourToOne.AppendixA.GameProfile
import Hardness.FourToOne.AppendixA.RepeatedWire
import Hardness.Feige.BaseGame.Encoder
import Hardness.Feige.Dinur.FrontierCorrect

namespace Hardness.FourToOne.AppendixA

open Games
open scoped BigOperators

noncomputable section

/-! ## Theorem A.2 — hardness of biregular projection label cover

We state Theorem A.2 against the instance type `UniqueGames.DKKMS.BundledGame` together with its
concrete bit encoding `UniqueGames.DKKMS.bundledGameEncoding`, rather than introducing a second
encoding: the constraints of a `LabelCover` are `Finset (L₀ × L₁)`, and being the graph of a
projection is a predicate on them (`IsProjectionGame`). -/

/-- A `LabelCover` constraint is a *projection constraint* when it is the graph of a map
`L₀ → L₁` (Definition A.1(4)). -/
def IsProjectionConstraint {LA LB : Type*} [Fintype LA] [Fintype LB] [DecidableEq LA]
    [DecidableEq LB] (π : Finset (LA × LB)) : Prop :=
  ∃ f : LA → LB, ∀ a b, (a, b) ∈ π ↔ f a = b

/-- A `LabelCover` instance all of whose constraints are projections. -/
def IsProjectionGame {A B LA LB : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB] (G : LabelCover A B LA LB) :
    Prop :=
  ∀ e ∈ G.edges, IsProjectionConstraint (G.constraint e)

/-- A `LabelCover` instance is `(d₀, d₁)`-biregular (Definition A.1(2)). -/
def IsBiregularGame {A B LA LB : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB] (G : LabelCover A B LA LB)
    (d₀ d₁ : ℕ) : Prop :=
  (∀ a : A, (G.edges.filter fun e => e.1 = a).card = d₀) ∧
  (∀ b : B, (G.edges.filter fun e => e.2 = b).card = d₁)

/-- The shape of instance Theorem A.2 produces: a `(3^u, 5^u)`-biregular projection label cover
with `|L₀| = 7^u` and `|L₁| = 2^u`. -/
def IsTheoremA2Instance (G : UniqueGames.DKKMS.BundledGame) (u : ℕ) : Prop :=
  G.sA = 7 ^ u ∧ G.sB = 2 ^ u ∧ IsProjectionGame G.game ∧ IsBiregularGame G.game (3 ^ u) (5 ^ u)

/-- **The repeated game is a projection game**, in Definition A.1(4)'s direction (`Σ_L → Σ_R`).

The repeated constraint is the graph of the coordinatewise product of the base maps, transported
along `finFunctionFinEquiv`; `Games.LabelCover.isProjection_congr` does the transport. -/
theorem isProjectionGame_repeatBundled {G : UniqueGames.DKKMS.BundledGame}
    (h : TheoremA2Slice.IsBaseGameShape G) (u : ℕ) :
    IsProjectionGame (TheoremA2Slice.repeatBundled G u).game := by
  classical
  obtain ⟨-, -, hproj, -⟩ := h
  choose F hF using hproj
  intro e he
  rw [TheoremA2Slice.repeatBundled_edges] at he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  have hmem : ∀ i, (p.1 i, p.2 i) ∈ G.game.edges := TheoremA2Slice.mem_repeatEdges.1 hp
  refine ⟨fun x => finFunctionFinEquiv
      (fun i => F (p.1 i, p.2 i) (hmem i) (finFunctionFinEquiv.symm x i)), fun a b => ?_⟩
  have hgraph : ∀ (q : Fin u → Fin G.sA) (r : Fin u → Fin G.sB),
      (q, r) ∈ (TheoremA2Slice.repeatLabelCover G u).constraint p
        ↔ (fun i => F (p.1 i, p.2 i) (hmem i) (q i)) = r := by
    intro q r
    rw [TheoremA2Slice.mem_repeatLabelCover_constraint]
    constructor
    · intro hq; funext i; exact (hF _ (hmem i) (q i) (r i)).1 (hq i)
    · intro hq i; exact (hF _ (hmem i) (q i) (r i)).2 (congrFun hq i)
  exact (LabelCover.isProjection_congr finFunctionFinEquiv finFunctionFinEquiv
    finFunctionFinEquiv finFunctionFinEquiv (hgraph) a b)

/-- **The repeated game has Theorem A.2's profile at level `u`** — alphabets `7^u`, `2^u`,
`(3^u, 5^u)`-biregular, projection constraints. -/
theorem isTheoremA2Instance_repeatBundled {G : UniqueGames.DKKMS.BundledGame}
    (h : TheoremA2Slice.IsBaseGameShape G) (u : ℕ) :
    IsTheoremA2Instance (TheoremA2Slice.repeatBundled G u) u :=
  ⟨(TheoremA2Slice.repeatBundled_profile h u).1,
    (TheoremA2Slice.repeatBundled_profile h u).2.1,
    isProjectionGame_repeatBundled h u,
    (TheoremA2Slice.repeatBundled_profile h u).2.2⟩

/-- **Perfect completeness survives repetition.**  A base assignment of value `1` satisfies every
base edge, so its coordinatewise product satisfies every repeated edge.  No parallel-repetition
theorem is needed for this direction. -/
theorem yes_repeatBundled {G : UniqueGames.DKKMS.BundledGame} (hy : UniqueGames.DKKMS.BundledGame.Yes G 1) (u : ℕ) :
    UniqueGames.DKKMS.BundledGame.Yes (TheoremA2Slice.repeatBundled G u) 1 := by
  obtain ⟨c, hc⟩ := hy
  have hcard0 : 0 < G.game.edges.card := Finset.card_pos.2 G.game.edges_nonempty
  have hcardR : (0 : ℝ) < (G.game.edges.card : ℝ) := by exact_mod_cast hcard0
  -- every base edge is satisfied
  have hge : (1 : ℝ) ≤ (G.game.numSatisfied c : ℝ) / (G.game.edges.card : ℝ) := hc
  have hgeR : (G.game.edges.card : ℝ) ≤ (G.game.numSatisfied c : ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    have : (G.game.numSatisfied c : ℝ) / (G.game.edges.card : ℝ) < 1 := (div_lt_one hcardR).2 hcon
    linarith
  have hgeN : G.game.edges.card ≤ G.game.numSatisfied c := by exact_mod_cast hgeR
  have hleN : G.game.numSatisfied c ≤ G.game.edges.card := Finset.card_filter_le _ _
  have hval : G.game.numSatisfied c = G.game.edges.card := le_antisymm hleN hgeN
  have hfilter : G.game.edges.filter (fun e => G.game.satisfies c e) = G.game.edges :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hval.symm)
  have hall : ∀ e ∈ G.game.edges, G.game.satisfies c e := Finset.filter_eq_self.1 hfilter
  -- the coordinatewise product assignment
  set c' : LabelCover.Assignment (TheoremA2Slice.repeatLabelCover G u) :=
    ⟨fun a i => c.labelA (a i), fun b i => c.labelB (b i)⟩ with hc'
  have hsat : ∀ e ∈ (TheoremA2Slice.repeatLabelCover G u).edges,
      (TheoremA2Slice.repeatLabelCover G u).satisfies c' e := by
    intro e he
    have hmem : ∀ i, (e.1 i, e.2 i) ∈ G.game.edges := TheoremA2Slice.mem_repeatEdges.1 he
    show (c'.labelA e.1, c'.labelB e.2) ∈ (TheoremA2Slice.repeatLabelCover G u).constraint e
    rw [TheoremA2Slice.mem_repeatLabelCover_constraint]
    intro i
    exact hall _ (hmem i)
  have hfilR : (TheoremA2Slice.repeatLabelCover G u).edges.filter
      (fun e => (TheoremA2Slice.repeatLabelCover G u).satisfies c' e)
      = (TheoremA2Slice.repeatLabelCover G u).edges := Finset.filter_true_of_mem hsat
  have hvalue : (TheoremA2Slice.repeatLabelCover G u).value c' = 1 := by
    have hne : ((TheoremA2Slice.repeatLabelCover G u).edges.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2
        (Finset.card_pos.2 (TheoremA2Slice.repeatLabelCover G u).edges_nonempty).ne'
    show ((TheoremA2Slice.repeatLabelCover G u).numSatisfied c' : ℝ)
        / ((TheoremA2Slice.repeatLabelCover G u).edges.card : ℝ) = 1
    rw [show (TheoremA2Slice.repeatLabelCover G u).numSatisfied c'
        = (TheoremA2Slice.repeatLabelCover G u).edges.card from congrArg Finset.card hfilR]
    exact div_self hne
  refine ⟨LabelCover.Assignment.congr finFunctionFinEquiv finFunctionFinEquiv
    finFunctionFinEquiv finFunctionFinEquiv c', ?_⟩
  show (1 : ℝ) ≤ LabelCover.value
    ((TheoremA2Slice.repeatLabelCover G u).congr finFunctionFinEquiv finFunctionFinEquiv
      finFunctionFinEquiv finFunctionFinEquiv) _
  rw [LabelCover.value_congr, hvalue]

/-! **Rao's bound, transported to `repeatBundled`.**

`TheoremA2Slice.theoremA2_profile` states Rao's bound for `ProjectionGame.value` with uniform
questions, while `repeatBundled` is built at the `LabelCover` level. The transport swaps the base
edge coordinates, builds the projection map from the per-edge maps of `IsBaseGameShape`, and
transposes the bundled game so the projection constraint has the right orientation. For the
repeated game, the supported-edge assignment identity proves that projection acceptance is
equivalent, coordinate by coordinate, to satisfaction in the transposed repeated label cover;
`repeatEdges_swap` then identifies their finite supports. This gives equality of the average
values, after which the `Fin`-indexed assignment equivalence transports it back to
`repeatBundled`.

The first conjunct (the repeated value is still at most the base value, for every `u ≥ 1`) is
not Rao's theorem but the trivial direction (play the first coordinate and answer the rest
arbitrarily); it is stated here because the exponent arithmetic needs it for the finitely many
`u` below `2/(α·ε)`, where Rao's exponent `⌊α·ε·u⌋` is still `0` and his bound is vacuous.

The arithmetic half is `exists_gamma_of_rao` below; `exists_gamma_no_repeatBundled` puts the
two together. -/
open Games
open Hardness.FourToOne.TheoremA2Slice Probability

namespace RepeatBundledBridge

/-- The uniform distribution on a nonempty finite set `E`. -/
noncomputable def uniformOnFinset {X : Type*} [Fintype X] [DecidableEq X]
    (E : Finset X) (hE : E.Nonempty) : FDist X :=
  ⟨fun x => if x ∈ E then (E.card : NNReal)⁻¹ else 0, by
    have hc : (E.card : NNReal) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr hE)
    calc
      (∑ x, if x ∈ E then (E.card : NNReal)⁻¹ else 0)
          = ∑ x ∈ E, (E.card : NNReal)⁻¹ := by
            rw [← Finset.sum_filter]
            simp
      _ = (E.card : NNReal) * (E.card : NNReal)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hc⟩

theorem repeatEdges_swap {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (E : Finset (X × Y)) (u : ℕ) :
    repeatEdges (E.image Prod.swap) u = (repeatEdges E u).image (fun p => (p.2, p.1)) := by
  classical
  apply Finset.ext
  intro p
  simp only [repeatEdges, Finset.mem_filter, Finset.mem_univ, Finset.mem_image]
  constructor
  · intro hp
    refine ⟨(p.2, p.1), ⟨trivial, ?_⟩, rfl⟩
    intro i
    rcases hp.2 i with ⟨a, ha, hswap⟩
    have hpair : a = (p.2 i, p.1 i) :=
      Prod.swap_injective (by simpa using hswap)
    simpa [hpair] using ha
  · rintro ⟨q, ⟨_, hq⟩, hqp⟩
    rw [← hqp]
    constructor
    · trivial
    · intro i
      exact ⟨(q.1 i, q.2 i), hq i, rfl⟩

/-- A base-shape game as a `Games.ProjectionGame` with its two sides transposed: questions are
uniform on the swapped edge set, and on each edge the projection is the map supplied by
`IsBaseGameShape` (off the edges it is the constant `0`). -/
noncomputable def baseProjection (G : UniqueGames.DKKMS.BundledGame)
    (h : TheoremA2Slice.IsBaseGameShape G) :
    ProjectionGame (Fin G.nB) (Fin G.nA) (Fin G.sB) (Fin G.sA) := by
  classical
  let E := G.game.edges.image Prod.swap
  have hE := G.game.edges_nonempty.image Prod.swap
  have hsB : 0 < G.sB := by rw [h.2.1]; norm_num
  have hsA : 0 < G.sA := by rw [h.1]; norm_num
  have hA : Nonempty (Fin G.sB) := ⟨⟨0, hsB⟩⟩
  have hB : Nonempty (Fin G.sA) := ⟨⟨0, hsA⟩⟩
  letI := hA
  letI := hB
  refine ⟨uniformOnFinset E hE, fun b a lb => ?_⟩
  by_cases he : (a, b) ∈ G.game.edges
  · exact Classical.choose (h.2.2.1 (a, b) he) lb
  · exact ⟨0, hsB⟩

theorem baseProjection_proj (G : UniqueGames.DKKMS.BundledGame)
    (h : TheoremA2Slice.IsBaseGameShape G) {a : Fin G.nA} {b : Fin G.nB}
    (he : (a, b) ∈ G.game.edges) (la : Fin G.sA) :
    (baseProjection G h).proj b a la = Classical.choose (h.2.2.1 (a, b) he) la := by
  simp [baseProjection, he]

theorem base_q_uniform (G : UniqueGames.DKKMS.BundledGame)
    (h : TheoremA2Slice.IsBaseGameShape G) :
    UniformQuestions (baseProjection G h).q (G.game.edges.image Prod.swap) := by
  intro p
  rfl

theorem base_value_identity (G : UniqueGames.DKKMS.BundledGame)
    (h : TheoremA2Slice.IsBaseGameShape G)
    (c : (toLabelCoverInstance (baseProjection G h)
      (G.game.edges.image Prod.swap) (G.game.edges_nonempty.image Prod.swap)).Assignment) :
    (toLabelCoverInstance (baseProjection G h)
      (G.game.edges.image Prod.swap) (G.game.edges_nonempty.image Prod.swap)).value c =
        G.game.transpose.value ⟨c.labelA, c.labelB⟩ := by
  classical
  let E := G.game.edges.image Prod.swap
  let PG := baseProjection G h
  let hE : E.Nonempty := G.game.edges_nonempty.image Prod.swap
  let P := toLabelCoverInstance PG E hE
  let LT := G.game.transpose
  let cT : LT.Assignment := ⟨c.labelA, c.labelB⟩
  have hfilter : E.filter (fun e => P.satisfies c e) =
      E.filter (fun e => LT.satisfies cT e) := by
    apply Finset.filter_congr
    intro e he
    have hb : (e.2, e.1) ∈ G.game.edges := LabelCover.mem_image_swap.1 he
    have hf := Classical.choose_spec (h.2.2.1 (e.2, e.1) hb)
      (c.labelB e.2) (c.labelA e.1)
    have hproj := baseProjection_proj G h hb (c.labelB e.2)
    have htrans := LabelCover.mem_constraint_transpose G.game e.swap
      (c.labelB e.2) (c.labelA e.1)
    have htrans' : (c.labelA e.1, c.labelB e.2) ∈ LT.constraint e ↔
        (c.labelB e.2, c.labelA e.1) ∈ G.game.constraint (e.2, e.1) := by
      simpa [Prod.swap, LT] using htrans
    have hwin : c.labelA e.1 = PG.proj e.1 e.2 (c.labelB e.2) ↔
        (c.labelB e.2, c.labelA e.1) ∈ G.game.constraint (e.2, e.1) := by
      rw [show PG.proj e.1 e.2 (c.labelB e.2) =
        Classical.choose (h.2.2.1 (e.2, e.1) hb) (c.labelB e.2) from
          hproj]
      simpa [eq_comm] using hf.symm
    calc
      P.satisfies c e ↔ c.labelA e.1 = PG.proj e.1 e.2 (c.labelB e.2) := by
        simp [P, LabelCover.satisfies, toLabelCoverInstance]
      _ ↔ LT.satisfies cT e := hwin.trans htrans'.symm
  have hnum : P.numSatisfied c = LT.numSatisfied cT := by
    unfold LabelCover.numSatisfied
    exact congrArg Finset.card hfilter
  have hcard : P.edges.card = LT.edges.card := by
    change E.card = E.card
    rfl
  change P.value c = LT.value cT
  unfold LabelCover.value
  rw [hnum, hcard]

theorem repeated_satisfies_iff (G : UniqueGames.DKKMS.BundledGame) (h : TheoremA2Slice.IsBaseGameShape G)
    (u : ℕ) (c : (repeatLabelCover G u).transpose.Assignment)
    (e : (Fin u → Fin G.nB) × (Fin u → Fin G.nA))
    (he : e ∈ repeatEdges (G.game.edges.image Prod.swap) u) :
    (∀ i, c.labelA e.1 i =
      (((baseProjection G h).parallelRepeat u).proj e.1 e.2 (c.labelB e.2)) i) ↔
      (repeatLabelCover G u).transpose.satisfies c e := by
  classical
  have he' : ∀ i, (e.1 i, e.2 i) ∈ G.game.edges.image Prod.swap := by
    simp only [repeatEdges, Finset.mem_filter, Finset.mem_univ] at he
    exact he.2
  have hbase : ∀ i, (e.2 i, e.1 i) ∈ G.game.edges := by
    intro i
    exact LabelCover.mem_image_swap.1 (he' i)
  have hproj : ∀ i, (((baseProjection G h).parallelRepeat u).proj e.1 e.2
      (c.labelB e.2)) i = Classical.choose (h.2.2.1 (e.2 i, e.1 i) (hbase i))
        (c.labelB e.2 i) := by
    intro i
    simp [Games.ProjectionGame.parallelRepeat_proj_apply,
      baseProjection_proj, hbase i]
  have hrel : ∀ i,
      (c.labelB e.2 i, c.labelA e.1 i) ∈ G.game.constraint (e.2 i, e.1 i) ↔
      Classical.choose (h.2.2.1 (e.2 i, e.1 i) (hbase i)) (c.labelB e.2 i) =
        c.labelA e.1 i := by
    intro i
    exact Classical.choose_spec (h.2.2.1 (e.2 i, e.1 i) (hbase i))
      (c.labelB e.2 i) (c.labelA e.1 i)
  have hSat : (repeatLabelCover G u).transpose.satisfies c e ↔
      ∀ i, (c.labelB e.2 i, c.labelA e.1 i) ∈ G.game.constraint (e.2 i, e.1 i) := by
    change (c.labelA e.1, c.labelB e.2) ∈
      (repeatLabelCover G u).transpose.constraint e ↔ _
    have htrans := LabelCover.mem_constraint_transpose (repeatLabelCover G u) e.swap
      (c.labelB e.2) (c.labelA e.1)
    have htrans' : (c.labelA e.1, c.labelB e.2) ∈
        (repeatLabelCover G u).transpose.constraint e ↔
        (c.labelB e.2, c.labelA e.1) ∈ (repeatLabelCover G u).constraint e.swap := by
      simpa only [Prod.swap_swap] using htrans
    rw [htrans']
    simpa only [TheoremA2Slice.mem_repeatLabelCover_constraint, Prod.swap]
  rw [hSat]
  constructor
  · intro hw i
    exact (hrel i).2 ((hw i).trans (hproj i)).symm
  · intro hw i
    exact ((hrel i).1 (hw i)).symm.trans (hproj i).symm

theorem repeated_value_identity (G : UniqueGames.DKKMS.BundledGame)
    (h : TheoremA2Slice.IsBaseGameShape G) (u : ℕ)
    (c : (repeatLabelCover G u).transpose.Assignment) :
    ((baseProjection G h).parallelRepeat u).winProb (c.labelA, c.labelB) =
      (repeatLabelCover G u).transpose.value c := by
  classical
  let E := repeatEdges (G.game.edges.image Prod.swap) u
  let hE := repeatEdges_nonempty (G.game.edges_nonempty.image Prod.swap) u
  let PG := baseProjection G h
  let PR := PG.parallelRepeat u
  let P := toLabelCoverInstance PR E hE
  let LT := (repeatLabelCover G u).transpose
  let cp : P.Assignment := ⟨c.labelA, c.labelB⟩
  have hq : UniformQuestions PR.q E := by
    dsimp [PR, E, PG]
    exact uniformQuestions_parallelRepeat (base_q_uniform G h) u
  have hfilter : E.filter (fun e => P.satisfies cp e) =
      E.filter (fun e => LT.satisfies c e) := by
    apply Finset.filter_congr
    intro e he
    calc
      P.satisfies cp e ↔ (∀ i, c.labelA e.1 i = (PR.proj e.1 e.2 (c.labelB e.2)) i) := by
        simp [P, cp, LabelCover.satisfies, toLabelCoverInstance, funext_iff]
      _ ↔ LT.satisfies c e := repeated_satisfies_iff G h u c e he
  have hEdges : E = LT.edges := by
    dsimp [E, LT]
    exact repeatEdges_swap G.game.edges u
  have hnum : P.numSatisfied cp = LT.numSatisfied c := by
    unfold LabelCover.numSatisfied
    change (E.filter fun e => P.satisfies cp e).card =
      (LT.edges.filter fun e => LT.satisfies c e).card
    rw [← hEdges]
    exact congrArg Finset.card hfilter
  have hcard : P.edges.card = LT.edges.card := by
    change E.card = LT.edges.card
    exact congrArg Finset.card hEdges
  calc
    PR.winProb (c.labelA, c.labelB) = P.value cp :=
      winProb_eq_value_toLabelCoverInstance PR E hE hq cp
    _ = LT.value c := by
      unfold LabelCover.value
      rw [hnum, hcard]

theorem roundtrip (G : UniqueGames.DKKMS.BundledGame) (u : ℕ)
    (c : (repeatBundled G u).game.Assignment) :
    LabelCover.Assignment.congr
      (finFunctionFinEquiv (m := G.nA) (n := u))
      (finFunctionFinEquiv (m := G.nB) (n := u))
      (finFunctionFinEquiv (m := G.sA) (n := u))
      (finFunctionFinEquiv (m := G.sB) (n := u))
      (LabelCover.Assignment.ofCongr
      (finFunctionFinEquiv (m := G.nA) (n := u))
      (finFunctionFinEquiv (m := G.nB) (n := u))
      (finFunctionFinEquiv (m := G.sA) (n := u))
      (finFunctionFinEquiv (m := G.sB) (n := u)) c) = c := by
  change LabelCover.Assignment
    ((repeatLabelCover G u).congr finFunctionFinEquiv finFunctionFinEquiv
      finFunctionFinEquiv finFunctionFinEquiv) at c
  obtain ⟨la, lb⟩ := c
  simp [LabelCover.Assignment.congr, LabelCover.Assignment.ofCongr,
    Equiv.apply_symm_apply]

theorem repeated_bundled_value_identity (G : UniqueGames.DKKMS.BundledGame)
    (h : TheoremA2Slice.IsBaseGameShape G) (u : ℕ)
    (c : (repeatBundled G u).game.Assignment) :
    ((baseProjection G h).parallelRepeat u).winProb
        ((LabelCover.Assignment.transpose
          (LabelCover.Assignment.ofCongr
            (finFunctionFinEquiv (m := G.nA) (n := u))
            (finFunctionFinEquiv (m := G.nB) (n := u))
            (finFunctionFinEquiv (m := G.sA) (n := u))
            (finFunctionFinEquiv (m := G.sB) (n := u)) c)).labelA,
         (LabelCover.Assignment.transpose
          (LabelCover.Assignment.ofCongr
            (finFunctionFinEquiv (m := G.nA) (n := u))
            (finFunctionFinEquiv (m := G.nB) (n := u))
            (finFunctionFinEquiv (m := G.sA) (n := u))
            (finFunctionFinEquiv (m := G.sB) (n := u)) c)).labelB) =
      (repeatBundled G u).game.value c := by
  classical
  let eA := finFunctionFinEquiv (m := G.nA) (n := u)
  let eB := finFunctionFinEquiv (m := G.nB) (n := u)
  let eLA := finFunctionFinEquiv (m := G.sA) (n := u)
  let eLB := finFunctionFinEquiv (m := G.sB) (n := u)
  let c0 := LabelCover.Assignment.ofCongr eA eB eLA eLB c
  let ct := LabelCover.Assignment.transpose c0
  have hcongr : LabelCover.Assignment.congr eA eB eLA eLB c0 = c := by
    exact roundtrip G u c
  have hvalue := LabelCover.value_congr (repeatLabelCover G u) eA eB eLA eLB c0
  rw [hcongr] at hvalue
  calc
    ((baseProjection G h).parallelRepeat u).winProb (ct.labelA, ct.labelB) =
        (repeatLabelCover G u).transpose.value ct := repeated_value_identity G h u ct
    _ = (repeatLabelCover G u).value c0 :=
      LabelCover.value_transpose (repeatLabelCover G u) c0
    _ = (repeatBundled G u).game.value c := hvalue.symm


end RepeatBundledBridge

open TheoremA2Slice
open RepeatBundledBridge

/-- **Rao's bound for `repeatBundled`.**  There is an absolute `α > 0` such that for every
base-shape game of value at most `1 - ε` (`0 < ε < 1`) and every `u ≥ 1`, the `u`-fold
repetition has value at most `1 - ε` and at most `(1 - ε/2)^⌊α·ε·u⌋`. -/
theorem exists_alpha_no_repeatBundled :
    ∃ α : ℝ, 0 < α ∧
      ∀ G : UniqueGames.DKKMS.BundledGame, TheoremA2Slice.IsBaseGameShape G →
        ∀ ε : ℝ, 0 < ε → ε < 1 → UniqueGames.DKKMS.BundledGame.No G (1 - ε) →
          ∀ u : ℕ, 0 < u →
            UniqueGames.DKKMS.BundledGame.No (TheoremA2Slice.repeatBundled G u) (1 - ε) ∧
            UniqueGames.DKKMS.BundledGame.No (TheoremA2Slice.repeatBundled G u)
              ((1 - ε / 2) ^ ⌊α * ε * (u : ℝ)⌋₊) := by
  classical
  obtain ⟨α, hα, hprofile⟩ := TheoremA2Slice.theoremA2_profile
  refine ⟨α, hα, ?_⟩
  intro G h ε hε0 hε1 hNo u hu
  have hsB : 0 < G.sB := by rw [h.2.1]; norm_num
  have hsA : 0 < G.sA := by rw [h.1]; norm_num
  letI : Nonempty (Fin G.sB) := ⟨⟨0, hsB⟩⟩
  letI : Nonempty (Fin G.sA) := ⟨⟨0, hsA⟩⟩
  let E := G.game.edges.image Prod.swap
  let hE : E.Nonempty := G.game.edges_nonempty.image Prod.swap
  let PG := baseProjection G h
  have hq : UniformQuestions PG.q E := base_q_uniform G h
  have hbi : IsBiregularOn E 5 3 :=
    TheoremA2Slice.isBiregularOn_image_swap h.2.2.2
  have hbaseStrategy : ∀ σ : Strategy
      (Fin G.nB) (Fin G.nA) (Fin G.sB) (Fin G.sA), PG.winProb σ ≤ 1 - ε := by
    intro σ
    let P := toLabelCoverInstance PG E hE
    let cp : P.Assignment := ⟨σ.1, σ.2⟩
    let cOrig : G.game.Assignment := ⟨cp.labelB, cp.labelA⟩
    have htrVal : G.game.transpose.value ⟨cp.labelA, cp.labelB⟩ =
        G.game.value cOrig := by
      simpa [cOrig, LabelCover.Assignment.transpose] using
        (LabelCover.value_transpose G.game cOrig)
    calc
      PG.winProb σ = P.value cp :=
        winProb_eq_value_toLabelCoverInstance PG E hE hq cp
      _ = G.game.transpose.value ⟨cp.labelA, cp.labelB⟩ :=
        base_value_identity G h cp
      _ = G.game.value cOrig := htrVal
      _ ≤ 1 - ε := hNo cOrig
  have hbaseValue : PG.value ≤ 1 - ε :=
    ProjectionGame.value_le_of_forall_strategy PG hbaseStrategy
  rcases hprofile PG E 5 3 u hE hq hbi hε0 with
    ⟨_, _, _, _, _, _, hRao⟩
  constructor
  · intro c
    let eA := finFunctionFinEquiv (m := G.nA) (n := u)
    let eB := finFunctionFinEquiv (m := G.nB) (n := u)
    let eLA := finFunctionFinEquiv (m := G.sA) (n := u)
    let eLB := finFunctionFinEquiv (m := G.sB) (n := u)
    let c0 := LabelCover.Assignment.ofCongr eA eB eLA eLB c
    let ct := LabelCover.Assignment.transpose c0
    have hident := repeated_bundled_value_identity G h u c
    change (PG.parallelRepeat u).winProb (ct.labelA, ct.labelB) =
      (repeatBundled G u).game.value c at hident
    calc
      (repeatBundled G u).game.value c =
          (PG.parallelRepeat u).winProb (ct.labelA, ct.labelB) := hident.symm
      _ ≤ (PG.parallelRepeat u).value := ProjectionGame.strategyValue_le_value _ _
      _ ≤ PG.value := ProjectionGame.parallelRepeat_value_le_value_of_pos PG u hu
      _ ≤ 1 - ε := hbaseValue
  · intro c
    let eA := finFunctionFinEquiv (m := G.nA) (n := u)
    let eB := finFunctionFinEquiv (m := G.nB) (n := u)
    let eLA := finFunctionFinEquiv (m := G.sA) (n := u)
    let eLB := finFunctionFinEquiv (m := G.sB) (n := u)
    let c0 := LabelCover.Assignment.ofCongr eA eB eLA eLB c
    let ct := LabelCover.Assignment.transpose c0
    have hident := repeated_bundled_value_identity G h u c
    change (PG.parallelRepeat u).winProb (ct.labelA, ct.labelB) =
      (repeatBundled G u).game.value c at hident
    calc
      (repeatBundled G u).game.value c =
          (PG.parallelRepeat u).winProb (ct.labelA, ct.labelB) := hident.symm
      _ ≤ (PG.parallelRepeat u).value := ProjectionGame.strategyValue_le_value _ _
      _ ≤ (1 - ε / 2) ^ ⌊α * ε * (u : ℝ)⌋₊ := hRao hbaseValue

/-- **The exponent arithmetic of Theorem A.2's No side.**  A pair of bounds of Rao's shape — the
value is at most `1 - ε`, and at most `(1 - ε/2)^⌊α·ε·u⌋` — is a bound of the shape `2^{-γu}` for
a single `γ ∈ (0, 1)` depending only on `α` and `ε`.

The two bounds are needed together and neither suffices alone: Rao's exponent `⌊α·ε·u⌋` is `0`
for every `u < 1/(α·ε)`, where his bound degenerates to `v ≤ 1`, and `1 - ε` is a constant, which
`2^{-γu}` eventually beats.  `γ` is the minimum of the two thresholds (and of `1/2`, so that
`γ < 1` needs no argument):

* `α·ε·(-log(1-ε/2)) / (2·log 2)` handles `u ≥ u₀ := ⌈2/(α·ε)⌉ + 1`, where `⌊α·ε·u⌋ ≥ α·ε·u/2`;
* `(-log(1-ε)) / (u₀·log 2)` handles `1 ≤ u < u₀`, where the constant bound is used.

`0 < u` is not needed: at `u = 0` the target is `1` and `v ≤ 1 - ε ≤ 1`. -/
theorem exists_gamma_of_rao {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (u : ℕ) (v : ℝ),
      v ≤ 1 - ε → v ≤ (1 - ε / 2) ^ ⌊α * ε * (u : ℝ)⌋₊ →
        v ≤ (2 : ℝ) ^ (-(γ * (u : ℝ))) := by
  set β : ℝ := 1 - ε / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hc0 : 0 < 1 - ε := by linarith
  have hc1 : 1 - ε < 1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLβ : 0 < -Real.log β := by
    have := Real.log_neg hβ0 hβ1; linarith
  have hLc : 0 < -Real.log (1 - ε) := by
    have := Real.log_neg hc0 hc1; linarith
  set u₀ : ℕ := ⌈2 / (α * ε)⌉₊ + 1 with hu₀
  have hu₀pos : 0 < (u₀ : ℝ) := by positivity
  set γ : ℝ := min (min (α * ε * (-Real.log β) / (2 * Real.log 2))
      ((-Real.log (1 - ε)) / ((u₀ : ℝ) * Real.log 2))) (1 / 2) with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]
    refine lt_min (lt_min ?_ ?_) (by norm_num)
    · positivity
    · positivity
  have hγ1 : γ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨γ, hγ0, hγ1, fun u v hv1 hv2 => ?_⟩
  have htar : (2 : ℝ) ^ (-(γ * (u : ℝ))) = Real.exp (Real.log 2 * (-(γ * (u : ℝ)))) :=
    Real.rpow_def_of_pos (by norm_num) _
  rw [htar]
  by_cases hbig : (u₀ : ℝ) ≤ (u : ℝ)
  · have hge2 : (2 : ℝ) ≤ α * ε * (u : ℝ) := by
      have h1 : 2 / (α * ε) ≤ (⌈2 / (α * ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 / (α * ε)⌉₊ : ℝ) ≤ (u : ℝ) := by
        refine le_trans ?_ hbig
        rw [hu₀]; push_cast; linarith
      have hαε : 0 < α * ε := by positivity
      rw [div_le_iff₀ hαε] at h1
      nlinarith
    set k : ℕ := ⌊α * ε * (u : ℝ)⌋₊ with hk
    have hkge : α * ε * (u : ℝ) / 2 ≤ (k : ℝ) := by
      have := Nat.lt_floor_add_one (α * ε * (u : ℝ))
      rw [← hk] at this
      linarith
    have hpow : β ^ k = Real.exp (Real.log β * (k : ℝ)) := by
      rw [← Real.rpow_natCast β k, Real.rpow_def_of_pos hβ0]
    rw [hpow] at hv2
    refine le_trans hv2 (Real.exp_le_exp.2 ?_)
    have hγle : γ * Real.log 2 ≤ α * ε * (-Real.log β) / 2 := by
      have h := min_le_left (min (α * ε * (-Real.log β) / (2 * Real.log 2))
        ((-Real.log (1 - ε)) / ((u₀ : ℝ) * Real.log 2))) (1 / 2 : ℝ)
      have h' : γ ≤ α * ε * (-Real.log β) / (2 * Real.log 2) :=
        le_trans h (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h'
      nlinarith
    have hupos : (0 : ℝ) ≤ (u : ℝ) := by positivity
    nlinarith [hkge, hLβ, hupos, hγle]
  · rw [not_le] at hbig
    have hcexp : (1 : ℝ) - ε = Real.exp (Real.log (1 - ε)) := (Real.exp_log hc0).symm
    rw [hcexp] at hv1
    refine le_trans hv1 (Real.exp_le_exp.2 ?_)
    have hγle : γ * ((u₀ : ℝ) * Real.log 2) ≤ -Real.log (1 - ε) := by
      have h := min_le_left (min (α * ε * (-Real.log β) / (2 * Real.log 2))
        ((-Real.log (1 - ε)) / ((u₀ : ℝ) * Real.log 2))) (1 / 2 : ℝ)
      have h' : γ ≤ (-Real.log (1 - ε)) / ((u₀ : ℝ) * Real.log 2) :=
        le_trans h (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h'
      linarith
    have hule : (u : ℝ) ≤ (u₀ : ℝ) := le_of_lt hbig
    nlinarith [hγ0, hl2, hule]

/-- **The No side of Theorem A.2**: the transport of Rao's bound
(`exists_alpha_no_repeatBundled`) together with the exponent arithmetic
(`exists_gamma_of_rao`). -/
theorem exists_gamma_no_repeatBundled {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ G : UniqueGames.DKKMS.BundledGame, TheoremA2Slice.IsBaseGameShape G →
        UniqueGames.DKKMS.BundledGame.No G (1 - ε) →
        ∀ u : ℕ, 0 < u →
          UniqueGames.DKKMS.BundledGame.No (TheoremA2Slice.repeatBundled G u)
            ((2 : ℝ) ^ (-(γ * (u : ℝ)))) := by
  obtain ⟨α, hα, hrao⟩ := exists_alpha_no_repeatBundled
  obtain ⟨γ, hγ0, hγ1, hkey⟩ := exists_gamma_of_rao hα hε0 hε1
  refine ⟨γ, hγ0, hγ1, fun G hG hno u hu c => ?_⟩
  obtain ⟨h1, h2⟩ := hrao G hG ε hε0 hε1 hno u hu
  exact hkey u _ (h1 c) (h2 c)

open Cslib.Complexity UniqueGames.DKKMS in
/-- Label-cover value promises restricted to games of a specified shape. -/
def shapedGameGap (shape : BundledGame → Prop) (s : ℝ) (hs : s < 1) :
    PromiseProblem BundledGame where
  yes := {G | shape G ∧ G.Yes 1}
  no := {G | shape G ∧ G.No s}
  disjoint := Set.disjoint_left.mpr fun _ hy hn =>
    Set.disjoint_left.mp (bundledGameGap 1 s hs).disjoint hy.2 hn.2

open Cslib.Complexity UniqueGames.DKKMS in
/-- Repeat a Frontier base-game reduction with the same profile and soundness as Theorem A.2. -/
theorem theoremA2_of_frontierBase {α : Type} {enc : α ↪ List Bool}
    {source : PromiseProblem α} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbase : PromiseProblem.PolyTimeReducible enc bundledGameEncoding.embedding source
      (shapedGameGap TheoremA2Slice.IsBaseGameShape (1 - ε) (by linarith))) :
    ∃ (γ : ℝ) (hγ : 0 < γ), γ < 1 ∧ ∀ (u : ℕ) (hu : 0 < u),
      PromiseProblem.PolyTimeReducible enc bundledGameEncoding.embedding source
        (shapedGameGap (fun G => IsTheoremA2Instance G u)
          ((2 : ℝ) ^ (-(γ * (u : ℝ))))
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (neg_neg_of_pos (mul_pos hγ (by exact_mod_cast hu))))) := by
  obtain ⟨γ, hγ0, hγ1, hdecay⟩ := exists_gamma_no_repeatBundled hε0 hε1
  refine ⟨γ, hγ0, hγ1, fun u hu => hbase.trans ?_⟩
  refine ⟨fun G => TheoremA2Slice.repeatBundled G u,
    RepeatedEncoder.repeatBundled_computableInPolyTime u, ?_, ?_⟩
  · intro G hG
    exact ⟨isTheoremA2Instance_repeatBundled hG.1 u, yes_repeatBundled hG.2 u⟩
  · intro G hG
    exact ⟨isTheoremA2Instance_repeatBundled hG.1 u, hdecay G hG.1 hG.2 u hu⟩

open Cslib.Complexity UniqueGames.DKKMS Hardness.Feige Hardness.Feige.DinurCNF in
/-- Feige's regularization and game writer turn a bounded-occurrence CNF gap into the
base-game promise for Theorem A.2. -/
theorem boundedCNFGap_reduces_baseGame {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (hε : 0 < ε), ε < 1 ∧
      PromiseProblem.PolyTimeReducible cnfBEncoding bundledGameEncoding.embedding
        (boundedCNFGap B δ hδ)
        (shapedGameGap TheoremA2Slice.IsBaseGameShape (1 - ε) (by linarith)) := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hden : (0 : ℝ) < 210 * B := by positivity
  refine ⟨min (δ / (210 * B)) (1 / 2), lt_min (div_pos hδ hden) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), baseGameOf,
    BaseEncoder.baseGameOf_computableInPolyTime, ?_, ?_⟩
  · intro ψ hψ
    have := NeZero.of_pos hψ.1
    exact ⟨isBaseGameShape_baseGameOf ψ, yes_baseGameOf ψ hψ.2.2⟩
  · intro ψ hψ
    have := NeZero.of_pos hψ.1
    refine ⟨isBaseGameShape_baseGameOf ψ, fun c => (no_baseGameOf ψ hψ.2.1 hB hψ.2.2 c).trans ?_⟩
    have hmin := min_le_left (δ / (210 * B)) (1 / 2 : ℝ)
    linarith

open Cslib.Complexity Cslib.PCP.Encoded UniqueGames.DKKMS Hardness.Feige.DinurCNF in
/-- Reduce a bounded-degree encoded constraint-graph gap to the repeated label-cover
promise of Theorem A.2. -/
theorem boundedGraphGap_reduces_theoremA2 {A C : Type} [Fintype A] [Nonempty A] [Finite C]
    {N : ℕ} (hN : 2 ≤ N) (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (encC : C ↪ List Bool) (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (γ : ℝ) (hγ : 0 < γ), γ < 1 ∧ ∀ (u : ℕ) (hu : 0 < u),
      PromiseProblem.PolyTimeReducible (Graph.encoding encC) bundledGameEncoding.embedding
        (boundedGraphGap eval D δ hδ)
        (shapedGameGap (fun G => IsTheoremA2Instance G u)
          ((2 : ℝ) ^ (-(γ * (u : ℝ))))
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (neg_neg_of_pos (mul_pos hγ (by exact_mod_cast hu))))) := by
  have hcnf := boundedGraphGap_reduces_cnf hN label eval encC D hδ
  dsimp only at hcnf
  obtain ⟨ε, hε0, hε1, hbase⟩ :=
    boundedCNFGap_reduces_baseGame
      (B := 3 + 3 * (Fintype.card (A × A) * (2 * N - 2)) * (D + 1)) (by omega)
      (δ := δ / (1 + ((Fintype.card (A × A) * (2 * N - 2) : ℕ) : ℝ)))
      (div_pos hδ (by positivity))
  exact theoremA2_of_frontierBase hε0 hε1 (hcnf.trans hbase)

end

end Hardness.FourToOne.AppendixA
