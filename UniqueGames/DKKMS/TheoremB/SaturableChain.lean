import UniqueGames.DKKMS.TheoremB.Presentation

/-!
# The reduction's games are presentable: edge sets, vanishing weights, and `d`-to-`1` padding

This file concerns the Unique Games corollary of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
"Towards a proof of the 2-to-1 Games Conjecture?", Section 1.5, as formalized in Theorem B (see
`UniqueGames.DKKMS.TheoremB.Interface`). `UniqueGames.DKKMS.TheoremB.Presentation` reduces "is
`Q.toWeighted` for a `MultWeightedGame` `Q`" to two conditions (`mem_range_toWeighted_iff`):
`edges = Finset.univ` and `AllWeightsRat`. Rationality holds for the whole reduction by
`UniqueGames.DKKMS.weightedCorollaryUG_ratWeights`. This file proves the condition on the edge set,
and shows that the reduction's output needs no saturation.

## §1–§2  The conversion never has a sparse edge set

`MultPresentation.saturate` (§7 of `UniqueGames.DKKMS.TheoremB.Presentation`) handles games with a
sparse edge set whose missing indices carry weight `0`. The first step of the reduction produces
such a game: `ThreeLin.foldedGame` takes `edges = validGoodEdges`, and
`MultPresentation.foldedGame_weight_eq_zero_of_not_mem` proves the vanishing (`Folded` in that name
is a `section`, not a namespace); §2 below extends that through `constAlphabet` and
`reindexVertices` to `foldedBundled`.

The sparse edge set does not reach the output. `WeightedTwoToOneSquare.squareGame` indexes its
edges by `SquareEdge G = Σ e : ↑G.edges, ↑(incident G (G.right e.1))`, so the source edge set
becomes part of the edge type, and declares `edges := Finset.univ`. Every later step preserves this:
`splitGame` takes `edges ×ˢ univ`, `addPerfectMass` takes `insert (inr ()) (edges.map inl)`, and
`reindexVertices` maps along an equivalence. §1 proves each step and composes them into
`convertedBundled_edges_eq_univ` and `uniqueReduction_edges_eq_univ`.

So for the games the reduction emits, `saturate` is unnecessary: the edge index is already full,
`mem_range_toWeighted_iff` applies directly, and there are no discarded indices at which `IsDTo1`
could fail. `exists_present_uniqueReduction` and `weightedCorollaryUG_present` are the
consequences.

## §3  Saturation can break `IsDTo1`

`MultPresentation.isDTo1_saturate` takes the everywhere-`d`-to-`1` condition as a hypothesis rather
than deriving it from `G.IsDTo1 d`, and this is necessary: `saturate_not_isDTo1` exhibits a Unique
Game whose one non-edge index carries weight `0` and whose saturation is not a Unique Game. The
constraint at a discarded index is arbitrary; in the example it is the empty relation, which is the
graph of no function.

## §4  Saturation with a defined padding constraint

`saturateDTo1` declares every index an edge and installs a chosen `d`-to-`1` constraint `f` at the
indices that were not edges. The value of every assignment is unchanged (`value_saturateDTo1`,
since the discarded indices carry weight `0`), and `isDTo1_saturateDTo1` holds with no extra
hypothesis, because a suitable `f` can be read off one of the game's own edges
(`exists_dTo1_fun`, using that a probability-weighted game has at least one edge).

`exists_present_of_dTo1` is the resulting strengthening of
`MultPresentation.exists_present_of_saturable`: the everywhere-`d`-to-`1` hypothesis is dropped,
leaving nonnegativity, vanishing outside the edge set, rationality, and `G.IsDTo1 d`.

## §5  Scope

`weightedCorollaryUG_present` is about the whole reduction: its proof is that of
`UniqueGames.DKKMS.weightedCorollaryUG_ratWeights` with a stronger certificate, so the reduction
is the same composite (`weightedMainResult_rat` followed by `WeightedUnique.uniqueReduction`). It
says that the games this reduction emits lie in the image of `MultWeightedGame.toWeighted`. It
says nothing about polynomial time (the `Complexity.FP` part of Theorem B) or about the size of
the presentation, which `MultPresentation.lcm_den_le_of_gapReducesPoly` reduces to the lcm of the
weights' denominators.

The size is bounded in `UniqueGames.DKKMS.TheoremB.RoundedChain`: rounding removes the `lcm`
(`RoundedChain.scaleBound_le`), and `RoundedChain.exists_presentsChain_encodeLength` bounds the
encoded length of the emitted presentation by a polynomial in that of the source instance. That
reduction uses the same `WeightedUnique.uniqueReduction`, so everything proved here applies to it;
it needs in addition `UniqueGames.DKKMS.FoldedShape`, which records which game
`weightedMainResult_ratShape` emits.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace SaturableChain

/-! ## §1  The conversion side produces a full edge index -/

section EdgesUniv

variable {A B Ed Label : Type*}

/-- `splitGame` keeps a full edge index full: `univ ×ˢ univ = univ`. -/
theorem splitGame_edges_eq_univ [Fintype Ed] [DecidableEq Ed]
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) (h : G.TwoToTwoSplit)
    (hG : G.edges = Finset.univ) :
    (WeightedGame.TwoToTwoSplit.splitGame G h).edges = Finset.univ := by
  show G.edges ×ˢ Finset.univ = Finset.univ
  rw [hG, Finset.univ_product_univ]

/-- `addPerfectMass` keeps a full edge index full: the one new index is inserted. -/
theorem addPerfectMass_edges_eq_univ [Fintype Ed] [DecidableEq Ed]
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hG : G.edges = Finset.univ) :
    (G.addPerfectMass η hη0 hη1).edges = Finset.univ := by
  show insert (Sum.inr ()) (G.edges.map Function.Embedding.inl) = Finset.univ
  refine Finset.eq_univ_iff_forall.2 fun e => ?_
  cases e with
  | inl e =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨e, ?_, rfl⟩)
      rw [hG]; exact Finset.mem_univ e
  | inr u =>
      cases u
      exact Finset.mem_insert_self _ _

/-- `reindexVertices` keeps a full edge index full: the edge set is mapped along an
equivalence. -/
theorem reindexVertices_edges_eq_univ {sA sB : ℕ}
    (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)) {A' B' Ed' : Type*}
    [Fintype Ed] [Fintype Ed'] (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (hG : G.edges = Finset.univ) :
    (G.reindexVertices eA eB eE).edges = Finset.univ := by
  show G.edges.map eE.symm.toEmbedding = Finset.univ
  rw [hG]
  exact Finset.map_univ_equiv eE.symm

end EdgesUniv

section Converted

open WeightedTwoToOneSquare

variable {A B Ed LA LB : Type*}
variable [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB]

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
    [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The squared game declares every ordered pair of edges with the same right endpoint an edge: the
source edge set is part of the edge type. -/
@[simp] theorem squareGame_edges_eq_univ (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) : (squareGame G hG).edges = Finset.univ := rfl

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LB] [DecidableEq A] [DecidableEq LA] in
open Classical in
/-- The full squaring-and-padding conversion `paddedSquareGame` has a full edge index. -/
theorem paddedSquareGame_edges_eq_univ (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (δ : ℝ) (hδ : 0 ≤ δ) :
    (paddedSquareGame G hG δ hδ).edges = Finset.univ := by
  have h2 : (0 : ℝ) ≤ 2 * δ := by linarith
  refine addPerfectMass_edges_eq_univ _ (appendixPaddingMass_nonneg h2)
    (appendixPaddingMass_le_one h2) ?_
  exact splitGame_edges_eq_univ _ _ (squareGame_edges_eq_univ G hG)

end Converted

/-- **The packaged conversion to a Unique Game has a full edge index**, whatever `G.game.edges`
is. -/
theorem convertedBundled_edges_eq_univ (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (WeightedUnique.convertedBundled G hG δ hδ).game.edges = Finset.univ :=
  reindexVertices_edges_eq_univ _ _ _ _ (paddedSquareGame_edges_eq_univ G.game hG δ hδ)

/-- **Every index of the converted game is an edge.** So the hypothesis of
`MultPresentation.isDTo1_saturate`, about indices outside `edges`, is empty here, and
`convertedBundled_isUniqueGame` already covers every index. -/
theorem convertedBundled_mem_edges (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (e : Fin (WeightedUnique.convertedBundled G hG δ hδ).nE) :
    e ∈ (WeightedUnique.convertedBundled G hG δ hδ).game.edges := by
  rw [convertedBundled_edges_eq_univ]
  exact Finset.mem_univ e

@[simp] theorem trivialWeightedBundledGame_edges_eq_univ :
    trivialWeightedBundledGame.game.edges = Finset.univ := rfl

@[simp] theorem perfectProjectionBundledGame_edges_eq_univ (m : ℕ) [NeZero m] :
    (perfectProjectionBundledGame m).game.edges = Finset.univ := rfl

@[simp] theorem cyclicProjectionBundledGame_edges_eq_univ (m : ℕ) [NeZero m] :
    (cyclicProjectionBundledGame m).game.edges = Finset.univ := rfl

open Classical in
/-- **The output of `uniqueReduction` has a full edge index**, including when `G` is not
`2`-to-`1`. -/
theorem uniqueReduction_edges_eq_univ {δ : ℝ} (hδ : 0 ≤ δ) (G : WeightedBundledGame) :
    (WeightedUnique.uniqueReduction δ hδ G).game.edges = Finset.univ := by
  by_cases hG : G.IsDTo1 2
  · have hEq : WeightedUnique.uniqueReduction δ hδ G
        = WeightedUnique.convertedBundled G hG δ hδ := dite_eq_left hG
    rw [hEq]
    exact convertedBundled_edges_eq_univ G hG δ hδ
  · have hEq : WeightedUnique.uniqueReduction δ hδ G
        = trivialWeightedBundledGame := dite_eq_right hG
    rw [hEq]
    exact trivialWeightedBundledGame_edges_eq_univ

/-! ## §2  Vanishing outside the edge set, through the packaging

§1 does not need this, since the conversion does not use the edge `Finset`, but it is the other
hypothesis of `MultPresentation.exists_present_of_saturable`, and it makes the first step of the
reduction saturable. `MultPresentation.foldedGame_weight_eq_zero_of_not_mem` proves it for
`ThreeLin.foldedGame`; the lemmas below extend it through `constAlphabet` and `reindexVertices`,
that is, to `foldedBundled`. -/

section Vanishing

variable {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}

@[simp] theorem constAlphabet_weight_eq_zero_of_not_mem (G : WeightedGame A B Ed LA LB)
    {sA sB : ℕ} (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB)
    (hz : ∀ e, e ∉ G.edges → G.weight e = 0) (e : Ed)
    (he : e ∉ (G.constAlphabet eLA eLB).edges) :
    (G.constAlphabet eLA eLB).weight e = 0 :=
  hz e he

theorem reindexVertices_weight_eq_zero_of_not_mem {sA sB : ℕ}
    (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)) {A' B' Ed' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (hz : ∀ e, e ∉ G.edges → G.weight e = 0) (e' : Ed')
    (he' : e' ∉ (G.reindexVertices eA eB eE).edges) :
    (G.reindexVertices eA eB eE).weight e' = 0 := by
  show G.weight (eE e') = 0
  refine hz _ fun hmem => he' ?_
  show e' ∈ G.edges.map eE.symm.toEmbedding
  refine Finset.mem_map.2 ⟨eE e', hmem, ?_⟩
  rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]

end Vanishing

section FoldedPackaging

open UniqueGames.DKKMS.ThreeLin Boolean Boolean Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Classical in
/-- **The weights of `foldedBundled` vanish outside its edge set.**
`MultPresentation.foldedGame_weight_eq_zero_of_not_mem` covers the unpackaged folded game, and the
packaging renames the edges. -/
theorem foldedBundled_weight_eq_zero_of_not_mem (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (x : Fin (foldedBundled hthin h0 h1 hne hell hlk).nE)
    (hx : x ∉ (foldedBundled hthin h0 h1 hne hell hlk).game.edges) :
    (foldedBundled hthin h0 h1 hne hell hlk).game.weight x = 0 :=
  reindexVertices_weight_eq_zero_of_not_mem _ _ _ _
    (fun e he => MultPresentation.foldedGame_weight_eq_zero_of_not_mem
      (β := β) hthin h0 h1 hne hell hlk e he) x hx

end FoldedPackaging

/-! ## §3  Saturation can break `IsDTo1`

A Unique Game with one weight-`0` non-edge whose saturation is not a Unique Game. The constraint at
the non-edge index is the empty relation: it is not the graph of a function, so no `f` witnesses
`IsDTo1` there, whatever `d` is. -/

/-- A game with two edge indices, of which only `0` is an edge. Index `0` carries all the mass and
the (unique) constraint on singleton alphabets; index `1` carries weight `0` and the empty
constraint. -/
def gapGame : WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  nE := 2
  game :=
    { edges := {0}
      weight := fun e => if (e : ℕ) = 0 then 1 else 0
      left := fun _ => 0
      right := fun _ => 0
      accepts := fun e _ _ => (e : ℕ) = 0
      weight_nonneg := by
        intro e _
        split <;> norm_num
      weight_total := by
        rw [Finset.sum_singleton]
        norm_num }

theorem gapGame_weight_eq_zero_of_not_mem (e : Fin gapGame.nE)
    (he : e ∉ gapGame.game.edges) : gapGame.game.weight e = 0 := by
  show (if (e : ℕ) = 0 then (1 : ℝ) else 0) = 0
  rw [ite_eq_right]
  intro h0
  exact he (Finset.mem_singleton.2 (Fin.ext h0))

theorem gapGame_weight_nonneg (e : Fin gapGame.nE) : 0 ≤ gapGame.game.weight e := by
  show (0 : ℝ) ≤ if (e : ℕ) = 0 then (1 : ℝ) else 0
  split <;> norm_num

theorem natCard_fin_one_fiber (f : Fin 1 → Fin 1) (σ' : Fin 1) :
    Nat.card {σ : Fin 1 // f σ = σ'} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun σ : Fin 1 => Subsingleton.elim (f σ) σ')),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `gapGame` is a Unique Game. -/
theorem gapGame_isUniqueGame : gapGame.IsUniqueGame := by
  show ∀ e ∈ ({0} : Finset (Fin 2)), ∃ f : Fin 1 → Fin 1,
      (∀ (σ σ' : Fin 1), ((e : ℕ) = 0) ↔ f σ = σ') ∧
        ∀ σ' : Fin 1, Nat.card {σ : Fin 1 // f σ = σ'} = 1
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  exact ⟨fun _ => 0, fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩,
    natCard_fin_one_fiber _⟩

/-- **The saturation of `gapGame` is not `d`-to-`1`, for any `d`.** The constraint at the discarded
index is empty, so it is the graph of no function. Hence the hypothesis of
`MultPresentation.isDTo1_saturate` is strictly stronger than `G.IsDTo1 d`. -/
theorem saturate_not_isDTo1 (d : ℕ) :
    ¬ (MultPresentation.saturate gapGame gapGame_weight_nonneg
        gapGame_weight_eq_zero_of_not_mem).IsDTo1 d := by
  intro h
  have key : ∀ e ∈ (Finset.univ : Finset (Fin 2)), ∃ f : Fin 1 → Fin 1,
      (∀ (σ σ' : Fin 1), ((e : ℕ) = 0) ↔ f σ = σ') ∧
        ∀ σ' : Fin 1, Nat.card {σ : Fin 1 // f σ = σ'} = d := h
  obtain ⟨f, hf, -⟩ := key 1 (Finset.mem_univ _)
  exact absurd ((hf 0 0).2 (Subsingleton.elim _ _)) (by decide)

/-! ## §4  Saturation with a defined padding constraint

`saturateDTo1` declares every index an edge, as `saturate` does, but installs a chosen `d`-to-`1`
constraint at the indices that were not edges. Since a `d`-to-`1` constraint on the game's own
alphabets can be read off any one of its edges, and a probability-weighted game always has one,
no extra hypothesis is needed. -/

section SaturateDTo1

variable (G : WeightedBundledGame)

/-- Every probability-weighted game has at least one edge. -/
theorem edges_nonempty : G.game.edges.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have ht := G.game.weight_total
  rw [h, Finset.sum_empty] at ht
  exact zero_ne_one ht

/-- **A `d`-to-`1` constraint on the game's own alphabets**, read off one of its edges. -/
theorem exists_dTo1_fun {d : ℕ} (hd : G.IsDTo1 d) :
    ∃ f : Fin G.sA → Fin G.sB, ∀ σ' : Fin G.sB, Nat.card {σ : Fin G.sA // f σ = σ'} = d := by
  obtain ⟨e, he⟩ := edges_nonempty G
  obtain ⟨f, -, hcard⟩ := hd e he
  exact ⟨f, hcard⟩

variable (hnn : ∀ e, 0 ≤ G.game.weight e)
  (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0)

/-- **Saturation with a defined padding constraint**: the game `G` with every index declared an
edge, the constraint at each index outside `G.game.edges` replaced by the graph of `f`, and all
other data unchanged. -/
def saturateDTo1 (f : Fin G.sA → Fin G.sB) : WeightedBundledGame where
  nA := G.nA
  nB := G.nB
  sA := G.sA
  sB := G.sB
  nE := G.nE
  game :=
    { edges := Finset.univ
      weight := G.game.weight
      left := G.game.left
      right := G.game.right
      accepts := fun e σ σ' => if e ∈ G.game.edges then G.game.accepts e σ σ' else f σ = σ'
      weight_nonneg := fun e _ => hnn e
      weight_total := by
        rw [← G.game.weight_total]
        exact (Finset.sum_subset (Finset.subset_univ _) fun e _ he => hz e he).symm }

@[simp] theorem saturateDTo1_edges (f : Fin G.sA → Fin G.sB) :
    (saturateDTo1 G hnn hz f).game.edges = Finset.univ := rfl

@[simp] theorem saturateDTo1_weight (f : Fin G.sA → Fin G.sB) :
    (saturateDTo1 G hnn hz f).game.weight = G.game.weight := rfl

theorem saturateDTo1_accepts (f : Fin G.sA → Fin G.sB) (e : Fin G.nE)
    (σ : Fin G.sA) (σ' : Fin G.sB) :
    (saturateDTo1 G hnn hz f).game.accepts e σ σ'
      ↔ if e ∈ G.game.edges then G.game.accepts e σ σ' else f σ = σ' := Iff.rfl

theorem allWeightsRat_saturateDTo1 (f : Fin G.sA → Fin G.sB) (hrat : AllWeightsRat G) :
    AllWeightsRat (saturateDTo1 G hnn hz f) := hrat

/-- An assignment of `G`, as an assignment of `saturateDTo1 G hnn hz f` (same vertices and
alphabets). -/
def satDTo1Assign {f : Fin G.sA → Fin G.sB} (c : G.game.Assignment) :
    (saturateDTo1 G hnn hz f).game.Assignment where
  labelA := c.labelA
  labelB := c.labelB

/-- **`d`-to-`1` transports to `saturateDTo1`**, given a padding map `f` with fibres of size `d`. -/
theorem isDTo1_saturateDTo1 {d : ℕ} {f : Fin G.sA → Fin G.sB}
    (hf : ∀ σ' : Fin G.sB, Nat.card {σ : Fin G.sA // f σ = σ'} = d) (hd : G.IsDTo1 d) :
    (saturateDTo1 G hnn hz f).IsDTo1 d := by
  intro e _
  by_cases he : e ∈ G.game.edges
  · obtain ⟨g, hg, hcard⟩ := hd e he
    refine ⟨g, fun σ σ' => ?_, hcard⟩
    exact (saturateDTo1_accepts G hnn hz f e σ σ').trans
      ((Iff.of_eq (ite_eq_left he)).trans (hg σ σ'))
  · refine ⟨f, fun σ σ' => ?_, hf⟩
    exact (saturateDTo1_accepts G hnn hz f e σ σ').trans
      (Iff.of_eq (ite_eq_right he))

/-- **Redefining the constraint at the weight-`0` indices costs nothing**: every assignment has
the same value, because the redefined indices carry no mass. -/
theorem value_saturateDTo1 {f : Fin G.sA → Fin G.sB} (c : G.game.Assignment) :
    (saturateDTo1 G hnn hz f).game.value (satDTo1Assign G hnn hz c) = G.game.value c := by
  classical
  show wexp Finset.univ G.game.weight
      (fun e => if (saturateDTo1 G hnn hz f).game.Satisfies (satDTo1Assign G hnn hz c) e
        then (1 : ℝ) else 0)
    = wexp G.game.edges G.game.weight (fun e => if G.game.Satisfies c e then (1 : ℝ) else 0)
  rw [wexp, wexp]
  rw [← Finset.sum_subset (Finset.subset_univ G.game.edges)
    (fun e _ he => by rw [hz e he, zero_mul])]
  refine Finset.sum_congr rfl fun e he => ?_
  have hiff : (saturateDTo1 G hnn hz f).game.Satisfies (satDTo1Assign G hnn hz c) e
      ↔ G.game.Satisfies c e := by
    refine (saturateDTo1_accepts G hnn hz f e (c.labelA (G.game.left e))
      (c.labelB (G.game.right e))).trans ?_
    rw [ite_eq_left he]
    exact Iff.rfl
  by_cases hs : G.game.Satisfies c e
  · rw [ite_eq_left hs, ite_eq_left (hiff.2 hs)]
  · rw [ite_eq_right hs, ite_eq_right fun hc => hs (hiff.1 hc)]

theorem yes_saturateDTo1 {f : Fin G.sA → Fin G.sB} {t : ℝ} (h : G.Yes t) :
    (saturateDTo1 G hnn hz f).Yes t := by
  obtain ⟨c, hc⟩ := h
  exact ⟨satDTo1Assign G hnn hz c, by rw [value_saturateDTo1]; exact hc⟩

theorem no_saturateDTo1 {f : Fin G.sA → Fin G.sB} {t : ℝ} (h : G.No t) :
    (saturateDTo1 G hnn hz f).No t := by
  intro c
  have hv : (saturateDTo1 G hnn hz f).game.value c
      = G.game.value ⟨c.labelA, c.labelB⟩ :=
    value_saturateDTo1 G hnn hz ⟨c.labelA, c.labelB⟩
  rw [hv]
  exact h _

end SaturateDTo1

/-- **`MultPresentation.exists_present_of_saturable` without its everywhere-`d`-to-`1` hypothesis.**

A game with nonnegative rational weights that vanish outside its edge set, and with `G.IsDTo1 d`
(a condition on edges only), is presented by a `MultWeightedGame` `Q` with the same alphabet size
`sA`, with `Q.toWeighted.IsDTo1 d`, and with `G.Yes t → Q.toWeighted.Yes t` and
`G.No t → Q.toWeighted.No t` for every `t`. -/
theorem exists_present_of_dTo1 {G : WeightedBundledGame}
    (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0)
    (hrat : AllWeightsRat G) {d : ℕ} (hd : G.IsDTo1 d) :
    ∃ Q : MultWeightedGame, Q.sA = G.sA ∧ Q.toWeighted.IsDTo1 d ∧
      (∀ t : ℝ, G.Yes t → Q.toWeighted.Yes t) ∧ (∀ t : ℝ, G.No t → Q.toWeighted.No t) := by
  obtain ⟨f, hf⟩ := exists_dTo1_fun G hd
  obtain ⟨Q, hQ⟩ := MultPresentation.exists_present_of_allWeightsRat (saturateDTo1 G hnn hz f)
    rfl (allWeightsRat_saturateDTo1 G hnn hz f hrat)
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · show Q.toWeighted.sA = G.sA
    rw [hQ]; rfl
  · rw [hQ]; exact isDTo1_saturateDTo1 G hnn hz hf hd
  · intro t ht; rw [hQ]; exact yes_saturateDTo1 G hnn hz ht
  · intro t ht; rw [hQ]; exact no_saturateDTo1 G hnn hz ht

/-! ## §5  The reduction's output, presented

From §1 and `UniqueGames.DKKMS.WeightedUnique.uniqueReduction_allWeightsRat`: at a rational
padding parameter, every game the conversion to Unique Games emits from a rationally-weighted
source is exactly `Q.toWeighted` for a `MultWeightedGame` `Q`, with no saturation or side
condition.

`GapReducesPres` and `weightedCorollaryUG_present` extend this to the whole reduction from `3`-Lin
of the DKKMS Unique Games corollary, so its output lies in the image of
`MultWeightedGame.toWeighted`. The `Complexity.FP` part of Theorem B and the size bound
(`MultPresentation.lcm_den_le_of_gapReducesPoly`) are separate. -/

/-- **Every game the conversion emits is presented by a `MultWeightedGame`**, at a rational padding
parameter `δ` and a source with rational weights. -/
theorem exists_present_uniqueReduction {δ : ℝ} (hδ : 0 ≤ δ) (hδrat : δ ∈ ratReals)
    (G : WeightedBundledGame) (hGrat : AllWeightsRat G) :
    ∃ Q : MultWeightedGame, Q.toWeighted = WeightedUnique.uniqueReduction δ hδ G :=
  (MultPresentation.mem_range_toWeighted_iff _).2
    ⟨uniqueReduction_edges_eq_univ hδ G,
      WeightedUnique.uniqueReduction_allWeightsRat hδ hδrat G hGrat⟩

/-- `GapReduces` with the emitted games certified to be presented by `MultWeightedGame`s: a map `f`
with each `f s` in the image of `MultWeightedGame.toWeighted`, sending YES instances to `ty` and
NO instances to `tn`. The analogue of `UniqueGames.DKKMS.GapReducesRat`. -/
def GapReducesPres {S : Type*} (sy sn : S → Prop)
    (ty tn : WeightedBundledGame → Prop) : Prop :=
  ∃ f : S → WeightedBundledGame,
    (∀ s, ∃ Q : MultWeightedGame, Q.toWeighted = f s) ∧
      (∀ s, sy s → ty (f s)) ∧ (∀ s, sn s → tn (f s))

theorem GapReducesPres.gapReduces {S : Type*} {sy sn : S → Prop}
    {ty tn : WeightedBundledGame → Prop} (h : GapReducesPres sy sn ty tn) :
    GapReduces sy sn ty tn := by
  obtain ⟨f, _, hy, hn⟩ := h
  exact ⟨f, hy, hn⟩

/-- Composing a rationality-certified reduction with `WeightedUnique.uniqueReduction` at a
rational parameter upgrades the certificate from "rational weights" to "is a
`MultWeightedGame`". -/
theorem GapReducesRat.trans_uniqueReduction_present {S : Type*} {sy sn : S → Prop}
    {ty tn ty' tn' : WeightedBundledGame → Prop}
    {δ : ℝ} (hδ : 0 ≤ δ) (hδrat : δ ∈ ratReals)
    (h : GapReducesRat sy sn ty tn)
    (hy : ∀ G, ty G → ty' (WeightedUnique.uniqueReduction δ hδ G))
    (hn : ∀ G, tn G → tn' (WeightedUnique.uniqueReduction δ hδ G)) :
    GapReducesPres sy sn ty' tn' := by
  obtain ⟨f, hrat, hfy, hfn⟩ := h
  refine ⟨fun s => WeightedUnique.uniqueReduction δ hδ (f s), ?_, ?_, ?_⟩
  · exact fun s => exists_present_uniqueReduction hδ hδrat _ (hrat s)
  · exact fun s hs => hy _ (hfy s hs)
  · exact fun s hs => hn _ (hfn s hs)

/-- **The reduction of the DKKMS Unique Games corollary emits `MultWeightedGame`s.**

`UniqueGames.DKKMS.weightedCorollaryUG_ratWeights` with a stronger certificate: the same
reduction, the same completeness `1/2` and soundness `ε`, and every emitted weighted Unique Game is
exactly `Q.toWeighted` for some `Q : MultWeightedGame`. The proof is that of
`weightedCorollaryUG_ratWeights`, with `GapReducesRat.trans_uniqueReduction` replaced by
`GapReducesRat.trans_uniqueReduction_present`. -/
theorem weightedCorollaryUG_present (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ 6 * (δ : ℝ) ≤ ε ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
      GapReducesPres (Gap3LinYes ε₀) (Gap3LinNo s)
        (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
        (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε) := by
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, hmain⟩ := weightedMainResult_rat s hs1 (δ : ℝ) hδR
  refine ⟨δ, hδ0, hδε, ε₀, hε₀, sA, ?_⟩
  refine GapReducesRat.trans_uniqueReduction_present hδR.le (ratCast_mem_ratReals δ) hmain ?_ ?_
  · rintro G ⟨hsA, hG, _, hy⟩
    simp only [WeightedUnique.uniqueReduction, dite_eq_left hG]
    exact ⟨hsA, WeightedUnique.convertedBundled_isUniqueGame G hG _ hδR.le,
      WeightedUnique.convertedBundled_yes G hG _ hδR.le hy⟩
  · rintro G ⟨hsA, hG, hn⟩
    simp only [WeightedUnique.uniqueReduction, dite_eq_left hG]
    exact ⟨hsA, WeightedUnique.convertedBundled_isUniqueGame G hG _ hδR.le,
      WeightedBundledGame.no_mono hδε (WeightedUnique.convertedBundled_no G hG _ hδR.le hn)⟩

end SaturableChain

/-! ### The chain's promise transfer, as a map

`SaturableChain.weightedCorollaryUG_present` gives a weighted-game map together
with a `MultWeightedGame` presentation of each output and the promise transfer.
`exists_presentsChain` chooses those presentations to obtain a map into
`MultWeightedGame`. The computational premise in `UniqueGames.DKKMS.Relabelling`
additionally requires `MultWeightedFP P` for such a presentation map. -/

/-- The promise transfer, as a property of a presentation map. -/
def PresentsChain (s ε ε₀ : ℝ) (sA : ℕ) (P : BundledThreeLin → MultWeightedGame) : Prop :=
  (∀ I, Gap3LinYes ε₀ I →
      (P I).toWeighted.sA = sA ∧ (P I).toWeighted.IsUniqueGame ∧ (P I).toWeighted.Yes (1 / 2)) ∧
    (∀ I, Gap3LinNo s I →
      (P I).toWeighted.sA = sA ∧ (P I).toWeighted.IsUniqueGame ∧ (P I).toWeighted.No ε)

/-- **The chain supplies a presentation map.**  `weightedCorollaryUG_present` gives a map into
`WeightedBundledGame` together with, for each instance, *some* `MultWeightedGame` presenting its
value; choosing one for each instance turns it into a map into `MultWeightedGame`.
The conclusion here asserts promise transfer, without a running-time bound. -/
theorem exists_presentsChain (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ, ∃ P : BundledThreeLin → MultWeightedGame,
      PresentsChain s ε ε₀ sA P := by
  classical
  obtain ⟨δ, -, -, ε₀, hε₀, sA, f, hpres, hfy, hfn⟩ :=
    SaturableChain.weightedCorollaryUG_present s hs1 ε hε
  refine ⟨ε₀, hε₀, sA, fun I => (hpres I).choose, ⟨fun I hI => ?_, fun I hI => ?_⟩⟩
  · rw [(hpres I).choose_spec]; exact hfy I hI
  · rw [(hpres I).choose_spec]; exact hfn I hI

end UniqueGames.DKKMS

end
