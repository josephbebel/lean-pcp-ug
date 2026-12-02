import UniqueGames.RichGames.Reduction

/-!
# Transporting a `LabelCover` along equivalences of its four index types

`UniqueGames.DKKMS.BundledGame` requires the vertex and alphabet types of a `LabelCover` to be
literally `Fin _`. The Appendix B construction in `UniqueGames.RichGames.Reduction` produces a game
whose right vertex type is `B × TwoToOne LB LC` and whose alphabets may be products; to view it as a
`BundledGame` those types must be transported along equivalences. The transport itself is general
and applies to any `Games.LabelCover`.

## Contents

* `isDToOne_postcomp` — postcomposing a `d`-to-1 map with a bijection keeps it `d`-to-1;
* `finTwoMulEquiv`, `nonempty_twoToOne_fin` — `Fin (2n) ≃ Fin n × Bool`, so a 2-to-1 map
  `[2n] → [n]` exists;
* `reindex` — the transported instance, and `reindexAssignment` / `reindexAssignmentSymm`;
* `reindex_value`, `reindex_value_symm` — the value is preserved, in both directions;
* `reindex_isDTo1`, `reindex_isRich` — the structural properties are preserved.
-/

namespace UniqueGames.RichGames
open Games

open Finset

noncomputable section

section Post

variable {LA LB LC : Type*} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  [Fintype LC] [DecidableEq LC]

omit [DecidableEq LA] [Fintype LB] [Fintype LC] in
/-- **Postcomposing a `d`-to-1 map with a bijection keeps it `d`-to-1.** `isDToOne_comp` is the
corresponding statement for precomposition. -/
theorem isDToOne_postcomp {d : ℕ} {π : LA → LB} {g : LB → LC} (hg : Function.Bijective g)
    (hπ : IsDToOne d π) : IsDToOne d (g ∘ π) := by
  classical
  intro c
  obtain ⟨b, rfl⟩ := hg.2 c
  rw [← hπ b]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h => hg.1 h, fun h => congrArg g h⟩

end Post

/-! ## Existence of 2-to-1 maps on `Fin` -/

/-- `Fin (2n) ≃ Fin n × Bool`. -/
def finTwoMulEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool :=
  (finCongr (Nat.mul_comm 2 n)).trans
    ((finProdFinEquiv (m := n) (n := 2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))

/-- **`S_{2n,n}` is nonempty**: there is always a 2-to-1 map `[2n] → [n]`. -/
instance nonempty_twoToOne_fin (n : ℕ) : Nonempty (TwoToOne (Fin (2 * n)) (Fin n)) :=
  nonempty_twoToOne_of_prodEquiv (finTwoMulEquiv n)

section Transport

variable {A B LA LB A' B' LA' LB' : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype LA'] [DecidableEq LA'] [Fintype LB'] [DecidableEq LB']

variable (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA') (eLB : LB ≃ LB')

/-- **A `LabelCover` transported along equivalences of its four index types.** -/
def reindex (G : LabelCover A B LA LB) : LabelCover A' B' LA' LB' where
  edges := G.edges.map (eA.prodCongr eB).toEmbedding
  constraint := fun e =>
    (G.constraint ((eA.prodCongr eB).symm e)).map (eLA.prodCongr eLB).toEmbedding
  edges_nonempty := by
    obtain ⟨e, he⟩ := G.edges_nonempty
    exact ⟨_, Finset.mem_map_of_mem _ he⟩

variable {eA eB eLA eLB}

@[simp]
theorem reindex_edges (G : LabelCover A B LA LB) :
    (reindex eA eB eLA eLB G).edges = G.edges.map (eA.prodCongr eB).toEmbedding := rfl

@[simp]
theorem reindex_constraint (G : LabelCover A B LA LB) (e : A' × B') :
    (reindex eA eB eLA eLB G).constraint e
      = (G.constraint ((eA.prodCongr eB).symm e)).map (eLA.prodCongr eLB).toEmbedding := rfl

@[simp]
theorem mem_reindex_edges {G : LabelCover A B LA LB} {e : A' × B'} :
    e ∈ (reindex eA eB eLA eLB G).edges ↔ (eA.prodCongr eB).symm e ∈ G.edges :=
  Finset.mem_map_equiv

@[simp]
theorem reindex_card_edges (G : LabelCover A B LA LB) :
    (reindex eA eB eLA eLB G).edges.card = G.edges.card :=
  Finset.card_map _

/-- The image of a graph under a product of equivalences is again a graph. -/
theorem map_graphOf (ψ : LA → LB) :
    (graphOf ψ).map (eLA.prodCongr eLB).toEmbedding
      = graphOf (fun a => eLB (ψ (eLA.symm a))) := by
  classical
  ext ab
  rw [Finset.mem_map_equiv, mem_graphOf, mem_graphOf]
  exact Equiv.eq_symm_apply eLB

/-- **The transported constraint is a graph exactly when the original one is.** -/
theorem reindex_constraint_eq_graphOf_iff {G : LabelCover A B LA LB} {e : A' × B'}
    (ρ : LA' → LB') :
    (reindex eA eB eLA eLB G).constraint e = graphOf ρ
      ↔ G.constraint ((eA.prodCongr eB).symm e) = graphOf (fun a => eLB.symm (ρ (eLA a))) := by
  classical
  have hmap : (graphOf (fun a => eLB.symm (ρ (eLA a)))).map (eLA.prodCongr eLB).toEmbedding
      = graphOf ρ := by
    rw [map_graphOf]
    congr 1
    funext a
    simp
  rw [reindex_constraint]
  constructor
  · intro h
    apply Finset.map_injective (eLA.prodCongr eLB).toEmbedding
    rw [hmap]; exact h
  · intro h
    rw [h, hmap]

/-- An assignment, transported forward. -/
def reindexAssignment {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    LabelCover.Assignment (reindex eA eB eLA eLB G) where
  labelA := fun a => eLA (c.labelA (eA.symm a))
  labelB := fun b => eLB (c.labelB (eB.symm b))

/-- An assignment, transported back. -/
def reindexAssignmentSymm {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment (reindex eA eB eLA eLB G)) : LabelCover.Assignment G where
  labelA := fun a => eLA.symm (c.labelA (eA a))
  labelB := fun b => eLB.symm (c.labelB (eB b))

theorem reindexAssignment_symm_apply {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment (reindex eA eB eLA eLB G)) :
    reindexAssignment (eA := eA) (eB := eB) (eLA := eLA) (eLB := eLB)
      (reindexAssignmentSymm c) = c := by
  cases c with
  | mk la lb =>
    simp only [reindexAssignment, reindexAssignmentSymm]
    congr 1 <;> funext x <;> simp

theorem reindex_satisfies {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) (e : A' × B') :
    (reindex eA eB eLA eLB G).satisfies (reindexAssignment (eLA := eLA) (eLB := eLB) c) e
      ↔ G.satisfies c ((eA.prodCongr eB).symm e) := by
  classical
  rw [LabelCover.satisfies, reindex_constraint, Finset.mem_map_equiv, LabelCover.satisfies]
  congr! 1
  simp [reindexAssignment, Equiv.prodCongr]

theorem reindex_satisfied_filter {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    ((reindex eA eB eLA eLB G).edges.filter fun e =>
        (reindex eA eB eLA eLB G).satisfies (reindexAssignment (eLA := eLA) (eLB := eLB) c) e)
      = (G.edges.filter fun e => G.satisfies c e).map (eA.prodCongr eB).toEmbedding := by
  classical
  ext e
  rw [Finset.mem_filter, mem_reindex_edges, Finset.mem_map_equiv, Finset.mem_filter,
    reindex_satisfies]

theorem reindex_numSatisfied {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    (reindex eA eB eLA eLB G).numSatisfied (reindexAssignment (eLA := eLA) (eLB := eLB) c)
      = G.numSatisfied c := by
  classical
  rw [LabelCover.numSatisfied, LabelCover.numSatisfied, reindex_satisfied_filter,
    Finset.card_map]

/-- **The transported game has the same value.** -/
theorem reindex_value {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    (reindex eA eB eLA eLB G).value (reindexAssignment (eLA := eLA) (eLB := eLB) c)
      = G.value c := by
  rw [LabelCover.value, LabelCover.value, reindex_numSatisfied, reindex_card_edges]

/-- Every assignment of the transported game comes from one of the original, with the same
value. -/
theorem reindex_value_symm {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment (reindex eA eB eLA eLB G)) :
    (reindex eA eB eLA eLB G).value c = G.value (reindexAssignmentSymm c) := by
  conv_lhs => rw [← reindexAssignment_symm_apply (eA := eA) (eB := eB) (eLA := eLA) (eLB := eLB) c]
  exact reindex_value _

/-- **The transported game is `d`-to-1 if the original is.** -/
theorem reindex_isDTo1 {G : LabelCover A B LA LB} {d : ℕ} (h : G.IsDTo1 d) :
    (reindex eA eB eLA eLB G).IsDTo1 d := by
  classical
  intro e he
  rw [mem_reindex_edges] at he
  obtain ⟨π, hgraph, hcard⟩ := h _ he
  have hπ : G.constraint ((eA.prodCongr eB).symm e) = graphOf π := eq_graphOf_iff.mpr hgraph
  refine ⟨fun a => eLB (π (eLA.symm a)), ?_, ?_⟩
  · intro a b
    have : (reindex eA eB eLA eLB G).constraint e = graphOf (fun a => eLB (π (eLA.symm a))) := by
      rw [reindex_constraint_eq_graphOf_iff, hπ]
      congr 1
      funext x
      simp
    rw [this, mem_graphOf]
  · have hd : IsDToOne d π := hcard
    exact isDToOne_postcomp eLB.bijective (isDToOne_comp eLA.symm.bijective hd)

/-- **The transported game is rich if the original is.** -/
theorem reindex_isRich {G : LabelCover A B LA LB} (h : IsRich G) :
    IsRich (reindex eA eB eLA eLB G) := by
  classical
  have key : ∀ (u : A') (ρ : LA' → LB'),
      ((reindex eA eB eLA eLB G).edges.filter fun e =>
          e.1 = u ∧ (reindex eA eB eLA eLB G).constraint e = graphOf ρ).card
        = (G.edges.filter fun e =>
          e.1 = eA.symm u ∧ G.constraint e = graphOf (fun a => eLB.symm (ρ (eLA a)))).card := by
    intro u ρ
    refine Finset.card_bij (fun e _ => (eA.prodCongr eB).symm e) (fun e he => ?_)
      (fun e₁ _ e₂ _ hh => (eA.prodCongr eB).symm.injective hh) (fun e he => ?_)
    · rw [Finset.mem_filter, mem_reindex_edges] at he
      rw [Finset.mem_filter]
      refine ⟨he.1, ?_, (reindex_constraint_eq_graphOf_iff ρ).mp he.2.2⟩
      show eA.symm e.1 = eA.symm u
      rw [he.2.1]
    · rw [Finset.mem_filter] at he
      refine ⟨(eA.prodCongr eB) e, ?_, (eA.prodCongr eB).symm_apply_apply e⟩
      rw [Finset.mem_filter, mem_reindex_edges, Equiv.symm_apply_apply]
      refine ⟨he.1, ?_, (reindex_constraint_eq_graphOf_iff ρ).mpr ?_⟩
      · show eA e.1 = u
        rw [he.2.1, Equiv.apply_symm_apply]
      · rw [Equiv.symm_apply_apply]
        exact he.2.2
  intro u ρ₁ ρ₂ hρ₁ hρ₂
  rw [key u ρ₁, key u ρ₂]
  refine h (eA.symm u) _ _ ?_ ?_
  · exact isDToOne_postcomp eLB.symm.bijective (isDToOne_comp eLA.bijective hρ₁)
  · exact isDToOne_postcomp eLB.symm.bijective (isDToOne_comp eLA.bijective hρ₂)

end Transport

end

end UniqueGames.RichGames
