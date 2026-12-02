import Probability.Average.Basic
import Boolean.Cube.Functions
import Slice.Restrict
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Counting points that satisfy equality constraints

For pairs `(a i, b i)`, `i ∈ I`, with `a` injective and `a i ≠ b i`, a uniformly random Boolean
assignment satisfies all equalities `x (a i) = x (b i)` with probability at most
`2^(-|I| / 2)` (`booleanEqualityConstraint_avg_le`). The proof counts assignments constant on the
connected components of the graph with these edges.

The bound is used in the proof of Lemma 5.1 of TR26-152 (`lemma51_matching_sampling`), to
control how often the spectral factors of the matching kernel are all nonzero.
-/

namespace Slice.LowDegreeTest

open scoped BigOperators

noncomputable section

/-- Index `i` is *special* for a choice of component representatives `rep` (with component map
`comp`) when `a i` is the representative of its own component. -/
def booleanEqualityConstraintSpecial {V C I : Type*}
    (rep : C → V) (comp : V → C) (a : I → V) (i : I) : Prop :=
  rep (comp (a i)) = a i

/-- The vertex charged to constraint `i`: `b i` if `a i` is the representative of its component
(`booleanEqualityConstraintSpecial`), and `a i` otherwise. When `a i` and `b i` are distinct
vertices of the same component, this vertex is never a representative
(`booleanEqualityConstraintChosen_not_mem_range`). -/
noncomputable def booleanEqualityConstraintChosen {V C I : Type*}
    (rep : C → V) (comp : V → C) (a b : I → V) (i : I) : V :=
  by
    classical
    exact if booleanEqualityConstraintSpecial rep comp a i then b i else a i

lemma booleanEqualityConstraintRep_injective {V C : Type*}
    (rep : C → V) (comp : V → C)
    (hcompRep : ∀ c, comp (rep c) = c) :
    Function.Injective rep := by
  intro c d h
  calc
    c = comp (rep c) := (hcompRep c).symm
    _ = comp (rep d) := congrArg comp h
    _ = d := hcompRep d

lemma booleanEqualityConstraintChosen_not_mem_range {V C I : Type*}
    (rep : C → V) (comp : V → C)
    (hcompRep : ∀ c, comp (rep c) = c)
    (a b : I → V) (hsame : ∀ i, comp (a i) = comp (b i))
    (hne : ∀ i, a i ≠ b i) (i : I) :
    booleanEqualityConstraintChosen rep comp a b i ∉ Set.range rep := by
  intro hrange
  obtain ⟨c, hc⟩ := hrange
  by_cases hs : booleanEqualityConstraintSpecial rep comp a i
  · have hbc : b i = rep c := by
      simpa [booleanEqualityConstraintChosen, hs] using hc.symm
    have hcc : c = comp (a i) := by
      calc
        c = comp (rep c) := (hcompRep c).symm
        _ = comp (b i) := congrArg comp hbc.symm
        _ = comp (a i) := (hsame i).symm
    apply hne i
    calc
      a i = rep (comp (a i)) := hs.symm
      _ = rep c := by rw [hcc]
      _ = b i := hbc.symm
  · have hac : a i = rep c := by
      simpa [booleanEqualityConstraintChosen, hs] using hc.symm
    apply hs
    calc
      rep (comp (a i)) = rep (comp (rep c)) := by rw [hac]
      _ = rep c := by rw [hcompRep]
      _ = a i := hac.symm

lemma booleanEqualityConstraintChosen_fiber_card_le_two {V C I : Type*}
    [Fintype I] [DecidableEq V] (rep : C → V) (comp : V → C)
    (a b : I → V) (v : V) (hainj : Function.Injective a)
    (hsame : ∀ i, comp (a i) = comp (b i)) :
    ((Finset.univ : Finset I).filter
      (fun i => booleanEqualityConstraintChosen rep comp a b i = v)).card ≤ 2 := by
  classical
  let left : Finset I := Finset.univ.filter (fun i =>
    ¬ booleanEqualityConstraintSpecial rep comp a i ∧
      booleanEqualityConstraintChosen rep comp a b i = v)
  let right : Finset I := Finset.univ.filter (fun i =>
    booleanEqualityConstraintSpecial rep comp a i ∧
      booleanEqualityConstraintChosen rep comp a b i = v)
  have hleft : left.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hai : a i = v := by
      simpa [booleanEqualityConstraintChosen, hi'.1] using hi'.2
    have haj : a j = v := by
      simpa [booleanEqualityConstraintChosen, hj'.1] using hj'.2
    exact hainj (hai.trans haj.symm)
  have hright : right.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hbi : b i = v := by
      simpa [booleanEqualityConstraintChosen, hi'.1] using hi'.2
    have hbj : b j = v := by
      simpa [booleanEqualityConstraintChosen, hj'.1] using hj'.2
    have hcomp : comp (a i) = comp (a j) := by
      calc
        comp (a i) = comp (b i) := hsame i
        _ = comp v := by rw [hbi]
        _ = comp (b j) := by rw [hbj]
        _ = comp (a j) := (hsame j).symm
    apply hainj
    calc
      a i = rep (comp (a i)) := hi'.1.symm
      _ = rep (comp (a j)) := congrArg rep hcomp
      _ = a j := hj'.1
  have hsub :
      (Finset.univ : Finset I).filter
        (fun i => booleanEqualityConstraintChosen rep comp a b i = v) ⊆
        left ∪ right := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    by_cases hs : booleanEqualityConstraintSpecial rep comp a i
    · exact Finset.mem_union.mpr <|
        Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hi'⟩)
    · exact Finset.mem_union.mpr <|
        Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hs, hi'⟩⟩)
  calc
    ((Finset.univ : Finset I).filter
        (fun i => booleanEqualityConstraintChosen rep comp a b i = v)).card ≤
        (left ∪ right).card := Finset.card_le_card hsub
    _ ≤ left.card + right.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hleft hright
    _ = 2 := rfl

/-- `booleanEqualityConstraintChosen` as a map into the vertices that are not component
representatives. -/
noncomputable def booleanEqualityConstraintChosenSubtype {V C I : Type*}
    (rep : C → V) (comp : V → C) (a b : I → V)
    (hcompRep : ∀ c, comp (rep c) = c)
    (hsame : ∀ i, comp (a i) = comp (b i))
    (hne : ∀ i, a i ≠ b i) (i : I) :
    {v : V // v ∉ Set.range rep} :=
  ⟨booleanEqualityConstraintChosen rep comp a b i,
    booleanEqualityConstraintChosen_not_mem_range rep comp hcompRep a b hsame hne i⟩

/-- If each constraint `(a i, b i)` joins two distinct vertices of the same component and `a` is
injective, then `|I| ≤ 2 (|V| - |C|)`, where `C` is the set of components: each constraint is
charged to a non-representative vertex, and each such vertex is charged at most twice. -/
lemma booleanEqualityConstraint_card_le_twice_sub_card {V C I : Type*}
    [Fintype V] [Fintype C] [Fintype I]
    (rep : C → V) (comp : V → C)
    (hcompRep : ∀ c, comp (rep c) = c)
    (a b : I → V) (hainj : Function.Injective a)
    (hsame : ∀ i, comp (a i) = comp (b i))
    (hne : ∀ i, a i ≠ b i) :
    Fintype.card I ≤ 2 * (Fintype.card V - Fintype.card C) := by
  classical
  let f : I → {v : V // v ∉ Set.range rep} :=
    booleanEqualityConstraintChosenSubtype rep comp a b hcompRep hsame hne
  have hfib : ∀ v ∈ Finset.image f (Finset.univ : Finset I),
      ((Finset.univ : Finset I).filter (fun i => f i = v)).card ≤ 2 := by
    intro v hv
    simpa [f, booleanEqualityConstraintChosenSubtype, Subtype.ext_iff] using
      (booleanEqualityConstraintChosen_fiber_card_le_two
        rep comp a b v.1 hainj hsame)
  have hcard :
      (Finset.univ : Finset I).card ≤
        2 * (Finset.image f (Finset.univ : Finset I)).card :=
    Finset.card_le_mul_card_image (Finset.univ : Finset I) 2 hfib
  have himage :
      (Finset.image f (Finset.univ : Finset I)).card ≤
        Fintype.card {v : V // v ∉ Set.range rep} := by
    calc
      (Finset.image f (Finset.univ : Finset I)).card ≤
          (Finset.univ : Finset {v : V // v ∉ Set.range rep}).card :=
        Finset.card_le_card (by
          intro v hv
          exact Finset.mem_univ _)
      _ = Fintype.card {v : V // v ∉ Set.range rep} := Finset.card_univ
  have hrange :
      Fintype.card {x : V // x ∈ Set.range rep} = Fintype.card C :=
    (Fintype.card_congr
      (Equiv.ofInjective rep
        (booleanEqualityConstraintRep_injective rep comp hcompRep))).symm
  have hcomp :
      Fintype.card {v : V // v ∉ Set.range rep} =
        Fintype.card V - Fintype.card C := by
    rw [Fintype.card_subtype_compl, hrange]
  calc
    Fintype.card I = (Finset.univ : Finset I).card := (Finset.card_univ).symm
    _ ≤ 2 * (Finset.image f (Finset.univ : Finset I)).card := hcard
    _ ≤ 2 * Fintype.card {v : V // v ∉ Set.range rep} :=
      Nat.mul_le_mul_left 2 himage
    _ = 2 * (Fintype.card V - Fintype.card C) := by rw [hcomp]

/-- The Boolean assignment `x` is constant along every edge of `G`. -/
def booleanEqualityConstraintEdgeConstant {V : Type*}
    (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → x u = x v

lemma booleanEqualityConstraint_graph_adj_iff {V I : Type*}
    [Fintype I] (a b : I → V) (x y : V) :
    (⨆ i, SimpleGraph.edge (a i) (b i)).Adj x y ↔
      ∃ i, (x = a i ∧ y = b i ∨ x = b i ∧ y = a i) ∧ x ≠ y := by
  simp [SimpleGraph.iSup_adj, SimpleGraph.edge_adj]

lemma booleanEqualityConstraint_edgeConstant_path {V : Type*}
    {G : SimpleGraph V} (x : V → Bool)
    (hx : booleanEqualityConstraintEdgeConstant G x) :
    ∀ (u v : V) (p : G.Walk u v), p.IsPath → x u = x v := by
  intro u v p
  induction p using SimpleGraph.Walk.rec with
  | nil =>
      intro
      rfl
  | @cons u v w h p ih =>
      intro hp
      exact (hx h).trans (ih hp.of_cons)

/-- Boolean assignments constant along the edges of `G` correspond to Boolean functions on the
connected components of `G`. -/
noncomputable def booleanEqualityConstraint_componentsEquiv {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    {x : V → Bool // booleanEqualityConstraintEdgeConstant G x} ≃
      (G.ConnectedComponent → Bool) where
  toFun x := SimpleGraph.ConnectedComponent.lift x.1
    (booleanEqualityConstraint_edgeConstant_path x.1 x.2)
  invFun y := ⟨(fun v => y (G.connectedComponentMk v)), by
    intro u v huv
    exact congrArg y (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv)⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    dsimp
  right_inv y := by
    funext c
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hvc : G.connectedComponentMk v = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv
    calc
      SimpleGraph.ConnectedComponent.lift _ _ c =
          SimpleGraph.ConnectedComponent.lift _ _ (G.connectedComponentMk v) :=
        congrArg _ hvc.symm
      _ = y (G.connectedComponentMk v) :=
        SimpleGraph.ConnectedComponent.lift_mk
      _ = y c := congrArg y hvc

lemma booleanEqualityConstraint_card_edgeConstant {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    [DecidablePred (booleanEqualityConstraintEdgeConstant G)] :
    Fintype.card {x : V → Bool //
      booleanEqualityConstraintEdgeConstant G x} =
      2 ^ Fintype.card G.ConnectedComponent := by
  rw [Fintype.card_congr booleanEqualityConstraint_componentsEquiv,
    Fintype.card_fun, Fintype.card_bool]

/-- If `a` is injective and `a i ≠ b i` for every `i`, a uniformly random `x : V → Bool`
satisfies `x (a i) = x (b i)` for all `i` with probability at most `2^(-|I| / 2)`. -/
theorem booleanEqualityConstraint_avg_le {V I : Type*}
    [Fintype V] [Fintype I] [DecidableEq V] (a b : I → V)
    (hainj : Function.Injective a) (hne : ∀ i, a i ≠ b i) :
    Probability.avg (fun x : V → Bool =>
      if ∀ i, x (a i) = x (b i) then (1 : ℝ) else 0) ≤
      Real.rpow (2 : ℝ) (-((Fintype.card I : ℝ) / 2)) := by
  classical
  let G : SimpleGraph V := ⨆ i, SimpleGraph.edge (a i) (b i)
  let : DecidableRel G.Adj := Classical.decRel _
  let : DecidableEq G.ConnectedComponent := Classical.decEq _
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let : DecidablePred (booleanEqualityConstraintEdgeConstant G) := Classical.decPred _
  have hcompRep : ∀ c : G.ConnectedComponent,
      G.connectedComponentMk (c.nonempty_supp.some) = c := by
    intro c
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mp
      c.nonempty_supp.some_mem
  have hcardcomp : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
    apply Fintype.card_le_of_surjective G.connectedComponentMk
    intro c
    exact ⟨c.nonempty_supp.some, hcompRep c⟩
  have hcardIndex :
      Fintype.card I ≤ 2 *
        (Fintype.card V - Fintype.card G.ConnectedComponent) := by
    apply booleanEqualityConstraint_card_le_twice_sub_card
      (fun c : G.ConnectedComponent => c.nonempty_supp.some)
      G.connectedComponentMk hcompRep a b hainj
    · intro i
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (by
          simpa [G] using
            (booleanEqualityConstraint_graph_adj_iff a b (a i) (b i)).2
              ⟨i, Or.inl ⟨rfl, rfl⟩, hne i⟩)
    · exact hne
  have hreal :
      (Fintype.card I : ℝ) / 2 ≤
        (Fintype.card V : ℝ) - Fintype.card G.ConnectedComponent := by
    have hcast :
        (Fintype.card I : ℝ) ≤
          2 * ((Fintype.card V : ℝ) - Fintype.card G.ConnectedComponent) := by
      rw [← Nat.cast_sub hcardcomp]
      exact_mod_cast hcardIndex
    linarith
  rw [Probability.avg_dite_indicator]
  have hcardSupport :
      Fintype.card {x : V → Bool // ∀ i, x (a i) = x (b i)} =
        2 ^ Fintype.card G.ConnectedComponent := by
    have hforward :
        ∀ x : {x : V → Bool // ∀ i, x (a i) = x (b i)},
          booleanEqualityConstraintEdgeConstant G x.1 := by
      intro x u v huv
      have hraw : (⨆ i, SimpleGraph.edge (a i) (b i)).Adj u v := by
        simpa [G] using huv
      obtain ⟨i, hior, hneuv⟩ :=
        (booleanEqualityConstraint_graph_adj_iff a b u v).mp hraw
      rcases hior with hleft | hright
      · rcases hleft with ⟨hua, hvb⟩
        rw [hua, hvb]
        exact x.2 i
      · rcases hright with ⟨hvb, hua⟩
        rw [hvb, hua]
        exact (x.2 i).symm
    have hback :
        ∀ x : {x : V → Bool // booleanEqualityConstraintEdgeConstant G x},
          ∀ i, x.1 (a i) = x.1 (b i) := by
      intro x i
      have hi : G.Adj (a i) (b i) := by
        simpa [G] using
          (booleanEqualityConstraint_graph_adj_iff a b (a i) (b i)).2
            ⟨i, Or.inl ⟨rfl, rfl⟩, hne i⟩
      exact x.2 hi
    let hequiv :
        {x : V → Bool // ∀ i, x (a i) = x (b i)} ≃
          {x : V → Bool // booleanEqualityConstraintEdgeConstant G x} :=
      { toFun := fun x => ⟨x.1, hforward x⟩
        invFun := fun x => ⟨x.1, hback x⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    rw [Fintype.card_congr hequiv,
      booleanEqualityConstraint_card_edgeConstant]
  have hratio :
      ((Finset.univ.filter (fun x : V → Bool =>
          ∀ i, x (a i) = x (b i))).card : ℝ) /
          (Fintype.card (V → Bool) : ℝ) =
        Real.rpow (2 : ℝ)
          ((Fintype.card G.ConnectedComponent : ℝ) - Fintype.card V) := by
    rw [← Slice.card_subtype_eq_card_filter, hcardSupport,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    exact (Real.rpow_sub (by norm_num) _ _).symm
  rw [hratio]
  apply Real.rpow_le_rpow_of_exponent_le
  · norm_num
  · linarith

end
end Slice.LowDegreeTest
