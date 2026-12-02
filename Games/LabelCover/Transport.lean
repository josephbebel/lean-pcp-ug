import Games.LabelCover.Basic
import Mathlib.Tactic

/-!
# Transposing and transporting label-cover instances

Two structural operations on `LabelCover`.  Both preserve `value` on the nose and therefore
`optValue`.

* `Games.LabelCover.transpose`: swap the two sides,
  `LabelCover A B LA LB ↦ LabelCover B A LB LA`, with edges reversed and every constraint's pairs
  reversed.  This reconciles the two conventions for a projection game:
  `Games.ProjectionGame X Y A B` has `proj : X → Y → B → A`, so presenting one as a label cover
  puts the *determining* side second, while Definition 1.1 of ECCC TR26-179 (*On the Hardness of
  4-to-1 Games with Perfect Completeness*; `Hardness.FourToOne.IsProjectionConstraint`) puts it
  first.  `isProjection_transpose` states that transposing turns one into the other.

* `Games.LabelCover.congr`: transport along equivalences of all four types.  This turns a label
  cover over abstract finite types into one over `Fin`s, as `UniqueGames.DKKMS.BundledGame`
  requires.
-/

open Finset

namespace Games.LabelCover

/-! ## Two `Finset` image lemmas -/

theorem mem_image_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset (α × β)} {p : β × α} : p ∈ s.image Prod.swap ↔ p.swap ∈ s := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    simpa using hq
  · intro h
    exact Finset.mem_image.2 ⟨p.swap, h, by simp⟩

theorem mem_image_equivProd {α β α' β' : Type*} [DecidableEq α'] [DecidableEq β']
    (f : α ≃ α') (g : β ≃ β') {s : Finset (α × β)} {p : α' × β'} :
    p ∈ s.image (fun e => (f e.1, g e.2)) ↔ (f.symm p.1, g.symm p.2) ∈ s := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    simpa using hq
  · intro h
    exact Finset.mem_image.2 ⟨(f.symm p.1, g.symm p.2), h, by simp⟩

theorem injective_equivProd {α β α' β' : Type*} (f : α ≃ α') (g : β ≃ β') :
    Function.Injective (fun e : α × β => (f e.1, g e.2)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
  exact Prod.ext (f.injective h1) (g.injective h2)

noncomputable section

variable {A B LA LB : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]

/-- The optimal value dominates every assignment's value.  (`le_ciSup` needs the range of `value`
to be bounded above, which `value_le_one` supplies.) -/
theorem value_le_optValue (G : LabelCover A B LA LB) (c : Assignment G) :
    G.value c ≤ G.optValue :=
  le_ciSup ⟨1, by rintro v ⟨c', rfl⟩; exact G.value_le_one c'⟩ c

/-! ## Transpose -/

/-- **The transpose of a label-cover instance**: swap the two vertex sides, the two alphabets, the
edge orientation and every constraint's pairs. -/
def transpose (G : LabelCover A B LA LB) : LabelCover B A LB LA where
  edges := G.edges.image Prod.swap
  constraint := fun e => (G.constraint e.swap).image Prod.swap
  edges_nonempty := G.edges_nonempty.image _

@[simp]
theorem mem_edges_transpose (G : LabelCover A B LA LB) {e : B × A} :
    e ∈ G.transpose.edges ↔ e.swap ∈ G.edges := mem_image_swap

theorem card_edges_transpose (G : LabelCover A B LA LB) :
    G.transpose.edges.card = G.edges.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

/-- **Transposing reverses the constraint pairs:** `(b, a)` lies in the transposed constraint at
`e.swap` iff `(a, b)` lies in the original constraint at `e`. -/
theorem mem_constraint_transpose (G : LabelCover A B LA LB) (e : A × B) (a : LA) (b : LB) :
    (b, a) ∈ G.transpose.constraint e.swap ↔ (a, b) ∈ G.constraint e := by
  show (b, a) ∈ (G.constraint e.swap.swap).image Prod.swap ↔ _
  rw [Prod.swap_swap, mem_image_swap]
  rfl

/-- **Transposing turns a `ProjectionGame`-shaped constraint into a Definition 1.1-shaped one.**
`{(a, b) | f b = a}` on `LA × LB` becomes `{(b, a) | f b = a}` on `LB × LA`, which is the graph of
`f` read forwards. -/
theorem isProjection_transpose {G : LabelCover A B LA LB} {f : LB → LA} {e : A × B}
    (hf : ∀ a b, (a, b) ∈ G.constraint e ↔ f b = a) (x : LB) (y : LA) :
    (x, y) ∈ G.transpose.constraint e.swap ↔ f x = y :=
  (mem_constraint_transpose G e y x).trans (hf y x)

/-- The corresponding assignment of the transpose. -/
def Assignment.transpose {G : LabelCover A B LA LB} (c : Assignment G) :
    Assignment G.transpose :=
  ⟨c.labelB, c.labelA⟩

/-- The assignment of `G` corresponding to an assignment of its transpose. -/
def Assignment.ofTranspose {G : LabelCover A B LA LB} (c : Assignment G.transpose) :
    Assignment G :=
  ⟨c.labelB, c.labelA⟩

/-- Assignments of a label cover and of its transpose are the same data. -/
def assignmentTransposeEquiv (G : LabelCover A B LA LB) :
    Assignment G ≃ Assignment G.transpose where
  toFun := Assignment.transpose
  invFun := Assignment.ofTranspose
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem satisfies_transpose (G : LabelCover A B LA LB) (c : Assignment G) (e : A × B) :
    G.transpose.satisfies c.transpose e.swap ↔ G.satisfies c e := by
  show ((c.labelB e.2, c.labelA e.1) ∈ (G.constraint e.swap.swap).image Prod.swap) ↔ _
  rw [Prod.swap_swap, mem_image_swap]
  rfl

theorem numSatisfied_transpose (G : LabelCover A B LA LB) (c : Assignment G) :
    G.transpose.numSatisfied c.transpose = G.numSatisfied c := by
  classical
  unfold numSatisfied
  refine Finset.card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hmem, hsat⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨mem_edges_transpose G |>.1 hmem, ?_⟩
    have := (satisfies_transpose G c e.swap).1 (by rwa [Prod.swap_swap])
    exact this
  · intro e he
    obtain ⟨hmem, hsat⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨mem_edges_transpose G |>.2 (by rwa [Prod.swap_swap]), ?_⟩
    exact (satisfies_transpose G c e).2 hsat
  · intro e _; exact Prod.swap_swap e
  · intro e _; exact Prod.swap_swap e

theorem value_transpose (G : LabelCover A B LA LB) (c : Assignment G) :
    G.transpose.value c.transpose = G.value c := by
  unfold value
  rw [numSatisfied_transpose, card_edges_transpose]

/-- **The transpose has the same optimal value.** -/
theorem optValue_transpose (G : LabelCover A B LA LB) : G.transpose.optValue = G.optValue := by
  have hrange : Set.range (fun c' : Assignment G.transpose => G.transpose.value c')
      = Set.range (fun c : Assignment G => G.value c) := by
    ext v
    constructor
    · rintro ⟨c', rfl⟩
      exact ⟨Assignment.ofTranspose c', (value_transpose G (Assignment.ofTranspose c')).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c.transpose, value_transpose G c⟩
  unfold optValue iSup
  rw [hrange]

/-! ## Transport along equivalences -/

variable {A' B' LA' LB' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype LA'] [Fintype LB'] [DecidableEq LA'] [DecidableEq LB']

/-- **Transport a label cover along equivalences of all four types.**  Relabelling the vertices
and the alphabets changes nothing about the instance; this is what puts an instance over abstract
finite types into the `Fin`-indexed form `UniqueGames.DKKMS.BundledGame` requires. -/
def congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') : LabelCover A' B' LA' LB' where
  edges := G.edges.image fun e => (eA e.1, eB e.2)
  constraint := fun e =>
    (G.constraint (eA.symm e.1, eB.symm e.2)).image fun p => (eLA p.1, eLB p.2)
  edges_nonempty := G.edges_nonempty.image _

@[simp]
theorem mem_edges_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') {e : A' × B'} :
    e ∈ (G.congr eA eB eLA eLB).edges ↔ (eA.symm e.1, eB.symm e.2) ∈ G.edges :=
  mem_image_equivProd eA eB

theorem card_edges_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') : (G.congr eA eB eLA eLB).edges.card = G.edges.card :=
  Finset.card_image_of_injective _ (injective_equivProd eA eB)

theorem mem_constraint_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B')
    (eLA : LA ≃ LA') (eLB : LB ≃ LB') (e : A × B) (a : LA') (b : LB') :
    (a, b) ∈ (G.congr eA eB eLA eLB).constraint (eA e.1, eB e.2)
      ↔ (eLA.symm a, eLB.symm b) ∈ G.constraint e := by
  show (a, b) ∈ (G.constraint (eA.symm (eA e.1), eB.symm (eB e.2))).image
      (fun p => (eLA p.1, eLB p.2)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mem_image_equivProd]

/-- **Transport carries a projection constraint to a projection constraint**, with the map
conjugated by the alphabet equivalences. -/
theorem isProjection_congr {G : LabelCover A B LA LB} (eA : A ≃ A') (eB : B ≃ B')
    (eLA : LA ≃ LA') (eLB : LB ≃ LB') {f : LA → LB} {e : A × B}
    (hf : ∀ a b, (a, b) ∈ G.constraint e ↔ f a = b) (x : LA') (y : LB') :
    (x, y) ∈ (G.congr eA eB eLA eLB).constraint (eA e.1, eB e.2)
      ↔ eLB (f (eLA.symm x)) = y := by
  rw [mem_constraint_congr, hf]
  constructor
  · intro h; rw [h, Equiv.apply_symm_apply]
  · intro h; rw [← h, Equiv.symm_apply_apply]

/-- The corresponding assignment of a transported instance. -/
def Assignment.congr {G : LabelCover A B LA LB} (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') (c : Assignment G) : Assignment (G.congr eA eB eLA eLB) :=
  ⟨fun x => eLA (c.labelA (eA.symm x)), fun y => eLB (c.labelB (eB.symm y))⟩

/-- The assignment of `G` corresponding to an assignment of a transported instance. -/
def Assignment.ofCongr {G : LabelCover A B LA LB} (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') (c : Assignment (G.congr eA eB eLA eLB)) : Assignment G :=
  ⟨fun x => eLA.symm (c.labelA (eA x)), fun y => eLB.symm (c.labelB (eB y))⟩

theorem satisfies_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') (c : Assignment G) (e : A × B) :
    (G.congr eA eB eLA eLB).satisfies (Assignment.congr eA eB eLA eLB c) (eA e.1, eB e.2)
      ↔ G.satisfies c e := by
  show (eLA (c.labelA (eA.symm (eA e.1))), eLB (c.labelB (eB.symm (eB e.2))))
      ∈ (G.congr eA eB eLA eLB).constraint (eA e.1, eB e.2) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mem_constraint_congr,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem numSatisfied_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') (c : Assignment G) :
    (G.congr eA eB eLA eLB).numSatisfied (Assignment.congr eA eB eLA eLB c)
      = G.numSatisfied c := by
  classical
  unfold numSatisfied
  refine Finset.card_bij' (fun e _ => (eA.symm e.1, eB.symm e.2))
    (fun e _ => (eA e.1, eB e.2)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hmem, hsat⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨(mem_edges_congr G eA eB eLA eLB).1 hmem, ?_⟩
    refine (satisfies_congr G eA eB eLA eLB c (eA.symm e.1, eB.symm e.2)).1 ?_
    simpa using hsat
  · intro e he
    obtain ⟨hmem, hsat⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨(mem_edges_congr G eA eB eLA eLB).2 (by simpa using hmem), ?_⟩
    exact (satisfies_congr G eA eB eLA eLB c e).2 hsat
  · intro e _; exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  · intro e _; exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

theorem value_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') (c : Assignment G) :
    (G.congr eA eB eLA eLB).value (Assignment.congr eA eB eLA eLB c) = G.value c := by
  unfold value
  rw [numSatisfied_congr, card_edges_congr]

/-- **Transport preserves the optimal value.** -/
theorem optValue_congr (G : LabelCover A B LA LB) (eA : A ≃ A') (eB : B ≃ B') (eLA : LA ≃ LA')
    (eLB : LB ≃ LB') : (G.congr eA eB eLA eLB).optValue = G.optValue := by
  have hround : ∀ c : Assignment (G.congr eA eB eLA eLB),
      Assignment.congr eA eB eLA eLB (Assignment.ofCongr eA eB eLA eLB c) = c := by
    intro c
    obtain ⟨la, lb⟩ := c
    simp [Assignment.congr, Assignment.ofCongr]
  have hrange : Set.range (fun c => (G.congr eA eB eLA eLB).value c)
      = Set.range (fun c : Assignment G => G.value c) := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨Assignment.ofCongr eA eB eLA eLB c, ?_⟩
      have h := value_congr G eA eB eLA eLB (Assignment.ofCongr eA eB eLA eLB c)
      rw [hround c] at h
      exact h.symm
    · rintro ⟨c, rfl⟩
      exact ⟨Assignment.congr eA eB eLA eLB c, value_congr G eA eB eLA eLB c⟩
  unfold optValue iSup
  rw [hrange]

end

end Games.LabelCover
