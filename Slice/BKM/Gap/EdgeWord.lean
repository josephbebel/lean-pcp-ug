import Slice.BKM.Gap.Compression

/-!
# Edges as balanced words over the six ordered colour pairs

This file identifies BKM edges with balanced words over the six ordered off-diagonal colour pairs
(`edgeWordEquiv`), the structural fact behind step 2 (the `k`-draws model) of the §6 argument.
`IsBKMEdge` says that each ordered pair `(a,b)`, `a ≠ b`, occurs on exactly `n` coordinates, and on
an edge every coordinate changes colour, so

`i ↦ (x i, y i)`

is a word in the six pair-types using each exactly `n` times; `x` and `y` are recovered as its two
coordinate projections.

Consequently the `k` pair-types seen on a fixed set `J` of `k` coordinates are exactly `k` draws
*without replacement* from the population with `n` tokens of each of the six types, which is the
model in which §5's two-coordinate contraction lemma is stated.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- A word assigning to each coordinate an ordered pair of distinct colours, using each of the six
ordered pairs exactly `n` times. -/
def EdgeWord (n : ℕ) : Type :=
  {π : Fin (6 * n) → Fin 3 × Fin 3 //
    (∀ i, (π i).1 ≠ (π i).2) ∧
      ∀ a b : Fin 3, a ≠ b →
        (Finset.univ.filter (fun i => π i = (a, b))).card = n}

instance instFintypeEdgeWord {n : ℕ} : Fintype (EdgeWord n) := by
  classical
  exact Subtype.fintype _

instance instDecidableEqEdgeWord {n : ℕ} : DecidableEq (EdgeWord n) := by
  classical
  infer_instance

/-- The first projection of an edge word. -/
def EdgeWord.fst {n : ℕ} (π : EdgeWord n) : Fin (6 * n) → Fin 3 := fun i => (π.1 i).1

/-- The second projection of an edge word. -/
def EdgeWord.snd {n : ℕ} (π : EdgeWord n) : Fin (6 * n) → Fin 3 := fun i => (π.1 i).2

/-- Each colour occupies `2n` coordinates in the first projection: it is the union of the two
pair-types beginning with that colour. -/
lemma EdgeWord.card_fst (n : ℕ) (π : EdgeWord n) (a : Fin 3) :
    (Finset.univ.filter (fun i => π.fst i = a)).card = 2 * n := by
  classical
  obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hsplit : (Finset.univ.filter (fun i => π.fst i = a))
      = (Finset.univ.filter (fun i => π.1 i = (a, b)))
        ∪ (Finset.univ.filter (fun i => π.1 i = (a, c))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hi
      have hne := π.2.1 i
      have h1 : (π.1 i).1 = a := hi
      have h2 : (π.1 i).2 = b ∨ (π.1 i).2 = c := by
        have : (π.1 i).2 ≠ a := by
          intro hcon
          exact hne (by rw [h1, hcon])
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          revert this hb hc hbc <;>
          · intro _ _ _ _
            omega
      rcases h2 with h2 | h2
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    · rintro (hi | hi) <;> · show (π.1 i).1 = a; rw [hi]
  have hdisj : Disjoint (Finset.univ.filter (fun i => π.1 i = (a, b)))
      (Finset.univ.filter (fun i => π.1 i = (a, c))) := by
    refine Finset.disjoint_left.mpr (fun i hi hi' => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [hi] at hi'
    exact hbc (by simpa using hi')
  rw [hsplit, Finset.card_union_of_disjoint hdisj, π.2.2 a b hb, π.2.2 a c hc]
  ring

/-- Each colour occupies `2n` coordinates in the second projection. -/
lemma EdgeWord.card_snd (n : ℕ) (π : EdgeWord n) (a : Fin 3) :
    (Finset.univ.filter (fun i => π.snd i = a)).card = 2 * n := by
  classical
  obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hsplit : (Finset.univ.filter (fun i => π.snd i = a))
      = (Finset.univ.filter (fun i => π.1 i = (b, a)))
        ∪ (Finset.univ.filter (fun i => π.1 i = (c, a))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hi
      have hne := π.2.1 i
      have h2 : (π.1 i).2 = a := hi
      have h1 : (π.1 i).1 = b ∨ (π.1 i).1 = c := by
        have : (π.1 i).1 ≠ a := by
          intro hcon
          exact hne (by rw [h2, hcon])
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          revert this hb hc hbc <;>
          · intro _ _ _ _
            omega
      rcases h1 with h1 | h1
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    · rintro (hi | hi) <;> · show (π.1 i).2 = a; rw [hi]
  have hdisj : Disjoint (Finset.univ.filter (fun i => π.1 i = (b, a)))
      (Finset.univ.filter (fun i => π.1 i = (c, a))) := by
    refine Finset.disjoint_left.mpr (fun i hi hi' => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [hi] at hi'
    exact hbc (by simpa using hi')
  rw [hsplit, Finset.card_union_of_disjoint hdisj, π.2.2 b a (Ne.symm hb),
    π.2.2 c a (Ne.symm hc)]
  ring

/-- The first projection of an edge word, as a vertex of the multislice. -/
def EdgeWord.left {n : ℕ} (π : EdgeWord n) : MultiSlice n :=
  ⟨π.fst, fun a => EdgeWord.card_fst n π a⟩

/-- The second projection of an edge word, as a vertex of the multislice. -/
def EdgeWord.right {n : ℕ} (π : EdgeWord n) : MultiSlice n :=
  ⟨π.snd, fun a => EdgeWord.card_snd n π a⟩

/-- The two projections of an edge word are BKM-adjacent. -/
lemma EdgeWord.isBKMEdge {n : ℕ} (π : EdgeWord n) :
    IsBKMEdge n (EdgeWord.left π).1 (EdgeWord.right π).1 := by
  classical
  intro a b hab
  have : (Finset.univ.filter (fun i => (EdgeWord.left π).1 i = a ∧ (EdgeWord.right π).1 i = b))
      = Finset.univ.filter (fun i => π.1 i = (a, b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro hi
      exact ⟨by show (π.1 i).1 = a; rw [hi], by show (π.1 i).2 = b; rw [hi]⟩
  rw [this]
  exact π.2.2 a b hab

/-- Conversely, an edge determines an edge word. -/
def edgeToWord {n : ℕ} (x y : MultiSlice n) (hxy : IsBKMEdge n x.1 y.1) :
    EdgeWord n :=
  ⟨fun i => (x.1 i, y.1 i), by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · exact isBKMEdge_ne_coord hxy i
    · have : (Finset.univ.filter (fun i => ((x.1 i, y.1 i) : Fin 3 × Fin 3) = (a, b)))
          = Finset.univ.filter (fun i => x.1 i = a ∧ y.1 i = b) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      rw [this]
      exact hxy a b hab⟩

@[simp] lemma edgeToWord_left {n : ℕ} (x y : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1) : (edgeToWord x y hxy).left = x := rfl

@[simp] lemma edgeToWord_right {n : ℕ} (x y : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1) : (edgeToWord x y hxy).right = y := rfl

/-- **Edges are exactly balanced words over the six ordered colour pairs.** -/
def edgeWordEquiv (n : ℕ) :
    {e : MultiSlice n × MultiSlice n // IsBKMEdge n e.1.1 e.2.1} ≃ EdgeWord n where
  toFun e := edgeToWord e.1.1 e.1.2 e.2
  invFun π := ⟨(EdgeWord.left π, EdgeWord.right π), EdgeWord.isBKMEdge π⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, hxy⟩
    apply Subtype.ext
    exact Prod.ext rfl rfl
  right_inv := by
    intro π
    apply Subtype.ext
    funext i
    exact Prod.ext rfl rfl

end Slice.BKM.Gap
