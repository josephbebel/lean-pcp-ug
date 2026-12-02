import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Card
import Games.Unique.Basic

/-!
# Rich 2-to-1 games

Reference: Mark Braverman, Subhash Khot, Dor Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141.

The paper's main result (Theorem 1.8) is that the Rich 2-to-1 Games Conjecture is equivalent to
the Unique Games Conjecture (UGC).  A Rich 2-to-1 game is a 2-to-1 game with the extra structure
that, at every left vertex, the induced distribution on the constraint map is uniform over all
2-to-1 maps, equivalently uniform over all partitions of `Σ_L` into pairs.  The richness gives the
long code a relaxed *sub-code covering* property (the paper's Lemma 1.10), which is the technical
reason the conjecture is strong enough to recover UGC.

This file gives the `d`-to-1 structure and the richness condition, with their elementary
consequences.
-/

namespace UniqueGames.RichGames

open Games
open scoped BigOperators

noncomputable section

variable {LabL LabR : Type*} [Fintype LabL] [Fintype LabR] [DecidableEq LabR]

/-- **A `d`-to-1 map** (TR19-141 §1.1): every right label has exactly `d` preimages. -/
def IsDToOne (d : ℕ) (π : LabL → LabR) : Prop :=
  ∀ b : LabR, (Finset.univ.filter fun a => π a = b).card = d

/-- 2-to-1 maps: the constraint maps of a 2-to-1 game.  Equivalently, partitions of `Σ_L` into
pairs indexed by `Σ_R`. -/
abbrev IsTwoToOne (π : LabL → LabR) : Prop := IsDToOne 2 π

/-- **Alphabet sizes in a `d`-to-1 game**: `|Σ_L| = d · |Σ_R|`.

Double counting: the fibres of `π` partition `Σ_L` and each has size `d`. -/
theorem card_eq_of_isDToOne {d : ℕ} {π : LabL → LabR} (h : IsDToOne d π) :
    Fintype.card LabL = d * Fintype.card LabR := by
  classical
  have hpart :
      (Finset.univ : Finset LabL).card =
        ∑ b : LabR, (Finset.univ.filter fun a => π a = b).card :=
    Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (π a))
  rw [Finset.card_univ] at hpart
  rw [hpart, Finset.sum_congr rfl (fun b _ => h b), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- In particular a 2-to-1 game has `|Σ_L| = 2 |Σ_R|`. -/
theorem card_eq_two_mul_of_isTwoToOne {π : LabL → LabR} (h : IsTwoToOne π) :
    Fintype.card LabL = 2 * Fintype.card LabR :=
  card_eq_of_isDToOne h

omit [Fintype LabR] in
/-- **1-to-1 is the same as bijective** — the `d = 1` case of the `d`-to-1 hierarchy is exactly
the Unique Games case. -/
theorem isDToOne_one_iff_bijective {π : LabL → LabR} :
    IsDToOne 1 π ↔ Function.Bijective π := by
  classical
  constructor
  · intro h
    have hsurj : Function.Surjective π := by
      intro b
      have hcard := h b
      have hne : (Finset.univ.filter fun a => π a = b).Nonempty := by
        rw [← Finset.card_pos, hcard]
        norm_num
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    refine ⟨?_, hsurj⟩
    intro a₁ a₂ ha
    by_contra hne
    have hsub : ({a₁, a₂} : Finset LabL) ⊆ Finset.univ.filter fun a => π a = π a₁ := by
      intro a hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · simp [h1]
      · rw [Finset.mem_singleton] at h2
        simp [h2, ha]
    have h2 : 2 ≤ (Finset.univ.filter fun a => π a = π a₁).card := by
      calc (2 : ℕ) = ({a₁, a₂} : Finset LabL).card := by
            rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
        _ ≤ _ := Finset.card_le_card hsub
    rw [h (π a₁)] at h2
    omega
  · intro h b
    have : (Finset.univ.filter fun a => π a = b) = {Function.surjInv h.2 b} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ha
        apply h.1
        rw [ha, Function.surjInv_eq h.2 b]
      · intro ha
        rw [ha, Function.surjInv_eq h.2 b]
    rw [this, Finset.card_singleton]

/-! ## Graphs of maps

A projection constraint is the graph of its projection map.  `graphOf` records that as the
`Finset (Σ_L × Σ_R)` a `LabelCover` edge carries. -/

/-- The graph of a map, as the constraint `Finset` a `LabelCover` edge would carry. -/
def graphOf {LA LB : Type*} [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]
    (π : LA → LB) : Finset (LA × LB) :=
  Finset.univ.filter fun ab => π ab.1 = ab.2

@[simp]
theorem mem_graphOf {LA LB : Type*} [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]
    {π : LA → LB} {ab : LA × LB} : ab ∈ graphOf π ↔ π ab.1 = ab.2 := by
  simp [graphOf]

/-- A constraint determines its projection map: `graphOf` is injective.

This is what makes the richness condition of `IsRichLocal` a condition on *maps* rather than on
constraint sets. -/
theorem graphOf_injective {LA LB : Type*} [Fintype LA] [Fintype LB] [DecidableEq LA]
    [DecidableEq LB] : Function.Injective (graphOf (LA := LA) (LB := LB)) := by
  intro π₁ π₂ h
  funext a
  have h2 : ((a, π₁ a) : LA × LB) ∈ graphOf π₂ := by rw [← h]; simp
  simp only [mem_graphOf] at h2
  exact h2.symm

/-- A `Finset` constraint that is the graph of a map determines that map. -/
theorem eq_graphOf_iff {LA LB : Type*} [Fintype LA] [Fintype LB] [DecidableEq LA]
    [DecidableEq LB] {π : LA → LB} {C : Finset (LA × LB)} :
    C = graphOf π ↔ ∀ a b, (a, b) ∈ C ↔ π a = b := by
  constructor
  · rintro rfl a b; simp
  · intro h; ext ab; rw [mem_graphOf]; exact h ab.1 ab.2

/-! ## Richness

TR19-141 Definition 1.5: an instance of Rich 2-to-1 Games is a 2-to-1 game in which, for
every left vertex `u`, the distribution `𝒫(u)` on the constraint map, induced by picking a random
edge at `u`, is uniform over all partitions of `Σ_L` into pairs, i.e. over all 2-to-1 maps.

The uniformity is stated here as: every 2-to-1 map is hit with the same probability. -/

variable {L R : Type*} [Fintype L] [Fintype R]

/-- **The richness condition.**  For every left vertex, the constraint map induced by a random
incident edge is uniformly distributed over all 2-to-1 maps `Σ_L → Σ_R`.

Recorded as "any two 2-to-1 maps are equally likely", which is what the sub-code covering argument
of TR19-141 §1.2 uses. -/
def IsRichLocal (mapAt : L → R → (LabL → LabR)) (edgeAt : L → R → ℝ) : Prop :=
  ∀ u : L, ∀ π₁ π₂ : LabL → LabR, IsTwoToOne π₁ → IsTwoToOne π₂ →
    (∑ v : R, if mapAt u v = π₁ then edgeAt u v else 0) =
      (∑ v : R, if mapAt u v = π₂ then edgeAt u v else 0)

end

end UniqueGames.RichGames
