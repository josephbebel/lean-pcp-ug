import Probability.Average.Fubini
import Mathlib.Data.Set.Finite.Basic

/-!
# Robust locally testable codes: finite definitions and Tanner composition

This file formalizes the definitions in Section 2 of Ben-Sasson–Sudan,
*Robust Locally Testable Codes and Products of Codes* (arXiv:cs/0408066v1): words, relative
Hamming distance, distance to a code, ordered bipartite (Tanner) graphs, Tanner product codes and
robustness. It proves Lemma 4.1 (composition): composing two Tanner graphs gives the same code as
iterating the Tanner product, and multiplies the robustness parameters.

Words are functions on a finite index type. The distance from a word to the empty code is `0`
by the definition of `distanceToCode`; the paper applies the definition only to nonempty codes,
and the composition argument does not use the empty case.
-/

namespace PCP.RobustLTC
section

open scoped BigOperators

noncomputable section

/-- A word indexed by `Index` with symbols in `Alphabet`. -/
abbrev Word (Index Alphabet : Type*) := Index → Alphabet

variable {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
  [DecidableEq Index] [DecidableEq Alphabet]

/-- The (non-relative) Hamming distance between two finite words. -/
def hammingDistance (x y : Word Index Alphabet) : ℕ :=
  ((Finset.univ : Finset Index).filter fun i => x i ≠ y i).card

/-- Hamming distance divided by the word length. -/
def relativeDistance (x y : Word Index Alphabet) : ℝ :=
  (hammingDistance x y : ℝ) / (Fintype.card Index : ℝ)

omit [Fintype Alphabet] [DecidableEq Index] in
@[simp]
theorem hammingDistance_self (x : Word Index Alphabet) :
    hammingDistance x x = 0 := by
  simp [hammingDistance]

omit [Fintype Alphabet] [DecidableEq Index] in
theorem relativeDistance_nonneg (x y : Word Index Alphabet) :
    0 ≤ relativeDistance x y := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Minimum relative distance from a word to a code, the minimum taken over the codewords in the
finite word space; it is `0` when the code is empty. -/
noncomputable def distanceToCode (C : Set (Word Index Alphabet))
    (r : Word Index Alphabet) : ℝ := by
  classical
  exact
    let candidates :=
      (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C)
    if h : candidates.Nonempty then
      candidates.inf' h (fun c => relativeDistance r c)
    else 0

theorem distanceToCode_le {C : Set (Word Index Alphabet)}
    {r c : Word Index Alphabet} (hc : c ∈ C) :
    distanceToCode C r ≤ relativeDistance r c := by
  classical
  unfold distanceToCode
  dsimp
  have hmem :
      c ∈ (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C) := by
    simp [hc]
  split
  · next h =>
      exact Finset.inf'_le _ hmem
  · next h =>
      exact (h ⟨c, hmem⟩).elim

theorem distanceToCode_nonneg (C : Set (Word Index Alphabet))
    (r : Word Index Alphabet) :
    0 ≤ distanceToCode C r := by
  classical
  unfold distanceToCode
  dsimp
  split
  · next h =>
      apply Finset.le_inf' h
      intro c hc
      exact relativeDistance_nonneg _ _
  · next h => simp

/-- An ordered bipartite graph for a Tanner code: each right vertex has an ordered list of `t`
left neighbours. -/
structure OrderedBipartiteGraph (Left Right : Type*) (t : ℕ) where
  neighborhood : Right → Fin t → Left

namespace OrderedBipartiteGraph

/-- The local view of a received word at one right vertex. -/
def view {Left Right Alphabet : Type*}
    (G : OrderedBipartiteGraph Left Right t)
    (r : Word Left Alphabet) (j : Right) : Word (Fin t) Alphabet :=
  fun i => r (G.neighborhood j i)

/-- Composition of ordered bipartite graphs: if `G₁` gives each `Mid` vertex `D` neighbours in
`Left`, and `G₂` gives each `Right` vertex `d` positions in `Fin D`, the composite gives the vertex
`(j, j')` the neighbours `G₁.neighborhood j (G₂.neighborhood j' i)`. -/
def compose {Left Mid : Type*}
    (G₁ : OrderedBipartiteGraph Left Mid D)
    {Right : Type*}
    (G₂ : OrderedBipartiteGraph (Fin D) Right d) :
    OrderedBipartiteGraph Left (Mid × Right) d :=
  ⟨fun jr i => G₁.neighborhood jr.1 (G₂.neighborhood jr.2 i)⟩

end OrderedBipartiteGraph

/-- The Tanner product code of an ordered graph and a small code `C`: the words whose local view
at every right vertex lies in `C`. -/
def tannerProduct {Left Right Alphabet : Type*} [Fintype Right]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet)) : Set (Word Left Alphabet) :=
  {r | ∀ j, OrderedBipartiteGraph.view G r j ∈ C}

/-- The expected robustness of a word: the average, over a uniform right vertex, of the relative
distance of its local view from the small code. -/
def expectedRobustness {Left Right Alphabet : Type*}
    [Fintype Right] [Fintype Alphabet] [DecidableEq Alphabet]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet)) (r : Word Left Alphabet) : ℝ :=
  Probability.avg fun j => distanceToCode C (OrderedBipartiteGraph.view G r j)

/-- The pair `(G, C)` is `α`-robust: `0 ≤ α`, and for every word `r`, `α` times the distance of
`r` from the Tanner product code is at most the expected robustness of `r`. -/
def IsRobust {Left Right Alphabet : Type*}
    [Fintype Left] [Fintype Alphabet]
    [DecidableEq Left] [DecidableEq Alphabet]
    [Fintype Right] [Nonempty Right]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet)) (α : ℝ) : Prop :=
  0 ≤ α ∧
    ∀ r, α * distanceToCode (tannerProduct G C) r ≤ expectedRobustness G C r

/-- Iterated Tanner products are Tanner products of the composite graph:
`tannerProduct G₁ (tannerProduct G₂ C) = tannerProduct (G₁.compose G₂) C`. -/
theorem tannerProduct_comp {Left Mid Right Alphabet : Type*}
    [Fintype Mid] [Fintype Right]
    (G₁ : OrderedBipartiteGraph Left Mid D)
    (G₂ : OrderedBipartiteGraph (Fin D) Right d)
    (C : Set (Word (Fin d) Alphabet)) :
    tannerProduct G₁ (tannerProduct G₂ C) =
      tannerProduct (G₁.compose G₂) C := by
  ext r
  simp only [tannerProduct, Set.mem_ofPred_eq]
  constructor
  · intro hr jr
    change (fun i => r (G₁.neighborhood jr.1 (G₂.neighborhood jr.2 i))) ∈ C
    have h := hr jr.1 jr.2
    change (fun i => r (G₁.neighborhood jr.1 (G₂.neighborhood jr.2 i))) ∈ C at h
    exact h
  · intro hr j j'
    have h := hr (j, j')
    change (fun i => r (G₁.neighborhood j (G₂.neighborhood j' i))) ∈ C at h
    exact h

/-- Finite Fubini for the uniform average on a product of right-vertex types. -/
theorem avg_prod_eq_avg_right {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    Probability.avg f = Probability.avg (fun a : A => Probability.avg (fun b : B => f (a, b))) := by
  exact Probability.avg_prod_eq_avg_right f

/-- Lemma 4.1 (composition) of Ben-Sasson–Sudan: if `(G₁, tannerProduct G₂ C₂)` is
`α₁`-robust and `(G₂, C₂)` is `α₂`-robust, then `(G₁.compose G₂, C₂)` is `α₁ α₂`-robust. -/
theorem isRobust_comp {Left Mid Right Alphabet : Type*}
    [Fintype Left] [Fintype Alphabet] [Fintype Mid] [Nonempty Mid]
    [Fintype Right] [Nonempty Right]
    [DecidableEq Left] [DecidableEq Alphabet]
    (G₁ : OrderedBipartiteGraph Left Mid D)
    (G₂ : OrderedBipartiteGraph (Fin D) Right d)
    (C₂ : Set (Word (Fin d) Alphabet)) {α₁ α₂ : ℝ}
    (h₁ : IsRobust G₁ (tannerProduct G₂ C₂) α₁)
    (h₂ : IsRobust G₂ C₂ α₂) :
    IsRobust (G₁.compose G₂) C₂ (α₁ * α₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
  intro r
  have hpoint :
      ∀ j : Mid,
        α₂ * distanceToCode (tannerProduct G₂ C₂)
            (OrderedBipartiteGraph.view G₁ r j) ≤
          Probability.avg (fun j' : Right =>
            distanceToCode C₂
              (OrderedBipartiteGraph.view G₂
                (OrderedBipartiteGraph.view G₁ r j) j')) := by
    intro j
    simpa [expectedRobustness] using h₂.2
      (OrderedBipartiteGraph.view G₁ r j)
  have havg := Probability.avg_le_avg hpoint
  calc
    (α₁ * α₂) * distanceToCode
        (tannerProduct (G₁.compose G₂) C₂) r
        = α₂ * (α₁ * distanceToCode
            (tannerProduct G₁ (tannerProduct G₂ C₂)) r) := by
          rw [← tannerProduct_comp G₁ G₂ C₂]
          ring
    _ ≤ α₂ * expectedRobustness G₁ (tannerProduct G₂ C₂) r :=
      mul_le_mul_of_nonneg_left (h₁.2 r) h₂.1
    _ = Probability.avg (fun j : Mid =>
        α₂ * distanceToCode (tannerProduct G₂ C₂)
          (OrderedBipartiteGraph.view G₁ r j)) := by
      rw [expectedRobustness]
      exact (Probability.avg_mul_left α₂
        (fun j : Mid => distanceToCode (tannerProduct G₂ C₂)
          (OrderedBipartiteGraph.view G₁ r j))).symm
    _ ≤ Probability.avg (fun j : Mid =>
        Probability.avg (fun j' : Right =>
          distanceToCode C₂
            (OrderedBipartiteGraph.view G₂
              (OrderedBipartiteGraph.view G₁ r j) j'))) := havg
    _ = expectedRobustness (G₁.compose G₂) C₂ r := by
      rw [expectedRobustness]
      symm
      apply avg_prod_eq_avg_right

end
end
end PCP.RobustLTC
