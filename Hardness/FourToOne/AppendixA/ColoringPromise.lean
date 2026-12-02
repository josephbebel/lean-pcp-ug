import Hardness.FourToOne.AppendixA.HypergraphCore
import CslibFrontier.Computability.Complexity.Classes.Promise.Basic

/-!
# Disjointness of the hypergraph colouring promise

The one-edge hypergraph witnesses overlap of the two predicates when the
palette has fewer than two colours in the gap range `0 < ε ≤ 1`. The exact
condition below also covers thresholds outside that range.
-/

namespace Hardness.FourToOne

noncomputable section

/-- An injection from the Boolean palette transports a proper two-colouring. -/
theorem IsTwoColorable.not_noCaseOn {V C : Type*} {H : Hypergraph3 V}
    (h : IsTwoColorable H) (palette : Bool ↪ C) {ε : ℝ} (hε : 0 < ε) :
    ¬ NoCaseOn H C ε := by
  obtain ⟨f, hf⟩ := h
  intro hn
  have hproper : IsColoring H (palette ∘ f) :=
    fun e he hmono => hf e he fun x hx y hy => palette.injective (hmono x hx y hy)
  exact hε.not_ge ((monochromaticFraction_eq_zero_of_isColoring hproper) ▸ hn (palette ∘ f))

theorem IsTwoColorable.not_noCase {V : Type*} {H : Hypergraph3 V}
    (h : IsTwoColorable H) {c : ℕ} (hc : 2 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ¬ NoCase H c ε := by
  let palette : Bool ↪ Fin c :=
    ⟨fun b => ⟨b.toNat, by cases b <;> simp <;> omega⟩, by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      change x.toNat = y.toNat at hval
      cases x <;> cases y <;> simp_all⟩
  exact h.not_noCaseOn palette hε

namespace AppendixA

open Cslib.Complexity

/-- The 3-uniform hypergraph consisting of one triple. -/
def singleTriple : Hypergraph3 (Fin 3) where
  edges := {Finset.univ}
  card_eq_three := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst e
    simp

/-- The one-edge hypergraph as an input of the binary encoder. -/
def singleTripleBundle : BundledHypergraph3 := ⟨3, singleTriple⟩

theorem singleTriple_isTwoColorable : IsTwoColorable singleTriple := by
  refine ⟨fun i => i == 0, ?_⟩
  intro e he
  simp only [singleTriple, Finset.mem_singleton] at he
  subst e
  intro h
  have hf := h (0 : Fin 3) (Finset.mem_univ _) (1 : Fin 3) (Finset.mem_univ _)
  norm_num at hf

theorem singleTriple_noCase_zero (ε : ℝ) : NoCase singleTriple 0 ε := by
  intro f
  exact (f 0).elim0

theorem singleTriple_noCase_one {ε : ℝ} (hε : ε ≤ 1) : NoCase singleTriple 1 ε := by
  classical
  intro f
  have hm : IsMonochromatic f (Finset.univ : Finset (Fin 3)) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  simpa [monochromaticFraction, singleTriple, Finset.filter_singleton, hm] using hε

/-- The yes side on the binary hypergraph encoding. -/
def hypergraphColoringYes : Set (List Bool) := encodeBits '' {B | IsTwoColorable B.H}

/-- The no side on the binary hypergraph encoding. -/
def hypergraphColoringNo (c : ℕ) (ε : ℝ) : Set (List Bool) :=
  encodeBits '' {B | NoCase B.H c ε}

theorem hypergraphColoringSides_disjoint {c : ℕ} (hc : 2 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    Disjoint hypergraphColoringYes (hypergraphColoringNo c ε) := by
  apply Set.disjoint_image_of_injective encodeBits_injective
  exact Set.disjoint_left.mpr fun _ hy hn => hy.not_noCase hc hε hn

/-- The exact disjointness condition for the encoded predicates. The empty
palette always allows the one-triple overlap. For a nonempty palette and
`ε > 1`, no colouring can have the required monochromatic fraction. -/
theorem hypergraphColoringSides_disjoint_iff (c : ℕ) (ε : ℝ) :
    Disjoint hypergraphColoringYes (hypergraphColoringNo c ε) ↔
      0 < c ∧ (1 < ε ∨ (2 ≤ c ∧ 0 < ε)) := by
  constructor
  · intro h
    have hy : encodeBits singleTripleBundle ∈ hypergraphColoringYes :=
      ⟨singleTripleBundle, singleTriple_isTwoColorable, rfl⟩
    have hn : ¬ NoCase singleTriple c ε :=
      fun hn => Set.disjoint_left.mp h hy ⟨singleTripleBundle, hn, rfl⟩
    have hc : 0 < c := by
      by_contra! hc
      have : c = 0 := by omega
      subst c
      exact hn (singleTriple_noCase_zero ε)
    refine ⟨hc, ?_⟩
    by_cases hε : 1 < ε
    · exact Or.inl hε
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra! hc'
        have hc1 : c = 1 := by omega
        subst c
        exact hn (singleTriple_noCase_one (le_of_not_gt hε))
      · by_contra! hε'
        exact hn fun f => hε'.trans (monochromaticFraction_nonneg _ f)
  · rintro ⟨hc, hε | ⟨hc', hε⟩⟩
    · refine Set.disjoint_left.mpr fun _ _ hn => ?_
      obtain ⟨B, hB, _⟩ := hn
      have hfrac := hB (fun _ => ⟨0, hc⟩)
      exact hε.not_ge (hfrac.trans (monochromaticFraction_le_one _ _))
    · exact hypergraphColoringSides_disjoint hc' hε

/-- In the usual gap range, two colours are necessary and sufficient for
the two predicates to form a promise. -/
theorem hypergraphColoringSides_disjoint_iff_two_le {c : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Disjoint hypergraphColoringYes (hypergraphColoringNo c ε) ↔ 2 ≤ c := by
  rw [hypergraphColoringSides_disjoint_iff]
  simp [not_lt.mpr hε1, hε, and_iff_right_of_imp (show 2 ≤ c → 0 < c by omega)]

/-- In the gap range, a palette of size zero or one prevents any common
map of the two predicates into the sides of a promise problem. -/
theorem not_exists_hypergraphColoring_promise_map_of_lt_two {Y : Type*}
    (Q : PromiseProblem Y) {c : ℕ} (hc : c < 2) {ε : ℝ} (hε : ε ≤ 1) :
    ¬ ∃ f : List Bool → Y, Set.MapsTo f hypergraphColoringYes Q.yes ∧
      Set.MapsTo f (hypergraphColoringNo c ε) Q.no := by
  rintro ⟨f, hy, hn⟩
  have hd : Disjoint hypergraphColoringYes (hypergraphColoringNo c ε) :=
    Set.disjoint_left.mpr fun _ hyes hno => Set.disjoint_left.mp Q.disjoint (hy hyes) (hn hno)
  have h := (hypergraphColoringSides_disjoint_iff c ε).mp hd
  rcases h.2 with hbig | ⟨hlarge, _⟩
  · exact hbig.not_ge hε
  · omega

/-- The encoded 2-colourability versus positive monochromatic-fraction promise. -/
def hypergraphColoringGap (c : ℕ) (hc : 2 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    PromiseProblem (List Bool) where
  yes := hypergraphColoringYes
  no := hypergraphColoringNo c ε
  disjoint := hypergraphColoringSides_disjoint hc hε

end AppendixA

end

end Hardness.FourToOne
