import PCP.LinearAlgebra.SpanProbability
import PCP.Polynomial.SchwartzZippel

/-!
# Affine-functional fiber counting over a finite field

This file proves that a non-constant affine map from a finite `F`-module to `F` has uniform
fibers: each value of a surjective `F`-linear functional is attained on exactly a `1/|F|`
fraction of the domain, so its value lies in a finite set `S ⊆ F` with probability `|S|/|F|`.

This is the counting step of the family-slice coverage in the proof of Lemma 7.3 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*: an arbitrary
clique hyperplane `s`, transverse to a family direction, is sliced by the `2d+1` family
members at `2d+1` distinct transverse coordinates, so the slices cover exactly
`(2d+1)/|F|` of `s`, and `2d+1 > 2d`.

## Main results

* `eventProb_linearMap_eq_singleton`: a surjective linear functional `ℓ` attains any value `c`
  with probability `1/|F|` (all fibers are translates of each other and their probabilities sum
  to one).
* `eventProb_linearMap_mem_finset`: `eventProb {x : ℓ x ∈ S} = |S|/|F|` for a surjective `ℓ` and
  finite `S` (a disjoint union of singleton fibers).
* `eventProb_affine_mem_finset`: the same for the affine map `x ↦ ℓ x + b`, after translating `S`
  by `-b`.
-/

namespace PCP.FiniteLinearAlgebra

open scoped BigOperators
open Probability

noncomputable section

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- **Fiber decomposition of a value-membership event.**
For any map `f : Ω → β` and a finite set `S` of target values, the probability
that `f ω ∈ S` is the sum over `c ∈ S` of the single-value fiber probabilities.
The fibers `{f ω = c}` are disjoint, so their indicators add up exactly. -/
theorem eventProb_mem_eq_sum_fiber {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (f : Ω → β) (S : Finset β) :
    eventProb (fun ω : Ω => f ω ∈ S) =
      ∑ c ∈ S, eventProb (fun ω : Ω => f ω = c) := by
  classical
  unfold eventProb Probability.avg
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun ω => S)]
  · refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases hω : f ω ∈ S
    · rw [Finset.sum_eq_single (f ω)]
      · simp [hω]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd hω h
    · rw [ite_eq_right hω]
      refine (Finset.sum_eq_zero (fun c hc => ?_)).symm
      have : f ω ≠ c := by rintro rfl; exact hω hc
      simp [this]
  · intro c ω
    simp only [Finset.mem_univ]

omit [Fintype F] in
/-- **Translation invariance of a linear-functional fiber probability.**
For an `F`-linear functional `ℓ : V →ₗ[F] F` and values `c d` that are both
attained (`v` with `ℓ v = c - d`), the fibers `{ℓ x = d}` and `{ℓ x = c}` have
the same probability — translating `x ↦ x + v` is a bijection of `V` carrying one
event to the other. -/
theorem eventProb_linearMap_fiber_eq
    (ℓ : V →ₗ[F] F) {c d : F} (v : V) (hv : ℓ v = c - d) :
    eventProb (fun x : V => ℓ x = d) = eventProb (fun x : V => ℓ x = c) := by
  classical
  refine eventProb_equiv (Equiv.addRight v) (fun x : V => ℓ x = d)
    (fun x : V => ℓ x = c) ?_
  intro x
  simp only [Equiv.coe_addRight, map_add, hv]
  constructor
  · intro h; rw [h]; ring
  · intro h; linear_combination h

/-- **Uniform single-value fiber probability of a surjective linear functional.**
A surjective `F`-linear functional on a finite `F`-module attains any single value
`c` with probability exactly `1/|F|`.  The `|F|` fibers are all equal
(`eventProb_linearMap_fiber_eq`), and they sum to one
(`Probability.sum_eventProb_eq_one_of_unique`). -/
theorem eventProb_linearMap_eq_singleton
    [Nonempty V] (ℓ : V →ₗ[F] F) (hℓ : Function.Surjective ℓ) (c : F) :
    eventProb (fun x : V => ℓ x = c) = 1 / (Fintype.card F : ℝ) := by
  classical
  -- All fibers have the same probability.
  have hconst : ∀ b : F,
      eventProb (fun x : V => ℓ x = b) = eventProb (fun x : V => ℓ x = c) := by
    intro b
    obtain ⟨v, hv⟩ := hℓ (c - b)
    exact eventProb_linearMap_fiber_eq ℓ v hv
  -- The fibers sum to one.
  have hsum : (∑ b : F, eventProb (fun x : V => ℓ x = b)) = 1 :=
    Probability.sum_eventProb_eq_one_of_unique (fun x : V => ℓ x)
  have hsum' :
      (∑ _b : F, eventProb (fun x : V => ℓ x = c)) = 1 := by
    rw [← hsum]; exact (Finset.sum_congr rfl (fun b _ => (hconst b).symm))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum'
  have hcard : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
  field_simp at hsum' ⊢
  linarith [hsum']

/-- **Value-in-finset probability of a surjective linear functional.**
For a surjective `F`-linear functional `ℓ` and a finite set `S ⊆ F` of `|S|`
*distinct* values, `ℓ x ∈ S` holds with probability exactly `|S|/|F|` — each of
the `|S|` value-fibers contributes `1/|F|` (`eventProb_linearMap_eq_singleton`),
and they are disjoint (`eventProb_mem_eq_sum_fiber`). -/
theorem eventProb_linearMap_mem_finset
    [Nonempty V] [DecidableEq F] (ℓ : V →ₗ[F] F) (hℓ : Function.Surjective ℓ)
    (S : Finset F) :
    eventProb (fun x : V => ℓ x ∈ S) = (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rw [eventProb_mem_eq_sum_fiber (fun x : V => ℓ x) S]
  rw [Finset.sum_congr rfl (fun c _ => eventProb_linearMap_eq_singleton ℓ hℓ c)]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Value-in-finset probability of a non-constant affine functional.**
For a surjective `F`-linear part `ℓ` and a constant shift `b`, the affine map
`x ↦ ℓ x + b` lands in a finite set `S` with probability `|S|/|F|`.  Reduces to
`eventProb_linearMap_mem_finset` after translating the target set by `-b`. -/
theorem eventProb_affine_mem_finset
    [Nonempty V] [DecidableEq F] (ℓ : V →ₗ[F] F) (hℓ : Function.Surjective ℓ)
    (b : F) (S : Finset F) :
    eventProb (fun x : V => ℓ x + b ∈ S) = (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hev :
      (fun x : V => ℓ x + b ∈ S) =
        (fun x : V => ℓ x ∈ S.image (fun c => c - b)) := by
    funext x
    apply propext
    simp only [Finset.mem_image]
    constructor
    · intro h; exact ⟨ℓ x + b, h, by ring⟩
    · rintro ⟨c, hc, hcx⟩
      have : c = ℓ x + b := by linear_combination hcx
      rwa [← this]
  rw [hev, eventProb_linearMap_mem_finset ℓ hℓ]
  congr 1
  rw [Finset.card_image_of_injective]
  intro a c hac
  linear_combination hac
