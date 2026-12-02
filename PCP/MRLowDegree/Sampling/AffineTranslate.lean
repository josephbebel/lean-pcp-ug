import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import PCP.Composition.Soundness
import Codes.Hadamard.Basic

/-!
# Uniform marginals for random affine translates

Elementary point-marginal facts used in the analysis of the subfield-direction samplers of
Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*): a uniform base
point plus any independent offset is uniform (`eventProb_uniform_add_offset_eq`), and for a
uniformly random translate `z + W` of a fixed finite submodule `W ≤ V`, a fixed point lies in
it with probability `|W| / |V|`, two fixed points with probability `|W| / |V|` or `0` according
to whether their difference lies in `W`, and a uniform point of `z + W` is uniform in `V`.
-/

namespace PCP.MRLowDegree
section


noncomputable section

open scoped BigOperators
open Probability

variable {V K Offset : Type*}

/-- Translation `x ↦ x + k` by a fixed element, as an equivalence. -/
def addRightEquiv [AddCommGroup V] (k : V) : V ≃ V where
  toFun x := x + k
  invFun x := x - k
  left_inv x := by
    exact add_sub_cancel_right x k
  right_inv x := by
    exact sub_add_cancel x k

/-- Uniform event probability is invariant under translating the sample. -/
theorem eventProb_add_right_eq [Fintype V] [AddCommGroup V]
    (E : V → Prop) (k : V) :
    eventProb (fun x : V => E (x + k)) = eventProb E := by
  exact eventProb_equiv (addRightEquiv k)
    (fun x : V => E (x + k)) E (fun _ => Iff.rfl)

/--
If the ambient base point is uniform, adding any independently sampled offset
keeps the marginal uniform.  This is the finite point-marginal identity behind
the affine-subspace samplers of Moshkovitz–Raz.
-/
theorem eventProb_uniform_add_offset_eq
    [Fintype V] [AddCommGroup V] [Fintype Offset] [Nonempty Offset]
    (shift : Offset → V) (E : V → Prop) :
    eventProb (fun p : V × Offset => E (p.1 + shift p.2)) = eventProb E := by
  rw [eventProb_prod_eq_avg_left]
  unfold Probability.avg
  have hsum :
      (∑ w : Offset, eventProb (fun a : V => E ((a, w).1 + shift (a, w).2))) =
        ∑ _w : Offset, eventProb E := by
    apply Finset.sum_congr rfl
    intro w _hw
    exact eventProb_add_right_eq E (shift w)
  rw [hsum]
  have hcard : (Fintype.card Offset : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Singleton events in a finite uniform space have probability `1 / |V|`. -/
theorem eventProb_singleton_eq_inv_card [Fintype V] (a : V) :
    eventProb (fun x : V => x = a) = 1 / (Fintype.card V : ℝ) := by
  classical
  change Probability.avg (fun x : V => if x = a then (1 : ℝ) else 0) =
    1 / (Fintype.card V : ℝ)
  rw [Probability.avg_dite_indicator]
  have hfilter :
      ((Finset.univ : Finset V).filter fun x : V => x = a) = {a} := by
    ext x
    simp
  rw [hfilter]
  simp

section SubmoduleTranslate

variable [Field K] [AddCommGroup V] [Module K V] [Fintype V]

/--
Uniform probability that a random vector lands in a finite submodule is the
submodule cardinality divided by the ambient cardinality.
-/
theorem eventProb_mem_submodule_eq_card_div
    (W : Submodule K V) [Fintype W] :
    eventProb (fun x : V => x ∈ W) =
      (Fintype.card W : ℝ) / (Fintype.card V : ℝ) := by
  classical
  change Probability.avg (fun x : V => if x ∈ W then (1 : ℝ) else 0) =
    (Fintype.card W : ℝ) / (Fintype.card V : ℝ)
  rw [Probability.avg_dite_indicator]
  rw [← Fintype.card_subtype]

/-- The involution `z ↦ a - z` as an equivalence of a finite additive group. -/
def subLeftEquiv (a : V) : V ≃ V where
  toFun z := a - z
  invFun z := a - z
  left_inv z := by
    simp [sub_eq_add_neg]
  right_inv z := by
    simp [sub_eq_add_neg]

/--
One-point incidence for a random affine translate of a fixed finite submodule:
`a` lies in `z + W` with probability `|W| / |V|`.
-/
theorem eventProb_affineTranslate_mem_submodule_eq_card_div
    (W : Submodule K V) [Fintype W] (a : V) :
    eventProb (fun z : V => a - z ∈ W) =
      (Fintype.card W : ℝ) / (Fintype.card V : ℝ) := by
  rw [← eventProb_mem_submodule_eq_card_div (K := K) (V := V) W]
  exact eventProb_equiv (subLeftEquiv a)
    (fun z : V => a - z ∈ W)
    (fun x : V => x ∈ W)
    (fun _ => Iff.rfl)

/--
Equivalent coset-membership form of one-point incidence:
`a ∈ z + W` with probability `|W| / |V|`.
-/
theorem eventProb_mem_randomTranslate_submodule_eq_card_div
    (W : Submodule K V) [Fintype W] (a : V) :
    eventProb (fun z : V => ∃ w : W, a = z + (w : V)) =
      (Fintype.card W : ℝ) / (Fintype.card V : ℝ) := by
  have hpred :
      (fun z : V => ∃ w : W, a = z + (w : V)) =
        fun z : V => a - z ∈ W := by
    funext z
    apply propext
    constructor
    · intro h
      rcases h with ⟨w, hw⟩
      have hz : a - z = (w : V) := by
        rw [hw]
        exact add_sub_cancel_left z (w : V)
      rw [hz]
      exact w.2
    · intro hz
      refine ⟨⟨a - z, hz⟩, ?_⟩
      simp [sub_eq_add_neg, add_left_comm]
  rw [hpred]
  exact eventProb_affineTranslate_mem_submodule_eq_card_div
    (K := K) (V := V) W a

/--
Two-point incidence for a random affine translate of a fixed submodule.  If
`b - a ∈ W`, then the event that both `a` and `b` lie in `z + W` is the same
as the one-point incidence event for `a`.
-/
theorem eventProb_two_mem_randomTranslate_submodule_eq_card_div_of_sub_mem
    (W : Submodule K V) [Fintype W] {a b : V} (hsub : b - a ∈ W) :
    eventProb (fun z : V =>
      (∃ wa : W, a = z + (wa : V)) ∧
        ∃ wb : W, b = z + (wb : V)) =
      (Fintype.card W : ℝ) / (Fintype.card V : ℝ) := by
  have hpred :
      (fun z : V =>
        (∃ wa : W, a = z + (wa : V)) ∧
          ∃ wb : W, b = z + (wb : V)) =
        fun z : V => ∃ wa : W, a = z + (wa : V) := by
    funext z
    apply propext
    constructor
    · intro hz
      exact hz.1
    · intro hz
      rcases hz with ⟨wa, hwa⟩
      refine ⟨⟨wa, hwa⟩, ?_⟩
      let wdiff : W := ⟨b - a, hsub⟩
      refine ⟨wa + wdiff, ?_⟩
      change b = z + ((wa : V) + (b - a))
      have hcalc : z + ((wa : V) + (b - a)) = b := by
        calc
          z + ((wa : V) + (b - a))
              = (z + (wa : V)) + (b - a) := by
                rw [add_assoc]
          _ = a + (b - a) := by rw [← hwa]
          _ = b := by
            abel
      exact hcalc.symm
  rw [hpred]
  exact eventProb_mem_randomTranslate_submodule_eq_card_div
    (K := K) (V := V) W a

/--
If `b - a ∉ W`, no translate of `W` can contain both `a` and `b`.
-/
theorem eventProb_two_mem_randomTranslate_submodule_eq_zero_of_sub_not_mem
    (W : Submodule K V) [Fintype W] {a b : V} (hsub : b - a ∉ W) :
    eventProb (fun z : V =>
      (∃ wa : W, a = z + (wa : V)) ∧
        ∃ wb : W, b = z + (wb : V)) = 0 := by
  have hpred :
      (fun z : V =>
        (∃ wa : W, a = z + (wa : V)) ∧
          ∃ wb : W, b = z + (wb : V)) =
        fun _z : V => False := by
    funext z
    apply propext
    constructor
    · intro hz
      rcases hz with ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩
      apply hsub
      have hdiff : b - a = (wb : V) - (wa : V) := by
        calc
          b - a = (z + (wb : V)) - a := by rw [hwb]
          _ = (z + (wb : V)) - (z + (wa : V)) := by rw [hwa]
          _ = (wb : V) - (wa : V) := by
            rw [add_sub_add_left_eq_sub]
      rw [hdiff]
      exact W.sub_mem wb.2 wa.2
    · intro h
      exact False.elim h
  rw [hpred]
  exact eventProb_false

/--
Uniform upper bound for two-point incidence of a random affine translate:
the probability that both fixed points lie in the translate is at most
`|W| / |V|`.
-/
theorem eventProb_two_mem_randomTranslate_submodule_le_card_div
    (W : Submodule K V) [Fintype W] (a b : V) :
    eventProb (fun z : V =>
      (∃ wa : W, a = z + (wa : V)) ∧
        ∃ wb : W, b = z + (wb : V)) ≤
      (Fintype.card W : ℝ) / (Fintype.card V : ℝ) := by
  by_cases hsub : b - a ∈ W
  · rw [eventProb_two_mem_randomTranslate_submodule_eq_card_div_of_sub_mem
      (K := K) (V := V) W hsub]
  · rw [eventProb_two_mem_randomTranslate_submodule_eq_zero_of_sub_not_mem
      (K := K) (V := V) W hsub]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/--
Point marginal for a uniform random point inside a random ambient translate of
`W`: sampling `z` uniformly in `V` and `w` uniformly in `W`, the point
`z + w` is uniform in `V`.
-/
theorem eventProb_uniform_add_submodule_eq
    (W : Submodule K V) [Fintype W] (E : V → Prop) :
    eventProb (fun p : V × W => E (p.1 + (p.2 : V))) = eventProb E := by
  have : Nonempty W := ⟨0⟩
  exact eventProb_uniform_add_offset_eq
    (V := V) (Offset := W) (fun w : W => (w : V)) E

/--
Point-probability form of the same marginal: `z + w = a` has probability
`1 / |V|`.
-/
theorem eventProb_uniform_add_submodule_eq_point
    (W : Submodule K V) [Fintype W] (a : V) :
    eventProb (fun p : V × W => p.1 + (p.2 : V) = a) =
      1 / (Fintype.card V : ℝ) := by
  have h := eventProb_uniform_add_submodule_eq
    (K := K) (V := V) W (fun x : V => x = a)
  rw [h]
  exact eventProb_singleton_eq_inv_card a

end SubmoduleTranslate

end

end
end PCP.MRLowDegree
