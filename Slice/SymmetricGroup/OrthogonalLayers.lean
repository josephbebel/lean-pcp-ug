import Slice.SymmetricGroup.MixedDegree
import Slice.SymmetricGroup.Representation

/-!
# Pythagoras for layered representations and the empty-prefix influence

The layers of a layered normalized representation are pairwise orthogonal (mixed-degree
orthogonality, `coefficientRepresentation_mixed_degree_sum_eq_zero`), so the second moment of `F`
is the sum of the second moments of its layers (`layered_representation_secondMoment_eq`).
Combined with the Gram bound `coefficient_energy_le_factorial_mean` and `k! ≤ d!`, the weighted
layer energies `∑_k (k!)²/n^k ∑ a_k(S,T)²` are at most `d!` times the mean square of `F`
(`layered_coefficient_energy_le`). This bounds the analytic influence at the empty prefix
(`permAnalyticInfluence_empty_le`); nonempty prefixes are treated separately.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- Pythagoras for a layered normalized representation: `∑_π F(π)²` is the sum over `k ≤ d` of
the second moments of the layers `coefficientRepresentation (a k)`. -/
theorem layered_representation_secondMoment_eq {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) :
    (∑ π : Equiv.Perm (Fin n), F π^2) =
      ∑ k ∈ range (d+1), ∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^2 := by
  classical
  let g : Fin (d+1) → Equiv.Perm (Fin n) → ℝ :=
    fun k => coefficientRepresentation (a k.val)
  have horth (k l : Fin (d+1)) (hkl : k≠l) :
      (∑ π : Equiv.Perm (Fin n), g k π * g l π) = 0 := by
    have hne : k.val≠l.val := fun h => hkl (Fin.ext h)
    by_cases h : k.val<l.val
    · exact coefficientRepresentation_mixed_degree_sum_eq_zero h (a k.val) (a l.val) (hrep.1 l.val)
    · have hh := coefficientRepresentation_mixed_degree_sum_eq_zero (by omega : l.val<k.val)
        (a l.val) (a k.val) (hrep.1 k.val)
      simpa only [g,mul_comm] using hh
  have hF (π : Equiv.Perm (Fin n)) : F π=∑ k : Fin (d+1), g k π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    change F π=∑ k : Fin (d+1), coefficientRepresentation (a k.val) π
    rw [Fin.sum_univ_eq_sum_range (fun k => coefficientRepresentation (a k) π)]
    exact h
  have hcollapse (k : Fin (d+1)) :
      (∑ l : Fin (d+1), ∑ π : Equiv.Perm (Fin n), g k π * g l π) =
      ∑ π : Equiv.Perm (Fin n), g k π^2 := by
    calc
      _ = ∑ π : Equiv.Perm (Fin n), g k π * g k π := by
        apply sum_eq_single k
        · intro l hl hlk
          exact horth k l (Ne.symm hlk)
        · intro hk
          exact False.elim (hk (mem_univ k))
      _ = _ := by simp only [pow_two]
  have hFin :
      (∑ π : Equiv.Perm (Fin n), F π^2) =
      ∑ k : Fin (d+1), ∑ π : Equiv.Perm (Fin n), g k π^2 := by
    simp_rw [hF,pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [sum_comm]
    simpa only [pow_two] using hcollapse k
  calc
    _ = ∑ k : Fin (d+1), ∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k.val) π^2 := hFin
    _ = _ := Fin.sum_univ_eq_sum_range (fun k =>
      ∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^2) (d+1)

/-- Each normalized layer's second moment is dominated by the full function's second moment. -/
theorem layer_secondMoment_le {d k n : ℕ} (hk : k≤d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^2) ≤
      ∑ π : Equiv.Perm (Fin n), F π^2 := by
  rw [layered_representation_secondMoment_eq F a hrep]
  exact single_le_sum (f := fun j : ℕ =>
    ∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a j) π^2)
    (s := range (d+1)) (fun j hj => by positivity) (mem_range.mpr (by omega : k<d+1))

/-- For `d ≤ n`, the weighted layer energies `∑_{k ≤ d} (k!)²/n^k ∑_{S,T} a_k(S,T)²` of a layered
normalized representation of `F` are at most `d!` times the mean square of `F`. -/
theorem layered_coefficient_energy_le {d n : ℕ} (hdn : d≤n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) :
    (∑ k ∈ range (d+1), ((Nat.factorial k : ℝ)^2/(n : ℝ)^k) *
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, a k S T^2) ≤
    (Nat.factorial d : ℝ) *
      ((∑ π : Equiv.Perm (Fin n), F π^2) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let E : ℕ → ℝ := fun k => (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hpoint (k : ℕ) (hk : k∈range (d+1)) :
      ((Nat.factorial k : ℝ)^2/(n : ℝ)^k) *
        (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, a k S T^2) ≤
      (Nat.factorial d : ℝ)*E k := by
    have hkd : k≤d := by have h := mem_range.mp hk; omega
    have h := coefficient_energy_le_factorial_mean (hkd.trans hdn) (a k) (hrep.1 k)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (show (0 : ℝ)≤E k by dsimp only [E]; positivity)
    exact_mod_cast Nat.factorial_le hkd
  have hmean : (∑ k ∈ range (d+1), E k) =
      (∑ π : Equiv.Perm (Fin n), F π^2) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    dsimp only [E]
    rw [← sum_div, ← layered_representation_secondMoment_eq F a hrep]
  calc
    _ ≤ ∑ k ∈ range (d+1), (Nat.factorial d : ℝ)*E k := sum_le_sum hpoint
    _ = _ := by rw [← mul_sum,hmean]

/-- For `d ≤ n`, the analytic influence of a layered normalized representation of `F` at the empty
prefix is at most `d!` times the mean square of `F`. -/
theorem permAnalyticInfluence_empty_le {d n : ℕ} (hdn : d≤n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple 0 n) :
    permAnalyticInfluence d a R V ≤
      (Nat.factorial d : ℝ) *
        ((∑ π : Equiv.Perm (Fin n), F π^2) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  have hRV : R=V := Subtype.ext (funext (fun i => Fin.elim0 i))
  subst V
  have hzero (k : ℕ) :
      permAnalyticInfluenceLayer (Nat.zero_le k) (a k) R R =
      ((Nat.factorial k : ℝ)^2/(n : ℝ)^k) *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, a k S T^2 := by
    rw [AnalyticContraction.influence_eq_prefix_sum]
    have hR (S : OrderedTuple k n) : orderedTuplePrefixPart (Nat.zero_le k) S=R := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    simp only [hR,eq_self,true_and,ite_true,Nat.sub_zero]
  unfold permAnalyticInfluence
  simp only [Nat.zero_le,dite_true,hzero]
  exact layered_coefficient_energy_le hdn F a hrep

end
end Slice.SymmetricGroup
