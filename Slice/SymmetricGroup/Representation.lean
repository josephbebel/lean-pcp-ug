import Slice.SymmetricGroup.PBiased.AnalyticInfluence
import Slice.SymmetricGroup.NormalizedRepresentation
import Slice.SymmetricGroup.PBiased.Lift

/-!
# Layered normalized representations and the cube lift bound

`IsLayeredNormalizedRepresentation d f a` says that `f : Equiv.Perm (Fin n) → ℝ` is the sum over
`m ≤ d` of the functions represented by coefficient arrays `a m` that are normalized in the sense
of Definition 6.1 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*;
every function of degree at most `d` has such a representation. The file also compares the
generalized influence of the `p = 1/n` cube lift of a coefficient array with the analytic
influence layer `permAnalyticInfluenceLayer`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- `a` is a layered normalized representation of `f` up to degree `d`: every layer's coefficient
array `a k` satisfies Definition 6.1 (`IsNormalizedArray`), and `f` is the sum of the functions
represented by `a 0, …, a d`. This is the shape produced by
`Slice.SymmetricGroup.exists_layered_normalized_representation`. -/
def IsLayeredNormalizedRepresentation {n : ℕ} (d : ℕ) (f : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, Slice.SymmetricGroup.OrderedTuple k n → Slice.SymmetricGroup.OrderedTuple k n → ℝ) : Prop :=
  (∀ k : ℕ, Slice.SymmetricGroup.IsNormalizedArray k (a k)) ∧
    f = ∑ m ∈ Finset.range (d + 1), Slice.SymmetricGroup.coefficientRepresentation (a m)

/-- Every `f` of degree at most `d` has a layered normalized representation up to degree `d`, by
`Slice.SymmetricGroup.exists_layered_normalized_representation`. -/
theorem exists_isLayeredNormalizedRepresentation {n : ℕ} (d : ℕ)
    (f : Equiv.Perm (Fin n) → ℝ) (hf : f ∈ Slice.SymmetricGroup.permDegreeLE n d) :
    ∃ a : ∀ k, Slice.SymmetricGroup.OrderedTuple k n → Slice.SymmetricGroup.OrderedTuple k n → ℝ,
      IsLayeredNormalizedRepresentation d f a := by
  classical
  obtain ⟨g, hg, hsum⟩ := Slice.SymmetricGroup.exists_layered_normalized_representation d f hf
  choose a ha hga using hg
  refine ⟨a, fun k => (ha k), ?_⟩
  rw [hsum]
  exact Finset.sum_congr rfl (fun m _ => hga m)

/-! ## The lift bound in `n^{-s}` form -/

/-- **The `p = 1/n` lift bound, rescaled against the analytic-influence layer.** For `s ≤ k`,
`2 ≤ n` and a coordinate-symmetric array `a`, the generalized influence at the pair support of
`(R, V)` of the `p = 1/n` cube lift of `a` is at most `n^{-s} · permAnalyticInfluenceLayer a R V`.

`Slice.SymmetricGroup.cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper` bounds the
lift's generalized influence by `(k!)²/n^k · Σ_tails a²`, while
`Slice.SymmetricGroup.permAnalyticInfluenceLayer` is `(k!)²/n^{k-s} · Σ_tails a²`. The two differ
by the factor `n^{-s}` predicted by the `n^{-r}` normalization of the analytic influence
(`Slice/SymmetricGroup/ERRATA.md` E225). -/
theorem cubeGeneralizedInfluence_le_analyticInfluenceLayer_div
    {s k n : ℕ} (hsk : s ≤ k) (hn : 2 ≤ n)
    (a : Slice.SymmetricGroup.OrderedTuple k n → Slice.SymmetricGroup.OrderedTuple k n → ℝ)
    (ha : Slice.SymmetricGroup.IsCoordinateSymmetric a)
    (R V : Slice.SymmetricGroup.OrderedTuple s n) :
    Slice.SymmetricGroup.cubeGeneralizedInfluence (1 / (n : ℝ))
        (Slice.SymmetricGroup.symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
        (Slice.SymmetricGroup.orderedTuplePairSupport R V) ≤
      (1 / (n : ℝ)) ^ s * Slice.SymmetricGroup.permAnalyticInfluenceLayer hsk a R V := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  have hbound :=
    Slice.SymmetricGroup.cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper hsk hn a ha R V
  refine hbound.trans_eq ?_
  unfold Slice.SymmetricGroup.permAnalyticInfluenceLayer
  have hsplit : (n : ℝ) ^ k = (n : ℝ) ^ s * (n : ℝ) ^ (k - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsk]
  rw [hsplit]
  field_simp
  rw [mul_comm ((n : ℝ) ^ s) _, mul_assoc, ← mul_pow]
  field_simp
  simp

end

end Slice.SymmetricGroup
