import Slice.SymmetricGroup.Gram.Prefix.Containing

/-!
# The cubic layer of the one-head part of a degree-five restriction

For a normalized degree-5 coefficient array `a` and a prefix pair `(R, V)` of size `s`,
`quintic_containing_cubic_layer_le` bounds the cubic layer of the one-head part
`coefficientPrefixPart (h := 1) (k := 4) a R V` by `2^46 s³ / (n - s)` times the singleton analytic
influence layers of `a`. It is a case of `coefficientPrefixPart_layer_le`.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- If `n - s ≥ 8`, `n ≤ 2(n - s)` and `b` is a layered normalized representation of the one-head
part `coefficientPrefixPart (h := 1) (k := 4) a R V` of a normalized degree-5 array `a`, the cubic
layer `b 3` has mean square at most `2^46 s³ / (n - s)` times the sum of the singleton analytic
influence layers `I^A_{R_i,V_i}` of `a`. -/
theorem quintic_containing_cubic_layer_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 5 n) (ha : IsNormalizedArray 5 a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4
      (coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 4) a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 3) π^2)/
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        ((2 : ℝ)^46*(s : ℝ)^3/((n-s : ℕ) : ℝ))*
          ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
            (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  have hh := coefficientPrefixPart_layer_le (h := 1) (j := 3) (r := 1) (by decide)
    hn hbalance a ha R V b hrep
  have hsum : (∑ H : OrderedTuple 1 s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩) =
      ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    rw [← Equiv.sum_comp degreeOneSingletonEquiv]
    rfl
  rw [hsum] at hh
  have hI : 0 ≤ ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    apply sum_nonneg
    intro i hi
    unfold permAnalyticInfluenceLayer
    positivity
  norm_num only [Nat.cast_ofNat,Nat.cast_one,show (5 : ℕ).choose 1=5 by decide,
    show Nat.factorial 5=120 by decide,pow_one] at hh
  have hcoef : (1759218604441600 : ℝ)*(s : ℝ)^3/(14400*((n-s : ℕ) : ℝ)) ≤
      (2 : ℝ)^46*(s : ℝ)^3/((n-s : ℕ) : ℝ) := by
    calc
      _ = ((1759218604441600 : ℝ)/14400)*(s : ℝ)^3/((n-s : ℕ) : ℝ) := by ring
      _ ≤ _ := by gcongr; norm_num
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef hI)

end Slice.SymmetricGroup
