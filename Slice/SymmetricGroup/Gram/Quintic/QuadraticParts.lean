import Slice.SymmetricGroup.Gram.Quintic.CubicPart
import Slice.SymmetricGroup.Gram.Quintic.TwoHead

/-!
# Quadratic layers of the fixed-head parts of a degree-five restriction

For a normalized degree-5 coefficient array `a` and a prefix pair `(R, V)` of size `s`, this file
bounds the quadratic layers of the one-head part (`quintic_containing_quadratic_layer_le`) and of
the two-head part (`quintic_two_head_quadratic_layer_le`) by analytic influence layers of `a`, and
writes the three-head part as a normalized quadratic plus a function of degree at most one
(`exists_quintic_containing_quadratic_top_le`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- If `n - s ≥ 8`, `n ≤ 2(n - s)` and `b` is a layered normalized representation of the one-head
part `coefficientPrefixPart (h := 1) (k := 4) a R V` of a normalized degree-5 array `a`, the
quadratic layer `b 2` has mean square at most `2^36 s⁵ / (n - s)²` times the sum of the singleton
analytic influence layers `I^A_{R_i,V_i}` of `a`. -/
theorem quintic_containing_quadratic_layer_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 5 n) (ha : IsNormalizedArray 5 a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4
      (coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 4) a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 2) π^2)/
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        ((2 : ℝ)^36*(s : ℝ)^5/((n-s : ℕ) : ℝ)^2)*
          ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
            (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  have hh := coefficientPrefixPart_layer_le (h := 1) (j := 2) (r := 2) (by decide)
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
  have hcoef : ((2 : ℝ)^16*4^10*5^2*(s : ℝ)^5)/(120^2*((n-s : ℕ) : ℝ)^2) ≤
      (2 : ℝ)^36*(s : ℝ)^5/((n-s : ℕ) : ℝ)^2 := by
    calc
      _ = ((2 : ℝ)^16*4^10*5^2/120^2)*(s : ℝ)^5/((n-s : ℕ) : ℝ)^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  norm_num only [Nat.cast_ofNat,show (5 : ℕ).choose 1=5 by decide,
    show Nat.factorial 5=120 by decide] at hh hcoef ⊢
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef hI)

/-- If `n - s ≥ 6`, `n ≤ 2(n - s)` and `b` is a layered normalized representation of the two-head
part `coefficientPrefixPart (h := 2) (k := 3) a R V` of a normalized degree-5 array `a`, the
quadratic layer `b 2` has mean square at most `2^29 s⁴ / (n - s)` times the sum of the analytic
influence layers of `a` over the two-element sub-prefixes of `(R, V)`. -/
theorem quintic_two_head_quadratic_layer_le {s n : ℕ}
    (hn : 6 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 5 n) (ha : IsNormalizedArray 5 a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation 3
      (coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 3) a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 2) π^2)/
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        ((2 : ℝ)^29*(s : ℝ)^4/((n-s : ℕ) : ℝ))*
          ∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) a
            ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
            ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  have hh := coefficientPrefixPart_layer_le (h := 2) (j := 2) (r := 1) (by decide)
    hn hbalance a ha R V b hrep
  have hI : 0 ≤ ∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    apply sum_nonneg
    intro H hH
    unfold permAnalyticInfluenceLayer
    positivity
  have hcoef : ((2 : ℝ)^13*3^10*10^2*(s : ℝ)^4)/(120^2*((n-s : ℕ) : ℝ)) ≤
      (2 : ℝ)^29*(s : ℝ)^4/((n-s : ℕ) : ℝ) := by
    calc
      _ = ((2 : ℝ)^13*3^10*10^2/120^2)*(s : ℝ)^4/((n-s : ℕ) : ℝ) := by ring
      _ ≤ _ := by gcongr; norm_num
  norm_num only [Nat.cast_ofNat,Nat.cast_one,show (5 : ℕ).choose 2=10 by decide,
    show Nat.factorial 5=120 by decide,pow_one] at hh hcoef ⊢
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef hI)

/-- If `n - s ≥ 8` and `n ≤ 2(n - s)`, the representation of the three-head part
`coefficientPrefixPart (h := 3) (k := 2) a R V` of a coordinate-symmetric degree-5 array `a` is
`F_b + G` with `b` a normalized quadratic array and `G` of degree at most one, and the mean square
of `F_b` is at most `s³` times the sum of the analytic influence layers of `a` over the
three-element sub-prefixes of `(R, V)`. -/
theorem exists_quintic_containing_quadratic_top_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 5 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray 2 (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray 2 b ∧ G∈permDegreeLE (n-s) 1 ∧
      coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) a R V)=coefficientRepresentation b+G ∧
      (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2)/
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          (s : ℝ)^3*∑ H : OrderedTuple 3 s, permAnalyticInfluenceLayer (by decide : 3 ≤ 5) a
            ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
            ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  obtain ⟨b,G,hb,hG,hrep,hbudget⟩ := exists_coefficientPrefixPart_top_le (h := 3) (k := 1) hn a ha R V
  refine ⟨b,G,hb,hG,hrep,?_⟩
  norm_num only [show (5 : ℕ).choose 3=10 by decide,show Nat.factorial 2=2 by decide,
    show Nat.factorial 5=120 by decide,Nat.cast_ofNat] at hbudget
  let D : ℝ := (n-s).descFactorial 2
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 ≤ n-s)
  have hnm : (n : ℝ) ≤ 2*((n-s : ℕ) : ℝ) := by exact_mod_cast hbalance
  have hlow := ForMathlib.pow_le_two_pow_mul_descFactorial (by omega : 2*2 ≤ (n-s)+2)
  have hnD : (n : ℝ)^2 ≤ 16*D := by
    calc
      _ ≤ (2*((n-s : ℕ) : ℝ))^2 := by gcongr
      _ = 4*((n-s : ℕ) : ℝ)^2 := by ring
      _ ≤ 4*((2 : ℝ)^2*((n-s).descFactorial 2 : ℝ)) := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ = _ := by dsimp only [D]; ring
  have hsR : (0 : ℝ) ≤ (s : ℝ)^3 := by positivity
  have hscalar : (2*2/D)*(10^2*(s : ℝ)^3*(n : ℝ)^2/120^2) ≤ (s : ℝ)^3 := by
    have heq : (2*2/D)*(10^2*(s : ℝ)^3*(n : ℝ)^2/120^2) = (s : ℝ)^3*(n : ℝ)^2/(36*D) := by ring
    rw [heq]
    apply (div_le_iff₀ (mul_pos (by norm_num) hD)).mpr
    have hh := mul_le_mul_of_nonneg_left hnD hsR
    nlinarith only [hh,mul_nonneg hsR hD.le]
  have hI : 0 ≤ ∑ H : OrderedTuple 3 s, permAnalyticInfluenceLayer (by decide : 3 ≤ 5) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    apply sum_nonneg
    intro H hH
    unfold permAnalyticInfluenceLayer
    positivity
  exact hbudget.trans (by
    convert mul_le_mul_of_nonneg_right hscalar hI using 1
    dsimp only [D]
    ring)

end Slice.SymmetricGroup
