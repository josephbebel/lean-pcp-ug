import Slice.SymmetricGroup.Gram.Prefix.Mass
import ForMathlib.Data.Nat.DescFactorialBound

/-!
# The degree-3 top of a degree-5 layer with two fixed heads

For a coordinate-symmetric degree-5 coefficient array `a` and a prefix pair `(R, V)` of length
`s`, the degree-3 array on the remaining `n - s` points obtained by fixing a head of two pairs
taken from `(R, V)` (`coefficientPrefixPart` with `h = 2`) represents a normalized degree-3
function plus a function of degree at most 2. The mean square of the degree-3 part is bounded by
the layer influences of `a` at the length-2 sub-pairs `(R ∘ H, V ∘ H)` of `(R, V)`
(`exists_quintic_containing_cubic_top_le`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- If `12 ≤ n - s` and `n ≤ 2(n - s)`, the two-fixed-head part of a coordinate-symmetric degree-5
array `a` at `(R, V)` equals `coefficientRepresentation b + G` with `b` a normalized degree-3 array
and `G` of degree at most 2, where the mean square of `coefficientRepresentation b` is at most
`8 s²` times the sum, over ordered pairs `H` in `[s]`, of the layer influences
`permAnalyticInfluenceLayer` of `a` at `(R ∘ H, V ∘ H)`. -/
theorem exists_quintic_containing_cubic_top_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 5 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray 3 (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray 3 b ∧ G∈permDegreeLE (n-s) 2 ∧
      coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 3) a R V)=coefficientRepresentation b+G ∧
      (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2)/
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          8*(s : ℝ)^2*∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) a
            ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
            ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  obtain ⟨b,G,hb,hG,hrep,hbudget⟩ := exists_coefficientPrefixPart_top_le (h := 2) (k := 2) hn a ha R V
  refine ⟨b,G,hb,hG,hrep,?_⟩
  norm_num only [show (5 : ℕ).choose 2=10 by decide,show Nat.factorial 3=6 by decide,
    show Nat.factorial 5=120 by decide,Nat.cast_ofNat] at hbudget
  let D : ℝ := (n-s).descFactorial 3
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ n-s)
  have hnm : (n : ℝ) ≤ 2*((n-s : ℕ) : ℝ) := by exact_mod_cast hbalance
  have hlow := ForMathlib.pow_le_two_pow_mul_descFactorial (by omega : 2*3 ≤ (n-s)+2)
  have hnD : (n : ℝ)^3 ≤ 64*D := by
    calc
      _ ≤ (2*((n-s : ℕ) : ℝ))^3 := by gcongr
      _ = 8*((n-s : ℕ) : ℝ)^3 := by ring
      _ ≤ 8*((2 : ℝ)^3*((n-s).descFactorial 3 : ℝ)) := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ = _ := by dsimp only [D]; ring
  have hsR : (0 : ℝ) ≤ (s : ℝ)^2 := sq_nonneg _
  have hscalar : (2*6/D)*(10^2*(s : ℝ)^2*(n : ℝ)^3/120^2) ≤ 8*(s : ℝ)^2 := by
    have heq : (2*6/D)*(10^2*(s : ℝ)^2*(n : ℝ)^3/120^2) = (s : ℝ)^2*(n : ℝ)^3/(12*D) := by ring
    rw [heq]
    apply (div_le_iff₀ (mul_pos (by norm_num) hD)).mpr
    have hh := mul_le_mul_of_nonneg_left hnD hsR
    nlinarith only [hh,mul_nonneg hsR hD.le]
  have hI : 0 ≤ ∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) a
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
