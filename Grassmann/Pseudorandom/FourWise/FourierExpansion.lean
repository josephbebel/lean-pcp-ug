import Grassmann.Pseudorandom.Fourier.Inversion
import Grassmann.Pseudorandom.Average.Nested
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# Fourier expansion helpers for the four-wise normal forms

Sections 6 and 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), expand restrictions of the level-`i` function after
splitting coordinates into several blocks. This file provides the tools for those
expansions: Fourier inversion over four `Fin.append` blocks
(`fourierExpansion_append_four`, `fourierExpansion_product_four`), the collapse of the
average of a character over each Section 7 coordinate block to an indicator of matching
frequencies (`avg_section7_cleanK_character_blocks_eq_indicators` combines all of them),
and the elementary bounds that discard the resulting indicator weights.

The Section 7 blocks are those of the variable sets `K₁, …, K₄` on which the restrictions
`λ_s` are Fourier-expanded, read in basis (26) with the `σ(·)` shifts removed ("cleaned", hence
`cleanK`): the `a/y/z` blocks `(a+y+z)_{Σ₁}`, `(a+y)_{Σ₂}`, `(a+z)_{Σ₃}`, `a_{Σ₄}`,
`(y+z)_{Φ₅}`, `y_{Φ₆}` of the Lemma A.2 families, and the `p/q` blocks on `Δ₀'`, `Δ₀''` and
`Δ₁` (where `Δ₀ = Δ₀' ∪ Δ₀''` is the Step 2 split of §5.5, with `|Δ₀'| = |Ψ₇a|`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/-- Split a tuple character evaluated on a pointwise three-term sum. -/
theorem hCharacter_add_right_three {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V)
    (x y z : HVertex ι V) :
    hCharacter B T (fun i => x i + y i + z i) =
      hCharacter B T x * hCharacter B T y * hCharacter B T z := by
  rw [hCharacter_add_right B T (fun i => x i + y i) z]
  rw [hCharacter_add_right B T x y]

/-- Split a tuple character evaluated on a pointwise four-term sum. -/
theorem hCharacter_add_right_four {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V)
    (w x y z : HVertex ι V) :
    hCharacter B T (fun i => w i + x i + y i + z i) =
      hCharacter B T w * hCharacter B T x * hCharacter B T y * hCharacter B T z := by
  rw [hCharacter_add_right B T (fun i => w i + x i + y i) z]
  rw [hCharacter_add_right B T (fun i => w i + x i) y]
  rw [hCharacter_add_right B T w x]

/-- Split a tuple character over four appended coordinate blocks. -/
theorem hCharacter_append_four {a b c d : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (A : Fin a → V) (Bfreq : Fin b → V) (C : Fin c → V) (D : Fin d → V)
    (x : HVertex (Fin a) V) (y : HVertex (Fin b) V)
    (z : HVertex (Fin c) V) (w : HVertex (Fin d) V) :
    hCharacter B (Fin.append A (Fin.append Bfreq (Fin.append C D)))
        (Fin.append x (Fin.append y (Fin.append z w))) =
      hCharacter B A x * hCharacter B Bfreq y * hCharacter B C z * hCharacter B D w := by
  simp [hCharacter_append]
  ring

/--
Character collapse for a TR18-006 two-sum block such as `(a+y)_2`,
`(a+z)_3`, `(y+z)_5`, or `(p+q)`.
-/
theorem avg_hCharacter_two_add_block_eq_indicator {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (X Y D : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        hCharacter B X x * hCharacter B Y y *
          hCharacter B D (fun i => x i + y i))) =
      (if X = D then 1 else 0) * (if Y = D then 1 else 0) := by
  simp_rw [hCharacter_add_right B D]
  calc
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        hCharacter B X x * hCharacter B Y y * (hCharacter B D x * hCharacter B D y)))
        = Probability.avg (fun x : HVertex ι V =>
            (hCharacter B X x * hCharacter B D x) * (if Y = D then 1 else 0)) := by
          apply Probability.avg_eq_of_const
          intro x
          calc
            Probability.avg (fun y : HVertex ι V =>
              hCharacter B X x * hCharacter B Y y * (hCharacter B D x * hCharacter B D y))
                = Probability.avg (fun y : HVertex ι V =>
                    (hCharacter B X x * hCharacter B D x) *
                      (hCharacter B Y y * hCharacter B D y)) := by
                  apply Probability.avg_eq_of_const
                  intro y
                  ring
            _ = (hCharacter B X x * hCharacter B D x) * (if Y = D then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
    _ = (if X = D then 1 else 0) * (if Y = D then 1 else 0) := by
          calc
            Probability.avg (fun x : HVertex ι V =>
              (hCharacter B X x * hCharacter B D x) * (if Y = D then 1 else 0))
                = Probability.avg (fun x : HVertex ι V =>
                    (if Y = D then 1 else 0) * (hCharacter B X x * hCharacter B D x)) := by
                  apply Probability.avg_eq_of_const
                  intro x
                  ring
            _ = (if Y = D then 1 else 0) * (if X = D then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
            _ = (if X = D then 1 else 0) * (if Y = D then 1 else 0) := by
                  ring

/--
Character collapse for a two-sum block with an additional occurrence of the
left variable, as in the `p_Δ₁` coordinate of Section 7.
-/
theorem avg_hCharacter_two_add_block_left_extra_eq_indicator {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (X Y D E : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        hCharacter B X x * hCharacter B Y y *
          hCharacter B D (fun i => x i + y i) * hCharacter B E x)) =
      (if (∀ i, X i + D i + E i = 0) then 1 else 0) *
        (if Y = D then 1 else 0) := by
  simp_rw [hCharacter_add_right B D]
  calc
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        hCharacter B X x * hCharacter B Y y *
          (hCharacter B D x * hCharacter B D y) * hCharacter B E x))
        = Probability.avg (fun x : HVertex ι V =>
            (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
              (if Y = D then 1 else 0)) := by
          apply Probability.avg_eq_of_const
          intro x
          calc
            Probability.avg (fun y : HVertex ι V =>
              hCharacter B X x * hCharacter B Y y *
                (hCharacter B D x * hCharacter B D y) * hCharacter B E x)
                = Probability.avg (fun y : HVertex ι V =>
                    (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                      (hCharacter B Y y * hCharacter B D y)) := by
                  apply Probability.avg_eq_of_const
                  intro y
                  ring
            _ = (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                (if Y = D then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
    _ = (if (∀ i, X i + D i + E i = 0) then 1 else 0) *
        (if Y = D then 1 else 0) := by
          calc
            Probability.avg (fun x : HVertex ι V =>
              (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                (if Y = D then 1 else 0))
                = Probability.avg (fun x : HVertex ι V =>
                    (if Y = D then 1 else 0) *
                      (hCharacter B X x * hCharacter B D x * hCharacter B E x)) := by
                  apply Probability.avg_eq_of_const
                  intro x
                  ring
            _ = (if Y = D then 1 else 0) *
                (if (∀ i, X i + D i + E i = 0) then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_three_mul_eq_if_sum_eq_zero B hB]
            _ = (if (∀ i, X i + D i + E i = 0) then 1 else 0) *
                (if Y = D then 1 else 0) := by
                  ring

/--
Character collapse for the Section 7 mixed block involving both `(p+q)` and
`z+p`, as in the `Δ₀'`/`Ψ₇a` coordinates.
-/
theorem avg_hCharacter_two_add_with_cross_left_eq_indicator {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (X Y Z D E : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        Probability.avg (fun z : HVertex ι V =>
          hCharacter B X x * hCharacter B Y y * hCharacter B Z z *
            hCharacter B D (fun i => x i + y i) *
              hCharacter B E (fun i => z i + x i)))) =
      (if (∀ i, X i + D i + E i = 0) then 1 else 0) *
        (if Y = D then 1 else 0) * (if Z = E then 1 else 0) := by
  simp_rw [hCharacter_add_right B D]
  simp_rw [hCharacter_add_right B E]
  calc
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        Probability.avg (fun z : HVertex ι V =>
          hCharacter B X x * hCharacter B Y y * hCharacter B Z z *
            (hCharacter B D x * hCharacter B D y) *
              (hCharacter B E z * hCharacter B E x))))
        = Probability.avg (fun x : HVertex ι V =>
            Probability.avg (fun y : HVertex ι V =>
              (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                (hCharacter B Y y * hCharacter B D y) *
                  (if Z = E then 1 else 0))) := by
          apply Probability.avg_eq_of_const
          intro x
          apply Probability.avg_eq_of_const
          intro y
          calc
            Probability.avg (fun z : HVertex ι V =>
              hCharacter B X x * hCharacter B Y y * hCharacter B Z z *
                (hCharacter B D x * hCharacter B D y) *
                  (hCharacter B E z * hCharacter B E x))
                = Probability.avg (fun z : HVertex ι V =>
                    ((hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                      (hCharacter B Y y * hCharacter B D y)) *
                        (hCharacter B Z z * hCharacter B E z)) := by
                  apply Probability.avg_eq_of_const
                  intro z
                  ring
            _ = ((hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                    (hCharacter B Y y * hCharacter B D y)) *
                  (if Z = E then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
    _ = Probability.avg (fun x : HVertex ι V =>
            (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
              (if Y = D then 1 else 0) * (if Z = E then 1 else 0)) := by
          apply Probability.avg_eq_of_const
          intro x
          calc
            Probability.avg (fun y : HVertex ι V =>
              (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                (hCharacter B Y y * hCharacter B D y) *
                  (if Z = E then 1 else 0))
                = Probability.avg (fun y : HVertex ι V =>
                    ((hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                      (if Z = E then 1 else 0)) *
                        (hCharacter B Y y * hCharacter B D y)) := by
                  apply Probability.avg_eq_of_const
                  intro y
                  ring
            _ = ((hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                    (if Z = E then 1 else 0)) *
                  (if Y = D then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
            _ = (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                  (if Y = D then 1 else 0) * (if Z = E then 1 else 0) := by
                  ring
    _ = (if (∀ i, X i + D i + E i = 0) then 1 else 0) *
        (if Y = D then 1 else 0) * (if Z = E then 1 else 0) := by
          calc
            Probability.avg (fun x : HVertex ι V =>
              (hCharacter B X x * hCharacter B D x * hCharacter B E x) *
                (if Y = D then 1 else 0) * (if Z = E then 1 else 0))
                = Probability.avg (fun x : HVertex ι V =>
                    (((if Y = D then 1 else 0) * (if Z = E then 1 else 0)) *
                      (hCharacter B X x * hCharacter B D x * hCharacter B E x))) := by
                  apply Probability.avg_eq_of_const
                  intro x
                  ring
            _ = (((if Y = D then 1 else 0) * (if Z = E then 1 else 0)) *
                    (if (∀ i, X i + D i + E i = 0) then 1 else 0)) := by
                  rw [avg_const_mul_hCharacter_three_mul_eq_if_sum_eq_zero B hB]
            _ = (if (∀ i, X i + D i + E i = 0) then 1 else 0) *
                (if Y = D then 1 else 0) * (if Z = E then 1 else 0) := by
                  ring

/--
Character collapse for the TR18-006 Section 7 block `(a+y+z)_1`.
The three independent averages force all three one-variable frequencies to
match the frequency of the summed block.
-/
theorem avg_hCharacter_three_add_block_eq_indicator {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (A Y Z D : ι → V) :
    Probability.avg (fun a : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        Probability.avg (fun z : HVertex ι V =>
          hCharacter B A a * hCharacter B Y y * hCharacter B Z z *
            hCharacter B D (fun i => a i + y i + z i)))) =
      (if A = D then 1 else 0) * (if Y = D then 1 else 0) *
        (if Z = D then 1 else 0) := by
  simp_rw [hCharacter_add_right_three B D]
  calc
    Probability.avg (fun a : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        Probability.avg (fun z : HVertex ι V =>
          hCharacter B A a * hCharacter B Y y * hCharacter B Z z *
            (hCharacter B D a * hCharacter B D y * hCharacter B D z))))
        = Probability.avg (fun a : HVertex ι V =>
            Probability.avg (fun y : HVertex ι V =>
              (hCharacter B A a * hCharacter B D a) *
                (hCharacter B Y y * hCharacter B D y) *
                  (if Z = D then 1 else 0))) := by
          apply Probability.avg_eq_of_const
          intro a
          apply Probability.avg_eq_of_const
          intro y
          calc
            Probability.avg (fun z : HVertex ι V =>
              hCharacter B A a * hCharacter B Y y * hCharacter B Z z *
                (hCharacter B D a * hCharacter B D y * hCharacter B D z))
                = Probability.avg (fun z : HVertex ι V =>
                    ((hCharacter B A a * hCharacter B D a) *
                      (hCharacter B Y y * hCharacter B D y)) *
                        (hCharacter B Z z * hCharacter B D z)) := by
                  apply Probability.avg_eq_of_const
                  intro z
                  ring
            _ = ((hCharacter B A a * hCharacter B D a) *
                      (hCharacter B Y y * hCharacter B D y)) *
                    (if Z = D then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
    _ = Probability.avg (fun a : HVertex ι V =>
            (hCharacter B A a * hCharacter B D a) *
              (if Y = D then 1 else 0) * (if Z = D then 1 else 0)) := by
          apply Probability.avg_eq_of_const
          intro a
          calc
            Probability.avg (fun y : HVertex ι V =>
              (hCharacter B A a * hCharacter B D a) *
                (hCharacter B Y y * hCharacter B D y) *
                  (if Z = D then 1 else 0))
                = Probability.avg (fun y : HVertex ι V =>
                    ((hCharacter B A a * hCharacter B D a) *
                      (if Z = D then 1 else 0)) *
                        (hCharacter B Y y * hCharacter B D y)) := by
                  apply Probability.avg_eq_of_const
                  intro y
                  ring
            _ = ((hCharacter B A a * hCharacter B D a) *
                    (if Z = D then 1 else 0)) *
                  (if Y = D then 1 else 0) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
            _ = (hCharacter B A a * hCharacter B D a) *
                  (if Y = D then 1 else 0) * (if Z = D then 1 else 0) := by
                  ring
    _ = (if A = D then 1 else 0) * (if Y = D then 1 else 0) *
        (if Z = D then 1 else 0) := by
          calc
            Probability.avg (fun a : HVertex ι V =>
              (hCharacter B A a * hCharacter B D a) *
                (if Y = D then 1 else 0) * (if Z = D then 1 else 0))
                = Probability.avg (fun a : HVertex ι V =>
                    (((if Y = D then 1 else 0) * (if Z = D then 1 else 0)) *
                      (hCharacter B A a * hCharacter B D a))) := by
                  apply Probability.avg_eq_of_const
                  intro a
                  ring
            _ = (((if Y = D then 1 else 0) * (if Z = D then 1 else 0)) *
                    (if A = D then 1 else 0)) := by
                  rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
            _ = (if A = D then 1 else 0) * (if Y = D then 1 else 0) *
                (if Z = D then 1 else 0) := by
                  ring

/--
Constant-multiple form of the TR18-006 two-sum block collapse.
This is used when the other independent Fourier blocks are held fixed.
-/
theorem avg_const_mul_hCharacter_two_add_block_eq_indicator {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (X Y D : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        c * (hCharacter B X x * hCharacter B Y y *
          hCharacter B D (fun i => x i + y i)))) =
      c * ((if X = D then 1 else 0) * (if Y = D then 1 else 0)) := by
  simp_rw [Probability.avg_mul_left]
  rw [avg_hCharacter_two_add_block_eq_indicator B hB]

/--
Constant-multiple form of the two-sum block collapse with an additional
occurrence of the left variable.
-/
theorem avg_const_mul_hCharacter_two_add_block_left_extra_eq_indicator {ι : Type u}
    {V : Type v} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (X Y D E : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        c * (hCharacter B X x * hCharacter B Y y *
          hCharacter B D (fun i => x i + y i) * hCharacter B E x))) =
      c * ((if (∀ i, X i + D i + E i = 0) then 1 else 0) *
        (if Y = D then 1 else 0)) := by
  simp_rw [Probability.avg_mul_left]
  rw [avg_hCharacter_two_add_block_left_extra_eq_indicator B hB]

/--
Constant-multiple form of the mixed Section 7 block involving both `(p+q)`
and `z+p`.
-/
theorem avg_const_mul_hCharacter_two_add_with_cross_left_eq_indicator {ι : Type u}
    {V : Type v} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (X Y Z D E : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        Probability.avg (fun z : HVertex ι V =>
          c * (hCharacter B X x * hCharacter B Y y * hCharacter B Z z *
            hCharacter B D (fun i => x i + y i) *
              hCharacter B E (fun i => z i + x i))))) =
      c * ((if (∀ i, X i + D i + E i = 0) then 1 else 0) *
        (if Y = D then 1 else 0) * (if Z = E then 1 else 0)) := by
  simp_rw [Probability.avg_mul_left]
  rw [avg_hCharacter_two_add_with_cross_left_eq_indicator B hB]

/--
Constant-multiple form of the TR18-006 Section 7 `(a+y+z)_1` block collapse.
-/
theorem avg_const_mul_hCharacter_three_add_block_eq_indicator {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (A Y Z D : ι → V) :
    Probability.avg (fun a : HVertex ι V =>
      Probability.avg (fun y : HVertex ι V =>
        Probability.avg (fun z : HVertex ι V =>
          c * (hCharacter B A a * hCharacter B Y y * hCharacter B Z z *
            hCharacter B D (fun i => a i + y i + z i))))) =
      c * ((if A = D then 1 else 0) * (if Y = D then 1 else 0) *
        (if Z = D then 1 else 0)) := by
  simp_rw [Probability.avg_mul_left]
  rw [avg_hCharacter_three_add_block_eq_indicator B hB]

/-- A Section 7 three-sum character block, such as `(a+y+z)_1`. -/
def section7ThreeSumCharacterBlock {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (A Y Z D : ι → V)
    (a y z : HVertex ι V) : ℝ :=
  hCharacter B A a * hCharacter B Y y * hCharacter B Z z *
    hCharacter B D (fun i => a i + y i + z i)

/-- The indicator forced by averaging a Section 7 three-sum character block. -/
def section7ThreeSumIndicator {ι : Type u} {V : Type v} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] (A Y Z D : ι → V) : ℝ :=
  (if A = D then 1 else 0) * (if Y = D then 1 else 0) *
    (if Z = D then 1 else 0)

/-- A Section 7 two-sum character block, such as `(a+y)`, `(a+z)`, or `(y+z)`. -/
def section7TwoSumCharacterBlock {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (X Y D : ι → V)
    (x y : HVertex ι V) : ℝ :=
  hCharacter B X x * hCharacter B Y y * hCharacter B D (fun i => x i + y i)

/-- The indicator forced by averaging a Section 7 two-sum character block. -/
def section7TwoSumIndicator {ι : Type u} {V : Type v} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] (X Y D : ι → V) : ℝ :=
  (if X = D then 1 else 0) * (if Y = D then 1 else 0)

/-- A Section 7 one-variable pair block. -/
def section7PairCharacterBlock {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (X D : ι → V)
    (x : HVertex ι V) : ℝ :=
  hCharacter B X x * hCharacter B D x

/-- The indicator forced by averaging a Section 7 one-variable pair block. -/
def section7PairIndicator {ι : Type u} {V : Type v} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] (X D : ι → V) : ℝ :=
  if X = D then 1 else 0

/-- A Section 7 three-sum block multiplied by an independent two-sum block. -/
def section7ThreeSumTwoSumCharacterBlock
    {ι1 ι2 : Type u} {V : Type v} [Fintype ι1] [Fintype ι2]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (a1 y1 z1 : HVertex ι1 V) (a2 y2 : HVertex ι2 V) : ℝ :=
  section7ThreeSumCharacterBlock B A1 Y1 Z1 D1 a1 y1 z1 *
    section7TwoSumCharacterBlock B A2 Y2 D2 a2 y2

/-- The indicator for a Section 7 three-sum block times an independent two-sum block. -/
def section7ThreeSumTwoSumIndicator
    {ι1 ι2 : Type u} {V : Type v} [Fintype ι1] [Fintype ι2]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq V]
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V) : ℝ :=
  section7ThreeSumIndicator A1 Y1 Z1 D1 * section7TwoSumIndicator A2 Y2 D2

/-- A Section 7 two-sum block multiplied by an independent one-variable pair block. -/
def section7TwoSumPairCharacterBlock
    {ι1 ι2 : Type u} {V : Type v} [Fintype ι1] [Fintype ι2]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (X Y D : ι1 → V) (U E : ι2 → V)
    (x y : HVertex ι1 V) (u : HVertex ι2 V) : ℝ :=
  section7TwoSumCharacterBlock B X Y D x y * section7PairCharacterBlock B U E u

/-- The indicator for a Section 7 two-sum block times an independent pair block. -/
def section7TwoSumPairIndicator
    {ι1 ι2 : Type u} {V : Type v} [Fintype ι1] [Fintype ι2]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq V]
    (X Y D : ι1 → V) (U E : ι2 → V) : ℝ :=
  section7TwoSumIndicator X Y D * section7PairIndicator U E

/-- The Section 7 `Δ₀'` character block containing `(p+q)` and `z+p`. -/
def section7Delta0PrimeCharacterBlock {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (P Q Z D E : ι → V)
    (p q z : HVertex ι V) : ℝ :=
  hCharacter B P p * hCharacter B Q q * hCharacter B Z z *
    hCharacter B D (fun i => p i + q i) * hCharacter B E (fun i => z i + p i)

/-- The indicator forced by averaging the Section 7 `Δ₀'` block. -/
def section7Delta0PrimeIndicator {ι : Type u} {V : Type v} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P Q Z D E : ι → V) : ℝ :=
  (if (∀ i, P i + D i + E i = 0) then 1 else 0) *
    (if Q = D then 1 else 0) * (if Z = E then 1 else 0)

/-- The Section 7 `Δ₀''` character block containing only `(p+q)`. -/
def section7Delta0DoublePrimeCharacterBlock {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (P Q D : ι → V)
    (p q : HVertex ι V) : ℝ :=
  hCharacter B P p * hCharacter B Q q * hCharacter B D (fun i => p i + q i)

/-- The indicator forced by averaging the Section 7 `Δ₀''` block. -/
def section7Delta0DoublePrimeIndicator {ι : Type u} {V : Type v} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] (P Q D : ι → V) : ℝ :=
  (if P = D then 1 else 0) * (if Q = D then 1 else 0)

/-- The Section 7 `Δ₁` character block with an extra occurrence of `p`. -/
def section7Delta1CharacterBlock {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (P Q D E : ι → V)
    (p q : HVertex ι V) : ℝ :=
  hCharacter B P p * hCharacter B Q q *
    hCharacter B D (fun i => p i + q i) * hCharacter B E p

/-- The indicator forced by averaging the Section 7 `Δ₁` block. -/
def section7Delta1Indicator {ι : Type u} {V : Type v} [Fintype ι]
    [DecidableEq ι] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P Q D E : ι → V) : ℝ :=
  (if (∀ i, P i + D i + E i = 0) then 1 else 0) *
    (if Q = D then 1 else 0)

/-- The combined Section 7 `p/q` character block. -/
def section7PQCharacterBlock
    {ι0 ι0pp ι1 : Type u} {V : Type v}
    [Fintype ι0] [Fintype ι0pp] [Fintype ι1]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 D1 E1 : ι1 → V)
    (p0 q0 z0 : HVertex ι0 V) (p0pp q0pp : HVertex ι0pp V)
    (p1 q1 : HVertex ι1 V) : ℝ :=
  (section7Delta0PrimeCharacterBlock B P0 Q0 Z0 D0 E0 p0 q0 z0 *
    section7Delta0DoublePrimeCharacterBlock B P0pp Q0pp D0pp p0pp q0pp) *
      section7Delta1CharacterBlock B P1 Q1 D1 E1 p1 q1

/-- The indicator for the combined Section 7 `p/q` character block. -/
def section7PQIndicator
    {ι0 ι0pp ι1 : Type u} {V : Type v}
    [Fintype ι0] [Fintype ι0pp] [Fintype ι1]
    [DecidableEq ι0] [DecidableEq ι0pp] [DecidableEq ι1] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 D1 E1 : ι1 → V) : ℝ :=
  section7Delta0PrimeIndicator P0 Q0 Z0 D0 E0 *
    section7Delta0DoublePrimeIndicator P0pp Q0pp D0pp *
      section7Delta1Indicator P1 Q1 D1 E1

/--
Joint collapse of the three Section 7 blocks involving the `p` and `q`
variables: `Δ₀'`, `Δ₀''`, and `Δ₁`.
-/
theorem avg_section7_pq_character_blocks_eq_indicators
    {ι0 ι0pp ι1 : Type u} {V : Type v}
    [Fintype ι0] [DecidableEq ι0] [Fintype ι0pp] [DecidableEq ι0pp]
    [Fintype ι1] [DecidableEq ι1] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 D1 E1 : ι1 → V) :
    Probability.avg (fun p0 : HVertex ι0 V =>
      Probability.avg (fun q0 : HVertex ι0 V =>
        Probability.avg (fun z0 : HVertex ι0 V =>
          Probability.avg (fun p0pp : HVertex ι0pp V =>
            Probability.avg (fun q0pp : HVertex ι0pp V =>
              Probability.avg (fun p1 : HVertex ι1 V =>
                Probability.avg (fun q1 : HVertex ι1 V =>
                  (section7Delta0PrimeCharacterBlock B P0 Q0 Z0 D0 E0 p0 q0 z0 *
                    section7Delta0DoublePrimeCharacterBlock B P0pp Q0pp D0pp p0pp q0pp) *
                      section7Delta1CharacterBlock B P1 Q1 D1 E1 p1 q1))))))) =
      section7Delta0PrimeIndicator P0 Q0 Z0 D0 E0 *
        section7Delta0DoublePrimeIndicator P0pp Q0pp D0pp *
          section7Delta1Indicator P1 Q1 D1 E1 := by
  unfold section7Delta0PrimeCharacterBlock section7Delta0DoublePrimeCharacterBlock
    section7Delta1CharacterBlock section7Delta0PrimeIndicator
    section7Delta0DoublePrimeIndicator section7Delta1Indicator
  calc
    Probability.avg (fun p0 : HVertex ι0 V =>
      Probability.avg (fun q0 : HVertex ι0 V =>
        Probability.avg (fun z0 : HVertex ι0 V =>
          Probability.avg (fun p0pp : HVertex ι0pp V =>
            Probability.avg (fun q0pp : HVertex ι0pp V =>
              Probability.avg (fun p1 : HVertex ι1 V =>
                Probability.avg (fun q1 : HVertex ι1 V =>
                  (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                    hCharacter B D0 (fun i => p0 i + q0 i) *
                      hCharacter B E0 (fun i => z0 i + p0 i) *
                    (hCharacter B P0pp p0pp * hCharacter B Q0pp q0pp *
                      hCharacter B D0pp (fun i => p0pp i + q0pp i))) *
                    (hCharacter B P1 p1 * hCharacter B Q1 q1 *
                      hCharacter B D1 (fun i => p1 i + q1 i) *
                        hCharacter B E1 p1))))))))
        = Probability.avg (fun p0 : HVertex ι0 V =>
            Probability.avg (fun q0 : HVertex ι0 V =>
              Probability.avg (fun z0 : HVertex ι0 V =>
                Probability.avg (fun p0pp : HVertex ι0pp V =>
                  Probability.avg (fun q0pp : HVertex ι0pp V =>
                    (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                      hCharacter B D0 (fun i => p0 i + q0 i) *
                        hCharacter B E0 (fun i => z0 i + p0 i) *
                      (hCharacter B P0pp p0pp * hCharacter B Q0pp q0pp *
                        hCharacter B D0pp (fun i => p0pp i + q0pp i))) *
                      ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                        (if Q1 = D1 then 1 else 0))))))) := by
          apply Probability.avg_eq_of_const
          intro p0
          apply Probability.avg_eq_of_const
          intro q0
          apply Probability.avg_eq_of_const
          intro z0
          apply Probability.avg_eq_of_const
          intro p0pp
          apply Probability.avg_eq_of_const
          intro q0pp
          rw [avg_const_mul_hCharacter_two_add_block_left_extra_eq_indicator B hB]
    _ = Probability.avg (fun p0 : HVertex ι0 V =>
            Probability.avg (fun q0 : HVertex ι0 V =>
              Probability.avg (fun z0 : HVertex ι0 V =>
                (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                  hCharacter B D0 (fun i => p0 i + q0 i) *
                    hCharacter B E0 (fun i => z0 i + p0 i) *
                  ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                    (if Q1 = D1 then 1 else 0))) *
                  ((if P0pp = D0pp then 1 else 0) *
                    (if Q0pp = D0pp then 1 else 0))))) := by
          apply Probability.avg_eq_of_const
          intro p0
          apply Probability.avg_eq_of_const
          intro q0
          apply Probability.avg_eq_of_const
          intro z0
          calc
            Probability.avg (fun p0pp : HVertex ι0pp V =>
              Probability.avg (fun q0pp : HVertex ι0pp V =>
                (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                  hCharacter B D0 (fun i => p0 i + q0 i) *
                    hCharacter B E0 (fun i => z0 i + p0 i) *
                  (hCharacter B P0pp p0pp * hCharacter B Q0pp q0pp *
                    hCharacter B D0pp (fun i => p0pp i + q0pp i))) *
                  ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                    (if Q1 = D1 then 1 else 0))))
                = Probability.avg (fun p0pp : HVertex ι0pp V =>
                    Probability.avg (fun q0pp : HVertex ι0pp V =>
                      (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                        hCharacter B D0 (fun i => p0 i + q0 i) *
                          hCharacter B E0 (fun i => z0 i + p0 i) *
                        ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                          (if Q1 = D1 then 1 else 0))) *
                        (hCharacter B P0pp p0pp * hCharacter B Q0pp q0pp *
                          hCharacter B D0pp (fun i => p0pp i + q0pp i)))) := by
                  apply Probability.avg_eq_of_const
                  intro p0pp
                  apply Probability.avg_eq_of_const
                  intro q0pp
                  ring
            _ = (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                    hCharacter B D0 (fun i => p0 i + q0 i) *
                      hCharacter B E0 (fun i => z0 i + p0 i) *
                    ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                      (if Q1 = D1 then 1 else 0))) *
                  ((if P0pp = D0pp then 1 else 0) *
                    (if Q0pp = D0pp then 1 else 0)) := by
                  rw [avg_const_mul_hCharacter_two_add_block_eq_indicator B hB]
    _ = section7Delta0PrimeIndicator P0 Q0 Z0 D0 E0 *
        section7Delta0DoublePrimeIndicator P0pp Q0pp D0pp *
          section7Delta1Indicator P1 Q1 D1 E1 := by
          unfold section7Delta0PrimeIndicator section7Delta0DoublePrimeIndicator
            section7Delta1Indicator
          calc
            Probability.avg (fun p0 : HVertex ι0 V =>
              Probability.avg (fun q0 : HVertex ι0 V =>
                Probability.avg (fun z0 : HVertex ι0 V =>
                  (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                    hCharacter B D0 (fun i => p0 i + q0 i) *
                      hCharacter B E0 (fun i => z0 i + p0 i) *
                    ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                      (if Q1 = D1 then 1 else 0))) *
                    ((if P0pp = D0pp then 1 else 0) *
                      (if Q0pp = D0pp then 1 else 0)))))
                = Probability.avg (fun p0 : HVertex ι0 V =>
                    Probability.avg (fun q0 : HVertex ι0 V =>
                      Probability.avg (fun z0 : HVertex ι0 V =>
                        (((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                          (if Q1 = D1 then 1 else 0)) *
                          ((if P0pp = D0pp then 1 else 0) *
                            (if Q0pp = D0pp then 1 else 0))) *
                          (hCharacter B P0 p0 * hCharacter B Q0 q0 * hCharacter B Z0 z0 *
                            hCharacter B D0 (fun i => p0 i + q0 i) *
                              hCharacter B E0 (fun i => z0 i + p0 i))))) := by
                  apply Probability.avg_eq_of_const
                  intro p0
                  apply Probability.avg_eq_of_const
                  intro q0
                  apply Probability.avg_eq_of_const
                  intro z0
                  ring
            _ = (((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                    (if Q1 = D1 then 1 else 0)) *
                  ((if P0pp = D0pp then 1 else 0) *
                    (if Q0pp = D0pp then 1 else 0))) *
                ((if (∀ i, P0 i + D0 i + E0 i = 0) then 1 else 0) *
                  (if Q0 = D0 then 1 else 0) * (if Z0 = E0 then 1 else 0)) := by
                  rw [avg_const_mul_hCharacter_two_add_with_cross_left_eq_indicator B hB]
            _ = ((if (∀ i, P0 i + D0 i + E0 i = 0) then 1 else 0) *
                  (if Q0 = D0 then 1 else 0) * (if Z0 = E0 then 1 else 0)) *
                ((if P0pp = D0pp then 1 else 0) *
                  (if Q0pp = D0pp then 1 else 0)) *
                  ((if (∀ i, P1 i + D1 i + E1 i = 0) then 1 else 0) *
                    (if Q1 = D1 then 1 else 0)) := by
                  ring

/-- Constant-multiple form of the combined Section 7 `p/q` block collapse. -/
theorem avg_const_mul_section7_pq_character_block_eq_indicator
    {ι0 ι0pp ι1 : Type u} {V : Type v}
    [Fintype ι0] [DecidableEq ι0] [Fintype ι0pp] [DecidableEq ι0pp]
    [Fintype ι1] [DecidableEq ι1] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (r : ℝ) (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 D1 E1 : ι1 → V) :
    Probability.avg (fun p0 : HVertex ι0 V =>
      Probability.avg (fun q0 : HVertex ι0 V =>
        Probability.avg (fun z0 : HVertex ι0 V =>
          Probability.avg (fun p0pp : HVertex ι0pp V =>
            Probability.avg (fun q0pp : HVertex ι0pp V =>
              Probability.avg (fun p1 : HVertex ι1 V =>
                Probability.avg (fun q1 : HVertex ι1 V =>
                  r * section7PQCharacterBlock B P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
                    P1 Q1 D1 E1 p0 q0 z0 p0pp q0pp p1 q1))))))) =
      r * section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 D1 E1 := by
  unfold section7PQCharacterBlock section7PQIndicator
  rw [avg_seven_mul_left]
  rw [avg_section7_pq_character_blocks_eq_indicators B hB]

/--
Joint collapse of the Section 7 `Σ₁` and `Σ₂` blocks:
`(a+y+z)_1` and `(a+y)_2`.
-/
theorem avg_section7_sigma1_sigma2_character_blocks_eq_indicators
    {ι1 ι2 : Type u} {V : Type v}
    [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V) :
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              section7ThreeSumCharacterBlock B A1 Y1 Z1 D1 a1 y1 z1 *
                section7TwoSumCharacterBlock B A2 Y2 D2 a2 y2))))) =
      section7ThreeSumIndicator A1 Y1 Z1 D1 * section7TwoSumIndicator A2 Y2 D2 := by
  unfold section7ThreeSumCharacterBlock section7TwoSumCharacterBlock
    section7ThreeSumIndicator section7TwoSumIndicator
  calc
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              (hCharacter B A1 a1 * hCharacter B Y1 y1 * hCharacter B Z1 z1 *
                hCharacter B D1 (fun i => a1 i + y1 i + z1 i)) *
                (hCharacter B A2 a2 * hCharacter B Y2 y2 *
                  hCharacter B D2 (fun i => a2 i + y2 i)))))))
        = Probability.avg (fun a1 : HVertex ι1 V =>
            Probability.avg (fun y1 : HVertex ι1 V =>
              Probability.avg (fun z1 : HVertex ι1 V =>
                (hCharacter B A1 a1 * hCharacter B Y1 y1 * hCharacter B Z1 z1 *
                  hCharacter B D1 (fun i => a1 i + y1 i + z1 i)) *
                  ((if A2 = D2 then 1 else 0) * (if Y2 = D2 then 1 else 0))))) := by
          apply Probability.avg_eq_of_const
          intro a1
          apply Probability.avg_eq_of_const
          intro y1
          apply Probability.avg_eq_of_const
          intro z1
          rw [avg_const_mul_hCharacter_two_add_block_eq_indicator B hB]
    _ = (if A1 = D1 then 1 else 0) * (if Y1 = D1 then 1 else 0) *
        (if Z1 = D1 then 1 else 0) *
          ((if A2 = D2 then 1 else 0) * (if Y2 = D2 then 1 else 0)) := by
          calc
            Probability.avg (fun a1 : HVertex ι1 V =>
              Probability.avg (fun y1 : HVertex ι1 V =>
                Probability.avg (fun z1 : HVertex ι1 V =>
                  (hCharacter B A1 a1 * hCharacter B Y1 y1 * hCharacter B Z1 z1 *
                    hCharacter B D1 (fun i => a1 i + y1 i + z1 i)) *
                    ((if A2 = D2 then 1 else 0) * (if Y2 = D2 then 1 else 0)))))
                = Probability.avg (fun a1 : HVertex ι1 V =>
                    Probability.avg (fun y1 : HVertex ι1 V =>
                      Probability.avg (fun z1 : HVertex ι1 V =>
                        ((if A2 = D2 then 1 else 0) * (if Y2 = D2 then 1 else 0)) *
                          (hCharacter B A1 a1 * hCharacter B Y1 y1 * hCharacter B Z1 z1 *
                            hCharacter B D1 (fun i => a1 i + y1 i + z1 i))))) := by
                  apply Probability.avg_eq_of_const
                  intro a1
                  apply Probability.avg_eq_of_const
                  intro y1
                  apply Probability.avg_eq_of_const
                  intro z1
                  ring
            _ = ((if A2 = D2 then 1 else 0) * (if Y2 = D2 then 1 else 0)) *
                ((if A1 = D1 then 1 else 0) * (if Y1 = D1 then 1 else 0) *
                  (if Z1 = D1 then 1 else 0)) := by
                  rw [avg_const_mul_hCharacter_three_add_block_eq_indicator B hB]
            _ = (if A1 = D1 then 1 else 0) * (if Y1 = D1 then 1 else 0) *
                (if Z1 = D1 then 1 else 0) *
                  ((if A2 = D2 then 1 else 0) * (if Y2 = D2 then 1 else 0)) := by
                  ring

/--
Constant-multiple form of the Section 7 `Σ₁`/`Σ₂` joint collapse.
-/
theorem avg_const_mul_section7_threeSum_twoSum_character_block_eq_indicator
    {ι1 ι2 : Type u} {V : Type v}
    [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (c : ℝ)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V) :
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              c * section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                a1 y1 z1 a2 y2))))) =
      c * section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2 := by
  unfold section7ThreeSumTwoSumCharacterBlock section7ThreeSumTwoSumIndicator
  rw [avg_five_mul_left]
  rw [avg_section7_sigma1_sigma2_character_blocks_eq_indicators B hB]

/--
Joint collapse of a Section 7 two-sum block and an independent one-variable
pair block.  This covers both `(y+z)_5` with `y_6` and `(a+z)_3` with `a_4`.
-/
theorem avg_section7_twoSum_pair_character_blocks_eq_indicators
    {ι5 ι6 : Type u} {V : Type v}
    [Fintype ι5] [DecidableEq ι5] [Fintype ι6] [DecidableEq ι6]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V) :
    Probability.avg (fun y5 : HVertex ι5 V =>
      Probability.avg (fun z5 : HVertex ι5 V =>
        Probability.avg (fun y6 : HVertex ι6 V =>
          section7TwoSumCharacterBlock B Y5 Z5 D5 y5 z5 *
            section7PairCharacterBlock B Y6 D6 y6))) =
      section7TwoSumIndicator Y5 Z5 D5 * section7PairIndicator Y6 D6 := by
  unfold section7TwoSumCharacterBlock section7PairCharacterBlock
    section7TwoSumIndicator section7PairIndicator
  calc
    Probability.avg (fun y5 : HVertex ι5 V =>
      Probability.avg (fun z5 : HVertex ι5 V =>
        Probability.avg (fun y6 : HVertex ι6 V =>
          (hCharacter B Y5 y5 * hCharacter B Z5 z5 *
            hCharacter B D5 (fun i => y5 i + z5 i)) *
            (hCharacter B Y6 y6 * hCharacter B D6 y6))))
        = Probability.avg (fun y5 : HVertex ι5 V =>
            Probability.avg (fun z5 : HVertex ι5 V =>
              (hCharacter B Y5 y5 * hCharacter B Z5 z5 *
                hCharacter B D5 (fun i => y5 i + z5 i)) *
                (if Y6 = D6 then 1 else 0))) := by
          apply Probability.avg_eq_of_const
          intro y5
          apply Probability.avg_eq_of_const
          intro z5
          rw [avg_const_mul_hCharacter_mul_eq_if_eq B hB]
    _ = (if Y5 = D5 then 1 else 0) * (if Z5 = D5 then 1 else 0) *
        (if Y6 = D6 then 1 else 0) := by
          calc
            Probability.avg (fun y5 : HVertex ι5 V =>
              Probability.avg (fun z5 : HVertex ι5 V =>
                (hCharacter B Y5 y5 * hCharacter B Z5 z5 *
                  hCharacter B D5 (fun i => y5 i + z5 i)) *
                  (if Y6 = D6 then 1 else 0)))
                = Probability.avg (fun y5 : HVertex ι5 V =>
                    Probability.avg (fun z5 : HVertex ι5 V =>
                      (if Y6 = D6 then 1 else 0) *
                        (hCharacter B Y5 y5 * hCharacter B Z5 z5 *
                          hCharacter B D5 (fun i => y5 i + z5 i)))) := by
                  apply Probability.avg_eq_of_const
                  intro y5
                  apply Probability.avg_eq_of_const
                  intro z5
                  ring
            _ = (if Y6 = D6 then 1 else 0) *
                ((if Y5 = D5 then 1 else 0) * (if Z5 = D5 then 1 else 0)) := by
                  rw [avg_const_mul_hCharacter_two_add_block_eq_indicator B hB]
            _ = (if Y5 = D5 then 1 else 0) * (if Z5 = D5 then 1 else 0) *
                (if Y6 = D6 then 1 else 0) := by
                  ring

/--
Constant-multiple form of the Section 7 two-sum/pair joint collapse.
-/
theorem avg_const_mul_section7_twoSum_pair_character_block_eq_indicator
    {ι1 ι2 : Type u} {V : Type v}
    [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (c : ℝ)
    (X Y D : ι1 → V) (U E : ι2 → V) :
    Probability.avg (fun x : HVertex ι1 V =>
      Probability.avg (fun y : HVertex ι1 V =>
        Probability.avg (fun u : HVertex ι2 V =>
          c * section7TwoSumPairCharacterBlock B X Y D U E x y u))) =
      c * section7TwoSumPairIndicator X Y D U E := by
  unfold section7TwoSumPairCharacterBlock section7TwoSumPairIndicator
  rw [avg_three_mul_left]
  rw [avg_section7_twoSum_pair_character_blocks_eq_indicators B hB]

/--
Joint collapse of all Section 7 `a/y/z` Fourier blocks:
`(a+y+z)_1`, `(a+y)_2`, `(a+z)_3`, `a_4`, `(y+z)_5`, and `y_6`.
-/
theorem avg_section7_ayz_character_blocks_eq_indicators
    {ι1 ι2 ι3 ι4 ι5 ι6 : Type u} {V : Type v}
    [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    [Fintype ι3] [DecidableEq ι3] [Fintype ι4] [DecidableEq ι4]
    [Fintype ι5] [DecidableEq ι5] [Fintype ι6] [DecidableEq ι6]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V) :
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              Probability.avg (fun a3 : HVertex ι3 V =>
                Probability.avg (fun z3 : HVertex ι3 V =>
                  Probability.avg (fun a4 : HVertex ι4 V =>
                    Probability.avg (fun y5 : HVertex ι5 V =>
                      Probability.avg (fun z5 : HVertex ι5 V =>
                        Probability.avg (fun y6 : HVertex ι6 V =>
                          section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                            a1 y1 z1 a2 y2 *
                            (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4
                              a3 z3 a4 *
                              section7TwoSumPairCharacterBlock B Y5 Z5 D5 Y6 D6
                                y5 z5 y6)))))))))))) =
      section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2 *
        section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
          section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6 := by
  calc
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              Probability.avg (fun a3 : HVertex ι3 V =>
                Probability.avg (fun z3 : HVertex ι3 V =>
                  Probability.avg (fun a4 : HVertex ι4 V =>
                    Probability.avg (fun y5 : HVertex ι5 V =>
                      Probability.avg (fun z5 : HVertex ι5 V =>
                        Probability.avg (fun y6 : HVertex ι6 V =>
                          section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                            a1 y1 z1 a2 y2 *
                            (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4
                              a3 z3 a4 *
                              section7TwoSumPairCharacterBlock B Y5 Z5 D5 Y6 D6
                                y5 z5 y6))))))))))))
        = Probability.avg (fun a1 : HVertex ι1 V =>
            Probability.avg (fun y1 : HVertex ι1 V =>
              Probability.avg (fun z1 : HVertex ι1 V =>
                Probability.avg (fun a2 : HVertex ι2 V =>
                  Probability.avg (fun y2 : HVertex ι2 V =>
                    Probability.avg (fun a3 : HVertex ι3 V =>
                      Probability.avg (fun z3 : HVertex ι3 V =>
                        Probability.avg (fun a4 : HVertex ι4 V =>
                          section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                            a1 y1 z1 a2 y2 *
                            (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4
                              a3 z3 a4 *
                              section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6))))))))) := by
          apply Probability.avg_eq_of_const
          intro a1
          apply Probability.avg_eq_of_const
          intro y1
          apply Probability.avg_eq_of_const
          intro z1
          apply Probability.avg_eq_of_const
          intro a2
          apply Probability.avg_eq_of_const
          intro y2
          apply Probability.avg_eq_of_const
          intro a3
          apply Probability.avg_eq_of_const
          intro z3
          apply Probability.avg_eq_of_const
          intro a4
          calc
            Probability.avg (fun y5 : HVertex ι5 V =>
              Probability.avg (fun z5 : HVertex ι5 V =>
                Probability.avg (fun y6 : HVertex ι6 V =>
                  section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                    a1 y1 z1 a2 y2 *
                    (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4 *
                      section7TwoSumPairCharacterBlock B Y5 Z5 D5 Y6 D6 y5 z5 y6))))
                = Probability.avg (fun y5 : HVertex ι5 V =>
                    Probability.avg (fun z5 : HVertex ι5 V =>
                      Probability.avg (fun y6 : HVertex ι6 V =>
                        (section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                          a1 y1 z1 a2 y2 *
                          section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4) *
                          section7TwoSumPairCharacterBlock B Y5 Z5 D5 Y6 D6 y5 z5 y6))) := by
                  apply Probability.avg_eq_of_const
                  intro y5
                  apply Probability.avg_eq_of_const
                  intro z5
                  apply Probability.avg_eq_of_const
                  intro y6
                  ring
            _ = (section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                    a1 y1 z1 a2 y2 *
                  section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4) *
                section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6 := by
                  rw [avg_const_mul_section7_twoSum_pair_character_block_eq_indicator B hB]
            _ = section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                  a1 y1 z1 a2 y2 *
                (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4 *
                  section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6) := by
                  ring
    _ = Probability.avg (fun a1 : HVertex ι1 V =>
            Probability.avg (fun y1 : HVertex ι1 V =>
              Probability.avg (fun z1 : HVertex ι1 V =>
                Probability.avg (fun a2 : HVertex ι2 V =>
                  Probability.avg (fun y2 : HVertex ι2 V =>
                    section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                      a1 y1 z1 a2 y2 *
                      (section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
                        section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6)))))) := by
          apply Probability.avg_eq_of_const
          intro a1
          apply Probability.avg_eq_of_const
          intro y1
          apply Probability.avg_eq_of_const
          intro z1
          apply Probability.avg_eq_of_const
          intro a2
          apply Probability.avg_eq_of_const
          intro y2
          calc
            Probability.avg (fun a3 : HVertex ι3 V =>
              Probability.avg (fun z3 : HVertex ι3 V =>
                Probability.avg (fun a4 : HVertex ι4 V =>
                  section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                    a1 y1 z1 a2 y2 *
                    (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4 *
                      section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6))))
                = Probability.avg (fun a3 : HVertex ι3 V =>
                    Probability.avg (fun z3 : HVertex ι3 V =>
                      Probability.avg (fun a4 : HVertex ι4 V =>
                        (section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                          a1 y1 z1 a2 y2 *
                          section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6) *
                          section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4))) := by
                  apply Probability.avg_eq_of_const
                  intro a3
                  apply Probability.avg_eq_of_const
                  intro z3
                  apply Probability.avg_eq_of_const
                  intro a4
                  ring
            _ = (section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                    a1 y1 z1 a2 y2 *
                  section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6) *
                section7TwoSumPairIndicator A3 Z3 D3 A4 D4 := by
                  rw [avg_const_mul_section7_twoSum_pair_character_block_eq_indicator B hB]
            _ = section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                  a1 y1 z1 a2 y2 *
                (section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
                  section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6) := by
                  ring
    _ = section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2 *
        section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
          section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6 := by
          calc
            Probability.avg (fun a1 : HVertex ι1 V =>
              Probability.avg (fun y1 : HVertex ι1 V =>
                Probability.avg (fun z1 : HVertex ι1 V =>
                  Probability.avg (fun a2 : HVertex ι2 V =>
                    Probability.avg (fun y2 : HVertex ι2 V =>
                      section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                        a1 y1 z1 a2 y2 *
                        (section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
                          section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6))))))
                = Probability.avg (fun a1 : HVertex ι1 V =>
                    Probability.avg (fun y1 : HVertex ι1 V =>
                      Probability.avg (fun z1 : HVertex ι1 V =>
                        Probability.avg (fun a2 : HVertex ι2 V =>
                          Probability.avg (fun y2 : HVertex ι2 V =>
                            (section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
                              section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6) *
                              section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                                a1 y1 z1 a2 y2))))) := by
                  apply Probability.avg_eq_of_const
                  intro a1
                  apply Probability.avg_eq_of_const
                  intro y1
                  apply Probability.avg_eq_of_const
                  intro z1
                  apply Probability.avg_eq_of_const
                  intro a2
                  apply Probability.avg_eq_of_const
                  intro y2
                  ring
            _ = (section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
                  section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6) *
                section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2 := by
                  rw [avg_const_mul_section7_threeSum_twoSum_character_block_eq_indicator B hB]
            _ = section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2 *
                section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
                  section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6 := by
                  ring

/-- The combined Section 7 `a/y/z` character block. -/
def section7AYZCharacterBlock
    {ι1 ι2 ι3 ι4 ι5 ι6 : Type u} {V : Type v}
    [Fintype ι1] [Fintype ι2] [Fintype ι3] [Fintype ι4] [Fintype ι5] [Fintype ι6]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V)
    (a1 y1 z1 : HVertex ι1 V) (a2 y2 : HVertex ι2 V)
    (a3 z3 : HVertex ι3 V) (a4 : HVertex ι4 V)
    (y5 z5 : HVertex ι5 V) (y6 : HVertex ι6 V) : ℝ :=
  section7ThreeSumTwoSumCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2 a1 y1 z1 a2 y2 *
    (section7TwoSumPairCharacterBlock B A3 Z3 D3 A4 D4 a3 z3 a4 *
      section7TwoSumPairCharacterBlock B Y5 Z5 D5 Y6 D6 y5 z5 y6)

/-- The indicator for the combined Section 7 `a/y/z` character block. -/
def section7AYZIndicator
    {ι1 ι2 ι3 ι4 ι5 ι6 : Type u} {V : Type v}
    [Fintype ι1] [Fintype ι2] [Fintype ι3] [Fintype ι4] [Fintype ι5] [Fintype ι6]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] [DecidableEq ι4]
    [DecidableEq ι5] [DecidableEq ι6] [DecidableEq V]
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V) : ℝ :=
  section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2 *
    section7TwoSumPairIndicator A3 Z3 D3 A4 D4 *
      section7TwoSumPairIndicator Y5 Z5 D5 Y6 D6

/-- Constant-multiple form of the combined Section 7 `a/y/z` block collapse. -/
theorem avg_const_mul_section7_ayz_character_block_eq_indicator
    {ι1 ι2 ι3 ι4 ι5 ι6 : Type u} {V : Type v}
    [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    [Fintype ι3] [DecidableEq ι3] [Fintype ι4] [DecidableEq ι4]
    [Fintype ι5] [DecidableEq ι5] [Fintype ι6] [DecidableEq ι6]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (r : ℝ)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V) :
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              Probability.avg (fun a3 : HVertex ι3 V =>
                Probability.avg (fun z3 : HVertex ι3 V =>
                  Probability.avg (fun a4 : HVertex ι4 V =>
                    Probability.avg (fun y5 : HVertex ι5 V =>
                      Probability.avg (fun z5 : HVertex ι5 V =>
                        Probability.avg (fun y6 : HVertex ι6 V =>
                          r * section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                            A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
                              a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6))))))))))) =
      r * section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
        Y5 Z5 D5 Y6 D6 := by
  unfold section7AYZCharacterBlock section7AYZIndicator
  rw [avg_eleven_mul_left]
  rw [avg_section7_ayz_character_blocks_eq_indicators B hB]

/--
Collapse of the whole Section 7 character product for the `K` terms. This
combines the `a/y/z` blocks and the `p/q` blocks from the displayed Fourier expansion of
`K₁, …, K₄` in TR18-006.
-/
theorem avg_section7_cleanK_character_blocks_eq_indicators
    {ι1 ι2 ι3 ι4 ι5 ι6 ι0 ι0pp ιp1 : Type u} {V : Type v}
    [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    [Fintype ι3] [DecidableEq ι3] [Fintype ι4] [DecidableEq ι4]
    [Fintype ι5] [DecidableEq ι5] [Fintype ι6] [DecidableEq ι6]
    [Fintype ι0] [DecidableEq ι0] [Fintype ι0pp] [DecidableEq ι0pp]
    [Fintype ιp1] [DecidableEq ιp1] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V)
    (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 Dp1 Ep1 : ιp1 → V) :
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              Probability.avg (fun a3 : HVertex ι3 V =>
                Probability.avg (fun z3 : HVertex ι3 V =>
                  Probability.avg (fun a4 : HVertex ι4 V =>
                    Probability.avg (fun y5 : HVertex ι5 V =>
                      Probability.avg (fun z5 : HVertex ι5 V =>
                        Probability.avg (fun y6 : HVertex ι6 V =>
                          Probability.avg (fun p0 : HVertex ι0 V =>
                            Probability.avg (fun q0 : HVertex ι0 V =>
                              Probability.avg (fun z0 : HVertex ι0 V =>
                                Probability.avg (fun p0pp : HVertex ι0pp V =>
                                  Probability.avg (fun q0pp : HVertex ι0pp V =>
                                    Probability.avg (fun p1 : HVertex ιp1 V =>
                                      Probability.avg (fun q1 : HVertex ιp1 V =>
                                        section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                                          A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
                                            a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6 *
                                          section7PQCharacterBlock B P0 Q0 Z0 D0 E0
                                            P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
                                              p0 q0 z0 p0pp q0pp p1 q1)))))))))))))))))) =
      section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
  calc
    Probability.avg (fun a1 : HVertex ι1 V =>
      Probability.avg (fun y1 : HVertex ι1 V =>
        Probability.avg (fun z1 : HVertex ι1 V =>
          Probability.avg (fun a2 : HVertex ι2 V =>
            Probability.avg (fun y2 : HVertex ι2 V =>
              Probability.avg (fun a3 : HVertex ι3 V =>
                Probability.avg (fun z3 : HVertex ι3 V =>
                  Probability.avg (fun a4 : HVertex ι4 V =>
                    Probability.avg (fun y5 : HVertex ι5 V =>
                      Probability.avg (fun z5 : HVertex ι5 V =>
                        Probability.avg (fun y6 : HVertex ι6 V =>
                          Probability.avg (fun p0 : HVertex ι0 V =>
                            Probability.avg (fun q0 : HVertex ι0 V =>
                              Probability.avg (fun z0 : HVertex ι0 V =>
                                Probability.avg (fun p0pp : HVertex ι0pp V =>
                                  Probability.avg (fun q0pp : HVertex ι0pp V =>
                                    Probability.avg (fun p1 : HVertex ιp1 V =>
                                      Probability.avg (fun q1 : HVertex ιp1 V =>
                                        section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                                          A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
                                            a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6 *
                                          section7PQCharacterBlock B P0 Q0 Z0 D0 E0
                                            P0pp Q0pp D0pp P1 Q1 Dp1 Ep1
                                              p0 q0 z0 p0pp q0pp p1 q1))))))))))))))))))
        = Probability.avg (fun a1 : HVertex ι1 V =>
            Probability.avg (fun y1 : HVertex ι1 V =>
              Probability.avg (fun z1 : HVertex ι1 V =>
                Probability.avg (fun a2 : HVertex ι2 V =>
                  Probability.avg (fun y2 : HVertex ι2 V =>
                    Probability.avg (fun a3 : HVertex ι3 V =>
                      Probability.avg (fun z3 : HVertex ι3 V =>
                        Probability.avg (fun a4 : HVertex ι4 V =>
                          Probability.avg (fun y5 : HVertex ι5 V =>
                            Probability.avg (fun z5 : HVertex ι5 V =>
                              Probability.avg (fun y6 : HVertex ι6 V =>
                                section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                                  A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
                                    a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6 *
                                  section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
                                    P1 Q1 Dp1 Ep1))))))))))) := by
          apply Probability.avg_eq_of_const
          intro a1
          apply Probability.avg_eq_of_const
          intro y1
          apply Probability.avg_eq_of_const
          intro z1
          apply Probability.avg_eq_of_const
          intro a2
          apply Probability.avg_eq_of_const
          intro y2
          apply Probability.avg_eq_of_const
          intro a3
          apply Probability.avg_eq_of_const
          intro z3
          apply Probability.avg_eq_of_const
          intro a4
          apply Probability.avg_eq_of_const
          intro y5
          apply Probability.avg_eq_of_const
          intro z5
          apply Probability.avg_eq_of_const
          intro y6
          rw [avg_const_mul_section7_pq_character_block_eq_indicator B hB]
    _ = section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
          calc
            Probability.avg (fun a1 : HVertex ι1 V =>
              Probability.avg (fun y1 : HVertex ι1 V =>
                Probability.avg (fun z1 : HVertex ι1 V =>
                  Probability.avg (fun a2 : HVertex ι2 V =>
                    Probability.avg (fun y2 : HVertex ι2 V =>
                      Probability.avg (fun a3 : HVertex ι3 V =>
                        Probability.avg (fun z3 : HVertex ι3 V =>
                          Probability.avg (fun a4 : HVertex ι4 V =>
                            Probability.avg (fun y5 : HVertex ι5 V =>
                              Probability.avg (fun z5 : HVertex ι5 V =>
                                Probability.avg (fun y6 : HVertex ι6 V =>
                                  section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                                    A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
                                      a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6 *
                                    section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
                                      P1 Q1 Dp1 Ep1)))))))))))
                = Probability.avg (fun a1 : HVertex ι1 V =>
                    Probability.avg (fun y1 : HVertex ι1 V =>
                      Probability.avg (fun z1 : HVertex ι1 V =>
                        Probability.avg (fun a2 : HVertex ι2 V =>
                          Probability.avg (fun y2 : HVertex ι2 V =>
                            Probability.avg (fun a3 : HVertex ι3 V =>
                              Probability.avg (fun z3 : HVertex ι3 V =>
                                Probability.avg (fun a4 : HVertex ι4 V =>
                                  Probability.avg (fun y5 : HVertex ι5 V =>
                                    Probability.avg (fun z5 : HVertex ι5 V =>
                                      Probability.avg (fun y6 : HVertex ι6 V =>
                                        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp
                                          P1 Q1 Dp1 Ep1 *
                                          section7AYZCharacterBlock B A1 Y1 Z1 D1 A2 Y2 D2
                                            A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6
                                              a1 y1 z1 a2 y2 a3 z3 a4 y5 z5 y6))))))))))) := by
                  apply Probability.avg_eq_of_const
                  intro a1
                  apply Probability.avg_eq_of_const
                  intro y1
                  apply Probability.avg_eq_of_const
                  intro z1
                  apply Probability.avg_eq_of_const
                  intro a2
                  apply Probability.avg_eq_of_const
                  intro y2
                  apply Probability.avg_eq_of_const
                  intro a3
                  apply Probability.avg_eq_of_const
                  intro z3
                  apply Probability.avg_eq_of_const
                  intro a4
                  apply Probability.avg_eq_of_const
                  intro y5
                  apply Probability.avg_eq_of_const
                  intro z5
                  apply Probability.avg_eq_of_const
                  intro y6
                  ring
            _ = section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 *
                section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
                  Y5 Z5 D5 Y6 D6 := by
                  rw [avg_const_mul_section7_ayz_character_block_eq_indicator B hB]
            _ = section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
                  Y5 Z5 D5 Y6 D6 *
                section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1 := by
                  ring

/-- A `0/1` real indicator has absolute value at most one. -/
theorem abs_if_one_zero_le_one (p : Prop) [Decidable p] :
    |(if p then (1 : ℝ) else 0)| ≤ 1 := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]

/-- Product form for quantities bounded by one in absolute value. -/
theorem abs_mul_le_one_of_abs_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x * y| ≤ 1 := by
  rw [abs_mul]
  calc
    |x| * |y| ≤ 1 * 1 := by
      exact mul_le_mul hx hy (abs_nonneg y) (by norm_num)
    _ = 1 := by ring

/-- A Section 7 pair-block indicator has absolute value at most one. -/
theorem abs_section7PairIndicator_le_one {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] (X D : ι → V) :
    |section7PairIndicator X D| ≤ 1 := by
  unfold section7PairIndicator
  exact abs_if_one_zero_le_one (X = D)

/-- A Section 7 two-sum indicator has absolute value at most one. -/
theorem abs_section7TwoSumIndicator_le_one {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] (X Y D : ι → V) :
    |section7TwoSumIndicator X Y D| ≤ 1 := by
  unfold section7TwoSumIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_if_one_zero_le_one (X = D)) (abs_if_one_zero_le_one (Y = D))

/-- A Section 7 three-sum indicator has absolute value at most one. -/
theorem abs_section7ThreeSumIndicator_le_one {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] (A Y Z D : ι → V) :
    |section7ThreeSumIndicator A Y Z D| ≤ 1 := by
  unfold section7ThreeSumIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_mul_le_one_of_abs_le_one
      (abs_if_one_zero_le_one (A = D)) (abs_if_one_zero_le_one (Y = D)))
    (abs_if_one_zero_le_one (Z = D))

/-- A Section 7 three-sum/two-sum combined indicator has absolute value at most one. -/
theorem abs_section7ThreeSumTwoSumIndicator_le_one
    {ι1 ι2 : Type u} {V : Type v} [Fintype ι1] [Fintype ι2]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq V]
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V) :
    |section7ThreeSumTwoSumIndicator A1 Y1 Z1 D1 A2 Y2 D2| ≤ 1 := by
  unfold section7ThreeSumTwoSumIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_section7ThreeSumIndicator_le_one A1 Y1 Z1 D1)
    (abs_section7TwoSumIndicator_le_one A2 Y2 D2)

/-- A Section 7 two-sum/pair combined indicator has absolute value at most one. -/
theorem abs_section7TwoSumPairIndicator_le_one
    {ι1 ι2 : Type u} {V : Type v} [Fintype ι1] [Fintype ι2]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq V]
    (X Y D : ι1 → V) (U E : ι2 → V) :
    |section7TwoSumPairIndicator X Y D U E| ≤ 1 := by
  unfold section7TwoSumPairIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_section7TwoSumIndicator_le_one X Y D)
    (abs_section7PairIndicator_le_one U E)

/-- The Section 7 `Δ₀'` indicator has absolute value at most one. -/
theorem abs_section7Delta0PrimeIndicator_le_one {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P Q Z D E : ι → V) :
    |section7Delta0PrimeIndicator P Q Z D E| ≤ 1 := by
  unfold section7Delta0PrimeIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_mul_le_one_of_abs_le_one
      (abs_if_one_zero_le_one (∀ i, P i + D i + E i = 0))
      (abs_if_one_zero_le_one (Q = D)))
    (abs_if_one_zero_le_one (Z = E))

/-- The Section 7 `Δ₀''` indicator has absolute value at most one. -/
theorem abs_section7Delta0DoublePrimeIndicator_le_one {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] (P Q D : ι → V) :
    |section7Delta0DoublePrimeIndicator P Q D| ≤ 1 := by
  unfold section7Delta0DoublePrimeIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_if_one_zero_le_one (P = D)) (abs_if_one_zero_le_one (Q = D))

/-- The Section 7 `Δ₁` indicator has absolute value at most one. -/
theorem abs_section7Delta1Indicator_le_one {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P Q D E : ι → V) :
    |section7Delta1Indicator P Q D E| ≤ 1 := by
  unfold section7Delta1Indicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_if_one_zero_le_one (∀ i, P i + D i + E i = 0))
    (abs_if_one_zero_le_one (Q = D))

/-- The combined Section 7 `p/q` indicator has absolute value at most one. -/
theorem abs_section7PQIndicator_le_one
    {ι0 ι0pp ι1 : Type u} {V : Type v}
    [Fintype ι0] [Fintype ι0pp] [Fintype ι1]
    [DecidableEq ι0] [DecidableEq ι0pp] [DecidableEq ι1]
    [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 D1 E1 : ι1 → V) :
    |section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 D1 E1| ≤ 1 := by
  unfold section7PQIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_mul_le_one_of_abs_le_one
      (abs_section7Delta0PrimeIndicator_le_one P0 Q0 Z0 D0 E0)
      (abs_section7Delta0DoublePrimeIndicator_le_one P0pp Q0pp D0pp))
    (abs_section7Delta1Indicator_le_one P1 Q1 D1 E1)

/-- The combined Section 7 `a/y/z` indicator has absolute value at most one. -/
theorem abs_section7AYZIndicator_le_one
    {ι1 ι2 ι3 ι4 ι5 ι6 : Type u} {V : Type v}
    [Fintype ι1] [Fintype ι2] [Fintype ι3] [Fintype ι4] [Fintype ι5] [Fintype ι6]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] [DecidableEq ι4]
    [DecidableEq ι5] [DecidableEq ι6] [DecidableEq V]
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V) :
    |section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
        Y5 Z5 D5 Y6 D6| ≤ 1 := by
  unfold section7AYZIndicator
  exact abs_mul_le_one_of_abs_le_one
    (abs_mul_le_one_of_abs_le_one
      (abs_section7ThreeSumTwoSumIndicator_le_one A1 Y1 Z1 D1 A2 Y2 D2)
      (abs_section7TwoSumPairIndicator_le_one A3 Z3 D3 A4 D4))
    (abs_section7TwoSumPairIndicator_le_one Y5 Z5 D5 Y6 D6)

/-- The Section 7 `K` indicator product has absolute value at most one. -/
theorem abs_section7_cleanK_indicator_product_le_one
    {ι1 ι2 ι3 ι4 ι5 ι6 ι0 ι0pp ιp1 : Type u} {V : Type v}
    [Fintype ι1] [Fintype ι2] [Fintype ι3] [Fintype ι4] [Fintype ι5] [Fintype ι6]
    [Fintype ι0] [Fintype ι0pp] [Fintype ιp1]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] [DecidableEq ι4]
    [DecidableEq ι5] [DecidableEq ι6] [DecidableEq ι0] [DecidableEq ι0pp]
    [DecidableEq ιp1]
    [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (A1 Y1 Z1 D1 : ι1 → V) (A2 Y2 D2 : ι2 → V)
    (A3 Z3 D3 : ι3 → V) (A4 D4 : ι4 → V)
    (Y5 Z5 D5 : ι5 → V) (Y6 D6 : ι6 → V)
    (P0 Q0 Z0 D0 E0 : ι0 → V) (P0pp Q0pp D0pp : ι0pp → V)
    (P1 Q1 Dp1 Ep1 : ιp1 → V) :
    |section7AYZIndicator A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4 Y5 Z5 D5 Y6 D6 *
        section7PQIndicator P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1| ≤ 1 := by
  exact abs_mul_le_one_of_abs_le_one
    (abs_section7AYZIndicator_le_one A1 Y1 Z1 D1 A2 Y2 D2 A3 Z3 D3 A4 D4
      Y5 Z5 D5 Y6 D6)
    (abs_section7PQIndicator_le_one P0 Q0 Z0 D0 E0 P0pp Q0pp D0pp P1 Q1 Dp1 Ep1)

/--
Finite weighted-sum bound used after taking absolute values in the Section 7
Fourier expansion: weights bounded by one in absolute value can be discarded.
-/
theorem abs_sum_mul_weight_le_sum_abs_of_abs_weight_le_one
    {σ : Type*} [Fintype σ] (c w : σ → ℝ) (hw : ∀ s, |w s| ≤ 1) :
    |∑ s : σ, c s * w s| ≤ ∑ s : σ, |c s| := by
  calc
    |∑ s : σ, c s * w s| ≤ ∑ s : σ, |c s * w s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : σ, |c s| := by
      apply Finset.sum_le_sum
      intro s _
      calc
        |c s * w s| = |c s| * |w s| := by
          rw [abs_mul]
        _ ≤ |c s| * 1 := by
          exact mul_le_mul_of_nonneg_left (hw s) (abs_nonneg (c s))
        _ = |c s| := by ring

/--
Pointwise Section 7 Fourier-sum bound: after the character averages have
collapsed to weights bounded by one, a coefficientwise four-square-root bound
gives the pointwise bound used in the final Cauchy–Schwarz estimate.
-/
theorem abs_weighted_sum_le_sum_four_sqrt_of_abs_weight_le_one
    {σ : Type*} [Fintype σ] (coeff weight A B C D : σ → ℝ)
    (hweight : ∀ s, |weight s| ≤ 1)
    (hcoeff : ∀ s,
      |coeff s| ≤ √(A s) * √(B s) * √(C s) * √(D s)) :
    |∑ s : σ, coeff s * weight s| ≤
      ∑ s : σ, √(A s) * √(B s) * √(C s) * √(D s) := by
  calc
    |∑ s : σ, coeff s * weight s| ≤ ∑ s : σ, |coeff s| :=
      abs_sum_mul_weight_le_sum_abs_of_abs_weight_le_one coeff weight hweight
    _ ≤ ∑ s : σ, √(A s) * √(B s) * √(C s) * √(D s) := by
      exact Finset.sum_le_sum (fun s _ => hcoeff s)

/--
Function-valued form of the Section 7 pointwise bound. Its conclusion has the
form of the `hcorr` hypothesis of
`Fourier.Section7.abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound`, once the
Fourier expansion has been rewritten as a weighted frequency sum.
-/
theorem pointwise_abs_corr_le_sum_four_sqrt_of_weighted_sum
    {G σ : Type*} [Fintype σ] (corr : G → ℝ)
    (coeff weight A B C D : G → σ → ℝ)
    (hcorr : ∀ g, corr g = ∑ s : σ, coeff g s * weight g s)
    (hweight : ∀ g s, |weight g s| ≤ 1)
    (hcoeff : ∀ g s,
      |coeff g s| ≤ √(A g s) * √(B g s) * √(C g s) * √(D g s)) :
    ∀ g : G,
      |corr g| ≤ ∑ s : σ, √(A g s) * √(B g s) * √(C g s) * √(D g s) := by
  intro g
  rw [hcorr g]
  exact abs_weighted_sum_le_sum_four_sqrt_of_abs_weight_le_one
    (coeff g) (weight g) (A g) (B g) (C g) (D g) (hweight g) (hcoeff g)

/--
Absolute value of a product of four real Fourier coefficients as the product
of the square roots of their squares.
-/
theorem abs_four_mul_eq_sqrt_sq_mul_sqrt_sq
    (a b c d : ℝ) :
    |a * b * c * d| = √(a ^ 2) * √(b ^ 2) * √(c ^ 2) * √(d ^ 2) := by
  calc
    |a * b * c * d| = |a| * |b| * |c| * |d| := by
      rw [abs_mul, abs_mul, abs_mul]
    _ = √(a ^ 2) * √(b ^ 2) * √(c ^ 2) * √(d ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
        Real.sqrt_sq_eq_abs]

/--
Coefficientwise form of the four-factor square-root domination used after
discarding bounded Section 6/7 Fourier-collapse weights.
-/
theorem abs_four_coeff_mul_le_sqrt_sq_mul_sqrt_sq
    {σ : Type*} (c₁ c₂ c₃ c₄ : σ → ℝ) :
    ∀ s : σ,
      |c₁ s * c₂ s * c₃ s * c₄ s| ≤
        √((c₁ s) ^ 2) * √((c₂ s) ^ 2) * √((c₃ s) ^ 2) * √((c₄ s) ^ 2) := by
  intro s
  exact le_of_eq (abs_four_mul_eq_sqrt_sq_mul_sqrt_sq (c₁ s) (c₂ s) (c₃ s) (c₄ s))

/--
Pointwise Section 6/7 bound specialized to the Fourier coefficient
product.  Once the collapsed character weight is bounded by one, the local
correlation is bounded by the sum of the four square-root coefficient squares.
-/
theorem pointwise_abs_corr_le_sum_four_sqrt_sq_of_weighted_coeff_product
    {G σ : Type*} [Fintype σ] (corr : G → ℝ)
    (c₁ c₂ c₃ c₄ weight : G → σ → ℝ)
    (hcorr : ∀ g, corr g =
      ∑ s : σ, (c₁ g s * c₂ g s * c₃ g s * c₄ g s) * weight g s)
    (hweight : ∀ g s, |weight g s| ≤ 1) :
    ∀ g : G,
      |corr g| ≤ ∑ s : σ,
        √((c₁ g s) ^ 2) * √((c₂ g s) ^ 2) *
          √((c₃ g s) ^ 2) * √((c₄ g s) ^ 2) := by
  intro g
  rw [hcorr g]
  exact abs_weighted_sum_le_sum_four_sqrt_of_abs_weight_le_one
    (fun s : σ => c₁ g s * c₂ g s * c₃ g s * c₄ g s)
    (weight g)
    (fun s : σ => (c₁ g s) ^ 2)
    (fun s : σ => (c₂ g s) ^ 2)
    (fun s : σ => (c₃ g s) ^ 2)
    (fun s : σ => (c₄ g s) ^ 2)
    (hweight g)
    (abs_four_coeff_mul_le_sqrt_sq_mul_sqrt_sq
      (fun s : σ => c₁ g s) (fun s : σ => c₂ g s)
      (fun s : σ => c₃ g s) (fun s : σ => c₄ g s))

/-- Fourier inversion on a tuple split into four appended coordinate blocks. -/
theorem fourierExpansion_append_four
    {a b c d : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (a + (b + (c + d)))) V → ℝ)
    (x : HVertex (Fin a) V) (y : HVertex (Fin b) V)
    (z : HVertex (Fin c) V) (w : HVertex (Fin d) V) :
    F (Fin.append x (Fin.append y (Fin.append z w))) =
      ∑ A : Fin a → V, ∑ Bfreq : Fin b → V, ∑ C : Fin c → V, ∑ D : Fin d → V,
        fourierCoeff B F (Fin.append A (Fin.append Bfreq (Fin.append C D))) *
          hCharacter B (Fin.append A (Fin.append Bfreq (Fin.append C D)))
            (Fin.append x (Fin.append y (Fin.append z w))) := by
  rw [← congr_fun (hCharacterCombination_fourierCoeff_eq B hB F)
    (Fin.append x (Fin.append y (Fin.append z w)))]
  unfold hCharacterCombination
  rw [← sum_finAppend_eq_sum (fun S : Fin (a + (b + (c + d))) → V =>
    fourierCoeff B F S *
      hCharacter B S (Fin.append x (Fin.append y (Fin.append z w))))]
  apply Finset.sum_congr rfl
  intro A _
  rw [← sum_finAppend_eq_sum (fun S : Fin (b + (c + d)) → V =>
    fourierCoeff B F (Fin.append A S) *
      hCharacter B (Fin.append A S) (Fin.append x (Fin.append y (Fin.append z w))))]
  apply Finset.sum_congr rfl
  intro Bfreq _
  exact (sum_finAppend_eq_sum (fun S : Fin (c + d) → V =>
    fourierCoeff B F (Fin.append A (Fin.append Bfreq S)) *
      hCharacter B (Fin.append A (Fin.append Bfreq S))
        (Fin.append x (Fin.append y (Fin.append z w))))).symm

/--
Fourier inversion on four appended coordinate blocks with an explicit empty
prefix.  This matches the paper's habit of keeping a zero-length leading block
in some normalized restrictions.
-/
theorem fourierExpansion_empty_append_four
    {a b c d : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (0 + (a + (b + (c + d))))) V → ℝ)
    (x : HVertex (Fin a) V) (y : HVertex (Fin b) V)
    (z : HVertex (Fin c) V) (w : HVertex (Fin d) V) :
    F (Fin.append (fun i : Fin 0 => Fin.elim0 i)
        (Fin.append x (Fin.append y (Fin.append z w)))) =
      ∑ A : Fin a → V, ∑ Bfreq : Fin b → V, ∑ C : Fin c → V, ∑ D : Fin d → V,
        fourierCoeff B F
            (Fin.append (fun i : Fin 0 => Fin.elim0 i)
              (Fin.append A (Fin.append Bfreq (Fin.append C D)))) *
          hCharacter B
            (Fin.append (fun i : Fin 0 => Fin.elim0 i)
              (Fin.append A (Fin.append Bfreq (Fin.append C D))))
            (Fin.append (fun i : Fin 0 => Fin.elim0 i)
              (Fin.append x (Fin.append y (Fin.append z w)))) := by
  let E : Fin 0 → V := fun i => Fin.elim0 i
  rw [← congr_fun (hCharacterCombination_fourierCoeff_eq B hB F)
    (Fin.append E (Fin.append x (Fin.append y (Fin.append z w))))]
  unfold hCharacterCombination
  rw [← sum_finAppend_empty_left_eq_sum E
    (fun S : Fin (0 + (a + (b + (c + d)))) → V =>
      fourierCoeff B F S *
        hCharacter B S (Fin.append E (Fin.append x (Fin.append y (Fin.append z w)))))]
  rw [← sum_finAppend_eq_sum (fun S : Fin (a + (b + (c + d))) → V =>
    fourierCoeff B F (Fin.append E S) *
      hCharacter B (Fin.append E S)
        (Fin.append E (Fin.append x (Fin.append y (Fin.append z w)))))]
  apply Finset.sum_congr rfl
  intro A _
  rw [← sum_finAppend_eq_sum (fun S : Fin (b + (c + d)) → V =>
    fourierCoeff B F (Fin.append E (Fin.append A S)) *
      hCharacter B (Fin.append E (Fin.append A S))
        (Fin.append E (Fin.append x (Fin.append y (Fin.append z w)))))]
  apply Finset.sum_congr rfl
  intro Bfreq _
  exact (sum_finAppend_eq_sum (fun S : Fin (c + d) → V =>
    fourierCoeff B F (Fin.append E (Fin.append A (Fin.append Bfreq S))) *
      hCharacter B (Fin.append E (Fin.append A (Fin.append Bfreq S)))
        (Fin.append E (Fin.append x (Fin.append y (Fin.append z w)))))).symm

/--
Algebraic expansion of a product of four finite sums into the nested frequency
sum produced after expanding four Fourier series.
-/
theorem sum_four_product_expand
    {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F₁ : A → ℝ) (F₂ : B → ℝ) (F₃ : C → ℝ) (F₄ : D → ℝ) :
    (∑ a : A, F₁ a) * (∑ b : B, F₂ b) * (∑ c : C, F₃ c) * (∑ d : D, F₄ d) =
      ∑ d : D, ∑ c : C, ∑ b : B, ∑ a : A, F₁ a * F₂ b * F₃ c * F₄ d := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]

/--
The product of four finite character combinations expands as the quadruple
frequency sum whose character frequency is the pointwise sum of the four
frequencies. This is the form of the Fourier expansion to which the Section 7
character collapse `avg_section7_cleanK_character_blocks_eq_indicators` is applied.
-/
theorem hCharacterCombination_mul_four
    {σ₁ σ₂ σ₃ σ₄ : Type*} {ι : Type u} {V : Type v}
    [Fintype σ₁] [Fintype σ₂] [Fintype σ₃] [Fintype σ₄]
    [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (c₁ : σ₁ → ℝ) (c₂ : σ₂ → ℝ) (c₃ : σ₃ → ℝ) (c₄ : σ₄ → ℝ)
    (T₁ : σ₁ → ι → V) (T₂ : σ₂ → ι → V)
    (T₃ : σ₃ → ι → V) (T₄ : σ₄ → ι → V) (x : HVertex ι V) :
    hCharacterCombination B c₁ T₁ x * hCharacterCombination B c₂ T₂ x *
        hCharacterCombination B c₃ T₃ x * hCharacterCombination B c₄ T₄ x =
      ∑ s₄ : σ₄, ∑ s₃ : σ₃, ∑ s₂ : σ₂, ∑ s₁ : σ₁,
        c₁ s₁ * c₂ s₂ * c₃ s₃ * c₄ s₄ *
          hCharacter B
            (fun i => T₁ s₁ i + T₂ s₂ i + T₃ s₃ i + T₄ s₄ i) x := by
  classical
  unfold hCharacterCombination
  rw [sum_four_product_expand]
  apply Finset.sum_congr rfl
  intro s₄ _
  apply Finset.sum_congr rfl
  intro s₃ _
  apply Finset.sum_congr rfl
  intro s₂ _
  apply Finset.sum_congr rfl
  intro s₁ _
  calc
    (c₁ s₁ * hCharacter B (T₁ s₁) x) *
          (c₂ s₂ * hCharacter B (T₂ s₂) x) *
        (c₃ s₃ * hCharacter B (T₃ s₃) x) *
      (c₄ s₄ * hCharacter B (T₄ s₄) x)
        =
          c₁ s₁ * c₂ s₂ * c₃ s₃ * c₄ s₄ *
            (hCharacter B (T₁ s₁) x * hCharacter B (T₂ s₂) x *
              hCharacter B (T₃ s₃) x * hCharacter B (T₄ s₄) x) := by
            ring
    _ =
        c₁ s₁ * c₂ s₂ * c₃ s₃ * c₄ s₄ *
          hCharacter B
            (fun i => T₁ s₁ i + T₂ s₂ i + T₃ s₃ i + T₄ s₄ i) x := by
        congr 1
        rw [hCharacter_add B (fun i => T₁ s₁ i + T₂ s₂ i + T₃ s₃ i) (T₄ s₄) x]
        rw [hCharacter_add B (fun i => T₁ s₁ i + T₂ s₂ i) (T₃ s₃) x]
        rw [hCharacter_add B (T₁ s₁) (T₂ s₂) x]

/--
Pointwise Fourier expansion of a product of four tuple functions.  This is the
coefficient-product form used before applying Section 7 orthogonality to the
normal-form live coordinates (the `K` variables that are Fourier-expanded).
-/
theorem fourierExpansion_product_four
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F₁ F₂ F₃ F₄ : HVertex ι V → ℝ) (x : HVertex ι V) :
    F₁ x * F₂ x * F₃ x * F₄ x =
      ∑ T₄ : ι → V, ∑ T₃ : ι → V, ∑ T₂ : ι → V, ∑ T₁ : ι → V,
        fourierCoeff B F₁ T₁ * fourierCoeff B F₂ T₂ *
          fourierCoeff B F₃ T₃ * fourierCoeff B F₄ T₄ *
            hCharacter B (fun i => T₁ i + T₂ i + T₃ i + T₄ i) x := by
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₁) x]
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₂) x]
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₃) x]
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₄) x]
  exact hCharacterCombination_mul_four
    (B := B)
    (c₁ := fun T : ι → V => fourierCoeff B F₁ T)
    (c₂ := fun T : ι → V => fourierCoeff B F₂ T)
    (c₃ := fun T : ι → V => fourierCoeff B F₃ T)
    (c₄ := fun T : ι → V => fourierCoeff B F₄ T)
    (T₁ := fun T : ι → V => T)
    (T₂ := fun T : ι → V => T)
    (T₃ := fun T : ι → V => T)
    (T₄ := fun T : ι → V => T)
    x

/--
Average form of `fourierExpansion_product_four`. This is the generic
four-factor Fourier identity that precedes the Section 7 orthogonality step for the
`K` terms, which evaluates the average of the combined character on the
relevant coordinate system.
-/
theorem avg_fourierExpansion_product_four
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F₁ F₂ F₃ F₄ : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => F₁ x * F₂ x * F₃ x * F₄ x) =
      ∑ T₄ : ι → V, ∑ T₃ : ι → V, ∑ T₂ : ι → V, ∑ T₁ : ι → V,
        fourierCoeff B F₁ T₁ * fourierCoeff B F₂ T₂ *
          fourierCoeff B F₃ T₃ * fourierCoeff B F₄ T₄ *
            Probability.avg
              (fun x : HVertex ι V =>
                hCharacter B (fun i => T₁ i + T₂ i + T₃ i + T₄ i) x) := by
  rw [show
      (fun x : HVertex ι V => F₁ x * F₂ x * F₃ x * F₄ x) =
        fun x : HVertex ι V =>
          ∑ T₄ : ι → V, ∑ T₃ : ι → V, ∑ T₂ : ι → V, ∑ T₁ : ι → V,
            fourierCoeff B F₁ T₁ * fourierCoeff B F₂ T₂ *
              fourierCoeff B F₃ T₃ * fourierCoeff B F₄ T₄ *
                hCharacter B (fun i => T₁ i + T₂ i + T₃ i + T₄ i) x from by
    funext x
    rw [fourierExpansion_product_four B hB F₁ F₂ F₃ F₄ x]]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T₄ _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T₃ _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T₂ _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T₁ _
  rw [Probability.avg_mul_left]

end Grassmann.Pseudorandom
