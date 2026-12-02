import PCP.LinearAlgebra.LinearFunctionalAgreement

/-!
# Agreement of affine functionals on an affine coset

The proof of Lemma 6.11 of Dinur–Harsha–Kindler (the subspace-vs-point linearity test) and the
linear-soundness argument after it use the following finite-field fact: two distinct
affine-linear functions on an affine subspace agree at a uniformly random point of that subspace
with probability at most `1 / |K|`.

This file proves that statement for explicit affine cosets `p + W` of a finite vector space
(`affineFunctionalOnCoset_agreement_eventProb_le`).  It is the local consistency estimate used
in the subspace-agreement extraction of Moshkovitz–Raz.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability PCP.HadLintest

variable {K V : Type*}

section AffineCoset

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]

/-- Explicit affine coset `p + W` in a vector space. -/
def AffineCoset (p : V) (W : Submodule K V) : Type _ :=
  {x : V // x - p ∈ W}

noncomputable instance instFintypeSubmoduleOfFintype (W : Submodule K V) : Fintype W := by
  classical
  exact Fintype.ofFinite W

noncomputable instance instFintypeAffineCosetOfFintype (p : V) (W : Submodule K V) :
    Fintype (AffineCoset p W) := by
  classical
  unfold AffineCoset
  exact Fintype.ofFinite {x : V // x - p ∈ W}

namespace AffineCoset

variable (p : V) (W : Submodule K V)

/-- The affine coset `p + W` is in bijection with its direction `W`. -/
def equivDirection : W ≃ AffineCoset p W where
  toFun w := ⟨p + w.1, by
    have hw : (w : V) ∈ W := w.2
    simp [hw, sub_eq_add_neg, add_assoc]⟩
  invFun x := ⟨x.1 - p, x.2⟩
  left_inv w := by
    apply Subtype.ext
    simp [sub_eq_add_neg, add_assoc]
  right_inv x := by
    apply Subtype.ext
    simp [sub_eq_add_neg]

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
@[simp]
theorem equivDirection_apply_val (w : W) :
    (equivDirection (K := K) p W w).1 = p + w.1 := rfl

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
@[simp]
theorem equivDirection_symm_apply_val (x : AffineCoset p W) :
    ((equivDirection (K := K) p W).symm x : V) = x.1 - p := rfl

instance : Nonempty (AffineCoset p W) :=
  ⟨equivDirection (K := K) p W 0⟩

end AffineCoset

/--
An affine-linear functional on the explicit affine coset `p + W`, written as
`c + ℓ (x - p)`.
-/
def affineFunctionalOnCoset (p : V) (W : Submodule K V)
    (c : K) (ℓ : W →ₗ[K] K) (x : AffineCoset p W) : K :=
  c + ℓ ⟨x.1 - p, x.2⟩

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/-- The probability that `c + ℓ (x - p) = t` for a uniform point `x` of `p + W` equals the
probability that `c + ℓ w = t` for a uniform `w ∈ W`. -/
theorem affineFunctionalOnCoset_eventProb_eq_direction
    (p : V) (W : Submodule K V) (c t : K) (ℓ : W →ₗ[K] K) :
    eventProb (fun x : AffineCoset p W => affineFunctionalOnCoset p W c ℓ x = t) =
      eventProb (fun w : W => c + ℓ w = t) := by
  classical
  refine (eventProb_equiv (AffineCoset.equivDirection (K := K) p W)
    (fun w : W => c + ℓ w = t)
    (fun x : AffineCoset p W => affineFunctionalOnCoset p W c ℓ x = t) ?_).symm
  intro w
  simp [affineFunctionalOnCoset, sub_eq_add_neg, add_assoc]

omit [Nonempty V] in
/-- If `ℓ ≠ 0`, the affine functional `c + ℓ (x - p)` takes each value `t` on exactly a
`1 / |K|` fraction of `p + W`. -/
theorem affineFunctionalOnCoset_eventProb_of_linear_ne_zero
    (p : V) (W : Submodule K V) (c t : K) {ℓ : W →ₗ[K] K}
    (hℓ : ℓ ≠ 0) :
    eventProb (fun x : AffineCoset p W => affineFunctionalOnCoset p W c ℓ x = t) =
      1 / (Fintype.card K : ℝ) := by
  classical
  rw [affineFunctionalOnCoset_eventProb_eq_direction]
  have hpoint : ∃ w₀ : W, ℓ w₀ ≠ 0 := by
    by_contra hnone
    apply hℓ
    ext w
    have hw : ℓ w = 0 := by
      by_contra hw
      exact hnone ⟨w, hw⟩
    exact hw
  rcases hpoint with ⟨w₀, hw₀⟩
  have hprob := linearMapFiber_eventProb (K := K) (V := W)
    (f := ℓ) (x₀ := w₀) hw₀ (t - c)
  have hevent :
      (fun w : W => c + ℓ w = t) =
        (fun w : W => ℓ w = t - c) := by
    funext w
    apply propext
    constructor
    · intro hw
      have hsub := congrArg (fun z : K => z - c) hw
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub
    · intro hw
      rw [hw]
      abel
  rw [hevent]
  exact hprob

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/-- The constant functional `c` takes a value `t ≠ c` with probability `0`. -/
theorem affineFunctionalOnCoset_eventProb_const_ne_zero
    (p : V) (W : Submodule K V) {c t : K}
    (hct : c ≠ t) :
    eventProb (fun x : AffineCoset p W =>
      affineFunctionalOnCoset p W c (0 : W →ₗ[K] K) x = t) = 0 := by
  classical
  have hevent :
      (fun x : AffineCoset p W =>
        affineFunctionalOnCoset p W c (0 : W →ₗ[K] K) x = t) =
        (fun _x : AffineCoset p W => False) := by
    funext x
    apply propext
    constructor
    · intro hx
      exact hct (by simpa [affineFunctionalOnCoset] using hx)
    · intro hfalse
      exact False.elim hfalse
  rw [hevent, eventProb_false]

omit [Nonempty V] in
/--
Two distinct affine-linear functionals on an affine coset agree on at most a
`1 / |K|` fraction of the coset.
-/
theorem affineFunctionalOnCoset_agreement_eventProb_le
    (p : V) (W : Submodule K V) {c₁ c₂ : K} {ℓ₁ ℓ₂ : W →ₗ[K] K}
    (hdiff : c₁ ≠ c₂ ∨ ℓ₁ ≠ ℓ₂) :
    eventProb (fun x : AffineCoset p W =>
      affineFunctionalOnCoset p W c₁ ℓ₁ x =
        affineFunctionalOnCoset p W c₂ ℓ₂ x)
      ≤ 1 / (Fintype.card K : ℝ) := by
  classical
  by_cases hlin : ℓ₁ - ℓ₂ = 0
  · have hℓeq : ℓ₁ = ℓ₂ := sub_eq_zero.mp hlin
    have hcne : c₁ ≠ c₂ := by
      rcases hdiff with hc | hℓ
      · exact hc
      · exact False.elim (hℓ hℓeq)
    have hevent :
        (fun x : AffineCoset p W =>
          affineFunctionalOnCoset p W c₁ ℓ₁ x =
            affineFunctionalOnCoset p W c₂ ℓ₂ x) =
          (fun x : AffineCoset p W =>
            affineFunctionalOnCoset p W (c₁ - c₂) (0 : W →ₗ[K] K) x = 0) := by
      funext x
      subst hℓeq
      apply propext
      constructor
      · intro hx
        have hc : c₁ = c₂ := add_right_cancel hx
        simp [affineFunctionalOnCoset, sub_eq_zero.mpr hc]
      · intro hx
        have hc : c₁ = c₂ := sub_eq_zero.mp (by
          simpa [affineFunctionalOnCoset] using hx)
        simp [affineFunctionalOnCoset, hc]
    rw [hevent, affineFunctionalOnCoset_eventProb_const_ne_zero]
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact sub_ne_zero.mpr hcne
  · have hprob :=
      affineFunctionalOnCoset_eventProb_of_linear_ne_zero
        (K := K) (V := V) p W (c₁ - c₂) 0 (ℓ := ℓ₁ - ℓ₂) hlin
    have hevent :
        (fun x : AffineCoset p W =>
          affineFunctionalOnCoset p W c₁ ℓ₁ x =
            affineFunctionalOnCoset p W c₂ ℓ₂ x) =
          (fun x : AffineCoset p W =>
            affineFunctionalOnCoset p W (c₁ - c₂) (ℓ₁ - ℓ₂) x = 0) := by
      funext x
      apply propext
      constructor
      · intro hx
        have hsub :
            (c₁ + ℓ₁ ⟨x.1 - p, x.2⟩) -
              (c₂ + ℓ₂ ⟨x.1 - p, x.2⟩) = 0 :=
          sub_eq_zero.mpr hx
        simpa [affineFunctionalOnCoset, map_sub, sub_eq_add_neg,
          add_comm, add_left_comm, add_assoc] using hsub
      · intro hx
        have hsub :
            (c₁ + ℓ₁ ⟨x.1 - p, x.2⟩) -
              (c₂ + ℓ₂ ⟨x.1 - p, x.2⟩) = 0 := by
          simpa [affineFunctionalOnCoset, map_sub, sub_eq_add_neg,
            add_comm, add_left_comm, add_assoc] using hx
        exact sub_eq_zero.mp hsub
    rw [hevent, hprob]

end AffineCoset

end HadLintest

end

end PCP.DHK
