import PCP.DFKRS.SubspaceVsPoint.Sampler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Planes and plane provers for Lemma 4.6 of DFKRS

Lemma 4.6 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP: towards a
polynomially-small error-probability", is the Raz–Safra plane-vs-plane low-degree test
theorem, which DFKRS cite from Raz–Safra (1997). Paraphrasing DFKRS Section 4.2:

  Let `F` be a finite field and let `P ↦ g^P` assign to each plane a bivariate polynomial of
  degree at most `r`. For every `ρ > d · (r/|F|)^{c_g}`, sample a random line `ℓ` and two
  independent planes `P¹, P²` containing `ℓ`. The probability that `g^{P¹}` and `g^{P²}` agree
  on `ℓ` but are not both `ρ`-planewise-permissible is `O(ρ)`.

This file defines the elementary objects of that statement: affine planes `Plane F d`, plane
provers, the plane-agreement fraction, and the global constant `c_g`. The Raz–Safra theorem
itself is applied in `PCP.DFKRS.SubspaceVsPoint.RazSafraBridge`, where it is stated for plane
pairs over `RazSafra.RS97PlaneSet`.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

/-! ### Plane structures

An affine plane in `F^d` is given by a base point and two direction vectors. Linear
independence is not required; degenerate planes contribute trivially. -/

/-- An affine plane in `F^d`: base point + two direction vectors. -/
@[ext]
structure Plane (F : Type*) (d : ℕ) where
  base : Fin d → F
  dir1 : Fin d → F
  dir2 : Fin d → F

/-- A `Plane F d` is equivalent to a triple `(F^d)^3`. -/
def Plane.equivProd (F : Type*) (d : ℕ) :
    Plane F d ≃ (Fin d → F) × (Fin d → F) × (Fin d → F) where
  toFun P := (P.base, P.dir1, P.dir2)
  invFun p := { base := p.1, dir1 := p.2.1, dir2 := p.2.2 }
  left_inv P := by rfl
  right_inv p := by rfl

instance {F : Type*} {d : ℕ} [Fintype F] : Fintype (Plane F d) :=
  Fintype.ofEquiv _ (Plane.equivProd F d).symm

variable {F : Type*} [CommSemiring F]

/-- Map of plane parameters to ambient points: `(s, t) ↦ base + s · dir1 + t · dir2`. -/
def Plane.embed {d : ℕ} (P : Plane F d) (s t : F) : Fin d → F :=
  fun j => P.base j + s * P.dir1 j + t * P.dir2 j

/-- A plane-prover: at each plane, claims a polynomial of degree `≤ r` on
`F^2`. -/
abbrev PlaneProver (F : Type*) [CommSemiring F] (d r : ℕ) :=
  Plane F d → LDF F 2 r

/-- Agreement between a function `f : F^d → F` and a plane-prover at the
(plane, parameter) pair `(P, (s, t))`. -/
def planeAgreement {d r : ℕ} (f : (Fin d → F) → F)
    (prv : PlaneProver F d r) (P : Plane F d) (s t : F) : Prop :=
  (prv P).eval (fun i : Fin 2 => if i = 0 then s else t) = f (P.embed s t)

/-! ### Plane-agreement fraction

We model the "ρ-fraction of agreeing (plane, point) pairs" hypothesis of Lemma 4.6 using
the underlying universe of (plane, scalar, scalar) triples, with the
decidability of `planeAgreement` resolved classically.
-/

/-- The fraction of triples `(P, s, t)` (a plane and two parameters) at which the plane prover
`prv` agrees with `f`, i.e. `planeAgreement f prv P s t` holds. The predicate is decided
classically, so the definition needs no decidability instances. -/
noncomputable def planeAgreementFraction
    [Fintype F] {d r : ℕ}
    (f : (Fin d → F) → F) (prv : PlaneProver F d r) : ℝ := by
  classical
  exact (((Finset.univ : Finset ((Plane F d) × F × F)).filter
      (fun p : (Plane F d) × F × F =>
        planeAgreement f prv p.1 p.2.1 p.2.2)).card : ℝ) /
    ((Fintype.card (Plane F d) : ℝ) * (Fintype.card F : ℝ) ^ 2)

/-! ### Basic range bounds for `planeAgreementFraction` -/

/-- `planeAgreementFraction` is always nonnegative. -/
theorem planeAgreementFraction_nonneg [Fintype F] {d r : ℕ}
    (f : (Fin d → F) → F) (prv : PlaneProver F d r) :
    0 ≤ planeAgreementFraction f prv := by
  classical
  unfold planeAgreementFraction
  positivity

/-- `planeAgreementFraction` is always at most `1`. -/
theorem planeAgreementFraction_le_one [Fintype F] [DecidableEq F] {d r : ℕ}
    (f : (Fin d → F) → F) (prv : PlaneProver F d r) :
    planeAgreementFraction f prv ≤ 1 := by
  classical
  unfold planeAgreementFraction
  have h_F_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have : Nonempty (Plane F d) :=
    ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
  have h_Plane_pos : (0 : ℝ) < (Fintype.card (Plane F d) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h_denom_pos :
      (0 : ℝ) < ((Fintype.card (Plane F d) : ℝ) * (Fintype.card F : ℝ) ^ 2) := by
    positivity
  rw [div_le_one h_denom_pos]
  have h_filter_le_univ :
      ((((Finset.univ : Finset ((Plane F d) × F × F)).filter
          (fun p : (Plane F d) × F × F =>
            planeAgreement f prv p.1 p.2.1 p.2.2)).card) : ℝ) ≤
      ((Finset.univ : Finset ((Plane F d) × F × F)).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have h_univ_card :
      ((Finset.univ : Finset ((Plane F d) × F × F)).card : ℝ) =
      (Fintype.card (Plane F d) : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  linarith

/-- The plane embedding at parameters `(0, 0)` returns the base point. -/
theorem Plane.embed_zero {d : ℕ} (P : Plane F d) :
    P.embed 0 0 = P.base := by
  funext j
  unfold Plane.embed
  simp

/-! ### The global constant `c_g`

DFKRS Section 4.2 introduces a global constant `c_g ∈ (0, 1/2]` just before Lemma 4.6; it
controls the threshold `d · (r/|F|)^{c_g}` above which the plane-vs-plane theorem applies. In
the Raz–Safra statement used here the exponent is `1 / c` with `2 ≤ c`, so `c_g = 1 / c`. -/

/-- The global constant `c_g = 1 / c` of DFKRS §4.2 (just before Lemma 4.6), defined from the
Raz–Safra exponent parameter `c`; for `2 ≤ c` it lies in `(0, 1/2]`. -/
def ppcp49_c_g (c : ℝ) : ℝ := 1 / c

theorem ppcp49_c_g_pos {c : ℝ} (hc : 2 ≤ c) : 0 < ppcp49_c_g c := by
  unfold ppcp49_c_g
  exact one_div_pos.mpr (by linarith)

theorem ppcp49_c_g_le_half {c : ℝ} (hc : 2 ≤ c) : ppcp49_c_g c ≤ 1 / 2 := by
  unfold ppcp49_c_g
  have hc_pos : 0 < c := by linarith
  rw [div_le_iff₀ hc_pos]
  nlinarith

end

end SubspaceVsPoint
end
end PCP.DFKRS
