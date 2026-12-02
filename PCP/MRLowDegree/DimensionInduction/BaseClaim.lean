import PCP.MRLowDegree.Section9.SurfaceInduction

/-!
# Claim 1 in dimension two

The base case `k = 2` of Claim 1 in the proof of Lemma 9.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*. In ambient dimension two the single
sampled affine plane is the whole space, so one local polynomial of degree `≤ d` explains the
whole consistency mass.

This file proves that `Claim1` holds for a two-dimensional surface as soon as one polynomial of
degree `≤ 2d` (or `≤ d`) has point agreement at least the surface consistency.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.Section9

noncomputable section

variable {K F : Type*} [Fintype K] [Field F] [Fintype F]
variable {d : ℕ}

/--
`Claim1` in dimension two: if some polynomial `P` of total degree `≤ 2d` has point agreement at
least `surface.consistency`, then `Claim1 K F surface d` holds.

For `k = 2` the loss `(8k - 16)θ` in Claim 1 vanishes, so `P` itself witnesses the claim for
every `γ`.
-/
theorem mrLemma9_claim1_dimTwo_of_consistency_le_pointAgreement
    (surface : Surface F 2)
    (P : MvPolynomial (Fin 2) F)
    (hdeg : P.totalDegree ≤ 2 * d)
    (hagree : surface.consistency ≤ surface.pointAgreement P) :
    Claim1 K F surface d := by
  intro γ _hγ_pos hγ_le
  refine ⟨P, ?_, ?_⟩
  · simpa using hdeg
  · calc
      γ - (8 * ((2 : ℕ) : ℝ) - 16) * mrLemma9DimensionTheta K F 2 d
          = γ := by ring
      _ ≤ surface.consistency := hγ_le
      _ ≤ surface.pointAgreement P := hagree

/--
The same statement for a polynomial of total degree `≤ d`, the form of the paper's base case
("take `Q = A(s)`").
-/
theorem mrLemma9_claim1_dimTwo_of_degree_le_d
    (surface : Surface F 2)
    (P : MvPolynomial (Fin 2) F)
    (hdeg : P.totalDegree ≤ d)
    (hagree : surface.consistency ≤ surface.pointAgreement P) :
    Claim1 K F surface d := by
  exact
    mrLemma9_claim1_dimTwo_of_consistency_le_pointAgreement
      (K := K) (F := F) (d := d) surface P
      (hdeg.trans (by
        have h : d ≤ 2 * d := Nat.le_mul_of_pos_left d (by decide : 0 < 2)
        simpa [mul_comm] using h))
      hagree

end

end
end PCP.MRLowDegree
