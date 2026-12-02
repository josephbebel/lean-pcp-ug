import PCP.BGHSV04.Verifier.TestPredicates
import PCP.ALMSS.BestPoly
import PCP.RobustLTC.Proximity

/-!
# Distance of one line to low-degree polynomials

The closest-polynomial step in Claim 8.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity*: the distance of a function `F → F` from the set of degree-`d`
polynomials is its distance to the polynomial `bestPoly g d` (`lowDegreeLineDistance_eq_bestPoly`).
The λ-biased sampling theorem (Theorem B.4, i.e. Theorem 4.1 of Ben-Sasson, Sudan, Vadhan and
Wigderson [BSVW03]) is not used here.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.ALMSS


noncomputable section

theorem hammingDistance_add_agreeCount_eq_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → F) (p : Polynomial F) :
    hammingDistance g (fun t => p.eval t) + agreeCount g p = Fintype.card F := by
  unfold hammingDistance agreeCount
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset F))
    (p := fun t : F => p.eval t = g t)
  simpa [Finset.card_univ, ne_comm, add_comm] using h

/-- The distance of `g : F → F` from the degree-`d` line code `{v | lowDegreeLineAccepts d v}`
equals its relative distance to the evaluation of `bestPoly g d`. -/
theorem lowDegreeLineDistance_eq_bestPoly
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (g : F → F) :
    distanceToCode
        {v : F → F | lowDegreeLineAccepts d v} g =
      relativeDistance g (fun t => (bestPoly g d).eval t) := by
  let C : Set (F → F) := {v | lowDegreeLineAccepts d v}
  have hC : C.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    exact ⟨Polynomial.C 0, by simp, by intro t; simp⟩
  have hbest : (fun t => (bestPoly g d).eval t) ∈ C := by
    exact ⟨bestPoly g d, bestPoly_natDegree_le g d, by intro t; rfl⟩
  have hle : distanceToCode C g ≤
      relativeDistance g (fun t => (bestPoly g d).eval t) :=
    distanceToCode_le hbest
  obtain ⟨c, hc, hmin⟩ :=
    PCP.RobustLTC.Proximity.exists_closest_word (C := C) (r := g) hC
  rcases hc with ⟨p, hpdeg, hp⟩
  have hagree := agreeCount_le_bestPoly g d p hpdeg
  have hham_p := hammingDistance_add_agreeCount_eq_card g p
  have hham_best := hammingDistance_add_agreeCount_eq_card g (bestPoly g d)
  have hham_le :
      hammingDistance g (fun t => (bestPoly g d).eval t) ≤
        hammingDistance g (fun t => p.eval t) := by
    omega
  have hcardpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hdist :
      relativeDistance g (fun t => p.eval t) ≥
        relativeDistance g (fun t => (bestPoly g d).eval t) := by
    unfold relativeDistance
    apply (div_le_div_iff_of_pos_right hcardpos).2
    exact_mod_cast hham_le
  have hmin' :
      distanceToCode C g = relativeDistance g (fun t => p.eval t) := by
    rw [hmin]
    congr 1
    funext t
    rw [hp t]
  change distanceToCode C g =
      relativeDistance g (fun t => (bestPoly g d).eval t)
  have hle' : relativeDistance g (fun t => p.eval t) ≤
      relativeDistance g (fun t => (bestPoly g d).eval t) := by
    rw [← hmin']
    exact hle
  rw [hmin']
  exact le_antisymm hle' hdist

end

end
end PCP.BGHSV04
