import Slice.LowDegreeTest.Section7.Theorem11
import Slice.LowDegreeTest.Section8.Lemma81

/-!
# Global distance from local distances (TR26-152, Section 8)

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). This file derives equation (28) of the proof of Theorem 1.4 from Lemma 8.1
(`claim81_globalFromLocal`): the degree-`d` distance of `f` on `Slice n k` is at most a
degree-dependent multiple of the average distance of its restrictions to random `2k`-subsets of
coordinates (`claim81_localDistance_avg_ge`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

/-- Equation (28) in the proof of Theorem 1.4 of TR26-152. There is a positive `c : ℕ → ℝ`
such that for `0 < n`, `0 < k`, `0 < d`, `2k ≤ n` and `8d ≤ 2k`, every `f : Slice n k → G`
satisfies `c d · δ_d(f) ≤ E_U δ_d(f^(U))`, the average over uniformly random `2k`-subsets `U` of
coordinates. -/
theorem claim81_localDistance_avg_ge :
    ∃ c : ℕ → ℝ,
      (∀ d : ℕ, 0 < c d) ∧
      ∀ (n k d : ℕ) (G : Type u) [AddCommGroup G],
        0 < n → 0 < k → 0 < d →
        2 * k ≤ n → 8 * d ≤ 2 * k →
        ∀ f : Slice n k → G,
          c d * claim81SliceDegreeDistance (d := d) f ≤
            Probability.avg (fun U : claim82Carrier n (2 * k) =>
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction f U)) := by
  obtain ⟨K, hK, hglobal⟩ := claim81_globalFromLocal
  let c : ℕ → ℝ := fun d => 1 / (2 * K d)
  refine ⟨c, ?_, ?_⟩
  · intro d
    dsimp [c]
    exact one_div_pos.mpr (mul_pos (by norm_num) (hK d))
  · intro n k d G instG hn hk hd h2kn h8d f
    let delta : ℝ := claim81SliceDegreeDistance (d := d) f
    let localAvg : ℝ := Probability.avg (fun U : claim82Carrier n (2 * k) =>
      claim81SliceDegreeDistance (d := d) (claim81RestrictedFunction f U))
    have hdelta0 : 0 ≤ delta := by
      dsimp [delta, claim81SliceDegreeDistance]
      positivity
    by_cases hdeltaZero : delta = 0
    · rw [show claim81SliceDegreeDistance (d := d) f = 0 by
          simpa [delta] using hdeltaZero,
        mul_zero]
      let _ : Nonempty (claim82Carrier n (2 * k)) := by
        rw [← Fintype.card_pos_iff, Fintype.card_coe]
        simp only [claim82Carrier, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_pos h2kn
      exact Probability.avg_nonneg (fun U => by
        unfold claim81SliceDegreeDistance
        positivity)
    · have hdeltaPos : 0 < delta :=
        lt_of_le_of_ne hdelta0 (Ne.symm hdeltaZero)
      have hKPos : 0 < K d := hK d
      let eta : ℝ := delta / (2 * K d)
      have hetaPos : 0 < eta := by
        dsimp [eta]
        positivity
      have hnot : ¬ localAvg ≤ eta := by
        intro havg
        have hbound := hglobal n k d G hn hk hd h2kn h8d f eta hetaPos
          (by simpa [localAvg] using havg)
        have hfactor : K d * eta = delta / 2 := by
          dsimp [eta]
          field_simp
        rw [hfactor] at hbound
        linarith
      have hetaAvg : eta < localAvg := lt_of_not_ge hnot
      calc
        c d * claim81SliceDegreeDistance (d := d) f = eta := by
          dsimp [c, eta, delta]
          ring
        _ ≤ localAvg := le_of_lt hetaAvg
        _ = Probability.avg (fun U : claim82Carrier n (2 * k) =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f U)) := by rfl

end

end Slice.LowDegreeTest
