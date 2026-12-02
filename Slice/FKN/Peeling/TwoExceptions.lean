import Probability.Average.Basic
import Slice.FKN.MainTheorems

noncomputable section
open scoped BigOperators
open Finset
namespace Slice.FKN

theorem two_exceptions_contradiction_scratch {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ x : Fin (c + 1), κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (f : Multislice (m + 4) (c + 1) κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin (m + 4) → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin (m + 4),
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (base : Fin c → ℝ) (pattern : Fin (m + 4) → Fin c → Bool)
    (δ : ℝ)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last c) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hδ : δ ≤ 1 / 256)
    (v : Fin c → Bool) (j1 j2 J1 J2 : Fin (m + 4))
    (hj12 : j1 ≠ j2) (hj1 : pattern j1 = v) (hj2 : pattern j2 = v)
    (hJ1 : pattern J1 ≠ v) (hJ2 : pattern J2 ≠ v)
    (hJ12 : J1 ≠ J2)
    (i1 i2 : Fin c) (hi1 : pattern J1 i1 ≠ v i1)
    (hi2 : pattern J2 i2 ≠ v i2)
    (hsmall : 8 * ε <
      (if h : i1 = i2 then
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ)
          /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))
       else
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
            ((κ (Fin.last c) - 1 : ℕ) : ℝ)
          /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)))) :
    False := by
  have hJ1j1 : J1 ≠ j1 := by
    intro h
    apply hJ1
    simpa [h] using hj1
  have hJ1j2 : J1 ≠ j2 := by
    intro h
    apply hJ1
    simpa [h] using hj2
  have hJ2j1 : J2 ≠ j1 := by
    intro h
    apply hJ2
    simpa [h] using hj1
  have hJ2j2 : J2 ≠ j2 := by
    intro h
    apply hJ2
    simpa [h] using hj2
  obtain ⟨A1, B1, hpair1, hA1, hB1⟩ := orient_pattern_pair pattern v J1 j1 hj1 i1 hi1
  obtain ⟨A2, B2, hpair2, hA2, hB2⟩ := orient_pattern_pair pattern v J2 j2 hj2 i2 hi2
  have hA1B1 : A1 ≠ B1 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ1j1
    · exact Ne.symm hJ1j1
  have hA2B2 : A2 ≠ B2 := by
    rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ2j2
    · exact Ne.symm hJ2j2
  have hA1A2 : A1 ≠ A2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ12
    · exact hJ1j2
    · exact Ne.symm hJ2j1
    · exact hj12
  have hA1B2 : A1 ≠ B2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ1j2
    · exact hJ12
    · exact hj12
    · exact Ne.symm hJ2j1
  have hB1A2 : B1 ≠ A2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Ne.symm hJ2j1
    · exact hj12
    · exact hJ12
    · exact hJ1j2
  have hB1B2 : B1 ≠ B2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hj12
    · exact Ne.symm hJ2j1
    · exact hJ1j2
    · exact hJ12
  let coeff : Fin (m + 4) → Fin c → ℝ := fun j i =>
    a j i.castSucc - a j (Fin.last c)
  have hrows' : ∀ j i,
      (coeff j i - base i - (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ := by
    intro j i
    simpa [coeff] using hrows j i
  have hx : (coeff A1 i1 - coeff B1 i1 - 1) ^ 2 ≤ 4 * δ :=
    coefficient_rectangle_near_one coeff base pattern δ hrows' A1 B1 i1 hA1 hB1
  have hy : (coeff A2 i2 - coeff B2 i2 - 1) ^ 2 ≤ 4 * δ :=
    coefficient_rectangle_near_one coeff base pattern δ hrows' A2 B2 i2 hA2 hB2
  have hlower : (1 / 2 : ℝ) ≤
      distToSet (coeff A1 i1 - coeff B1 i1 + (coeff A2 i2 - coeff B2 i2))
        ({0, -1, 1} : Finset ℝ) ^ 2 :=
    doubleSwap_endpoint hδ hx hy
  by_cases hi : i1 = i2
  · subst i2
    simp at hsmall
    have hupper := doubleSwap_sameColour_event_dist_bound hsum hpos2 f ε herror a0 a hrepr
      A1 B1 A2 B2 hA1B1 hA2B2 hA1A2 hA1B2 hB1A2 hB1B2
      i1.castSucc (Fin.last c) (Fin.castSucc_ne_last i1)
    have hupper' :
        distToSet (coeff A1 i1 - coeff B1 i1 + (coeff A2 i1 - coeff B2 i1))
          ({0, -1, 1} : Finset ℝ) ^ 2 ≤
        4 * ε /
          ((κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
              (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) := by
      convert hupper using 1 <;> dsimp [coeff] <;> ring
    have hPpos : 0 <
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
      have hi1' := hpos2 i1.castSucc
      have hr' := hpos2 (Fin.last c)
      have hi1sub : 0 < ((κ i1.castSucc - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < κ i1.castSucc))
      have hrsub : 0 < ((κ (Fin.last c) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < κ (Fin.last c)))
      positivity
    have hlt : 4 * ε /
          ((κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
              (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) < (1 / 2 : ℝ) := by
      apply (div_lt_iff₀ hPpos).2
      nlinarith
    linarith [hlower, hupper', hlt]
  · simp [hi] at hsmall
    have hi12 : i1.castSucc ≠ i2.castSucc := by
      simpa using hi
    have hupper := doubleSwap_event_dist_bound hsum hpos2 f ε herror a0 a hrepr
      A1 B1 A2 B2 hA1B1 hA2B2 hA1A2 hA1B2 hB1A2 hB1B2
      i1.castSucc i2.castSucc (Fin.last c)
      (Fin.castSucc_ne_last i1) hi12 (Fin.castSucc_ne_last i2)
    have hupper' :
        distToSet (coeff A1 i1 - coeff B1 i1 + (coeff A2 i2 - coeff B2 i2))
          ({0, -1, 1} : Finset ℝ) ^ 2 ≤
        4 * ε /
          ((κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
              ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) := by
      convert hupper using 1 <;> dsimp [coeff] <;> ring
    have hPpos : 0 <
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
            ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
      have hi1' := hpos2 i1.castSucc
      have hi2' := hpos2 i2.castSucc
      have hr' := hpos2 (Fin.last c)
      have hrsub : 0 < ((κ (Fin.last c) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < κ (Fin.last c)))
      positivity
    have hlt : 4 * ε /
          ((κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
              ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) < (1 / 2 : ℝ) := by
      apply (div_lt_iff₀ hPpos).2
      nlinarith
    linarith [hlower, hupper', hlt]

end Slice.FKN
