import Games.FeigeKilian.McKayWormald.Lemma35.DoubleProfileRatio

/-!
# McKay--Wormald: signed error combination in Lemma 3.5

In the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), the fixed-residual ratio `a / b` is computed from two profile ratios
`a₀ / c`, `b₀ / c` and two optional-edge ratios `a₁ / a₀`, `b₁ / b₀`. This file proves the exact
algebraic identity combining them, keeping each relative error with its sign. Its instantiation
with the graph counts is in other files of this directory.
-/

namespace Games.FeigeKilian
section

noncomputable section

/-- If `a = a₀ + a₁`, `b = b₀ + b₁`, `a₀ / c = A₁ (1 + e₁)`, `b₀ / c = A₂ (1 + e₂)`,
`a₁ / a₀ = B₁ (1 + f₁)` and `b₁ / b₀ = B₂ (1 + f₂)`, then
`a / b = A₁ (1 + e₁)(1 + B₁ (1 + f₁)) / (A₂ (1 + e₂)(1 + B₂ (1 + f₂)))`, exactly. -/
theorem mckayWormaldLemma35_combine_signed_relativeErrors
    {a₀ a₁ b₀ b₁ a b c : ℕ}
    {A₁ A₂ B₁ B₂ e₁ e₂ f₁ f₂ : ℝ}
    (hc : 0 < c)
    (ha₀ : 0 < a₀)
    (hb₀ : 0 < b₀)
    (hb : 0 < b)
    (hpartA : a = a₀ + a₁)
    (hpartB : b = b₀ + b₁)
    (hbaseA : (a₀ : ℝ) / c = A₁ * (1 + e₁))
    (hbaseB : (b₀ : ℝ) / c = A₂ * (1 + e₂))
    (hoptionalA : (a₁ : ℝ) / a₀ = B₁ * (1 + f₁))
    (hoptionalB : (b₁ : ℝ) / b₀ = B₂ * (1 + f₂)) :
    (a : ℝ) / b =
      (A₁ * (1 + e₁) * (1 + B₁ * (1 + f₁))) /
        (A₂ * (1 + e₂) * (1 + B₂ * (1 + f₂))) := by
  have hcne : (c : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hc)
  have ha₀ne : (a₀ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ha₀)
  have hb₀ne : (b₀ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hb₀)
  have hbne : (b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hb)
  have hpartA' : (a : ℝ) = (a₀ : ℝ) + (a₁ : ℝ) := by
    exact_mod_cast hpartA
  have hpartB' : (b : ℝ) = (b₀ : ℝ) + (b₁ : ℝ) := by
    exact_mod_cast hpartB
  have hsumA : (a : ℝ) / c =
      A₁ * (1 + e₁) * (1 + B₁ * (1 + f₁)) := by
    rw [hpartA']
    calc
      ((a₀ : ℝ) + (a₁ : ℝ)) / c =
          ((a₀ : ℝ) / c) * (1 + (a₁ : ℝ) / a₀) := by
            field_simp [hcne, ha₀ne]
      _ = A₁ * (1 + e₁) * (1 + B₁ * (1 + f₁)) := by
        rw [hbaseA, hoptionalA]
  have hsumB : (b : ℝ) / c =
      A₂ * (1 + e₂) * (1 + B₂ * (1 + f₂)) := by
    rw [hpartB']
    calc
      ((b₀ : ℝ) + (b₁ : ℝ)) / c =
          ((b₀ : ℝ) / c) * (1 + (b₁ : ℝ) / b₀) := by
            field_simp [hcne, hb₀ne]
      _ = A₂ * (1 + e₂) * (1 + B₂ * (1 + f₂)) := by
        rw [hbaseB, hoptionalB]
  calc
    (a : ℝ) / b = ((a : ℝ) / c) / ((b : ℝ) / c) := by
      field_simp [hcne, hbne]
    _ = (A₁ * (1 + e₁) * (1 + B₁ * (1 + f₁))) /
        (A₂ * (1 + e₂) * (1 + B₂ * (1 + f₂))) := by
      rw [hsumA, hsumB]

end
end
end Games.FeigeKilian
