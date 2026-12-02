import PCP.HarshaSudan.Encoded.Psi.Lift

/-!
# Size of the `ψ` circuit

The circuit `colorPsiWordCircuit` for `ψ` (with all `131136` summands of the color constraint and
all four tag selectors written out), and its lift `colorPsiOuterWordCircuit` to the outer field,
have at most `1083453933` nodes. This is below the size bound `(D+1)^7·(7(2D+2)+4)+1` at
`D = 4(|C₁|+|C₂|)+5 = 8217` (`colorPsiOuterWordCircuit_size_le_budget`), the bound on `ψ` used for
the constraint circuits of the gap polynomial-constraint-satisfaction instance built from `ψ`.
-/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05

namespace ColorWordCircuit

theorem mapVar_size {m n : ℕ} (f : Fin m → Fin n) (c : ColorWordCircuit m) :
    (mapVar f c).size = c.size := by
  induction c with
  | var i => simp [mapVar, size]
  | const w => simp [mapVar, size]
  | add a b iha ihb => simp [mapVar, size, iha, ihb]
  | mul a b iha ihb => simp [mapVar, size, iha, ihb]

theorem liftConst_size {n : ℕ} (outer beta : List Bool) (c : ColorWordCircuit n) :
    (liftConst outer beta c).size = c.size := by
  induction c with
  | var i => simp [liftConst, size]
  | const w => simp [liftConst, size]
  | add a b iha ihb => simp [liftConst, size, iha, ihb]
  | mul a b iha ihb => simp [liftConst, size, iha, ihb]

end ColorWordCircuit

theorem colorTagSelectorCircuit_size_le (lower : List Bool) (j : Fin 4) :
    (colorTagSelectorCircuit lower j).size ≤ 19 := by
  let js := (List.finRange 4).filter (· != j)
  have hlen : js.length ≤ 4 := by
    dsimp [js]
    exact List.length_filter_le _ _
  have hleaf : ∀ c ∈ js.map (fun u =>
      ColorWordCircuit.add (ColorWordCircuit.var (6 : Fin 7))
        (ColorWordCircuit.const (colorTagWord u))), c.size ≤ 3 := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
    simp [ColorWordCircuit.size]
  have h := ColorWordCircuit.listProduct_size_le
    (js.map fun u => ColorWordCircuit.add
      (ColorWordCircuit.var (6 : Fin 7))
      (ColorWordCircuit.const (colorTagWord u))) 3 hleaf
  simp only [List.length_map] at h
  change (colorTagNumeratorCircuit j).size ≤ 1 + js.length * (3 + 1) at h
  simp only [colorTagSelectorCircuit, ColorWordCircuit.size]
  omega

theorem colorMembershipCircuit_size_le (lower : List Bool) (N : ℕ) (i : Fin 7) :
    (colorMembershipCircuit lower N i).size ≤ 1 + 4 * N := by
  have hleaf : ∀ c ∈ (List.range N).map (fun j => colorMembershipFactor lower j i),
      c.size ≤ 3 := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    simp [colorMembershipFactor, ColorWordCircuit.size]
  have h := ColorWordCircuit.listProduct_size_le
    ((List.range N).map (fun j => colorMembershipFactor lower j i)) 3 hleaf
  simpa only [colorMembershipCircuit, List.length_map, List.length_range,
    Nat.mul_comm] using h

/-- The `ψ` circuit has at most `1083453933` nodes. -/
theorem colorPsiWordCircuit_size_le (lower : List Bool) :
    (colorPsiWordCircuit lower).size ≤ 1083453933 := by
  have hφ := colorConstraintWordCircuit_size_le lower
  have heq : colorEqualityCircuit.size = 3 := by
    simp [colorEqualityCircuit, ColorWordCircuit.size]
  have hm4 := colorMembershipCircuit_size_le lower 4 (1 : Fin 7)
  have hm2049 := colorMembershipCircuit_size_le lower 2049 (0 : Fin 7)
  have hs0 := colorTagSelectorCircuit_size_le lower (0 : Fin 4)
  have hs1 := colorTagSelectorCircuit_size_le lower (1 : Fin 4)
  have hs2 := colorTagSelectorCircuit_size_le lower (2 : Fin 4)
  have hs3 := colorTagSelectorCircuit_size_le lower (3 : Fin 4)
  simp only [colorPsiWordCircuit, ColorWordCircuit.size,
    ColorWordCircuit.mapVar_size] at ⊢
  omega

/-- The lifted `ψ` circuit has at most `1083453933` nodes, since lifting the constants does not
change the circuit's shape. -/
theorem colorPsiOuterWordCircuit_size_le (inner outer beta : List Bool) :
    (colorPsiOuterWordCircuit inner outer beta).size ≤ 1083453933 := by
  rw [colorPsiOuterWordCircuit, ColorWordCircuit.liftConst_size]
  exact colorPsiWordCircuit_size_le inner

set_option maxRecDepth 2048 in
/-- For the Boolean-rule color problem, `|C₁| = 2049` and `|C₂| = 4`, so
`4(|C₁|+|C₂|)+5 = 8217`. -/
theorem booleanRulePsiBudget_eq :
    4 * (Fintype.card booleanRuleColorProblem.C₁ +
      Fintype.card booleanRuleColorProblem.C₂) + 5 = 8217 := by
  have h1 : Fintype.card booleanRuleColorProblem.C₁ = 2049 := by
    change Fintype.card BooleanRuleTheoremColor = 2049
    exact booleanRuleTheoremColor_card
  have h2 : Fintype.card booleanRuleColorProblem.C₂ = 4 := by
    change Fintype.card BooleanRuleProofColor = 4
    exact booleanRuleProofColor_card
  omega

/-- The lifted `ψ` circuit, as a circuit over `GF(2)[X]/(outer)`, has size at most
`(D+1)^7·(7(2D+2)+4)+1` with `D = 4(|C₁|+|C₂|)+5`. -/
theorem colorPsiOuterWordCircuit_size_le_budget (inner outer beta : List Bool) :
    ((colorPsiOuterWordCircuit inner outer beta).toField outer).size ≤
      (4 * (Fintype.card booleanRuleColorProblem.C₁ +
        Fintype.card booleanRuleColorProblem.C₂) + 5 + 1)^7 *
        (7 * (2 * (4 * (Fintype.card booleanRuleColorProblem.C₁ +
          Fintype.card booleanRuleColorProblem.C₂) + 5) + 2) + 4) + 1 := by
  rw [booleanRulePsiBudget_eq]
  rw [ColorWordCircuit.toField_size]
  exact (colorPsiOuterWordCircuit_size_le inner outer beta).trans (by norm_num)

end
end PCP.HarshaSudan
