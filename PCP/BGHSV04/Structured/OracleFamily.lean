import PCP.BGHSV04.Structured.ZeroPropagation

/-!
# The finite oracle family `P_{i,j}`

Equation (4) of *Robust PCPs of Proximity* (§6.2) indexes the interpolated component oracles by
`j = 0, ..., m`. `zeroPropagationFamily` uses a natural-number stage index so that its recursion
is total; this file restates it with the paper's finite index `Fin (m + 1)` and proves Equation (4)
for adjacent stages in that indexing.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The oracle `P_j`, `j ∈ Fin (m + 1)`, of Equation (4): the `j`-th member of
`zeroPropagationFamily nodes p₀`. -/
def paperOracleFamily
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : (Fin m → F) → F)
    (j : Fin (m + 1)) (x : Fin m → F) : F :=
  zeroPropagationFamily nodes p₀ j.1 x

theorem paperOracleFamily_zero
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : (Fin m → F) → F) (x : Fin m → F) :
    paperOracleFamily nodes p₀ (0 : Fin (m + 1)) x = p₀ x := by
  rfl

/-- Equation (4) relates `P_j` and `P_{j+1}` for every `j < m`. -/
theorem paperOracleFamily_succ_equation
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : (Fin m → F) → F) (j : Fin m) :
    zeroPropagationEquation nodes j
      (fun x => paperOracleFamily nodes p₀ j.castSucc x)
      (fun x => paperOracleFamily nodes p₀ j.succ x) := by
  simpa [paperOracleFamily] using
    (zeroPropagationFamily_succ_equation nodes p₀ j)

theorem paperOracleFamily_terminal
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : (Fin m → F) → F) (x : Fin m → F) :
    paperOracleFamily nodes p₀ (Fin.last m) x =
      zeroPropagationFamily nodes p₀ m x := by
  rfl

end

end
end PCP.BGHSV04
