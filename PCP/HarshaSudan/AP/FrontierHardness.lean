import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.AP.FrontierCNFColor

namespace PCP.HarshaSudan

/-- Proposition 23 with the Frontier CNF rule table. -/
theorem exists_frontierAPPrime_reduction :
    ∀ n : ℕ, 2 ≤ n → ∀ φ : PCP.SizedThreeSAT n,
        ∀ (mm k : ℕ) (_ : NeZero mm) (_ : NeZero k) (_ : NeZero (mm * k))
          (hcapacity : 40 * n ≤ 2 ^ (mm * k)),
            ∀ p : Polynomial (ZMod 2), p.Monic → Irreducible p → p.natDegree = k →
              5 * (mm * k) < orderOf (AdjoinRoot.root p) →
              ∀ (H : Type) [Field H] [Fintype H] [DecidableEq H],
                ∀ ι : AdjoinRoot p →+* H,
                ∀ CA : ColorArithmetization booleanRuleColorProblem H,
                ∀ tag : Fin 4 → H, Function.Injective tag →
                  let T := frontierThreeSATColorTable φ (mm * k) hcapacity
                  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H ι CA
                  (∀ y, TH y ∈ Set.range CA.emb₁) ∧
                    (PCP.sizedThreeSATSatisfiable φ ↔
                      (colorAPPrimeInstance TH tag CA
                        (ι (AdjoinRoot.root p)) (5 * (mm * k))).Accepts) := by
  intro n _ φ mm k _ _ _ hcapacity p hmonic hirr hpdeg hord H _ _ _ ι CA tag htag
  have hcore := exists_apPrime_of_deBruijnColor booleanRuleColorProblem mm k none
    booleanRuleColorProblem_wildcard booleanRuleColorProblem_symmetric
    (frontierThreeSATColorTable φ (mm * k) hcapacity) (frontierThreeSATColorTable_lastLayer φ (mm * k) hcapacity)
    p hmonic hirr hpdeg hord H ι CA tag htag
  exact ⟨hcore.1, (accepts_frontierThreeSATColorTable_iff φ (mm * k) hcapacity).symm.trans hcore.2.symm⟩

end PCP.HarshaSudan
