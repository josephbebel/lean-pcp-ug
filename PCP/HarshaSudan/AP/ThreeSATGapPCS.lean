import PCP.HarshaSudan.AP.PrimeGapPCSCircuit
import PCP.HarshaSudan.AP.ThreeSATHardness

namespace PCP.HarshaSudan

/-- **Lemma 10 at explicit parameters.** Proposition 23 (`exists_apPrime_reduction`) composed with
Lemma 29 for `AP'` (`colorAPPrimeInstance_reduces_to_gapPCS`). The paper states Lemma 10
asymptotically; this version keeps explicit the field tower `AdjoinRoot p → H → F`, the
interpolation nodes `fs`, the dimension `mm + 2` that the composition gives (`ERRATA.md` E167:
the paper's dimension is one too small), the bound `b` on degree, queries and circuit
size, and the Schwartz–Zippel threshold `apPrimeUniformThreshold`. -/
theorem exists_gapPCS_reduction :
    ∀ n : ℕ, 2 ≤ n → ∀ phi : PCP.SizedThreeSAT n,
        ∀ (mm k : ℕ) (_ : NeZero mm) (_ : NeZero k) (_ : NeZero (mm * k))
          (hcapacity : 40 * n ≤ 2 ^ (mm * k)),
            ∀ p : Polynomial (ZMod 2), p.Monic → Irreducible p →
              p.natDegree = k → 5 * (mm * k) < orderOf (AdjoinRoot.root p) →
              ∀ (H : Type) [Field H] [Fintype H] [DecidableEq H],
                ∀ iotaRoot : AdjoinRoot p →+* H,
                  ∀ CA : ColorArithmetization booleanRuleColorProblem H,
                  ∀ tag : Fin 4 → H, Function.Injective tag →
                    let T := frontierThreeSATColorTable phi (mm * k) hcapacity
                    let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H iotaRoot CA
                    (PCP.sizedThreeSATSatisfiable phi ↔
                          (colorAPPrimeInstance TH tag CA
                            (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))).Accepts) ∧
                        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
                          ∀ iota : H →+* F, ∀ fs : Fin (mm + 4) → F,
                            ∀ pointIndex : (Fin (mm + 2) → F) ≃
                              Fin (Fintype.card F ^ (mm + 2)),
                            ∀ enum : Fin (gridOf iota).card ≃ gridOf iota,
                            Function.Injective fs → ∀ (b : ℕ) (epsilon : ℝ),
                              (CA.deg + 5) * (mm + 2) * Fintype.card H < Fintype.card F →
                              apPrimeBundleDegree (colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))) ≤ b →
                              gapPCSQueryCount (mm + 2) (Fintype.card H) ≤ b →
                              apPrimeGapPCSSize iota (colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))) ≤ b →
                              ((apPrimeUniformThreshold (colorAPPrimeInstance TH tag CA
                                  (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)))
                                (apPrimeBundleDegree (colorAPPrimeInstance TH tag CA
                                  (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)))) : ℕ) : ℝ) /
                                  (Fintype.card F : ℝ) ≤ epsilon →
                              let I := colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))
                              0 < apPrimeBundleDegree I ∧
                                apPrimeBundleDegree I ≤ b ∧
                                gapPCSQueryCount (mm + 2) (gridOf iota).card ≤ b ∧
                                apPrimeGapPCSSize iota I ≤ b ∧
                                (PCP.sizedThreeSATSatisfiable phi →
                                  (apPrimeGapPCSInstance iota I fs pointIndex enum).IsYes
                                    (apPrimeBundleDegree I)) ∧
                                (¬ PCP.sizedThreeSATSatisfiable phi →
                                  (apPrimeGapPCSInstance iota I fs pointIndex enum).IsNo
                                    (apPrimeBundleDegree I) epsilon) := by
  intro n hn phi mm k hmm hkk hmk hcapacity p hmonic hirr hpdeg hord H _ _ _ iotaRoot CA tag htag
  let : NeZero mm := hmm
  let : NeZero k := hkk
  let : NeZero (mm * k) := hmk
  have hrest := exists_apPrime_reduction n hn phi mm k hmm hkk hmk hcapacity
    p hmonic hirr hpdeg hord H iotaRoot CA tag htag
  let T := frontierThreeSATColorTable phi (mm * k) hcapacity
  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H iotaRoot CA
  refine ⟨hrest.2, ?_⟩
  intro F _ _ _ iota fs pointIndex enum hfs b epsilon hq hdb hkb hsb hepsilon
  obtain ⟨hdpos, hd, hk, hs, hyes, hno⟩ :=
    colorAPPrimeInstance_reduces_to_gapPCS iota tag htag CA TH
      (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)) fs pointIndex hfs hq b epsilon
      hdb hkb hsb hepsilon enum
  refine ⟨hdpos, hd, hk, hs, ?_, ?_⟩
  · exact fun hphi => hyes (hrest.2.mp hphi)
  · intro hnphi
    exact hno (fun hI => hnphi (hrest.2.mpr hI))

end PCP.HarshaSudan
