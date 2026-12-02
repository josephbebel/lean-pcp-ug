import PCP.ABSSW.Algorithm10.Prover
import PCP.ABSSW.Algorithm9.Verifier

/-!
# Appendix E, Algorithms 9 and 10: completeness for graph three-colouring

Algorithm 10 in Appendix E of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple
algebraic proof of the PCP theorem*, ECCC TR26-134) is the honest prover: from a proper
three-colouring `C` of a graph `G` it computes the colour polynomial `χ`, the validity and
properness certificates (by the division loop of `PCP.ABSSW.Algorithm10.MultiDivide`), and their
tables. This file proves completeness: the Algorithm 9 verifier `appendixEAlgorithm9Reject`
(with the corrected degree test, see the component's errata) never rejects these tables
(`appendixEAlgorithm10GraphHonestTables_reject_honest_not`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

/-- Completeness of Algorithms 9 and 10: for a proper three-colouring `C` of `G`, the Algorithm 9
verifier does not reject the tables `appendixEAlgorithm10GraphHonestTables` on any choice of
its pair samples and special sample. The hypothesis `5 · |H| · m ≤ D` bounds the degrees of the
colour polynomial and both certificates by `D`, and `omega` is a primitive cube root of unity. -/
theorem appendixEAlgorithm10GraphHonestTables_reject_honest_not
    {m n m1 c D t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {omega : F} (hzeta : IsPrimitiveRoot omega (c + 1))
    (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (H : Finset F) (hH : H.Nonempty) (hm : 0 < m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hbudget : 5 * H.card * m ≤ D)
    (pairs : AppendixEAlgorithm9PairSamples (F := F) m m1 c t)
    (special : AppendixEAlgorithm9SpecialSample (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9Reject basis omega H
      (section7EdgeIndicator H G E)
      (appendixEAlgorithm10GraphHonestTables H hH basis hm1 hD hm G E omega C
        hbudget) pairs special := by
  let chi := appendixEAlgorithm10ColorPolynomial H G E omega C
  let edgeIndicator := section7EdgeIndicator H G E
  let validityCertificate :=
    appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C
  let propernessCertificate :=
    appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C
  have hchiGrid : chi.totalDegree ≤ H.card * m := by
    exact appendixEAlgorithm10ColorPolynomial_totalDegree_le H G E omega C
      hH.card_pos
  have hmul : H.card * m ≤ 5 * H.card * m := by
    exact Nat.mul_le_mul_right m (by omega)
  have hchi : chi.totalDegree ≤ D := hchiGrid.trans (hmul.trans hbudget)
  have hcolorDifference :
      (threeColorDifferencePolynomial chi).totalDegree ≤ D :=
    (threeColorDifferencePolynomial_totalDegree_le chi).trans hchi
  have hvaliditySource :
      (appendixEAlgorithm10ValidityPolynomial H G E omega C).totalDegree ≤ D := by
    exact (threeColorValidityPolynomial_totalDegree_le_five_mul chi hchiGrid).trans
      hbudget
  have hpropernessSource :
      (appendixEAlgorithm10PropernessPolynomial H G E omega C).totalDegree ≤ D := by
    exact (threeColorPropernessFromColorPolynomial_totalDegree_le_five_mul
      edgeIndicator chi (section7EdgeIndicator_totalDegree_le H G E) hchiGrid).trans
      hbudget
  have hvalidityCertificate : validityCertificate.totalDegree ≤ D := by
    exact appendixEAlgorithm10OperationalValidityCertificate_totalDegree_le
      hm H hH G E omega C hvaliditySource
  have hpropernessCertificate : propernessCertificate.totalDegree ≤ D := by
    exact appendixEAlgorithm10OperationalPropernessCertificate_totalDegree_le
      hm H hH G E omega C hpropernessSource
  have hvalidityOrigin : ∀ a : Fin m → F,
      MvPolynomial.eval (zeroGridOrigin a) validityCertificate = 0 := by
    intro a
    exact appendixEAlgorithm10OperationalValidityCertificate_eval_origin_eq_zero
      hm H G E omega C a
  have hvalidityGraph : ∀ a : Fin m → F,
      MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
          validityCertificate =
        MvPolynomial.eval a (threeColorValidityPolynomial chi) := by
    intro a
    have h := appendixEAlgorithm10OperationalValidityCertificate_eval_graph_eq
      hm H hH G E omega C homega a
    simpa [chi, validityCertificate, appendixEAlgorithm10ValidityPolynomial] using h
  have hpropernessOrigin : ∀ a : Fin (m + m) → F,
      MvPolynomial.eval (zeroGridOrigin a) propernessCertificate = 0 := by
    intro a
    exact appendixEAlgorithm10OperationalPropernessCertificate_eval_origin_eq_zero
      hm H G E omega C a
  have hpropernessGraph : ∀ a : Fin (m + m) → F,
      MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
          propernessCertificate =
        MvPolynomial.eval a
          (threeColorPropernessFromColorPolynomial edgeIndicator chi) := by
    intro a
    have h := appendixEAlgorithm10OperationalPropernessCertificate_eval_graph_eq
      hm H hH G E omega C homega hone a
    simpa [chi, edgeIndicator, propernessCertificate,
      appendixEAlgorithm10PropernessPolynomial] using h
  have hmain := appendixEAlgorithm9Reject_honest_not basis hc hzeta hm1 hD H
    edgeIndicator chi hchi validityCertificate hvalidityCertificate
    propernessCertificate hpropernessCertificate hvalidityOrigin hvalidityGraph
    hpropernessOrigin hpropernessGraph pairs special
  simpa [appendixEAlgorithm10GraphHonestTables, chi, edgeIndicator,
    validityCertificate, propernessCertificate] using hmain

end

end
end PCP.ABSSW
