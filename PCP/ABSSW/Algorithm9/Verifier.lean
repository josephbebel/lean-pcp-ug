import PCP.ABSSW.Algorithm9.Certificates

/-!
# Appendix E, Algorithm 9: the certificate checks and the full rejection predicate

This file defines the nine checks of Lines 21–23 of Algorithm 9
(`appendixEAlgorithm9CertificateReject`): for each of the four certificate lines, one check at
`Φ(λ)` and one at `Φ(0)`, plus the colour-difference check. The four line words use the shared
`u`, `v` and Hadamard randomness of the Algorithm 9 tape. It then assembles the full rejection
predicate `appendixEAlgorithm9Reject` from these checks, the pair checks and the `θ` checks of
`PCP.ABSSW.Algorithm9.LineCheck`, and proves perfect completeness for honest Algorithm 10 tables.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The randomness of Algorithm 9 for the special lines: the `θ` sample supplies the shared `u`,
`v`, `R`, `P_0`, `P_1`, `s` and `L`, and Lines 21–23 additionally sample the base points `a`, `b`,
the directions `α`, `β`, and a nonzero `λ`. -/
structure AppendixEAlgorithm9SpecialSample (m m1 c t : ℕ) where
  a : Fin m → F
  b : Fin m → F
  alpha : Fin (m + m) → F
  beta : Fin ((m + m) + (m + m)) → F
  lambda : Fˣ
  theta : AppendixEAlgorithm9ThetaSample (F := F) m1 c t

/-- Rejection by the checks of Lines 21–23 of Algorithm 9: on each of the lines `θ_A1`, `θ_A2`,
`θ_B1`, `θ_B2`, the local correction (the report's root-sum corrector
`standardLocalCorrectionValue`) at `Φ(λ)` must equal the certificate table entry, and at `Φ(0)`
must equal zero (origin lines) or the self-corrected value `SC` (graph lines); and the
colour-difference check `appendixEAlgorithm9ColorDifferenceReject` must pass. -/
def appendixEAlgorithm9CertificateReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9SpecialSample (F := F) m m1 c t) : Prop :=
  let L := s.theta.hadamard.L
  let R := s.theta.hadamard.R
  let ab : Fin (m + m) → F := Fin.addCases s.a s.b
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.validityCertificateLines (zeroGridOrigin s.a, s.alpha) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c (s.lambda : F)) s.theta.v ≠
    T.validityCertificate
      (fun i => zeroGridOrigin s.a i + (s.lambda : F) * s.alpha i)
      (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.validityCertificateLines (zeroGridOrigin s.a, s.alpha) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c 0) s.theta.v ≠ 0 ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.validityCertificateLines
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) s.a,
          s.alpha) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c (s.lambda : F)) s.theta.v ≠
    T.validityCertificate
      (fun i => zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) s.a i +
        (s.lambda : F) * s.alpha i)
      (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.validityCertificateLines
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) s.a,
          s.alpha) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c 0) s.theta.v ≠
    appendixEAlgorithm9Sc (T.chi s.a) R
      (appendixEAlgorithm9ValidityLiftQuery basis L) ∨
  appendixEAlgorithm9ColorDifferenceReject T.chi T.colorDifference s.a s.b L ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.propernessCertificateLines (zeroGridOrigin ab, s.beta) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c (s.lambda : F)) s.theta.v ≠
    T.propernessCertificate
      (fun i => zeroGridOrigin ab i + (s.lambda : F) * s.beta i)
      (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.propernessCertificateLines (zeroGridOrigin ab, s.beta) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c 0) s.theta.v ≠ 0 ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.propernessCertificateLines
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab,
          s.beta) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c (s.lambda : F)) s.theta.v ≠
    T.propernessCertificate
      (fun i => zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab i +
        (s.lambda : F) * s.beta i)
      (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) ∨
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => T.propernessCertificateLines
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab,
          s.beta) w
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
      (setMultilinearPoint m1 c 0) s.theta.v ≠
    appendixEAlgorithm9Sc (T.colorDifference ab) R
      (appendixEAlgorithm9PropernessLiftQuery basis L
        (MvPolynomial.eval ab edgeIndicator))

/-- The honest Algorithm 10 tables pass all checks of Lines 21–23 of Algorithm 9, given the
origin and graph identities of the two certificates (the identities that the two `MultiDivide`
calls of Algorithm 10 guarantee). -/
theorem appendixEAlgorithm9CertificateReject_honest_not
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (hd : d < m1 ^ c)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ d)
    (validityCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalidityCertificate : validityCertificate.totalDegree ≤ d)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ d)
    (hvalidityOrigin : ∀ a : Fin m → F,
      MvPolynomial.eval (zeroGridOrigin a) validityCertificate = 0)
    (hvalidityGraph : ∀ a : Fin m → F,
      MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
          validityCertificate =
        MvPolynomial.eval a (threeColorValidityPolynomial chi))
    (hpropernessOrigin : ∀ ab : Fin (m + m) → F,
      MvPolynomial.eval (zeroGridOrigin ab) propernessCertificate = 0)
    (hpropernessGraph : ∀ ab : Fin (m + m) → F,
      MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab)
          propernessCertificate =
        MvPolynomial.eval ab
          (threeColorPropernessFromColorPolynomial edgeIndicator chi))
    (s : AppendixEAlgorithm9SpecialSample (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9CertificateReject basis zeta H edgeIndicator
      (appendixEAlgorithm10HonestTables basis hm1 hd chi
        hchi (threeColorDifferencePolynomial chi)
        ((threeColorDifferencePolynomial_totalDegree_le chi).trans hchi)
        validityCertificate hvalidityCertificate
        propernessCertificate hpropernessCertificate) s := by
  intro hreject
  let ab : Fin (m + m) → F := Fin.addCases s.a s.b
  unfold appendixEAlgorithm9CertificateReject at hreject
  dsimp only [appendixEAlgorithm10HonestTables] at hreject
  rcases hreject with (hvalidityOriginLambda | hvalidityOriginZero |
    hvalidityGraphLambda | hvalidityGraphZero | hcolorDifference |
    hpropernessOriginLambda | hpropernessOriginZero |
    hpropernessGraphLambda | hpropernessGraphZero)
  · apply hvalidityOriginLambda
    exact appendixEAlgorithm9ValidityOriginLineCorrection_honest_eq
      basis hc hzeta hm1 validityCertificate hvalidityCertificate hd
      s.a s.alpha (s.lambda : F) s.theta.v s.theta.hadamard.L
  · apply hvalidityOriginZero
    exact appendixEAlgorithm9ValidityOriginLineCorrection_honest_eq_zero
      basis hc hzeta hm1 validityCertificate hvalidityCertificate hd
      s.a s.alpha s.theta.v s.theta.hadamard.L (hvalidityOrigin s.a)
  · apply hvalidityGraphLambda
    exact appendixEAlgorithm9ValidityGraphLineCorrection_honest_eq
      basis hc hzeta hm1 validityCertificate hvalidityCertificate hd H
      s.a s.alpha (s.lambda : F) s.theta.v s.theta.hadamard.L
  · apply hvalidityGraphZero
    exact appendixEAlgorithm9ValidityGraphLineCorrection_honest_eq_sc
      basis hc hzeta hm1 chi validityCertificate hvalidityCertificate hd H
      s.a s.alpha s.theta.v s.theta.hadamard.L s.theta.hadamard.R
      (hvalidityGraph s.a)
  · exact appendixEAlgorithm9ColorDifferenceReject_honest_not basis chi
      s.a s.b s.theta.hadamard.L hcolorDifference
  · apply hpropernessOriginLambda
    exact appendixEAlgorithm9PropernessOriginLineCorrection_honest_eq
      basis hc hzeta hm1 propernessCertificate hpropernessCertificate hd
      ab s.beta (s.lambda : F) s.theta.v s.theta.hadamard.L
  · apply hpropernessOriginZero
    exact appendixEAlgorithm9PropernessOriginLineCorrection_honest_eq_zero
      basis hc hzeta hm1 propernessCertificate hpropernessCertificate hd
      ab s.beta s.theta.v s.theta.hadamard.L
      (hpropernessOrigin ab)
  · apply hpropernessGraphLambda
    exact appendixEAlgorithm9PropernessGraphLineCorrection_honest_eq
      basis hc hzeta hm1 propernessCertificate hpropernessCertificate hd H
      ab s.beta (s.lambda : F) s.theta.v s.theta.hadamard.L
  · apply hpropernessGraphZero
    exact appendixEAlgorithm9PropernessGraphLineCorrection_honest_eq_sc
      basis hc hzeta hm1 edgeIndicator chi propernessCertificate
      hpropernessCertificate hd H s.a s.b s.beta s.theta.v s.theta.hadamard.L
      s.theta.hadamard.R (hpropernessGraph ab)

/-- The rejection predicate of corrected Algorithm 9: rejection by one of the four pair checks,
one of the four `θ` checks on the certificate lines, or one of the checks of Lines 21–23, all
reading the table layout `AppendixEAlgorithm10Tables` of Appendix E. -/
def appendixEAlgorithm9Reject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (pairs : AppendixEAlgorithm9PairSamples (F := F) m m1 c t)
    (special : AppendixEAlgorithm9SpecialSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9PairRejects basis zeta T pairs ∨
  appendixEAlgorithm9ThetaReject zeta
    (T.validityCertificateLines (zeroGridOrigin special.a, special.alpha))
    special.theta ∨
  appendixEAlgorithm9ThetaReject zeta
    (T.validityCertificateLines
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) special.a,
        special.alpha)) special.theta ∨
  appendixEAlgorithm9ThetaReject zeta
    (T.propernessCertificateLines
      (zeroGridOrigin (Fin.addCases special.a special.b), special.beta))
    special.theta ∨
  appendixEAlgorithm9ThetaReject zeta
    (T.propernessCertificateLines
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
        (Fin.addCases special.a special.b), special.beta)) special.theta ∨
  appendixEAlgorithm9CertificateReject basis zeta H edgeIndicator T special

/-- Perfect completeness of corrected Algorithm 9: honest Algorithm 10 tables, for certificates
of total degree at most `d` with the origin and graph identities, are never rejected. The
low-degree checks of the pair loop are the barycentric tests of `appendixEAlgorithm9PairRejects`,
not the report's root-of-unity test, which is not a sound degree test (see the component's
errata). -/
theorem appendixEAlgorithm9Reject_honest_not
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (hd : d < m1 ^ c)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ d)
    (validityCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalidityCertificate : validityCertificate.totalDegree ≤ d)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ d)
    (hvalidityOrigin : ∀ a : Fin m → F,
      MvPolynomial.eval (zeroGridOrigin a) validityCertificate = 0)
    (hvalidityGraph : ∀ a : Fin m → F,
      MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
          validityCertificate =
        MvPolynomial.eval a (threeColorValidityPolynomial chi))
    (hpropernessOrigin : ∀ ab : Fin (m + m) → F,
      MvPolynomial.eval (zeroGridOrigin ab) propernessCertificate = 0)
    (hpropernessGraph : ∀ ab : Fin (m + m) → F,
      MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab)
          propernessCertificate =
        MvPolynomial.eval ab
          (threeColorPropernessFromColorPolynomial edgeIndicator chi))
    (pairs : AppendixEAlgorithm9PairSamples (F := F) m m1 c t)
    (special : AppendixEAlgorithm9SpecialSample (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9Reject basis zeta H edgeIndicator
      (appendixEAlgorithm10HonestTables basis hm1 hd chi hchi
        (threeColorDifferencePolynomial chi)
        ((threeColorDifferencePolynomial_totalDegree_le chi).trans hchi)
        validityCertificate hvalidityCertificate
        propernessCertificate hpropernessCertificate) pairs special := by
  intro hreject
  unfold appendixEAlgorithm9Reject at hreject
  dsimp only [appendixEAlgorithm10HonestTables] at hreject
  rcases hreject with (hpairs | hvalidityOrigin | hvalidityGraph |
    hpropernessOrigin | hpropernessGraph | hcertificate)
  · exact appendixEAlgorithm9PairRejects_honest_not basis hc hzeta hm1 hd chi
      hchi (threeColorDifferencePolynomial chi)
      ((threeColorDifferencePolynomial_totalDegree_le chi).trans hchi)
      validityCertificate hvalidityCertificate propernessCertificate
      hpropernessCertificate pairs hpairs
  · exact appendixEAlgorithm9ThetaReject_honest_not basis hc hzeta hm1
      validityCertificate hvalidityCertificate hd
      (zeroGridOrigin special.a, special.alpha) special.theta hvalidityOrigin
  · exact appendixEAlgorithm9ThetaReject_honest_not basis hc hzeta hm1
      validityCertificate hvalidityCertificate hd
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) special.a,
        special.alpha) special.theta hvalidityGraph
  · let ab : Fin (m + m) → F := Fin.addCases special.a special.b
    exact appendixEAlgorithm9ThetaReject_honest_not basis hc hzeta hm1
      propernessCertificate hpropernessCertificate hd
      (zeroGridOrigin ab, special.beta) special.theta hpropernessOrigin
  · let ab : Fin (m + m) → F := Fin.addCases special.a special.b
    exact appendixEAlgorithm9ThetaReject_honest_not basis hc hzeta hm1
      propernessCertificate hpropernessCertificate hd
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab,
        special.beta) special.theta hpropernessGraph
  · exact appendixEAlgorithm9CertificateReject_honest_not basis hc hzeta hm1 hd
      H edgeIndicator chi hchi validityCertificate hvalidityCertificate
      propernessCertificate hpropernessCertificate hvalidityOrigin hvalidityGraph
      hpropernessOrigin hpropernessGraph special hcertificate

end

end
end PCP.ABSSW
