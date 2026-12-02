import PCP.ABSSW.Algorithm9.LineCheck

/-!
# Appendix E, Algorithm 9: the certificate lines

Before its main loop, Algorithm 9 selects four special lines, `θ_A1`, `θ_A2` (for the validity
certificate) and `θ_B1`, `θ_B2` (for the properness certificate). This file proves, for honest
line tables of a certificate polynomial of total degree at most `d`, the identities that
Lines 21–23 check: at `Φ(λ)` the local correction returns the certificate table entry at the
corresponding point of the line, and at `Φ(0)` it returns either zero (lines through the
origin `(a, 0)`, given that the certificate vanishes there) or the encoding of the target
polynomial (lines through the graph point `(a, Z_H(a))`, given the certificate's value there).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The query `Λ_1` of Algorithm 9: the degree-3 query obtained by applying the sampled
homogeneous field functional `L` to `Y³ - 1`. -/
def appendixEAlgorithm9ValidityLiftQuery {t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (L : HomogeneousHadamardQuery t) :
    DegreeHadamardQuery t 3 :=
  affineQueryLiftQuery basis (homogeneousHadamardFieldLinear basis L)
    (Polynomial.X ^ 3 - 1) 0 (by
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (by simp)))

/-- The query `Λ_γ` of Algorithm 9: the degree-3 query obtained by applying the sampled
homogeneous field functional `L` to `γ (Y³ - 1)`. -/
def appendixEAlgorithm9PropernessLiftQuery {t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (L : HomogeneousHadamardQuery t)
    (gamma : F) : DegreeHadamardQuery t 3 :=
  affineQueryLiftQuery basis (homogeneousHadamardFieldLinear basis L)
    (Polynomial.C gamma * (Polynomial.X ^ 3 - 1)) 0 (by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by norm_num) (by simp)))

/-- The line `θ_A1`: for the honest line table of the validity certificate on the line through
`(a, 0)` in direction `α`, the local correction at `Φ(λ)` equals the honest table entry at
`(a, 0) + λα`. -/
theorem appendixEAlgorithm9ValidityOriginLineCorrection_honest_eq
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (certificate : MvPolynomial (Fin (m + m)) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (a : Fin m → F) (alpha : Fin (m + m) → F)
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd (zeroGridOrigin a, alpha) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v =
      zeroGridHonestTable (r := 3) basis certificate
        (fun i => zeroGridOrigin a i + lambda * alpha i)
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  exact appendixEAlgorithm9LineCorrection_honest_eq basis hc hzeta hm1
    certificate hcertificate hd (zeroGridOrigin a, alpha) lambda v L

/-- The line `θ_A1` at `Φ(0)`: if the validity certificate vanishes at `(a, 0)`, the local
correction of its honest line table at `Φ(0)` is zero. -/
theorem appendixEAlgorithm9ValidityOriginLineCorrection_honest_eq_zero
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (certificate : MvPolynomial (Fin (m + m)) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (a : Fin m → F) (alpha : Fin (m + m) → F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t)
    (horigin : MvPolynomial.eval (zeroGridOrigin a) certificate = 0) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd (zeroGridOrigin a, alpha) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c 0) v = 0 := by
  apply appendixEAlgorithm9LineCorrection_honest_eq_zero_of_origin basis hc
    hzeta hm1 certificate hcertificate hd (zeroGridOrigin a, alpha) 0 v L a
  · funext i
    simp [zeroGridOrigin]
  · exact horigin

/-- The line `θ_A2`: for the honest line table of the validity certificate on the line through
`(a, Z_H(a))` in direction `α`, the local correction at `Φ(λ)` equals the honest table entry at
`(a, Z_H(a)) + λα`. -/
theorem appendixEAlgorithm9ValidityGraphLineCorrection_honest_eq
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (certificate : MvPolynomial (Fin (m + m)) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (H : Finset F) (a : Fin m → F) (alpha : Fin (m + m) → F)
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a,
            alpha) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v =
      zeroGridHonestTable (r := 3) basis certificate
        (fun i =>
          zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a i +
            lambda * alpha i)
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  exact appendixEAlgorithm9LineCorrection_honest_eq basis hc hzeta hm1
    certificate hcertificate hd
    (zeroGridGraphPoint
      (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a, alpha)
    lambda v L

/-- The line `θ_A2` at `Φ(0)`: if the validity certificate takes the value `target(a)` at
`(a, Z_H(a))`, the local correction of its honest line table at `Φ(0)` is the degree-3 Hadamard
encoding of `target(a)`. -/
theorem appendixEAlgorithm9ValidityGraphLineCorrection_honest_eq_target
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (target : MvPolynomial (Fin m) F)
    (certificate : MvPolynomial (Fin (m + m)) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (H : Finset F) (a : Fin m → F) (alpha : Fin (m + m) → F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t)
    (hgraph : MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
        certificate = MvPolynomial.eval a target) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a,
            alpha) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c 0) v =
      zeroGridHonestTable (r := 3) basis target a
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  apply appendixEAlgorithm9LineCorrection_honest_eq_graph basis hc hzeta hm1
    target certificate hcertificate hd
    (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a
    (zeroGridGraphPoint
      (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a, alpha)
    0 v L
  · funext i
    simp [zeroGridGraphPoint]
  · exact hgraph

/-- The `Φ(0)` check of `θ_A2` in Algorithm 9: if the validity certificate takes the value
`χ(a)³ - 1` at `(a, Z_H(a))`, the corrected certificate value equals the anchored
self-correction `SC` of the honest table of `χ` at `Λ_1`. -/
theorem appendixEAlgorithm9ValidityGraphLineCorrection_honest_eq_sc
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (chi : MvPolynomial (Fin m) F)
    (certificate : MvPolynomial (Fin (m + m)) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (H : Finset F) (a : Fin m → F) (alpha : Fin (m + m) → F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t)
    (R : DegreeHadamardQuery t 3)
    (hgraph : MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
        certificate = MvPolynomial.eval a (threeColorValidityPolynomial chi)) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a,
            alpha) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c 0) v =
      appendixEAlgorithm9Sc (zeroGridHonestTable (r := 3) basis chi a) R
        (appendixEAlgorithm9ValidityLiftQuery basis L) := by
  rw [appendixEAlgorithm9ValidityGraphLineCorrection_honest_eq_target
    basis hc hzeta hm1 (threeColorValidityPolynomial chi) certificate
    hcertificate hd H a alpha v L hgraph]
  change degreeHadamardEncode
      (basis.repr (MvPolynomial.eval a (threeColorValidityPolynomial chi)))
      (homogeneousHadamardDegreeQuery (by omega) L) =
    degreeHadamardSelfCorrect
      (degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi)))
      (appendixEAlgorithm9ValidityLiftQuery basis L) R
  unfold appendixEAlgorithm9ValidityLiftQuery
  exact (threeColorValidity_selfCorrected_hadamard_query_lift basis chi a L R).symm

/-- The line `θ_B1`: for the honest line table of the properness certificate on the line through
`(a, b, 0)` in direction `β`, the local correction at `Φ(λ)` equals the honest table entry at
`(a, b, 0) + λβ`. -/
theorem appendixEAlgorithm9PropernessOriginLineCorrection_honest_eq
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (certificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : Fin (m + m) → F) (beta : Fin ((m + m) + (m + m)) → F)
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd (zeroGridOrigin ab, beta) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v =
      zeroGridHonestTable (r := 3) basis certificate
        (fun i => zeroGridOrigin ab i + lambda * beta i)
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  unfold zeroGridHonestTable zeroGridHonestLineTable
  exact standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
    basis (by omega) hc hzeta hm1 certificate (zeroGridOrigin ab)
    beta hcertificate hd lambda v L

/-- The line `θ_B1` at `Φ(0)`: if the properness certificate vanishes at `(a, b, 0)`, the local
correction of its honest line table at `Φ(0)` is zero. -/
theorem appendixEAlgorithm9PropernessOriginLineCorrection_honest_eq_zero
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (certificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : Fin (m + m) → F) (beta : Fin ((m + m) + (m + m)) → F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t)
    (horigin : MvPolynomial.eval (zeroGridOrigin ab) certificate = 0) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd (zeroGridOrigin ab, beta) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c 0) v = 0 := by
  apply appendixEAlgorithm9LineCorrection_honest_eq_zero_of_origin basis hc
    hzeta hm1 certificate hcertificate hd
    (zeroGridOrigin ab, beta) 0 v L ab
  · funext i
    simp [zeroGridOrigin]
  · exact horigin

/-- The line `θ_B2`: for the honest line table of the properness certificate on the line through
`(a, b, Z_H(a, b))` in direction `β`, the local correction at `Φ(λ)` equals the honest table entry
at `(a, b, Z_H(a, b)) + λβ`. -/
theorem appendixEAlgorithm9PropernessGraphLineCorrection_honest_eq
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (certificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (H : Finset F) (ab : Fin (m + m) → F)
    (beta : Fin ((m + m) + (m + m)) → F)
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
            ab, beta) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v =
      zeroGridHonestTable (r := 3) basis certificate
        (fun i =>
          zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
              ab i + lambda * beta i)
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  unfold zeroGridHonestTable zeroGridHonestLineTable
  exact standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
    basis (by omega) hc hzeta hm1 certificate
    (zeroGridGraphPoint
      (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
      ab) beta hcertificate hd lambda v L

/-- The line `θ_B2` at `Φ(0)`: if the properness certificate takes the value `target(a, b)` at
`(a, b, Z_H(a, b))`, the local correction of its honest line table at `Φ(0)` is the degree-3
Hadamard encoding of `target(a, b)`. -/
theorem appendixEAlgorithm9PropernessGraphLineCorrection_honest_eq_target
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (target : MvPolynomial (Fin (m + m)) F)
    (certificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (H : Finset F) (ab : Fin (m + m) → F)
    (beta : Fin ((m + m) + (m + m)) → F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t)
    (hgraph : MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
          ab) certificate = MvPolynomial.eval ab target) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
            ab, beta) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c 0) v =
      zeroGridHonestTable (r := 3) basis target ab
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  apply appendixEAlgorithm9LineCorrection_honest_eq_graph basis hc hzeta hm1
    target certificate hcertificate hd
    (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
    ab
    (zeroGridGraphPoint
      (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
      ab, beta) 0 v L
  · funext i
    simp [zeroGridGraphPoint]
  · exact hgraph

/-- The `Φ(0)` check of `θ_B2` in Algorithm 9: if the properness certificate takes the value of
`threeColorPropernessFromColorPolynomial edgeIndicator χ` at `(a, b, Z_H(a, b))`, the corrected
certificate value equals the anchored self-correction `SC` of the honest table of
`χ' = χ(X) - χ(Y)` at `Λ_{LDE(E)(a,b)}`. -/
theorem appendixEAlgorithm9PropernessGraphLineCorrection_honest_eq_sc
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F)
    (certificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hcertificate : certificate.totalDegree ≤ d) (hd : d < m1 ^ c)
    (H : Finset F) (a b : Fin m → F)
    (beta : Fin ((m + m) + (m + m)) → F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t)
    (R : DegreeHadamardQuery t 3)
    (hgraph : MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
          (Fin.addCases a b)) certificate =
      MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi)) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis certificate hm1 d
          hcertificate hd
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
            (Fin.addCases a b), beta) w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c 0) v =
      appendixEAlgorithm9Sc
        (zeroGridHonestTable (r := 3) basis
          (threeColorDifferencePolynomial chi) (Fin.addCases a b)) R
        (appendixEAlgorithm9PropernessLiftQuery basis L
          (MvPolynomial.eval (Fin.addCases a b) edgeIndicator)) := by
  let ab : Fin (m + m) → F := Fin.addCases a b
  have hgraph' : MvPolynomial.eval
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) ab)
      certificate = MvPolynomial.eval ab
        (threeColorPropernessFromColorPolynomial edgeIndicator chi) := by
    exact hgraph
  rw [appendixEAlgorithm9PropernessGraphLineCorrection_honest_eq_target
    basis hc hzeta hm1 (threeColorPropernessFromColorPolynomial edgeIndicator chi)
    certificate hcertificate hd H ab beta v L hgraph']
  change degreeHadamardEncode
      (basis.repr (MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi)))
      (homogeneousHadamardDegreeQuery (by omega) L) =
    degreeHadamardSelfCorrect
      (degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
        (threeColorDifferencePolynomial chi))) )
      (appendixEAlgorithm9PropernessLiftQuery basis L
        (MvPolynomial.eval (Fin.addCases a b) edgeIndicator)) R
  unfold appendixEAlgorithm9PropernessLiftQuery
  exact (threeColorProperness_selfCorrected_hadamard_query_lift basis
    edgeIndicator chi a b L R).symm

end

end
end PCP.ABSSW
