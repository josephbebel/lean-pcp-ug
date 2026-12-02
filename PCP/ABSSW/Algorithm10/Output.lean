import PCP.ABSSW.Algorithm8.Corrected.Completeness

/-!
# Appendix E, Algorithm 10: the eight honest tables

Algorithm 10 in Appendix E of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple
algebraic proof of the PCP theorem*, ECCC TR26-134) outputs eight tables: degree-three Hadamard
encodings of the colour polynomial `χ`, of the colour difference `χ(X) - χ(Y)` and of the
validity and properness certificates, each with its table of line restrictions. The corrected
Algorithm 8 reads the same degree-three tables for `χ` and the colour difference, but only
degree-one queries of the two certificate tables. This file defines the Algorithm 10 tables
(`AppendixEAlgorithm10Tables`, `appendixEAlgorithm10HonestTables`), their restriction to
Algorithm 8's oracle (`AppendixEAlgorithm10Tables.toCorrectedAlgorithm8`), and proves that the
restriction of the honest tables is the honest Algorithm 8 oracle.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The eight degree-three tables output by Algorithm 10 of Appendix E, in the paper's order
`(χ, χ₁, χ', χ₁', A₀, A₀₁, B₀, B₀₁)`: a table for each of the colour polynomial, the colour
difference, the validity certificate and the properness certificate, each followed by its table
of line restrictions. Unlike Algorithm 8, the certificate tables are also indexed by
degree-three Hadamard queries. -/
structure AppendixEAlgorithm10Tables (m m1 c t : ℕ) [Algebra (ZMod 2) F] where
  chi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2
  chiLines : ((Fin m → F) × (Fin m → F)) →
    (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2
  colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2
  colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
    (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2
  validityCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2
  validityCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
    (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2
  propernessCertificate :
    (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 3 → ZMod 2
  propernessCertificateLines :
    ((Fin ((m + m) + (m + m)) → F) ×
      (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2

/-- Algorithm 10's honest tables for given polynomials `χ`, colour difference, validity
certificate and properness certificate, each of total degree at most `D`: the degree-three
Hadamard table of each polynomial (`zeroGridHonestTable`) and the Hadamard tables of its line
restrictions (`zeroGridHonestLineTable`, the paper's `Had(Ψ*(L(P)))`). -/
def appendixEAlgorithm10HonestTables
    {m m1 c D t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ D)
    (colorDifference : MvPolynomial (Fin (m + m)) F)
    (hcolorDifference : colorDifference.totalDegree ≤ D)
    (validityCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalidityCertificate : validityCertificate.totalDegree ≤ D)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ D) :
    AppendixEAlgorithm10Tables (F := F) m m1 c t where
  chi := zeroGridHonestTable basis chi
  chiLines := zeroGridHonestLineTable basis chi hm1 D hchi hD
  colorDifference := zeroGridHonestTable basis colorDifference
  colorDifferenceLines :=
    zeroGridHonestLineTable basis colorDifference hm1 D hcolorDifference hD
  validityCertificate := zeroGridHonestTable basis validityCertificate
  validityCertificateLines :=
    zeroGridHonestLineTable basis validityCertificate hm1 D hvalidityCertificate hD
  propernessCertificate := zeroGridHonestTable basis propernessCertificate
  propernessCertificateLines :=
    zeroGridHonestLineTable basis propernessCertificate hm1 D hpropernessCertificate hD

/-- The Algorithm 8 oracle read from Algorithm 10's tables: the tables for `χ` and the colour
difference are kept, and the certificate tables are queried only at degree-one queries, lifted
to degree three by `degreeHadamardQueryLift`. -/
def AppendixEAlgorithm10Tables.toCorrectedAlgorithm8
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t) :
    Algorithm8CorrectedOracleData (F := F) m m1 c t where
  edgeIndicator := edgeIndicator
  receivedChi := T.chi
  chiLines := T.chiLines
  valCertificate := fun a Q =>
    T.validityCertificate a (degreeHadamardQueryLift (by omega) Q)
  valCertificateLines := fun ab w Q =>
    T.validityCertificateLines ab w (degreeHadamardQueryLift (by omega) Q)
  colorDifference := T.colorDifference
  colorDifferenceLines := T.colorDifferenceLines
  propernessCertificate := fun a Q =>
    T.propernessCertificate a (degreeHadamardQueryLift (by omega) Q)
  propernessCertificateLines := fun ab w Q =>
    T.propernessCertificateLines ab w (degreeHadamardQueryLift (by omega) Q)

/-- The honest corrected Algorithm 8 oracle for given polynomials `χ`, colour difference,
validity certificate and properness certificate (each of total degree at most `D`) and edge
indicator. -/
def appendixEAlgorithm10CorrectedView
    {m m1 c D t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ D)
    (colorDifference : MvPolynomial (Fin (m + m)) F)
    (hcolorDifference : colorDifference.totalDegree ≤ D)
    (validityCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalidityCertificate : validityCertificate.totalDegree ≤ D)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ D) :
    Algorithm8CorrectedOracleData (F := F) m m1 c t where
  edgeIndicator := edgeIndicator
  receivedChi := zeroGridHonestTable basis chi
  chiLines := zeroGridHonestLineTable basis chi hm1 D hchi hD
  valCertificate := zeroGridHonestTable basis validityCertificate
  valCertificateLines :=
    zeroGridHonestLineTable basis validityCertificate hm1 D hvalidityCertificate hD
  colorDifference := zeroGridHonestTable basis colorDifference
  colorDifferenceLines :=
    zeroGridHonestLineTable basis colorDifference hm1 D hcolorDifference hD
  propernessCertificate := zeroGridHonestTable basis propernessCertificate
  propernessCertificateLines :=
    zeroGridHonestLineTable basis propernessCertificate hm1 D hpropernessCertificate hD

/-- Restricting Algorithm 10's honest tables to Algorithm 8's queries gives the honest Algorithm 8
oracle for the same polynomials. This is the table-level part of Appendix E's comparison of
the two algorithms. -/
theorem appendixEAlgorithm10HonestTables_toCorrectedAlgorithm8
    {m m1 c D t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ D)
    (colorDifference : MvPolynomial (Fin (m + m)) F)
    (hcolorDifference : colorDifference.totalDegree ≤ D)
    (validityCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalidityCertificate : validityCertificate.totalDegree ≤ D)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ D) :
    (appendixEAlgorithm10HonestTables basis hm1 hD chi hchi colorDifference
      hcolorDifference validityCertificate hvalidityCertificate
      propernessCertificate hpropernessCertificate).toCorrectedAlgorithm8
        edgeIndicator =
      appendixEAlgorithm10CorrectedView basis hm1 hD edgeIndicator chi hchi
        colorDifference hcolorDifference validityCertificate hvalidityCertificate
        propernessCertificate hpropernessCertificate := by
  rfl

/-- Existence of the certificates in Algorithm 10's output. If `χ` takes values in
`{1, ω, ω²}` on `H^m`, `χ(a) ≠ χ(b)` for `a, b ∈ H^m` whenever the edge indicator is nonzero at
`(a, b)`, `χ` and the edge indicator have total degree at most `h · m` and `2 · h · m`, and
`5 · h · m ≤ D`, then there are validity and properness certificates of total
degree at most `D` that vanish at the origin points (`zeroGridOrigin`) and agree on the graph
points (`zeroGridGraphPoint`) with the validity and properness polynomials of `χ`; moreover the
restriction of the resulting honest tables is the honest Algorithm 8 oracle. -/
theorem exists_appendixEAlgorithm10HonestTables
    {m h m1 c D t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (chi : MvPolynomial (Fin m) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hchi : chi.totalDegree ≤ h * m)
    (hedge : edgeIndicator.totalDegree ≤ 2 * h * m)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2)
    (hproper : ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator = 0 ∨
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi)
    (hbudget : 5 * h * m ≤ D) :
    ∃ (validityCertificate : MvPolynomial (Fin (m + m)) F)
      (hvalidityCertificateDegree : validityCertificate.totalDegree ≤ D)
      (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
      (hpropernessCertificateDegree : propernessCertificate.totalDegree ≤ D),
      (∀ a : Fin m → F,
        MvPolynomial.eval (zeroGridOrigin a) validityCertificate = 0) ∧
      (∀ a : Fin m → F,
        MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
            validityCertificate =
          MvPolynomial.eval a (threeColorValidityPolynomial chi)) ∧
      (∀ a : Fin (m + m) → F,
        MvPolynomial.eval (zeroGridOrigin a) propernessCertificate = 0) ∧
      (∀ a : Fin (m + m) → F,
        MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
            propernessCertificate =
          MvPolynomial.eval a
            (threeColorPropernessFromColorPolynomial edgeIndicator chi)) ∧
      (appendixEAlgorithm10HonestTables basis hm1 hD chi
          (by
            apply Nat.le_trans hchi
            calc
              h * m ≤ 5 * (h * m) := by omega
              _ = 5 * h * m := by ring
              _ ≤ D := hbudget)
          (threeColorDifferencePolynomial chi)
          ((threeColorDifferencePolynomial_totalDegree_le chi).trans
            (by
              apply Nat.le_trans hchi
              calc
                h * m ≤ 5 * (h * m) := by omega
                _ = 5 * h * m := by ring
                _ ≤ D := hbudget))
          validityCertificate hvalidityCertificateDegree
          propernessCertificate hpropernessCertificateDegree).toCorrectedAlgorithm8 edgeIndicator =
        appendixEAlgorithm10CorrectedView basis hm1 hD edgeIndicator chi
          (by
            apply Nat.le_trans hchi
            calc
              h * m ≤ 5 * (h * m) := by omega
              _ = 5 * h * m := by ring
              _ ≤ D := hbudget)
          (threeColorDifferencePolynomial chi)
          ((threeColorDifferencePolynomial_totalDegree_le chi).trans
            (by
              apply Nat.le_trans hchi
              calc
                h * m ≤ 5 * (h * m) := by omega
                _ = 5 * h * m := by ring
                _ ≤ D := hbudget))
          validityCertificate hvalidityCertificateDegree
          propernessCertificate hpropernessCertificateDegree := by
  obtain ⟨validityCertificate, hvaliditySourceDegree, hvalidityOrigin,
      hvalidityGraph⟩ :=
    exists_threeColorValidityCertificate H hH chi omega homega hcolor
  obtain ⟨propernessCertificate, hpropernessSourceDegree, hpropernessOrigin,
      hpropernessGraph⟩ :=
    exists_threeColorPropernessCertificate H hH edgeIndicator chi omega homega hone
      hcolor hproper
  have hvalidityDegree : (threeColorValidityPolynomial chi).totalDegree ≤ D :=
    (threeColorValidityPolynomial_totalDegree_le_five_mul chi hchi).trans hbudget
  have hpropernessDegree :
      (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ≤ D :=
    (threeColorPropernessFromColorPolynomial_totalDegree_le_five_mul
      edgeIndicator chi hedge hchi).trans hbudget
  have hchiDegree : chi.totalDegree ≤ D := by
    apply Nat.le_trans hchi
    calc
      h * m ≤ 5 * (h * m) := by omega
      _ = 5 * h * m := by ring
      _ ≤ D := hbudget
  have hcolorDifferenceDegree :
      (threeColorDifferencePolynomial chi).totalDegree ≤ D :=
    (threeColorDifferencePolynomial_totalDegree_le chi).trans hchiDegree
  have hvalidityCertificateDegree : validityCertificate.totalDegree ≤ D :=
    hvaliditySourceDegree.trans hvalidityDegree
  have hpropernessCertificateDegree : propernessCertificate.totalDegree ≤ D :=
    hpropernessSourceDegree.trans hpropernessDegree
  refine ⟨validityCertificate, hvalidityCertificateDegree,
    propernessCertificate, hpropernessCertificateDegree,
    hvalidityOrigin, hvalidityGraph, hpropernessOrigin, hpropernessGraph, ?_⟩
  exact appendixEAlgorithm10HonestTables_toCorrectedAlgorithm8 basis hm1 hD
    edgeIndicator chi hchiDegree (threeColorDifferencePolynomial chi)
    hcolorDifferenceDegree validityCertificate hvalidityCertificateDegree
    propernessCertificate hpropernessCertificateDegree

end

end
end PCP.ABSSW
