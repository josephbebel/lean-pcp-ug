import PCP.ABSSW.Algorithm10.Output

/-!
# Appendix E, Algorithm 9: corrected line-recognition check

Algorithm 9 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the
PCP theorem* (ECCC TR26-134), inlines Algorithm 5's low-degree checks for each of its four
table/line-table pairs. Its displayed root-of-unity equation is not a sound syntactic degree
test. This file defines the shared `SC` checks of Lines 12--13, states the barycentric
replacement for the line-recognition equation, keeps the paper's root-sum equation as a separate
local-correction check, and proves that honest tables pass every check.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Algorithm 9's shared anchored difference `sc(g,Q)`.  Lines 12--13 use
the same anchor `R` for every degree-three Hadamard identity. -/
def appendixEAlgorithm9Sc {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (R Q : DegreeHadamardQuery t 3) : ZMod 2 :=
  g (Q + R) - g R

/-- Failure of one Line-12 additive/constant equation, with `Q` standing for
the sampled `P_i` after it has been included in the degree-three query space. -/
def appendixEAlgorithm9ScAddReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (R Q : DegreeHadamardQuery t 3) (s : ZMod 2) : Prop :=
  appendixEAlgorithm9Sc g R (Q + degreeHadamardConstantQuery t 3 s) ≠ g Q + s

/-- Failure of one Line-13 multiplicative equation.  The explicit degree
bound is exactly the paper's requirement that `L * P_i` remain degree three. -/
def appendixEAlgorithm9ScMulReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (R L P : DegreeHadamardQuery t 3)
    (hLP : L.1.totalDegree + P.1.totalDegree ≤ 3) : Prop :=
  appendixEAlgorithm9Sc g R (degreeHadamardQueryMul L P hLP) ≠
    appendixEAlgorithm9Sc g R L * appendixEAlgorithm9Sc g R P

/-- An honest degree-three table satisfies every instance of Algorithm 9's
Line-12 anchored additivity/constant equation. -/
theorem appendixEAlgorithm9ScAddReject_honest_not
    {ι : Type*} {t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (P : MvPolynomial ι F) (a : ι → F)
    (R Q : DegreeHadamardQuery t 3) (s : ZMod 2) :
    ¬ appendixEAlgorithm9ScAddReject
      (fun W => degreeHadamardEncode (basis.repr (MvPolynomial.eval a P)) W) R Q s := by
  unfold appendixEAlgorithm9ScAddReject appendixEAlgorithm9Sc
  intro hreject
  apply hreject
  dsimp
  rw [degreeHadamardEncode_add, degreeHadamardEncode_add]
  have hconstant :
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
        (degreeHadamardConstantQuery t 3 s) = s := by
    simp [degreeHadamardEncode, degreeHadamardConstantQuery]
  rw [hconstant]
  abel

/-- An honest degree-three table satisfies every instance of Algorithm 9's
Line-13 anchored multiplicativity equation. -/
theorem appendixEAlgorithm9ScMulReject_honest_not
    {ι : Type*} {t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (M : MvPolynomial ι F) (a : ι → F)
    (R L P : DegreeHadamardQuery t 3)
    (hLP : L.1.totalDegree + P.1.totalDegree ≤ 3) :
    ¬ appendixEAlgorithm9ScMulReject
      (fun W => degreeHadamardEncode (basis.repr (MvPolynomial.eval a M)) W) R L P hLP := by
  unfold appendixEAlgorithm9ScMulReject appendixEAlgorithm9Sc
  intro hreject
  apply hreject
  dsimp
  rw [degreeHadamardEncode_add, degreeHadamardEncode_mul,
    degreeHadamardEncode_add, degreeHadamardEncode_add]
  abel

/-- The shared degree-Hadamard randomness in Algorithm 9's Lines 12--13.
`P_i` has the paper's degree bound `i`, while every oracle lookup is
made after inclusion in the degree-three query space. -/
structure AppendixEAlgorithm9HadamardSample (t : ℕ) where
  R : DegreeHadamardQuery t 3
  P0 : DegreeHadamardQuery t 0
  P1 : DegreeHadamardQuery t 1
  P2 : DegreeHadamardQuery t 2
  P3 : DegreeHadamardQuery t 3
  s : ZMod 2
  L : HomogeneousHadamardQuery t

namespace AppendixEAlgorithm9HadamardSample

/-- The sampled query `P_0`, included in the degree-three query space. -/
def p0 (s : AppendixEAlgorithm9HadamardSample t) : DegreeHadamardQuery t 3 :=
  degreeHadamardQueryLift (by omega) s.P0

/-- The sampled query `P_1`, included in the degree-three query space. -/
def p1 (s : AppendixEAlgorithm9HadamardSample t) : DegreeHadamardQuery t 3 :=
  degreeHadamardQueryLift (by omega) s.P1

/-- The sampled query `P_2`, included in the degree-three query space. -/
def p2 (s : AppendixEAlgorithm9HadamardSample t) : DegreeHadamardQuery t 3 :=
  degreeHadamardQueryLift (by omega) s.P2

/-- The degree-one query `s + L`: the constant `s` plus the homogeneous linear query `L`. -/
def lOne (s : AppendixEAlgorithm9HadamardSample t) : DegreeHadamardQuery t 1 :=
  degreeHadamardConstantQuery t 1 s.s +
    homogeneousHadamardDegreeQuery le_rfl s.L

/-- The degree-one query `s + L` of `lOne`, included in the degree-three query space. -/
def l (s : AppendixEAlgorithm9HadamardSample t) : DegreeHadamardQuery t 3 :=
  degreeHadamardQueryLift (by omega) s.lOne

theorem l_p1_degree (s : AppendixEAlgorithm9HadamardSample t) :
    s.l.1.totalDegree + s.p1.1.totalDegree ≤ 3 := by
  change s.lOne.1.totalDegree +
    s.P1.1.totalDegree ≤ 3
  have hL : s.lOne.1.totalDegree ≤ 1 := by
    change ((degreeHadamardConstantQuery t 1 s.s).1 +
      (homogeneousHadamardDegreeQuery le_rfl s.L).1).totalDegree ≤ 1
    have hconst : (degreeHadamardConstantQuery t 1 s.s).1.totalDegree ≤ 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact (degreeHadamardConstantQuery t 1 s.s).2
    have hhom : (homogeneousHadamardDegreeQuery le_rfl s.L).1.totalDegree ≤ 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact (homogeneousHadamardDegreeQuery le_rfl s.L).2
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hconst hhom)
  have hP : s.P1.1.totalDegree ≤ 1 := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact s.P1.2
  omega

theorem l_p2_degree (s : AppendixEAlgorithm9HadamardSample t) :
    s.l.1.totalDegree + s.p2.1.totalDegree ≤ 3 := by
  change s.lOne.1.totalDegree +
    s.P2.1.totalDegree ≤ 3
  have hL : s.lOne.1.totalDegree ≤ 1 := by
    change ((degreeHadamardConstantQuery t 1 s.s).1 +
      (homogeneousHadamardDegreeQuery le_rfl s.L).1).totalDegree ≤ 1
    have hconst : (degreeHadamardConstantQuery t 1 s.s).1.totalDegree ≤ 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact (degreeHadamardConstantQuery t 1 s.s).2
    have hhom : (homogeneousHadamardDegreeQuery le_rfl s.L).1.totalDegree ≤ 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact (homogeneousHadamardDegreeQuery le_rfl s.L).2
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hconst hhom)
  have hP : s.P2.1.totalDegree ≤ 2 := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact s.P2.2
  omega

/-- The complete shared `SC` portion of Lines 12--13 for one of Algorithm
9's eight tables. -/
def reject (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : AppendixEAlgorithm9HadamardSample t) : Prop :=
  appendixEAlgorithm9ScAddReject g s.R s.p0 s.s ∨
    appendixEAlgorithm9ScAddReject g s.R s.p1 s.s ∨
    appendixEAlgorithm9ScAddReject g s.R s.p2 s.s ∨
    appendixEAlgorithm9ScAddReject g s.R s.P3 s.s ∨
    appendixEAlgorithm9ScMulReject g s.R s.l s.p1 s.l_p1_degree ∨
    appendixEAlgorithm9ScMulReject g s.R s.l s.p2 s.l_p2_degree

/-- Every honest degree-three table passes the shared `SC` check. -/
theorem reject_honest_not {ι : Type*} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (M : MvPolynomial ι F) (a : ι → F)
    (s : AppendixEAlgorithm9HadamardSample t) :
    ¬ s.reject (fun W => degreeHadamardEncode (basis.repr (MvPolynomial.eval a M)) W) := by
  rintro (h0 | h1 | h2 | h3 | hmul1 | hmul2)
  · exact appendixEAlgorithm9ScAddReject_honest_not basis M a s.R s.p0 s.s h0
  · exact appendixEAlgorithm9ScAddReject_honest_not basis M a s.R s.p1 s.s h1
  · exact appendixEAlgorithm9ScAddReject_honest_not basis M a s.R s.p2 s.s h2
  · exact appendixEAlgorithm9ScAddReject_honest_not basis M a s.R s.P3 s.s h3
  · exact appendixEAlgorithm9ScMulReject_honest_not basis M a s.R s.l s.p1
      s.l_p1_degree hmul1
  · exact appendixEAlgorithm9ScMulReject_honest_not basis M a s.R s.l s.p2
      s.l_p2_degree hmul2

end AppendixEAlgorithm9HadamardSample

/-- The corrected replacement for Algorithm 9's line-recognition equation.
For one line table, sample `c + 2` distinct field nodes and query every node
with its own barycentric-coefficient-scaled homogeneous Hadamard query. -/
def appendixEAlgorithm9WeightedSyntaxReject
    {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (lineTable : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F))
    (u v : Fin c × Fin m1 → F) (alpha : Fin (c + 2) ↪ F)
    (L : HomogeneousHadamardQuery t) : Prop :=
  weightedLowDegreeBinaryTestValue basis hr alpha (lineTable ab) u v L ≠ 0

/-- Every honest `Psi*` line table passes Algorithm 9's corrected
line-recognition check. This is the completeness statement for the barycentric check that
replaces the unweighted Line-14 test; it uses the degree-`c` set-multilinear line
encoding rather than any root-of-unity recognition implication. -/
theorem appendixEAlgorithm9WeightedSyntaxReject_honest_not
    {m m1 c d t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : (Fin m → F) × (Fin m → F))
    (u v : Fin c × Fin m1 → F) (alpha : Fin (c + 2) ↪ F)
    (L : HomogeneousHadamardQuery t) :
    ¬ appendixEAlgorithm9WeightedSyntaxReject basis hr
      (zeroGridHonestLineTable basis P hm1 d hP hd) ab u v alpha L := by
  unfold appendixEAlgorithm9WeightedSyntaxReject zeroGridHonestLineTable
  intro hreject
  apply hreject
  apply weightedLowDegreeBinaryTestValue_eq_zero_of_field_eq_zero
  apply weightedLowDegreeTestValue_mvPolynomial_eq_zero
  exact setMultilinearEncode_totalDegree_le m1 c hm1
    (affineLineRestriction P ab.1 ab.2)
    (lt_of_le_of_lt
      ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)

/-- Algorithm 9's root-sum check used as a local corrector, not as a degree
recognizer.  This is the corrected form of Line 15: the table has separately
passed `appendixEAlgorithm9WeightedSyntaxReject`, and the root sum only
evaluates its set-multilinear line encoding at `lambda`. -/
def appendixEAlgorithm9RootCorrectionReject
    {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (zeta : F) (hr : 1 ≤ r)
    (baseTable : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (lineTable : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F))
    (v : Fin c × Fin m1 → F) (lambda : F)
    (L : HomogeneousHadamardQuery t) : Prop :=
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => lineTable ab w (homogeneousHadamardDegreeQuery hr L))
      (setMultilinearPoint m1 c lambda) v ≠
    baseTable (fun i => ab.1 i + lambda * ab.2 i)
      (homogeneousHadamardDegreeQuery hr L)

/-- The honest base and `Psi*` line tables satisfy Algorithm 9's root-sum
local-correction equation.  Its primitive-root hypothesis is used solely for
Fact 2.8's correction identity, never for syntactic degree recognition. -/
theorem appendixEAlgorithm9RootCorrectionReject_honest_not
    {m m1 c d t r : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : (Fin m → F) × (Fin m → F))
    (v : Fin c × Fin m1 → F) (lambda : F)
    (L : HomogeneousHadamardQuery t) :
    ¬ appendixEAlgorithm9RootCorrectionReject zeta hr
      (zeroGridHonestTable basis P)
      (zeroGridHonestLineTable basis P hm1 d hP hd)
      ab v lambda L := by
  unfold appendixEAlgorithm9RootCorrectionReject zeroGridHonestTable
    zeroGridHonestLineTable
  intro hreject
  apply hreject
  exact standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
    basis hr hc hzeta hm1 P ab.1 ab.2 hP hd lambda v L

/-- One complete corrected Lines-10--15 sample for a table/line-table pair.
The distinct `nodes` replace the paper's root-of-unity recognizer, which is
not a sound degree test; the nonzero `lambda` is retained for the paper's
local-correction location. -/
structure AppendixEAlgorithm9PairSample (m m1 c t : ℕ) where
  a : Fin m → F
  b : Fin m → F
  u : Fin c × Fin m1 → F
  v : Fin c × Fin m1 → F
  nodes : Fin (c + 2) ↪ F
  lambda : Fˣ
  L : HomogeneousHadamardQuery t
  hadamard : AppendixEAlgorithm9HadamardSample t

/-- All corrected Lines 10--15 rejection checks for one of Algorithm 9's
four polynomial/line-table pairs.  The first two disjuncts are the
shared `SC` checks on the base and selected line word; the remaining two are
the corrected recognition and the retained root-sum corrector. -/
def appendixEAlgorithm9PairReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (table : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (lineTable : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (s : AppendixEAlgorithm9PairSample (F := F) m m1 c t) : Prop :=
  s.hadamard.reject (table s.a) ∨
    s.hadamard.reject (lineTable (s.a, s.b) s.u) ∨
    appendixEAlgorithm9WeightedSyntaxReject basis (by omega) lineTable
      (s.a, s.b) s.u s.v s.nodes s.L ∨
    appendixEAlgorithm9RootCorrectionReject zeta (by omega) table lineTable
      (s.a, s.b) s.v s.lambda s.L

/-- An honest polynomial and its `Psi*` line table pass every corrected
Lines-10--15 check. Algorithm 9's completeness applies this once to each of its four
table/line-table pairs. -/
theorem appendixEAlgorithm9PairReject_honest_not
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (s : AppendixEAlgorithm9PairSample (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9PairReject basis zeta
      (zeroGridHonestTable basis P)
      (zeroGridHonestLineTable basis P hm1 d hP hd) s := by
  rintro (hbase | hline | hsyntax | hcorrection)
  · unfold zeroGridHonestTable at hbase
    exact s.hadamard.reject_honest_not basis P s.a hbase
  · unfold zeroGridHonestLineTable at hline
    exact s.hadamard.reject_honest_not basis
      (setMultilinearEncode m1 c hm1 (affineLineRestriction P s.a s.b)
        (lt_of_le_of_lt
          ((affineLineRestriction_natDegree_le_totalDegree P s.a s.b).trans hP) hd))
      s.u hline
  · exact appendixEAlgorithm9WeightedSyntaxReject_honest_not basis (by omega)
      hm1 P hP hd (s.a, s.b) s.u s.v s.nodes s.L hsyntax
  · exact appendixEAlgorithm9RootCorrectionReject_honest_not basis (by omega)
      hc hzeta hm1 P hP hd (s.a, s.b) s.v s.lambda s.L hcorrection

/-- The four independent pair samples in Algorithm 9's loop, in the paper's
order `(chi, chi', A0, B0)`. -/
structure AppendixEAlgorithm9PairSamples (m m1 c t : ℕ) where
  chi : AppendixEAlgorithm9PairSample (F := F) m m1 c t
  colorDifference : AppendixEAlgorithm9PairSample (F := F) (m + m) m1 c t
  validityCertificate : AppendixEAlgorithm9PairSample (F := F) (m + m) m1 c t
  propernessCertificate :
    AppendixEAlgorithm9PairSample (F := F) ((m + m) + (m + m)) m1 c t

/-- The corrected conjunction of Algorithm 9's four Lines-10--15 pair
checks, expressed as one rejection disjunction on their four samples. -/
def appendixEAlgorithm9PairRejects
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9PairSamples (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9PairReject basis zeta T.chi T.chiLines s.chi ∨
    appendixEAlgorithm9PairReject basis zeta T.colorDifference
      T.colorDifferenceLines s.colorDifference ∨
    appendixEAlgorithm9PairReject basis zeta T.validityCertificate
      T.validityCertificateLines s.validityCertificate ∨
    appendixEAlgorithm9PairReject basis zeta T.propernessCertificate
      T.propernessCertificateLines s.propernessCertificate

/-- Algorithm 10's four honest polynomial families pass all corrected
Lines-10--15 pair checks. -/
theorem appendixEAlgorithm9PairRejects_honest_not
    {m m1 c D t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (hD : D < m1 ^ c)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ D)
    (colorDifference : MvPolynomial (Fin (m + m)) F)
    (hcolorDifference : colorDifference.totalDegree ≤ D)
    (validityCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalidityCertificate : validityCertificate.totalDegree ≤ D)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ D)
    (s : AppendixEAlgorithm9PairSamples (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9PairRejects basis zeta
      (appendixEAlgorithm10HonestTables basis hm1 hD chi hchi colorDifference
        hcolorDifference validityCertificate hvalidityCertificate
        propernessCertificate hpropernessCertificate) s := by
  rintro (hchiReject | hcolorDifferenceReject | hvalidityReject | hpropernessReject)
  · exact appendixEAlgorithm9PairReject_honest_not basis hc hzeta hm1 chi hchi hD
      s.chi hchiReject
  · exact appendixEAlgorithm9PairReject_honest_not basis hc hzeta hm1
      colorDifference hcolorDifference hD s.colorDifference hcolorDifferenceReject
  · exact appendixEAlgorithm9PairReject_honest_not basis hc hzeta hm1
      validityCertificate hvalidityCertificate hD s.validityCertificate hvalidityReject
  · exact appendixEAlgorithm9PairReject_honest_not basis hc hzeta hm1
      propernessCertificate hpropernessCertificate hD s.propernessCertificate
      hpropernessReject

/-- The randomness used by one of Algorithm 9's four `theta`-slice checks.
The common global tape supplies the same `u`, `v`, and first two Hadamard
queries to every slice. -/
structure AppendixEAlgorithm9ThetaSample (m1 c t : ℕ) where
  u : Fin c × Fin m1 → F
  v : Fin c × Fin m1 → F
  hadamard : AppendixEAlgorithm9HadamardSample t

/-- Lines 17--20 for one selected `theta` slice: the first two shared `SC`
checks and the local-correction fixed-point check. -/
def appendixEAlgorithm9ThetaReject
    {m1 c t : ℕ} [Algebra (ZMod 2) F]
    (zeta : F)
    (theta : (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (s : AppendixEAlgorithm9ThetaSample (F := F) m1 c t) : Prop :=
  appendixEAlgorithm9ScAddReject (theta s.u) s.hadamard.R s.hadamard.p0
      s.hadamard.s ∨
    appendixEAlgorithm9ScAddReject (theta s.u) s.hadamard.R s.hadamard.p1
      s.hadamard.s ∨
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => theta w
          (homogeneousHadamardDegreeQuery (by omega) s.hadamard.L))
        s.u s.v ≠
      theta s.u (homogeneousHadamardDegreeQuery (by omega) s.hadamard.L)

/-- Every honest set-multilinear line table passes the corresponding theta
slice checks. The proof uses the corrected line-recognition check and Fact 2.8 as a local
corrector. -/
theorem appendixEAlgorithm9ThetaReject_honest_not
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : (Fin m → F) × (Fin m → F))
    (s : AppendixEAlgorithm9ThetaSample (F := F) m1 c t) :
    ¬ appendixEAlgorithm9ThetaReject zeta
      (zeroGridHonestLineTable basis P hm1 d hP hd ab) s := by
  let Q := setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
    (lt_of_le_of_lt
      ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)
  have hQ : Q.totalDegree ≤ c := by
    exact setMultilinearEncode_totalDegree_le m1 c hm1 _ _
  rintro (h0 | h1 | hcorrection)
  · unfold zeroGridHonestLineTable at h0
    exact appendixEAlgorithm9ScAddReject_honest_not basis Q s.u
      s.hadamard.R s.hadamard.p0 s.hadamard.s h0
  · unfold zeroGridHonestLineTable at h1
    exact appendixEAlgorithm9ScAddReject_honest_not basis Q s.u
      s.hadamard.R s.hadamard.p1 s.hadamard.s h1
  · unfold zeroGridHonestLineTable at hcorrection
    apply hcorrection
    exact standardLocalCorrectionValue_degreeHadamardEncode_homogeneous_eq
      basis (by omega) hc hzeta s.hadamard.L Q hQ s.u s.v

/-- The line-correction value used in Algorithm 9 at `Phi(lambda)` is the
base degree-three table at the corresponding affine point. Each special-address equality of
Lines 21--23 is an instance of this statement. -/
theorem appendixEAlgorithm9LineCorrection_honest_eq
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : (Fin m → F) × (Fin m → F))
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis P hm1 d hP hd ab w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v =
      zeroGridHonestTable (r := 3) basis P
        (fun i => ab.1 i + lambda * ab.2 i)
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  unfold zeroGridHonestTable zeroGridHonestLineTable
  exact standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
    basis (by omega) hc hzeta hm1 P ab.1 ab.2 hP hd lambda v L

/-- A special-address line correction is zero whenever its affine target is
the origin of a ZERO certificate. This is the `Phi(0)` case for `A0` and
`B0` in Algorithm 9. -/
theorem appendixEAlgorithm9LineCorrection_honest_eq_zero_of_origin
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin (m + m)) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (ab : (Fin (m + m) → F) × (Fin (m + m) → F))
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t) (a : Fin m → F)
    (haddress : (fun i => ab.1 i + lambda * ab.2 i) = zeroGridOrigin a)
    (hzero : MvPolynomial.eval (zeroGridOrigin a) P = 0) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis P hm1 d hP hd ab w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v = 0 := by
  rw [appendixEAlgorithm9LineCorrection_honest_eq basis hc hzeta hm1 P hP hd
    ab lambda v L, haddress]
  unfold zeroGridHonestTable
  rw [hzero]
  rw [degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery]
  exact (homogeneousHadamardFieldAddHom basis L).map_zero

/-- A special-address line correction equals a target polynomial table value
when its affine target is a ZERO graph point. This is the `Phi(0)` graph
case for `A0` and `B0` in Algorithm 9. -/
theorem appendixEAlgorithm9LineCorrection_honest_eq_graph
    {m m1 c d t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (target : MvPolynomial (Fin m) F)
    (P : MvPolynomial (Fin (m + m)) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (Z : (Fin m → F) → Fin m → F) (a : Fin m → F)
    (ab : (Fin (m + m) → F) × (Fin (m + m) → F))
    (lambda : F) (v : Fin c × Fin m1 → F)
    (L : HomogeneousHadamardQuery t)
    (haddress : (fun i => ab.1 i + lambda * ab.2 i) = zeroGridGraphPoint Z a)
    (hgraph : MvPolynomial.eval (zeroGridGraphPoint Z a) P =
      MvPolynomial.eval a target) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => zeroGridHonestLineTable (r := 3) basis P hm1 d hP hd ab w
          (homogeneousHadamardDegreeQuery (r := 3) (by omega) L))
        (setMultilinearPoint m1 c lambda) v =
      zeroGridHonestTable (r := 3) basis target a
        (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) := by
  rw [appendixEAlgorithm9LineCorrection_honest_eq basis hc hzeta hm1 P hP hd
    ab lambda v L, haddress]
  unfold zeroGridHonestTable
  rw [hgraph]

/-- Algorithm 9 Line 23's direct consistency check for the all-degree-three
table `chi'`. -/
def appendixEAlgorithm9ColorDifferenceReject
    {m t : ℕ} [Algebra (ZMod 2) F]
    (chi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t) : Prop :=
  colorDifference (Fin.addCases a b)
      (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) ≠
    chi a (homogeneousHadamardDegreeQuery (r := 3) (by omega) L) -
      chi b (homogeneousHadamardDegreeQuery (r := 3) (by omega) L)

/-- The honest `chi'` table satisfies Line 23 exactly. -/
theorem appendixEAlgorithm9ColorDifferenceReject_honest_not
    {m t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t) :
    ¬ appendixEAlgorithm9ColorDifferenceReject
      (zeroGridHonestTable (r := 3) basis chi)
      (zeroGridHonestTable (r := 3) basis (threeColorDifferencePolynomial chi))
      a b L := by
  unfold appendixEAlgorithm9ColorDifferenceReject zeroGridHonestTable
  intro hreject
  apply hreject
  rw [degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery,
    degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery,
    degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery,
    threeColorDifferencePolynomial_eval]
  exact (homogeneousHadamardFieldAddHom basis L).map_sub
    (MvPolynomial.eval a chi) (MvPolynomial.eval b chi)

end

end
end PCP.ABSSW
