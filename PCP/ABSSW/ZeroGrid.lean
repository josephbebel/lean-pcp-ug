import PCP.ABSSW.LDT.Algorithm6Soundness
import PCP.MRAlmostLinear.PowerSubstitution

/-!
# The zero-grid test (Algorithm 7 of TR26-134)

Section 6 and Appendix D of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic
proof of the PCP theorem* (ECCC TR26-134). The test ZERO (Algorithm 7) checks that a polynomial
`P` on `F^m` vanishes on the grid `H^m`, using a certificate polynomial `M(X, Y)` in `2m`
variables (Corollary 2.10) with `M(X, 0) = 0` and `M(X, Z_H(X)) = P(X)`, where
`Z_H(X)ᵢ = ∏_{h ∈ H} (Xᵢ - h)`. It samples a base point `a` and a homogeneous Hadamard query, runs
the local-correction procedure NewLC (Algorithm 6) on the certificate tables at the two points
`(a, 0)` and `(a, Z_H(a))` with the same NewLC randomness, and rejects if either call rejects,
if the value at `(a, 0)` is nonzero, or if the value at `(a, Z_H(a))` differs from the received
table of `P` at `a`.

The file defines the certificate points and the substitutions `M(X, 0)` and `M(X, Z_H(X))`, with
their degree bounds; the honest tables; the rejection events on the sample space
`zeroGridSample`; and the probability bounds of Appendix D: Observation 3.8 for the Hadamard
comparisons, Theorem 5.1 averaged over the base point, and the two union bounds. It ends with
completeness on honest tables and the certificate implication: `M(X, 0) = 0` and
`M(X, Z_H(X)) = P(X)` force `P` to vanish on `H^m`. Soundness (Theorem 6.1) is
`zeroGrid_theorem61_soundness` in `PCP.ABSSW.ZeroGridSoundness`.
-/

namespace PCP.ABSSW
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F]

/-- The certificate point `(a, 0)` of Algorithm 7. -/
def zeroGridOrigin {m : ℕ} (a : Fin m → F) : Fin (m + m) → F :=
  Fin.addCases a (fun _ => 0)

/-- The certificate point `(a, Z(a))` of Algorithm 7. -/
def zeroGridGraphPoint {m : ℕ} (Z : (Fin m → F) → Fin m → F)
    (a : Fin m → F) : Fin (m + m) → F :=
  Fin.addCases a (Z a)

/-- At a zero of the graph map, the two Algorithm-7 certificate points
coincide. -/
theorem zeroGridGraphPoint_eq_origin {m : ℕ}
    (Z : (Fin m → F) → Fin m → F) (a : Fin m → F) (hZ : Z a = 0) :
    zeroGridGraphPoint Z a = zeroGridOrigin a := by
  unfold zeroGridGraphPoint zeroGridOrigin
  rw [hZ]
  funext i
  rfl

/-- The certificate polynomial `M(X, Z(X))` from Appendix D. -/
def zeroGridSubstitute {m : ℕ} (M : MvPolynomial (Fin (m + m)) F)
    (Z : Fin m → MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases MvPolynomial.X Z) M

/-- The first restriction in Appendix D, namely `M(X, 0)`. -/
def zeroGridOriginSubstitute {m : ℕ} (M : MvPolynomial (Fin (m + m)) F) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.addCases MvPolynomial.X (fun _ => 0)) M

/-- Evaluating the substituted certificate polynomial is evaluation of the
original certificate at its graph point. -/
theorem zeroGridSubstitute_eval {m : ℕ} (M : MvPolynomial (Fin (m + m)) F)
    (Z : Fin m → MvPolynomial (Fin m) F) (a : Fin m → F) :
    MvPolynomial.eval a (zeroGridSubstitute M Z) =
      MvPolynomial.eval
        (zeroGridGraphPoint (fun x i => MvPolynomial.eval x (Z i)) a) M := by
  induction M using MvPolynomial.induction_on with
  | C x => simp [zeroGridSubstitute]
  | add M N hM hN =>
      rw [show zeroGridSubstitute (M + N) Z =
          zeroGridSubstitute M Z + zeroGridSubstitute N Z by
            simp [zeroGridSubstitute], MvPolynomial.eval_add, hM, hN,
        MvPolynomial.eval_add]
  | mul_X M i hM =>
      rw [show zeroGridSubstitute (M * MvPolynomial.X i) Z =
          zeroGridSubstitute M Z * Fin.addCases MvPolynomial.X Z i by
            simp [zeroGridSubstitute], MvPolynomial.eval_mul, hM,
        MvPolynomial.eval_mul, MvPolynomial.eval_X]
      have hcoord : MvPolynomial.eval a (Fin.addCases MvPolynomial.X Z i) =
          zeroGridGraphPoint (fun x j => MvPolynomial.eval x (Z j)) a i := by
        unfold zeroGridGraphPoint
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.addCases_left, Fin.addCases_left, MvPolynomial.eval_X]
        · intro j
          rw [Fin.addCases_right, Fin.addCases_right]
      rw [hcoord]

/-- Evaluating `M(X,0)` at `a` is evaluation of the certificate at `(a, 0)`. -/
theorem zeroGridOriginSubstitute_eval {m : ℕ} (M : MvPolynomial (Fin (m + m)) F)
    (a : Fin m → F) :
    MvPolynomial.eval a (zeroGridOriginSubstitute M) =
      MvPolynomial.eval (zeroGridOrigin a) M := by
  change MvPolynomial.eval a (zeroGridSubstitute M (fun _ => 0)) =
    MvPolynomial.eval (zeroGridOrigin a) M
  rw [zeroGridSubstitute_eval]
  have hzero :
      (fun x : Fin m → F => fun i : Fin m =>
        MvPolynomial.eval x (0 : MvPolynomial (Fin m) F)) =
        (fun _ : Fin m → F => fun _ : Fin m => 0) := by
    funext x i
    simp
  rw [hzero]
  exact congrArg (fun x => MvPolynomial.eval x M)
    (zeroGridGraphPoint_eq_origin
      (fun _ : Fin m → F => (0 : Fin m → F)) a rfl)

/-- Substitution of zero into the second coordinate block does not increase
total degree. -/
theorem zeroGridOriginSubstitute_totalDegree_le {m : ℕ}
    (M : MvPolynomial (Fin (m + m)) F) :
    (zeroGridOriginSubstitute M).totalDegree ≤ M.totalDegree := by
  let φ : Fin (m + m) → MvPolynomial (Fin m) F :=
    Fin.addCases MvPolynomial.X (fun _ => 0)
  have hcoordinates : ∀ i, (φ i).totalDegree ≤ 1 := by
    intro i
    refine Fin.addCases (m := m) (n := m) (motive := fun j =>
      (φ j).totalDegree ≤ 1) ?_ ?_ i
    · intro j
      simp only [φ, Fin.addCases_left, MvPolynomial.totalDegree_X]
      omega
    · intro j
      simp only [φ, Fin.addCases_right, MvPolynomial.totalDegree_zero]
      omega
  change (MvPolynomial.eval₂Hom MvPolynomial.C φ M).totalDegree ≤ _
  simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq] using
    PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      φ hcoordinates M

/-- The `i`-th coordinate of Corollary 2.10's vanishing map `Z_H`. -/
def zeroGridVanishingCoordinate {m : ℕ} (H : Finset F) (i : Fin m) :
    MvPolynomial (Fin m) F :=
  ∏ x ∈ H, (MvPolynomial.X i - MvPolynomial.C x)

/-- Corollary 2.10's tuple `Z_H` whose common zero set contains `H^m`. -/
def zeroGridVanishingMap {m : ℕ} (H : Finset F) :
    Fin m → MvPolynomial (Fin m) F :=
  zeroGridVanishingCoordinate H

/-- Evaluating the `i`-th coordinate of `Z_H` at `a` gives `∏_{x ∈ H} (a i - x)`. -/
theorem zeroGridVanishingCoordinate_eval {m : ℕ} (H : Finset F) (i : Fin m)
    (a : Fin m → F) :
    MvPolynomial.eval a (zeroGridVanishingCoordinate H i) =
      ∏ x ∈ H, (a i - x) := by
  simp [zeroGridVanishingCoordinate]

/-- A coordinate of `Z_H(a)` vanishes when the corresponding coordinate of
`a` belongs to `H`. -/
theorem zeroGridVanishingCoordinate_eval_eq_zero_of_mem {m : ℕ} (H : Finset F)
    (i : Fin m) (a : Fin m → F) (hai : a i ∈ H) :
    MvPolynomial.eval a (zeroGridVanishingCoordinate H i) = 0 := by
  rw [zeroGridVanishingCoordinate_eval]
  apply Finset.prod_eq_zero hai
  simp

/-- Each `Z_H` coordinate has degree at most the cardinality of `H`. -/
theorem zeroGridVanishingCoordinate_totalDegree_le {m : ℕ} (H : Finset F)
    (i : Fin m) : (zeroGridVanishingCoordinate H i).totalDegree ≤ H.card := by
  unfold zeroGridVanishingCoordinate
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ x ∈ H, (MvPolynomial.X i - MvPolynomial.C x).totalDegree ≤
        ∑ _x ∈ H, 1 := by
      refine Finset.sum_le_sum ?_
      intro x hx
      refine MvPolynomial.totalDegree_sub _ _ |>.trans ?_
      exact max_le (MvPolynomial.totalDegree_X i).le (by simp)
    _ = H.card := by simp

/-- The degree calculation in Corollary 2.10: substituting `Z_H` into the second block of
variables of a certificate multiplies its total degree by at most `|H|`. -/
theorem zeroGridSubstitute_vanishingMap_totalDegree_le {m : ℕ}
    (H : Finset F) (hH : 1 ≤ H.card) (M : MvPolynomial (Fin (m + m)) F) :
    (zeroGridSubstitute M (zeroGridVanishingMap H)).totalDegree ≤
      M.totalDegree * H.card := by
  let φ : Fin (m + m) → MvPolynomial (Fin m) F :=
    Fin.addCases MvPolynomial.X (zeroGridVanishingMap H)
  have hcoordinates : ∀ i, (φ i).totalDegree ≤ H.card := by
    intro i
    refine Fin.addCases (m := m) (n := m) (motive := fun j =>
      (φ j).totalDegree ≤ H.card) ?_ ?_ i
    · intro j
      simp only [φ, Fin.addCases_left]
      rw [MvPolynomial.totalDegree_X]
      exact hH
    · intro j
      simp only [φ, Fin.addCases_right]
      exact zeroGridVanishingCoordinate_totalDegree_le H j
  change (MvPolynomial.eval₂Hom MvPolynomial.C φ M).totalDegree ≤ _
  simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq] using
    PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      φ hcoordinates M

/-- The vanishing map evaluates to zero on the grid `H^m`. -/
theorem zeroGridVanishingMap_eval_eq_zero_of_forall_mem {m : ℕ} (H : Finset F)
    (a : Fin m → F) (ha : ∀ i, a i ∈ H) :
    (fun i => MvPolynomial.eval a (zeroGridVanishingMap H i)) = 0 := by
  funext i
  exact zeroGridVanishingCoordinate_eval_eq_zero_of_mem H i a (ha i)

/-- The second restricted polynomial in Appendix D:
`M(X,Z_H(X)) - P(X)`. -/
def zeroGridGraphDifference {m : ℕ} (H : Finset F)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin m) F :=
  zeroGridSubstitute M (zeroGridVanishingMap H) - P

/-- Evaluation of the graph difference is the scalar discrepancy between the
certificate and the target polynomial at `(a,Z_H(a))`. -/
theorem zeroGridGraphDifference_eval {m : ℕ} (H : Finset F)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F)
    (a : Fin m → F) :
    MvPolynomial.eval a (zeroGridGraphDifference H M P) =
      MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a) M -
        MvPolynomial.eval a P := by
  rw [zeroGridGraphDifference, MvPolynomial.eval_sub, zeroGridSubstitute_eval]

/-- The degree bound for `M(X,Z_H(X)) - P(X)` used in Appendix D: if `M` and `P` have total
degree `≤ d` and `H` is nonempty, the difference has total degree `≤ d·|H|`. -/
theorem zeroGridGraphDifference_totalDegree_le {m d : ℕ} (H : Finset F)
    (hH : 1 ≤ H.card) (M : MvPolynomial (Fin (m + m)) F)
    (P : MvPolynomial (Fin m) F) (hM : M.totalDegree ≤ d)
    (hP : P.totalDegree ≤ d) :
    (zeroGridGraphDifference H M P).totalDegree ≤ d * H.card := by
  unfold zeroGridGraphDifference
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (zeroGridSubstitute_vanishingMap_totalDegree_le H hH M).trans
      (Nat.mul_le_mul_right _ hM)
  · exact hP.trans (Nat.le_mul_of_pos_right d hH)

/-- The contrapositive Schwartz--Zippel step used twice in Appendix D: a
degree-`d` polynomial that is nonzero on fewer than a `1 - d / |F|` fraction
of the field cube is the zero polynomial. -/
theorem mvPolynomial_eq_zero_of_eventProb_ne_zero_lt_one_sub_degree_div_card
    {m d : ℕ} [Fintype F] [DecidableEq F]
    (p : MvPolynomial (Fin m) F) (hdeg : p.totalDegree ≤ d)
    (hprob : Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x p ≠ 0) <
      1 - (d : ℝ) / (Fintype.card F : ℝ)) :
    p = 0 := by
  by_contra hp
  have hsz := PCP.mvPolynomial_zero_eventProb_le_degree_div_card p hp hdeg
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun x : Fin m → F => MvPolynomial.eval x p = 0)
  change Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x p ≠ 0) =
    1 - Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x p = 0) at hcomp
  linarith

/-- The honest point table of a polynomial `M`: at each point `x`, the degree-`r` Hadamard
encoding (Definition 3.5) of the coordinates of `M(x)` in the `ZMod 2`-basis `basis`. -/
def zeroGridHonestTable {m t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (M : MvPolynomial (Fin m) F) :
    (Fin m → F) → DegreeHadamardQuery t r → ZMod 2 :=
  fun x Q => degreeHadamardEncode (basis.repr (MvPolynomial.eval x M)) Q

/-- The honest Algorithm-6 line table of a certificate polynomial.  This is
the paper's `Had(Ψ*(M_lines))` oracle for Algorithm 7. -/
def zeroGridHonestLineTable {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (M : MvPolynomial (Fin m) F) (hm1 : 2 ≤ m1)
    (d : ℕ) (hMdegree : M.totalDegree ≤ d) (hd : d < m1 ^ c) :
    ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2 :=
  fun ab w Q =>
    degreeHadamardEncode (basis.repr (MvPolynomial.eval w
      (setMultilinearEncode m1 c hm1 (affineLineRestriction M ab.1 ab.2)
        (lt_of_le_of_lt
          ((affineLineRestriction_natDegree_le_totalDegree M ab.1 ab.2).trans hMdegree)
          hd)))) Q

/-- Algorithm 7's rejection event on one sample `(a, L, s)`: NewLC rejects at `(a, 0)` or returns
a nonzero value there, or NewLC rejects at `(a, Z(a))` or returns a value different from the
received table `f` at `a`. -/
def zeroGridReject {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) : Prop :=
  weightedNewLCReject (c := c) basis zeta hr pi piLines
      (zeroGridOrigin a) L s ∨
    weightedNewLCValue (c := c) zeta hr piLines (zeroGridOrigin a) L s ≠ 0 ∨
    weightedNewLCReject (c := c) basis zeta hr pi piLines
      (zeroGridGraphPoint Z a) L s ∨
    weightedNewLCValue (c := c) zeta hr piLines (zeroGridGraphPoint Z a) L s ≠
      f a (homogeneousHadamardDegreeQuery hr L)

/-- The uniform sample space of Algorithm 7: a base point, a homogeneous Hadamard query, and one
NewLC sample shared by the two NewLC calls. -/
abbrev zeroGridSample (m m1 c t r : ℕ) : Type _ :=
  (Fin m → F) ×
    (HomogeneousHadamardQuery t ×
      WeightedNewLCTestSample (F := F) (m + m) m1 c t r)

/-- Observation 3.8 on Algorithm 7's sample space: for two functions `u, v : F^m → F`, the
Hadamard encodings of `u a` and `v a` differ at a random homogeneous query with probability
exactly half of `Pr_a[u a ≠ v a]`. The NewLC sample does not enter the event and is averaged
out. -/
theorem zeroGrid_homogeneousHadamardMismatch_eventProb_eq_half_scalar
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (u v : (Fin m → F) → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      degreeHadamardEncode (basis.repr (u x.1))
        (homogeneousHadamardDegreeQuery hr x.2.1) ≠
      degreeHadamardEncode (basis.repr (v x.1))
        (homogeneousHadamardDegreeQuery hr x.2.1)) =
      (1 / 2 : ℝ) * Probability.eventProb (fun a : Fin m → F => u a ≠ v a) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let A := Fin m → F
  let S := WeightedNewLCTestSample (F := F) (m + m) m1 c t r
  let _ : Nonempty S := ⟨⟨0, 0, 0, alpha0, 1, default⟩⟩
  let e : zeroGridSample (F := F) m m1 c t r ≃
      (A × HomogeneousHadamardQuery t) × S :=
    (Equiv.prodAssoc A (HomogeneousHadamardQuery t) S).symm
  let pu : A → Fin t → ZMod 2 := fun a => basis.repr (u a)
  let pv : A → Fin t → ZMod 2 := fun a => basis.repr (v a)
  let E : A × HomogeneousHadamardQuery t → Prop := fun p =>
    homogeneousHadamardEncode (pu p.1) p.2 ≠ homogeneousHadamardEncode (pv p.1) p.2
  have hevent : (fun x : zeroGridSample (F := F) m m1 c t r =>
      degreeHadamardEncode (basis.repr (u x.1))
        (homogeneousHadamardDegreeQuery hr x.2.1) ≠
      degreeHadamardEncode (basis.repr (v x.1))
        (homogeneousHadamardDegreeQuery hr x.2.1)) =
      fun x => E (e x).1 := by
    funext x
    simp [E, e, pu, pv, degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  calc
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
        degreeHadamardEncode (basis.repr (u x.1))
          (homogeneousHadamardDegreeQuery hr x.2.1) ≠
        degreeHadamardEncode (basis.repr (v x.1))
          (homogeneousHadamardDegreeQuery hr x.2.1)) =
        Probability.eventProb (fun x => E (e x).1) := by rw [hevent]
    _ = Probability.eventProb (fun y : (A × HomogeneousHadamardQuery t) × S => E y.1) :=
      PCP.DFKRS.DHK.eventProb_comp_equiv e (fun y => E y.1)
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E
    _ = (1 / 2 : ℝ) * Probability.eventProb (fun a : A => pu a ≠ pv a) :=
      homogeneousHadamardEncodeFunction_eventProb pu pv
    _ = (1 / 2 : ℝ) * Probability.eventProb (fun a : Fin m → F => u a ≠ v a) := by
      congr 1
      apply congrArg Probability.eventProb
      funext a
      simp [pu, pv]

/-- Algorithm 7's first failure event, at the origin certificate point. -/
def zeroGridOriginFailure {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  weightedNewLCReject (c := c) basis zeta hr pi piLines
      (zeroGridOrigin x.1) x.2.1 x.2.2 ∨
    weightedNewLCValue (c := c) zeta hr piLines (zeroGridOrigin x.1) x.2.1 x.2.2 ≠ 0

/-- Algorithm 7's second failure event, at the `Z(a)` certificate point. -/
def zeroGridGraphFailure {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  weightedNewLCReject (c := c) basis zeta hr pi piLines
      (zeroGridGraphPoint Z x.1) x.2.1 x.2.2 ∨
    weightedNewLCValue (c := c) zeta hr piLines
      (zeroGridGraphPoint Z x.1) x.2.1 x.2.2 ≠
        f x.1 (homogeneousHadamardDegreeQuery hr x.2.1)

/-- Algorithm 7's rejection event `zeroGridReject` as an event on `zeroGridSample`. -/
def zeroGridRejectEvent {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  zeroGridReject Z basis zeta hr f pi piLines x.1 x.2.1 x.2.2

/-- Algorithm 7 rejects exactly when the origin failure event or the graph-point failure event
occurs. -/
theorem zeroGridRejectEvent_iff {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (x : zeroGridSample (F := F) m m1 c t r) :
    zeroGridRejectEvent Z basis zeta hr f pi piLines x ↔
      zeroGridOriginFailure basis zeta hr pi piLines x ∨
        zeroGridGraphFailure Z basis zeta hr f pi piLines x := by
  simp only [zeroGridRejectEvent, zeroGridReject, zeroGridOriginFailure,
    zeroGridGraphFailure]
  tauto

/-- The origin failure event has probability at most Algorithm 7's rejection probability. -/
theorem zeroGridOriginFailure_eventProb_le_rejectEvent
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridOriginFailure basis zeta hr pi piLines) ≤
      Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  apply Probability.eventProb_mono
  intro x hx
  rw [zeroGridRejectEvent_iff]
  exact Or.inl hx

/-- The graph-point failure event is likewise bounded by the full Algorithm-7
rejection probability. -/
theorem zeroGridGraphFailure_eventProb_le_rejectEvent
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridGraphFailure Z basis zeta hr f pi piLines) ≤
      Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  apply Probability.eventProb_mono
  intro x hx
  rw [zeroGridRejectEvent_iff]
  exact Or.inr hx

/-- The local-correction error event of Theorem 5.1 at a certificate point, as an event on
Algorithm 7's sample space: NewLC rejects, or returns a value different from the Hadamard
encoding of `M` at that point. -/
def zeroGridNewLCFailureAgainst {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F) (point : Fin (m + m) → F)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  weightedNewLCReject (c := c) basis zeta hr pi piLines point x.2.1 x.2.2 ∨
    weightedNewLCValue (c := c) zeta hr piLines point x.2.1 x.2.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval point M))
        (homogeneousHadamardDegreeQuery hr x.2.1)

/-- The probability of the Theorem 5.1 error event on `zeroGridSample` is the average, over
the base point `a`, of its probability over the query and the NewLC sample. -/
theorem zeroGridNewLCFailureAgainst_eventProb_eq_avg
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F)
    (point : (Fin m → F) → Fin (m + m) → F) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (point x.1) x) =
      Probability.avg (fun a : Fin m → F => Probability.eventProb
        (fun p : HomogeneousHadamardQuery t ×
          WeightedNewLCTestSample (F := F) (m + m) m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (point a) (a, p))) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  exact Probability.eventProb_prod_eq_avg_right _

/-- The probability that NewLC rejects on `zeroGridSample` equals its rejection probability
averaged over the base point and the homogeneous query, the form in which it enters the
averaged Theorem 5.1 bound. -/
theorem zeroGridNewLCReject_eventProb_eq_avg
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (point : (Fin m → F) → Fin (m + m) → F) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr pi piLines
        (point x.1) x.2.1 x.2.2) =
      Probability.avg (fun a : Fin m → F =>
        Probability.avg (fun L : HomogeneousHadamardQuery t => Probability.eventProb
          (weightedNewLCReject (c := c) basis zeta hr pi piLines (point a) L))) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  change Probability.eventProb (fun x : (Fin m → F) ×
      (HomogeneousHadamardQuery t ×
        WeightedNewLCTestSample (F := F) (m + m) m1 c t r) =>
      weightedNewLCReject (c := c) basis zeta hr pi piLines
        (point x.1) x.2.1 x.2.2) = _
  rw [Probability.eventProb_prod_eq_avg_right]
  simp_rw [Probability.eventProb_prod_eq_avg_right]

/-- The identity `zeroGridNewLCReject_eventProb_eq_avg` for arbitrary `Fintype` instances on
the NewLC sample space and on `zeroGridSample`. The proof of Theorem 6.1 works with one fixed
instance on `zeroGridSample`. -/
theorem zeroGridNewLCReject_eventProb_eq_avg_of_fintype
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (iS : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r))
    (iFull : Fintype (zeroGridSample (F := F) m m1 c t r))
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (point : (Fin m → F) → Fin (m + m) → F) :
    @Probability.eventProb _ iFull (fun x : zeroGridSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr pi piLines
        (point x.1) x.2.1 x.2.2) =
      Probability.avg (fun a : Fin m → F =>
        Probability.avg (fun L : HomogeneousHadamardQuery t => @Probability.eventProb _ iS
          (weightedNewLCReject (c := c) basis zeta hr pi piLines (point a) L))) := by
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let A := Fin m → F
  let S := WeightedNewLCTestSample (F := F) (m + m) m1 c t r
  let _ : Nonempty S := ⟨⟨0, 0, 0, alpha0, 1, default⟩⟩
  let _ : Fintype S := iS
  let E : A → HomogeneousHadamardQuery t → S → Prop := fun a L s =>
    weightedNewLCReject (c := c) basis zeta hr pi piLines (point a) L s
  let E' : (A × HomogeneousHadamardQuery t) × S → Prop := fun p =>
    E p.1.1 p.1.2 p.2
  let e : zeroGridSample (F := F) m m1 c t r ≃
      (A × HomogeneousHadamardQuery t) × S :=
    (Equiv.prodAssoc A (HomogeneousHadamardQuery t) S).symm
  calc
    @Probability.eventProb _ iFull (fun x : zeroGridSample (F := F) m m1 c t r =>
        weightedNewLCReject (c := c) basis zeta hr pi piLines
          (point x.1) x.2.1 x.2.2) = Probability.eventProb E' := by
      rw [show (fun x : zeroGridSample (F := F) m m1 c t r =>
          weightedNewLCReject (c := c) basis zeta hr pi piLines
            (point x.1) x.2.1 x.2.2) = fun x => E' (e x) by rfl]
      exact PCP.DFKRS.DHK.eventProb_comp_equiv e E'
    _ = Probability.avg (fun p : A × HomogeneousHadamardQuery t =>
        Probability.eventProb (fun s : S => E p.1 p.2 s)) := by
      exact Probability.eventProb_prod_eq_avg_right E'
    _ = Probability.avg (fun a : A =>
        Probability.eventProb (fun p : HomogeneousHadamardQuery t × S => E a p.1 p.2)) := by
      symm
      exact avg_eventProb_pair_eq_avg_product_eventProb E
    _ = Probability.avg (fun a : A =>
        Probability.avg (fun L : HomogeneousHadamardQuery t =>
          Probability.eventProb (fun s : S => E a L s))) := by
      exact congrArg Probability.avg (funext fun a =>
        Probability.eventProb_prod_eq_avg_right (fun p => E a p.1 p.2))

/-- At the origin, the probability that NewLC rejects is at most Algorithm 7's rejection
probability. -/
theorem zeroGridOriginNewLCReject_eventProb_le_rejectEvent
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr pi piLines
        (zeroGridOrigin x.1) x.2.1 x.2.2) ≤
      Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  calc
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
        weightedNewLCReject (c := c) basis zeta hr pi piLines
          (zeroGridOrigin x.1) x.2.1 x.2.2) ≤
        Probability.eventProb (zeroGridOriginFailure basis zeta hr pi piLines) := by
      apply Probability.eventProb_mono
      intro x hx
      exact Or.inl hx
    _ ≤ Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) :=
      zeroGridOriginFailure_eventProb_le_rejectEvent Z basis zeta hr f pi piLines

/-- At the graph point, the probability that NewLC rejects is at most Algorithm 7's rejection
probability. -/
theorem zeroGridGraphNewLCReject_eventProb_le_rejectEvent
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr pi piLines
        (zeroGridGraphPoint Z x.1) x.2.1 x.2.2) ≤
      Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  calc
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
        weightedNewLCReject (c := c) basis zeta hr pi piLines
          (zeroGridGraphPoint Z x.1) x.2.1 x.2.2) ≤
        Probability.eventProb (zeroGridGraphFailure Z basis zeta hr f pi piLines) := by
      apply Probability.eventProb_mono
      intro x hx
      exact Or.inl hx
    _ ≤ Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) :=
      zeroGridGraphFailure_eventProb_le_rejectEvent Z basis zeta hr f pi piLines

/-- The origin rejection mass occurring in the averaged Theorem-5.1 bound is
at most Algorithm 7's full rejection probability. -/
theorem zeroGridOriginNewLCReject_avg_le_rejectEvent
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.avg (fun a : Fin m → F =>
      Probability.avg (fun L : HomogeneousHadamardQuery t => Probability.eventProb
        (weightedNewLCReject (c := c) basis zeta hr pi piLines
          (zeroGridOrigin a) L))) ≤
      Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  calc
    Probability.avg (fun a : Fin m → F =>
        Probability.avg (fun L : HomogeneousHadamardQuery t => Probability.eventProb
          (weightedNewLCReject (c := c) basis zeta hr pi piLines
            (zeroGridOrigin a) L))) =
        Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
          weightedNewLCReject (c := c) basis zeta hr pi piLines
            (zeroGridOrigin x.1) x.2.1 x.2.2) := by
      symm
      exact zeroGridNewLCReject_eventProb_eq_avg basis zeta hr pi piLines
        zeroGridOrigin
    _ ≤ Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) :=
      zeroGridOriginNewLCReject_eventProb_le_rejectEvent Z basis zeta hr f pi piLines

/-- The graph-point rejection mass occurring in the averaged Theorem-5.1
bound is at most Algorithm 7's full rejection probability. -/
theorem zeroGridGraphNewLCReject_avg_le_rejectEvent
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.avg (fun a : Fin m → F =>
      Probability.avg (fun L : HomogeneousHadamardQuery t => Probability.eventProb
        (weightedNewLCReject (c := c) basis zeta hr pi piLines
          (zeroGridGraphPoint Z a) L))) ≤
      Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  calc
    Probability.avg (fun a : Fin m → F =>
        Probability.avg (fun L : HomogeneousHadamardQuery t => Probability.eventProb
          (weightedNewLCReject (c := c) basis zeta hr pi piLines
            (zeroGridGraphPoint Z a) L))) =
        Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
          weightedNewLCReject (c := c) basis zeta hr pi piLines
            (zeroGridGraphPoint Z x.1) x.2.1 x.2.2) := by
      symm
      exact zeroGridNewLCReject_eventProb_eq_avg basis zeta hr pi piLines
        (zeroGridGraphPoint Z)
    _ ≤ Probability.eventProb (zeroGridRejectEvent Z basis zeta hr f pi piLines) :=
      zeroGridGraphNewLCReject_eventProb_le_rejectEvent Z basis zeta hr f pi piLines

/-- Theorem 5.1 averaged over Algorithm 7's base point: if the certificate table `pi` is
`δ`-close to the encoding of `M` on degree-one queries, the Theorem 5.1 error event at
`point a` has probability at most the average over `a` of the fixed-point failure bound. The
point map is a parameter, so the statement applies both to `(a,0)` and to `(a,Z_H(a))`. -/
theorem zeroGridNewLCFailureAgainst_eventProb_le_avg_theorem51
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (M : MvPolynomial (Fin (m + m)) F) (hM : M.totalDegree ≤ 4 * c * d)
    (delta : ℝ)
    (point : (Fin m → F) → Fin (m + m) → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
      pi p.1 (degreeHadamardQueryLift hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 M))
          (degreeHadamardQueryLift hr p.2)) ≤ delta →
    Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (point x.1) x) ≤
      Probability.avg (fun a : Fin m → F =>
        newLCFixedPointFailureBound (F := F) c (4 * c * d)
          (Probability.avg (fun L : HomogeneousHadamardQuery t =>
            Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr pi piLines
              (point a) L)))
          (2 * delta)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  intro hdelta
  change Probability.eventProb (fun x : (Fin m → F) ×
      (HomogeneousHadamardQuery t ×
        WeightedNewLCTestSample (F := F) (m + m) m1 c t r) =>
      zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (point x.1) x) ≤ _
  rw [Probability.eventProb_prod_eq_avg_right]
  refine Probability.avg_le_avg fun a => ?_
  simpa only [zeroGridNewLCFailureAgainst, newLCFixedPointFailureBound] using
    (newLC_theorem51_soundness hcEven hzeta hroom hfield basis hr pi piLines
      hc hcm hd M hM (point a) delta hdelta)

/-- The first encoded discrepancy of Appendix D: the Hadamard encoding of `M(a, 0)` is nonzero
at the sampled homogeneous query. -/
def zeroGridOriginEncodedNonzero {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (M : MvPolynomial (Fin (m + m)) F)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  degreeHadamardEncode (basis.repr (MvPolynomial.eval (zeroGridOrigin x.1) M))
    (homogeneousHadamardDegreeQuery hr x.2.1) ≠ 0

/-- The second encoded discrepancy of Appendix D: the Hadamard encodings of `M(a, Z(a))` and
`P(a)` differ at the sampled homogeneous query. -/
def zeroGridGraphEncodedMismatch {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  degreeHadamardEncode
      (basis.repr (MvPolynomial.eval (zeroGridGraphPoint Z x.1) M))
      (homogeneousHadamardDegreeQuery hr x.2.1) ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval x.1 P))
      (homogeneousHadamardDegreeQuery hr x.2.1)

/-- The received-word discrepancy used in the second union bound of Appendix D: the received
table `f` differs from the Hadamard encoding of `P` at `a` on the sampled homogeneous query. -/
def zeroGridReceivedMismatch {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F)
    (x : zeroGridSample (F := F) m m1 c t r) : Prop :=
  f x.1 (homogeneousHadamardDegreeQuery hr x.2.1) ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval x.1 P))
      (homogeneousHadamardDegreeQuery hr x.2.1)

/-- The received-word discrepancy on Algorithm 7's sample space has probability at most twice
the degree-one discrepancy of `f` from the encoding of `P`; the bound comes from restricting the
degree-one queries to the homogeneous ones. -/
theorem zeroGridReceivedMismatch_eventProb_le_two_mul_degreeOne
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridReceivedMismatch (m1 := m1) (c := c) basis hr f P) ≤
      2 * Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        f p.1 (degreeHadamardQueryLift hr p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
            (degreeHadamardQueryLift hr p.2)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let A := Fin m → F
  let S := WeightedNewLCTestSample (F := F) (m + m) m1 c t r
  let _ : Nonempty S := ⟨⟨0, 0, 0, alpha0, 1, default⟩⟩
  let e : zeroGridSample (F := F) m m1 c t r ≃
      (A × HomogeneousHadamardQuery t) × S :=
    (Equiv.prodAssoc A (HomogeneousHadamardQuery t) S).symm
  let E : A × HomogeneousHadamardQuery t → Prop := fun p =>
    f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
        (homogeneousHadamardDegreeQuery hr p.2)
  have hevent : zeroGridReceivedMismatch (m1 := m1) (c := c) basis hr f P =
      fun x => E (e x).1 := by
    funext x
    rfl
  calc
    Probability.eventProb (zeroGridReceivedMismatch (m1 := m1) (c := c) basis hr f P) =
        Probability.eventProb (fun x => E (e x).1) := by rw [hevent]
    _ = Probability.eventProb (fun y : (A × HomogeneousHadamardQuery t) × S => E y.1) :=
      PCP.DFKRS.DHK.eventProb_comp_equiv e (fun y => E y.1)
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E
    _ = Probability.avg (fun a : A => Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        f a (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (homogeneousHadamardDegreeQuery hr L))) :=
      Probability.eventProb_prod_eq_avg_right E
    _ ≤ Probability.avg (fun a : A => 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr Q) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (degreeHadamardQueryLift hr Q))) := by
      refine Probability.avg_le_avg fun a => ?_
      exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul hr
        (fun Q => f a Q ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval a P)) Q)
    _ = 2 * Probability.avg (fun a : A => Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr Q) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (degreeHadamardQueryLift hr Q))) := by
      rw [Probability.avg_mul_left]
    _ = 2 * Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        f p.1 (degreeHadamardQueryLift hr p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
            (degreeHadamardQueryLift hr p.2)) := by
      rw [Probability.eventProb_prod_eq_avg_right]

/-- The first encoded discrepancy has probability exactly half of `Pr_a[M(a,0) ≠ 0]`, by
Observation 3.8. -/
theorem zeroGridOriginEncodedNonzero_eventProb_eq_half_scalar
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (M : MvPolynomial (Fin (m + m)) F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridOriginEncodedNonzero (m1 := m1) (c := c) basis hr M) =
      (1 / 2 : ℝ) * Probability.eventProb (fun a : Fin m → F =>
        MvPolynomial.eval (zeroGridOrigin a) M ≠ 0) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  have hzero (L : HomogeneousHadamardQuery t) :
      degreeHadamardEncode (0 : Fin t → ZMod 2)
        (homogeneousHadamardDegreeQuery hr L) = 0 := by
    simp [degreeHadamardEncode_homogeneousHadamardDegreeQuery,
      homogeneousHadamardEncode]
  rw [show zeroGridOriginEncodedNonzero (m1 := m1) (c := c) basis hr M =
      fun x => degreeHadamardEncode
          (basis.repr (MvPolynomial.eval (zeroGridOrigin x.1) M))
          (homogeneousHadamardDegreeQuery hr x.2.1) ≠
        degreeHadamardEncode (0 : Fin t → ZMod 2)
          (homogeneousHadamardDegreeQuery hr x.2.1) by
    funext x
    simp only [zeroGridOriginEncodedNonzero]
    rw [hzero]]
  have hreprzero : (basis.repr (0 : F) : Fin t → ZMod 2) = 0 := by
    simp
  simpa only [hreprzero] using
    (zeroGrid_homogeneousHadamardMismatch_eventProb_eq_half_scalar hroom basis hr
      (fun a => MvPolynomial.eval (zeroGridOrigin a) M) (fun _ => 0))

/-- The second encoded discrepancy has probability exactly half of `Pr_a[M(a,Z(a)) ≠ P(a)]`, by
Observation 3.8. -/
theorem zeroGridGraphEncodedMismatch_eventProb_eq_half_scalar
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridGraphEncodedMismatch (m1 := m1) (c := c) Z basis hr M P) =
      (1 / 2 : ℝ) * Probability.eventProb (fun a : Fin m → F =>
        MvPolynomial.eval (zeroGridGraphPoint Z a) M ≠ MvPolynomial.eval a P) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  change Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
      degreeHadamardEncode
          (basis.repr (MvPolynomial.eval (zeroGridGraphPoint Z x.1) M))
          (homogeneousHadamardDegreeQuery hr x.2.1) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval x.1 P))
          (homogeneousHadamardDegreeQuery hr x.2.1)) = _
  exact zeroGrid_homogeneousHadamardMismatch_eventProb_eq_half_scalar hroom basis hr
    (fun a => MvPolynomial.eval (zeroGridGraphPoint Z a) M)
    (fun a => MvPolynomial.eval a P)

/-- Pointwise cover for the first union bound of Appendix D: if the encoding of `M(a,0)` is
nonzero at the query, then the origin failure event or the Theorem 5.1 error event at `(a, 0)`
occurs. -/
theorem zeroGridOriginEncodedNonzero_cover
    {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F)
    (x : zeroGridSample (F := F) m m1 c t r) :
    zeroGridOriginEncodedNonzero basis hr M x →
      zeroGridOriginFailure basis zeta hr pi piLines x ∨
        zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (zeroGridOrigin x.1) x := by
  intro h
  by_cases hfailure : zeroGridOriginFailure basis zeta hr pi piLines x
  · exact Or.inl hfailure
  right
  unfold zeroGridNewLCFailureAgainst
  right
  have hvalue : weightedNewLCValue (c := c) zeta hr piLines
      (zeroGridOrigin x.1) x.2.1 x.2.2 = 0 := by
    apply not_ne_iff.mp
    intro hne
    apply hfailure
    exact Or.inr hne
  intro heq
  apply h
  rw [← heq, hvalue]

/-- The first union bound of Appendix D: the first encoded discrepancy has probability at most
that of the origin failure event plus that of the Theorem 5.1 error event at `(a, 0)`. -/
theorem zeroGridOriginEncodedNonzero_eventProb_le
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridOriginEncodedNonzero (m1 := m1) (c := c) basis hr M) ≤
      Probability.eventProb (zeroGridOriginFailure basis zeta hr pi piLines) +
        Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
            (zeroGridOrigin x.1) x) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  let A : zeroGridSample (F := F) m m1 c t r → Prop :=
    zeroGridOriginFailure basis zeta hr pi piLines
  let B : zeroGridSample (F := F) m m1 c t r → Prop := fun x =>
    zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (zeroGridOrigin x.1) x
  calc
    Probability.eventProb (zeroGridOriginEncodedNonzero basis hr M) ≤
        Probability.eventProb (fun x => A x ∨ B x) := by
          apply Probability.eventProb_mono
          intro x hx
          exact zeroGridOriginEncodedNonzero_cover basis zeta hr pi piLines M x hx
    _ ≤ Probability.eventProb A + Probability.eventProb B := PCP.DFKRS.DHK.eventProb_or_le A B
    _ = _ := by rfl

/-- The first union bound of Appendix D for an arbitrary `Fintype` instance on
`zeroGridSample`, the form used in the proof of Theorem 6.1. -/
theorem zeroGridOriginEncodedNonzero_eventProb_le_of_fintype
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (iFull : Fintype (zeroGridSample (F := F) m m1 c t r))
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F) :
    @Probability.eventProb _ iFull (zeroGridOriginEncodedNonzero (m1 := m1) (c := c)
      basis hr M) ≤
      @Probability.eventProb _ iFull (zeroGridOriginFailure basis zeta hr pi piLines) +
        @Probability.eventProb _ iFull (fun x : zeroGridSample (F := F) m m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
            (zeroGridOrigin x.1) x) := by
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := iFull
  let A : zeroGridSample (F := F) m m1 c t r → Prop :=
    zeroGridOriginFailure basis zeta hr pi piLines
  let B : zeroGridSample (F := F) m m1 c t r → Prop := fun x =>
    zeroGridNewLCFailureAgainst basis zeta hr pi piLines M (zeroGridOrigin x.1) x
  calc
    Probability.eventProb (zeroGridOriginEncodedNonzero basis hr M) ≤
        Probability.eventProb (fun x => A x ∨ B x) := by
          apply Probability.eventProb_mono
          intro x hx
          exact zeroGridOriginEncodedNonzero_cover basis zeta hr pi piLines M x hx
    _ ≤ Probability.eventProb A + Probability.eventProb B := PCP.DFKRS.DHK.eventProb_or_le A B
    _ = _ := by rfl

/-- Pointwise cover for the second union bound of Appendix D: if the encodings of `M(a,Z(a))`
and `P(a)` differ at the query, then the graph-point failure event, the Theorem 5.1 error event
at `(a, Z(a))`, or the received-word discrepancy occurs. -/
theorem zeroGridGraphEncodedMismatch_cover
    {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F)
    (x : zeroGridSample (F := F) m m1 c t r) :
    zeroGridGraphEncodedMismatch Z basis hr M P x →
      zeroGridGraphFailure Z basis zeta hr f pi piLines x ∨
        zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
          (zeroGridGraphPoint Z x.1) x ∨
          zeroGridReceivedMismatch basis hr f P x := by
  intro h
  by_cases hgraph : zeroGridGraphFailure Z basis zeta hr f pi piLines x
  · exact Or.inl hgraph
  by_cases hlocal : zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
      (zeroGridGraphPoint Z x.1) x
  · exact Or.inr (Or.inl hlocal)
  right
  right
  intro hreceived
  apply h
  have hvalueGraph : weightedNewLCValue (c := c) zeta hr piLines
      (zeroGridGraphPoint Z x.1) x.2.1 x.2.2 =
        f x.1 (homogeneousHadamardDegreeQuery hr x.2.1) := by
    apply not_ne_iff.mp
    intro hne
    apply hgraph
    exact Or.inr hne
  have hvalueM : weightedNewLCValue (c := c) zeta hr piLines
      (zeroGridGraphPoint Z x.1) x.2.1 x.2.2 =
        degreeHadamardEncode
          (basis.repr (MvPolynomial.eval (zeroGridGraphPoint Z x.1) M))
          (homogeneousHadamardDegreeQuery hr x.2.1) := by
    apply not_ne_iff.mp
    intro hne
    apply hlocal
    exact Or.inr hne
  exact hvalueM.symm.trans (hvalueGraph.trans hreceived)

/-- The second union bound of Appendix D: the second encoded discrepancy has probability at
most the sum of the probabilities of the three events of `zeroGridGraphEncodedMismatch_cover`. -/
theorem zeroGridGraphEncodedMismatch_eventProb_le
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F) :
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t r
    letI : Fintype (zeroGridSample (F := F) m m1 c t r) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridGraphEncodedMismatch (m1 := m1) (c := c) Z basis hr M P) ≤
      Probability.eventProb (zeroGridGraphFailure Z basis zeta hr f pi piLines) +
        Probability.eventProb (fun x : zeroGridSample (F := F) m m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
            (zeroGridGraphPoint Z x.1) x) +
          Probability.eventProb (zeroGridReceivedMismatch (m1 := m1) (c := c) basis hr f P) := by
  let _ : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t r
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := by
    dsimp [zeroGridSample]
    infer_instance
  apply Probability.eventProb_union3_le
  intro x hx
  exact zeroGridGraphEncodedMismatch_cover Z basis zeta hr f pi piLines M P x hx

/-- The second union bound of Appendix D for an arbitrary `Fintype` instance on
`zeroGridSample`, the form used in the proof of Theorem 6.1. -/
theorem zeroGridGraphEncodedMismatch_eventProb_le_of_fintype
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (iFull : Fintype (zeroGridSample (F := F) m m1 c t r))
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (M : MvPolynomial (Fin (m + m)) F) (P : MvPolynomial (Fin m) F) :
    @Probability.eventProb _ iFull (zeroGridGraphEncodedMismatch (m1 := m1) (c := c)
      Z basis hr M P) ≤
      @Probability.eventProb _ iFull (zeroGridGraphFailure Z basis zeta hr f pi piLines) +
        @Probability.eventProb _ iFull (fun x : zeroGridSample (F := F) m m1 c t r =>
          zeroGridNewLCFailureAgainst basis zeta hr pi piLines M
            (zeroGridGraphPoint Z x.1) x) +
          @Probability.eventProb _ iFull (zeroGridReceivedMismatch (m1 := m1) (c := c)
            basis hr f P) := by
  let _ : Fintype (zeroGridSample (F := F) m m1 c t r) := iFull
  apply Probability.eventProb_union3_le
  intro x hx
  exact zeroGridGraphEncodedMismatch_cover Z basis zeta hr f pi piLines M P x hx

/-- Algorithm 7 has perfect completeness on every shared sample once its
certificate polynomial vanishes at `(a,0)` and evaluates to the target
polynomial at `(a,Z(a))`. -/
theorem zeroGridReject_honest_not
    {m m1 c t r : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (Z : (Fin m → F) → Fin m → F)
    (P : MvPolynomial (Fin m) F)
    (M : MvPolynomial (Fin (m + m)) F)
    (hMdegree : M.totalDegree < m1 ^ c)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (hzero : MvPolynomial.eval (zeroGridOrigin a) M = 0)
    (hgraph : MvPolynomial.eval (zeroGridGraphPoint Z a) M =
      MvPolynomial.eval a P)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :
    ¬ zeroGridReject Z basis zeta hr
      (zeroGridHonestTable basis P)
      (zeroGridHonestTable basis M)
      (zeroGridHonestLineTable basis M hm1 M.totalDegree le_rfl hMdegree) a L s := by
  have horigin := weightedNewLC_honest_not_and_value
    basis hr hc hzeta hm1 M le_rfl hMdegree (zeroGridOrigin a) L s
  have hgraphPoint := weightedNewLC_honest_not_and_value
    basis hr hc hzeta hm1 M le_rfl hMdegree (zeroGridGraphPoint Z a) L s
  unfold zeroGridReject
  dsimp only [zeroGridHonestTable, zeroGridHonestLineTable]
  rintro (hreject | hvalue | hreject | hvalue)
  · exact horigin.1 hreject
  · apply hvalue
    unfold zeroGridHonestLineTable
    rw [horigin.2, degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery]
    simp [homogeneousHadamardEncode, hzero]
  · exact hgraphPoint.1 hreject
  · apply hvalue
    unfold zeroGridHonestLineTable
    rw [hgraphPoint.2, hgraph]

/-- The certificate implication used in Theorem 6.1: if `M(X,0)` vanishes
and `M(X,Z(X))` equals `P(X)`, then `P` vanishes at every zero of `Z`. -/
theorem zeroGrid_certificate_vanishes_at
    {m : ℕ} (Z : (Fin m → F) → Fin m → F)
    (P : MvPolynomial (Fin m) F) (M : MvPolynomial (Fin (m + m)) F)
    (hzero : ∀ a : Fin m → F, MvPolynomial.eval (zeroGridOrigin a) M = 0)
    (hgraph : ∀ a : Fin m → F,
      MvPolynomial.eval (zeroGridGraphPoint Z a) M = MvPolynomial.eval a P)
    (a : Fin m → F) (hZa : Z a = 0) :
    MvPolynomial.eval a P = 0 := by
  calc
    MvPolynomial.eval a P = MvPolynomial.eval (zeroGridGraphPoint Z a) M :=
      (hgraph a).symm
    _ = MvPolynomial.eval (zeroGridOrigin a) M := by
      rw [zeroGridGraphPoint_eq_origin Z a hZa]
    _ = 0 := hzero a

/-- Corollary 2.10's final implication: the two global certificate
identities force `P` to vanish on the full grid `H^m`. -/
theorem zeroGrid_certificate_vanishes_on_grid {m : ℕ} (H : Finset F)
    (P : MvPolynomial (Fin m) F) (M : MvPolynomial (Fin (m + m)) F)
    (hzero : ∀ a : Fin m → F, MvPolynomial.eval (zeroGridOrigin a) M = 0)
    (hgraph : ∀ a : Fin m → F,
      MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a) M =
            MvPolynomial.eval a P)
    (a : Fin m → F) (ha : ∀ i, a i ∈ H) :
    MvPolynomial.eval a P = 0 := by
  apply zeroGrid_certificate_vanishes_at
    (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) P M hzero hgraph a
  exact zeroGridVanishingMap_eval_eq_zero_of_forall_mem H a ha

end

end
end PCP.ABSSW
