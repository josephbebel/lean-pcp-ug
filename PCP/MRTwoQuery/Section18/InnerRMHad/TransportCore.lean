import PCP.MRTwoQuery.Section18.InnerRMHad.Basic

/-!
# RM ◇ Had inner domain: transport consistency

The outside transfer `innerMsgToOuterTargetDecodedWithDegree` (a decoded Reed-Muller ◇ Hadamard
message sent to the Reed-Muller codeword of its extracted polynomial), decoded reading
consistency, the §18 inner codewords, and the decoded path functional, for the RM ◇ Had inner
domain of §15 and §18 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error".  The
transport and satisfaction lemmas built on these are in
`PCP.MRTwoQuery.Section18.InnerRMHad.Transport`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK RMHadEncoder ReadingSoundnessConcrete EncodeMapsM2

namespace ConcreteInnerRMHad

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ w : ℕ}

/-- §15 `innerMsgToOuterTarget`: an inner RM-Had decoded message maps to its underlying
outer RM codeword. -/
noncomputable def innerMsgToOuterTargetDecodedWithDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    (rmCodeDomWithDegree (F := F) degree w).Decoded :=
  rmCodeDecodedWithDegree degree w (extractRMHadPolynomialWithDegree vecOf fin)
    (extractRMHadPolynomialWithDegree_deg vecOf fin)

theorem innerMsgToOuterTargetDecodedWithDegree_apply (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (x : Fin w → F) :
    (innerMsgToOuterTargetDecodedWithDegree degree w vecOf fin).1 x =
      MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf fin) := by
  rfl

/-- Decoded-message form of §18 `reading_consistency`: an arbitrary decoded RM-Had inner
message agrees with an arbitrary decoded outer RM message at the RM point `p` exactly when
their extracted RM polynomials agree at `p`; the RM-Had symbols then agree at every
Hadamard coordinate `y`. -/
theorem decoded_reading_consistency_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (fout : (rmCodeDomWithDegree (F := F) degree w).Decoded)
    (p : Fin w → F) (y : Fin τ → L)
    (hRM :
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf fin) =
        MvPolynomial.eval p (extractRMPolynomialWithDegree fout)) :
    fin.1 (p, y) = (messageTransportDecodedWithDegree degree w vecOf fout).1 (p, y) := by
  rw [extractRMHadPolynomialWithDegree_eq vecOf fin]
  change hadEncode (vecOf (MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf fin))) y =
    hadEncode (vecOf (MvPolynomial.eval p (extractRMPolynomialWithDegree fout))) y
  rw [hRM]

/-- If a decoded RM message is the RM encoding of `P`, then the polynomial extracted from its
decoded-message witness has the same evaluation table as `P`. -/
theorem extractRMPolynomial_eval_eq_of_rmCodeDecoded_eq (degree w : ℕ)
    (fout : (rmCodeDomWithDegree (F := F) degree w).Decoded)
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree)
    (hfout : fout = rmCodeDecodedWithDegree degree w P hPdeg) (x : Fin w → F) :
    MvPolynomial.eval x (extractRMPolynomialWithDegree fout) = MvPolynomial.eval x P := by
  have hvalue : fout.1 x = (rmCodeDecodedWithDegree degree w P hPdeg).1 x := by
    rw [hfout]
  rw [extractRMPolynomialWithDegree_eq fout] at hvalue
  exact hvalue

/-- Message transport of honest RM messages: applying §15 `messageTransport` to the RM
encoding of `P` gives the degree-restricted RM ◇ Had encoding of `P`. -/
theorem messageTransportDecodedWithDegree_rmCodeDecoded (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) :
    messageTransportDecodedWithDegree degree w vecOf (rmCodeDecodedWithDegree degree w P hPdeg) =
      codeTransportDecodedWithDegree degree w vecOf P hPdeg := by
  apply Subtype.ext
  funext xy
  rw [messageTransportDecodedWithDegree_apply, codeTransportDecodedWithDegree_apply]
  change hadEncode
      (vecOf (MvPolynomial.eval xy.1
        (extractRMPolynomialWithDegree (rmCodeDecodedWithDegree degree w P hPdeg)))) xy.2 =
    hadEncode (vecOf (MvPolynomial.eval xy.1 P)) xy.2
  rw [extractRMPolynomial_eval_eq_of_rmCodeDecoded_eq degree w
    (rmCodeDecodedWithDegree degree w P hPdeg) P hPdeg rfl xy.1]

/-- If a decoded RM-Had message is the RM-Had encoding of `P`, then the polynomial extracted
from the decoded-message witness has the same RM evaluation table as `P`.  The proof uses the
Hadamard basis-coordinate readout and the injectivity of the `F → L^τ` coordinate map. -/
theorem extractRMHadPolynomial_eval_eq_of_codeTransportDecoded_eq (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree)
    (hfin : fin = codeTransportDecodedWithDegree degree w vecOf P hPdeg)
    (x : Fin w → F) :
    MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf fin) =
      MvPolynomial.eval x P := by
  apply hvec
  funext i
  have hvalue :
      fin.1 (x, Codes.Hadamard.basisVector (K := L) i) =
        (codeTransportDecodedWithDegree degree w vecOf P hPdeg).1
          (x, Codes.Hadamard.basisVector (K := L) i) := by
    rw [hfin]
  rw [extractRMHadPolynomialWithDegree_eq vecOf fin] at hvalue
  change
      hadEncode (vecOf (MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf fin)))
          (Codes.Hadamard.basisVector (K := L) i) =
        hadEncode (vecOf (MvPolynomial.eval x P)) (Codes.Hadamard.basisVector (K := L) i) at hvalue
  simpa [ProjCoreConcrete.hadEncode_basis_eq] using hvalue

/-- Outside transfer of honest RM ◇ Had messages: applying §15 `innerMsgToOuterTarget` to the
RM ◇ Had encoding of `P` recovers the degree-restricted RM codeword of `P` (for injective
`vecOf`). -/
theorem innerMsgToOuterTargetDecodedWithDegree_codeTransportDecoded (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) :
    innerMsgToOuterTargetDecodedWithDegree degree w vecOf
        (codeTransportDecodedWithDegree degree w vecOf P hPdeg) =
      rmCodeDecodedWithDegree degree w P hPdeg := by
  apply Subtype.ext
  funext x
  exact
    extractRMHadPolynomial_eval_eq_of_codeTransportDecoded_eq degree w vecOf hvec
      (codeTransportDecodedWithDegree degree w vecOf P hPdeg) P hPdeg rfl x

/-- The §18 left inner codeword attached to the projected RM polynomial
`proj_{G_out}(a_out, C_A(a_out), ξ_out)`: the RM ◇ Had encoded message of `P` over
`F^w × L^τ`.  The outer data determine the polynomial `P`. -/
def innerLeftCodewordWithDegree (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Encoded :=
  codeTransportEncodedWithDegree degree w vecOf P hPdeg

/-- The §18 right inner codeword attached to the right-vertex RM polynomial `C_B(b_out)`.
On a satisfied outer edge this polynomial equals the projected left polynomial, giving
`innerCodeword_consistency`. -/
def innerRightCodewordWithDegree (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (Q : MvPolynomial (Fin w) F) (hQdeg : Q.totalDegree ≤ degree) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Encoded :=
  codeTransportEncodedWithDegree degree w vecOf Q hQdeg

theorem innerLeftCodewordWithDegree_apply (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (FunctionDomain.encodedToDecoded (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
        (innerLeftCodewordWithDegree degree w vecOf P hPdeg)).1 xy =
      hadEncode (vecOf (MvPolynomial.eval xy.1 P)) xy.2 := by
  rfl

theorem innerRightCodewordWithDegree_apply (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (Q : MvPolynomial (Fin w) F)
    (hQdeg : Q.totalDegree ≤ degree)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (FunctionDomain.encodedToDecoded (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
        (innerRightCodewordWithDegree degree w vecOf Q hQdeg)).1 xy =
      hadEncode (vecOf (MvPolynomial.eval xy.1 Q)) xy.2 := by
  rfl

/-- **Two-degree §18 left inner codeword** at the encoding degree `d`.  The honest §18
completeness codeword `C_{A_in}(a_out, ξ_out)` attached to the projected RM polynomial
`proj_{G_out}(...) ∈ 𝒟_{1,enc}` (degree `≤ d`, as in the proof of Lemma 18.1), placed in the
two-degree inner domain's encoded set `{deg ≤ d}`. -/
def innerLeftCodewordWithDegree2 (d d' w : ℕ) (hdd' : d ≤ d') (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ d) :
    (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded :=
  codeTransportEncodedWithDegree2 d d' w hdd' vecOf P hPdeg

/-- **Two-degree §18 right inner codeword** at the encoding degree `d`. -/
def innerRightCodewordWithDegree2 (d d' w : ℕ) (hdd' : d ≤ d') (vecOf : F → (Fin τ → L))
    (Q : MvPolynomial (Fin w) F) (hQdeg : Q.totalDegree ≤ d) :
    (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded :=
  codeTransportEncodedWithDegree2 d d' w hdd' vecOf Q hQdeg

theorem innerLeftCodewordWithDegree2_apply (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ d)
    (xy : (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Point) :
    (FunctionDomain.encodedToDecoded
        (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf)
        (innerLeftCodewordWithDegree2 d d' w hdd' vecOf P hPdeg)).1 xy =
      hadEncode (vecOf (MvPolynomial.eval xy.1 P)) xy.2 := by
  rfl

theorem innerRightCodewordWithDegree2_apply (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) (Q : MvPolynomial (Fin w) F)
    (hQdeg : Q.totalDegree ≤ d)
    (xy : (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Point) :
    (FunctionDomain.encodedToDecoded
        (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf)
        (innerRightCodewordWithDegree2 d d' w hdd' vecOf Q hQdeg)).1 xy =
      hadEncode (vecOf (MvPolynomial.eval xy.1 Q)) xy.2 := by
  rfl

/-- Two-degree form of §18 `innerCodeword_consistency`. -/
theorem innerCodeword_consistency_withDegree2 (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) (P Q : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d) (hPQ : P = Q) :
    innerLeftCodewordWithDegree2 d d' w hdd' vecOf P hPdeg =
      innerRightCodewordWithDegree2 d d' w hdd' vecOf Q hQdeg := by
  subst Q
  apply Subtype.ext
  funext xy
  rfl

/-- Polynomial-level form of §18 `innerCodeword_consistency`: once outer edge
satisfaction identifies the projected left RM polynomial with the right-vertex RM polynomial,
their RM-Had inner codewords are the same encoded message. -/
theorem innerCodeword_consistency_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (P Q : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) (hQdeg : Q.totalDegree ≤ degree) (hPQ : P = Q) :
    innerLeftCodewordWithDegree degree w vecOf P hPdeg =
      innerRightCodewordWithDegree degree w vecOf Q hQdeg := by
  subst Q
  apply Subtype.ext
  funext xy
  rfl

/-- Degree-restricted form of §18 `reading_consistency`: if the inner left polynomial and
the transported outer polynomial agree at the outer read point, then their RM-Had symbols
agree at the composed point `(p, y)`. -/
theorem reading_consistency_withDegree (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (P Q : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree)
    (hQdeg : Q.totalDegree ≤ degree) (p : Fin w → F) (y : Fin τ → L)
    (hRM : MvPolynomial.eval p Q = MvPolynomial.eval p P) :
    (FunctionDomain.encodedToDecoded (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
        (innerLeftCodewordWithDegree degree w vecOf Q hQdeg)).1 (p, y) =
      (codeTransportDecodedWithDegree degree w vecOf P hPdeg).1 (p, y) := by
  change hadEncode (vecOf (MvPolynomial.eval p Q)) y =
    hadEncode (vecOf (MvPolynomial.eval p P)) y
  rw [hRM]

/-- The honest Hadamard node assignment used in §18 satisfaction consistency: a tree node is
assigned the RM value at its associated point, then Hadamard-queried at `y`. -/
def hadamardNodeValueWithDegree {Node : Type*} (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (pointOf : Node → (Fin w → F)) (y : Fin τ → L)
    (node : Node) : L :=
  hadEncode (vecOf (MvPolynomial.eval (pointOf node) P)) y

/-- Polynomial-level form of §18 `satisfaction_consistency`: evaluating the inner left
RM-Had codeword at the path point `(pointOf node, y)` is exactly the honest Hadamard
node assignment.  The full tree statement instantiates `pointOf` with the §17 path map. -/
theorem satisfaction_consistency_withDegree (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) {Node : Type*}
    (pointOf : Node → (Fin w → F)) (y : Fin τ → L) (node : Node) :
    (FunctionDomain.encodedToDecoded (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
        (innerLeftCodewordWithDegree degree w vecOf P hPdeg)).1 (pointOf node, y) =
      hadamardNodeValueWithDegree vecOf P pointOf y node := by
  rfl

/-- Decoded-message form of §18 `satisfaction_consistency`: for an arbitrary decoded RM ◇ Had
message, its values at the path points are the Hadamard node assignment of its extracted RM
polynomial.  In §18 `pointOf` is the outer path map. -/
theorem decoded_satisfaction_consistency_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    {Node : Type*} (pointOf : Node → (Fin w → F)) (y : Fin τ → L) (node : Node) :
    fin.1 (pointOf node, y) =
      hadamardNodeValueWithDegree vecOf (extractRMHadPolynomialWithDegree vecOf fin)
        pointOf y node := by
  rw [extractRMHadPolynomialWithDegree_eq vecOf fin]
  rfl

/--
The Section 17 path-prover answer induced by a decoded RM-Hadamard message at a fixed
outer path point `p`.

Because `codeInnerDomWithDegree.decoded` is code-restricted, an arbitrary decoded
message has an extracted RM polynomial.  Freezing its RM value at `p` gives a vector
in `L^τ`; the Hadamard symbol against a Tree-Path position `y` is the associated
`L`-linear functional.
-/
def decodedPathFunctionalWithDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) : (Fin τ → L) →ₗ[L] L :=
  PCP.FiniteLinearAlgebra.piDualEquiv (Fin τ) L
    (vecOf (MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf fin)))

/--
Evaluating the path functional at `y` recovers the decoded RM-Hadamard message at the
point `(p,y)`.  This is the linear-functional extraction needed for the Section 18
Tree-Path strategy: path answers are not arbitrary functions of `y`; they are exactly
Hadamard linear forms coming from the code-restricted decoded message.
-/
theorem decodedPathFunctionalWithDegree_apply (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) (y : Fin τ → L) :
    decodedPathFunctionalWithDegree degree w vecOf fin p y = fin.1 (p, y) := by
  rw [extractRMHadPolynomialWithDegree_eq vecOf fin]
  simp [decodedPathFunctionalWithDegree, RMHadEncoder.hadEncode, Codes.Hadamard.hadamard,
    PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply, RMHadEncoder.rmEncode]

end ConcreteInnerRMHad

end

end
end PCP.MRTwoQuery
