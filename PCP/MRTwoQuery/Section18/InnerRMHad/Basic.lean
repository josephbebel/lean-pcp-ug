import PCP.MRTwoQuery.Section18
import PCP.MRTwoQuery.Section18.RMHadDomain
import PCP.MRTwoQuery.Section15.Encoder
import PCP.MRTwoQuery.Section15.EncodeMaps

/-!
# The RM ◇ Had inner domain: basic definitions

Basic definitions and lemmas for the Reed-Muller ◇ Hadamard inner domain of §15 and §18 of
Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error": the inner domain, the
relative-distance constants `d'/|𝔽| + 1/|𝕃|`, the code-restricted domains
`codeInnerDomWithDegree` and `codeInnerDomWithDegree2`, the message transports between them,
polynomial extraction, and the coefficient coordinate equivalence.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open Probability PCP.MRTwoQuery.RMHadEncoder Probability PCP.MRTwoQuery.ReadingSoundnessConcrete Probability PCP.MRTwoQuery.EncodeMapsM2 Probability

namespace ConcreteInnerRMHad

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ w : ℕ}

/-- The RM ◇ Had inner domain `𝒟₁◇ = ⟨𝔽^w × 𝕃^τ, 𝕃, codewords⟩` (§15 of the paper),
which is `ReadingSoundnessConcrete.concreteRMHadDomain`. -/
abbrev innerDom (F L : Type) [Field F] [Fintype F] [DecidableEq F]
    [Field L] [Fintype L] [DecidableEq L] (τ w : ℕ) : FunctionDomain :=
  concreteRMHadDomain F L τ w

/-- `innerPointEquiv = Equiv.refl`: the inner point space is `𝔽^w × 𝕃^τ`, so the
decomposition is the identity (§15). -/
def innerPointEquivRefl :
    (innerDom F L τ w).Point ≃ (Fin w → F) × (Fin τ → L) :=
  Equiv.refl _

/-! ## (BAD₂) The relative agreement bound `d'/|𝔽| + 1/|𝕃|` (§18.1). -/

/-- **The RM ◇ Had relative-distance constant** `d'/|𝔽| + 1/|𝕃|` (§18.1, bound on `BAD₂`),
with an explicit RM degree bound `d'`.  The Hadamard-vector dimension `τ` is a separate
parameter of the code domain. -/
def innerCodeRelativeDistanceConstWithDegree
    (F L : Type) [Fintype F] [Fintype L] (degree : ℕ) : ℝ :=
  (degree : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card L : ℝ)

/-- The RM ◇ Had agreement constant `τ/|𝔽| + 1/|𝕃|`, i.e.
`innerCodeRelativeDistanceConstWithDegree` with the degree bound set to `τ`. -/
def innerCodeRelativeDistanceConst (F L : Type) [Fintype F] [Fintype L] (τ : ℕ) : ℝ :=
  innerCodeRelativeDistanceConstWithDegree F L τ

omit [Field F] [DecidableEq F] [Field L] [DecidableEq L] in
/-- `innerCodeRelativeDistanceConst F L τ ≤ τ/|𝔽| + 1/|𝕃|` (§18.1), by `le_refl`: the
constant is that value by definition. -/
theorem innerCodeRelativeDistance_le_refl :
    innerCodeRelativeDistanceConst F L τ ≤
      (τ : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card L : ℝ) :=
  le_refl _

omit [Field F] [DecidableEq F] [Field L] [DecidableEq L] in
/-- The explicit-degree agreement constant is definitionally the paper value
`d'/|𝔽| + 1/|𝕃|`. -/
theorem innerCodeRelativeDistanceWithDegree_le_refl (degree : ℕ) :
    innerCodeRelativeDistanceConstWithDegree F L degree ≤
      (degree : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card L : ℝ) :=
  le_refl _

omit [DecidableEq F] [DecidableEq L] in
/-- **The constant is nonnegative** (a probability fraction). -/
theorem innerCodeRelativeDistanceConst_nonneg :
    0 ≤ innerCodeRelativeDistanceConst F L τ := by
  unfold innerCodeRelativeDistanceConst innerCodeRelativeDistanceConstWithDegree
  positivity

omit [DecidableEq F] [DecidableEq L] in
/-- The explicit-degree RM ⋄ Had agreement constant is nonnegative. -/
theorem innerCodeRelativeDistanceConstWithDegree_nonneg (degree : ℕ) :
    0 ≤ innerCodeRelativeDistanceConstWithDegree F L degree := by
  unfold innerCodeRelativeDistanceConstWithDegree
  positivity

/-- **Explicit-degree BAD₂ bound** (§5.3, §18.1): for injective `vecOf`, the RM ◇ Had
codewords of two distinct polynomials of total degree `≤ d'` agree on at most a
`d'/|𝔽| + 1/|𝕃|` fraction of inner source points.  Here the RM degree bound `d'` is
independent of the Hadamard-vector dimension `τ`.  The proof combines
`rmEncode_agreement_le` with `rmHad_concat_agreement_le`. -/
theorem inner_code_relative_distance_concrete_withDegree
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (degree : ℕ) (P Q : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) (hQdeg : Q.totalDegree ≤ degree) (hPQ : P ≠ Q) :
    eventProb (fun p : (innerDom F L τ w).Point =>
        (transportDecoded vecOf P).1 p = (transportDecoded vecOf Q).1 p)
      ≤ innerCodeRelativeDistanceConstWithDegree F L degree := by
  show eventProb (fun p : (Fin w → F) × (Fin τ → L) =>
      hadEncode (vecOf (rmEncode P p.1)) p.2 = hadEncode (vecOf (rmEncode Q p.1)) p.2)
    ≤ innerCodeRelativeDistanceConstWithDegree F L degree
  unfold innerCodeRelativeDistanceConstWithDegree
  refine rmHad_concat_agreement_le (n := w) (τ := τ)
    (fun x => vecOf (rmEncode P x)) (fun x => vecOf (rmEncode Q x)) ?_
  refine le_trans (eventProb_mono ?_) (rmEncode_agreement_le (d := degree) hPQ hPdeg hQdeg)
  intro x hx
  exact hvec hx

/-- `inner_code_relative_distance` (§5.3, §18.1) over the RM ◇ Had domain for the codeword
messages `transportDecoded vecOf P` and `transportDecoded vecOf Q`: two distinct codewords of
polynomials of total degree `≤ τ` agree on at most a `τ/|𝔽| + 1/|𝕃|` fraction of inner
source points.  This is `inner_code_relative_distance_concrete_withDegree` at degree `τ`. -/
theorem inner_code_relative_distance_concrete
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (P Q : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ τ) (hQdeg : Q.totalDegree ≤ τ) (hPQ : P ≠ Q) :
    eventProb (fun p : (innerDom F L τ w).Point =>
        (transportDecoded vecOf P).1 p = (transportDecoded vecOf Q).1 p)
      ≤ innerCodeRelativeDistanceConst F L τ := by
  exact inner_code_relative_distance_concrete_withDegree vecOf hvec τ P Q hPdeg hQdeg hPQ

/-! ## The code-restricted inner domain: `decoded` = the RM ◇ Had codewords

The value-level `concreteRMHadDomain` has `decoded = univ`, so the field
`inner_code_relative_distance` (quantifying over all distinct decoded messages) fails there:
two arbitrary distinct functions can agree almost everywhere.  The inner domain of the paper
restricts `decoded` to the RM ◇ Had codewords `{transportDecoded vecOf P | deg P ≤ d'}`
(§15, §18.1), the set on which the BAD₂ distance bound holds for every pair. -/

/-- **The RM ◇ Had inner domain** `𝒟₁◇` of §15: point space `𝔽^w × 𝕃^τ`, value space `𝕃`,
and `decoded = encoded =` the RM ◇ Had codewords (polynomials of total degree `≤ degree`
encoded by `transportDecoded`).  On this domain `inner_code_relative_distance` holds for all
distinct decoded messages.  `w` is the RM dimension and `degree` is the RM decoding-degree
bound. -/
def codeInnerDomWithDegree (degree w : ℕ) (vecOf : F → (Fin τ → L)) : FunctionDomain where
  Point := (Fin w → F) × (Fin τ → L)
  Value := L
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := {f | ∃ P : MvPolynomial (Fin w) F, P.totalDegree ≤ degree ∧
    f = fun xy =>
      (hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2 : L)}
  decoded := {f | ∃ P : MvPolynomial (Fin w) F, P.totalDegree ≤ degree ∧
    f = fun xy =>
      (hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2 : L)}
  encoded_subset_decoded := fun _ h => h

/-- **The two-degree RM ◇ Had inner domain** `𝒟₁◇` of §15: point space `𝔽^w × 𝕃^τ`, value
space `𝕃`, with `encoded =` the RM ◇ Had codewords of degree `≤ d`, contained in
`decoded =` the codewords of degree `≤ d'` (`d ≤ d'`).  This is the analogue of
`reedMullerFunctionDomain F w d d'` at the RM ◇ Had layer: the encoded codewords have the
encoding degree `d`, while list-decoding produces decoded messages of degree `≤ d'`.  The
single-degree `codeInnerDomWithDegree degree` is the diagonal `d = d' = degree`
(`codeInnerDomWithDegree2_diag`).  Its decoded set equals that of `codeInnerDomWithDegree d'`
(`codeInnerDomWithDegree2_decoded_eq`), so the degree-`d'` decoded transport lemmas apply
after the transport `FunctionDomain.decodedEquivOfDecodedEq`, while polynomial extraction from
encoded messages is at degree `d`. -/
def codeInnerDomWithDegree2 (d d' w : ℕ) (hdd' : d ≤ d') (vecOf : F → (Fin τ → L)) :
    FunctionDomain where
  Point := (Fin w → F) × (Fin τ → L)
  Value := L
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := {f | ∃ P : MvPolynomial (Fin w) F, P.totalDegree ≤ d ∧
    f = fun xy =>
      (hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2 : L)}
  decoded := {f | ∃ P : MvPolynomial (Fin w) F, P.totalDegree ≤ d' ∧
    f = fun xy =>
      (hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2 : L)}
  encoded_subset_decoded := fun _ h => by
    obtain ⟨P, hP, rfl⟩ := h
    exact ⟨P, hP.trans hdd', rfl⟩

/-- The single-degree inner domain is the diagonal `d = d' = degree` of the two-degree one. -/
theorem codeInnerDomWithDegree2_diag (degree w : ℕ) (vecOf : F → (Fin τ → L)) :
    codeInnerDomWithDegree2 (F := F) (L := L) degree degree w (le_refl degree) vecOf =
      codeInnerDomWithDegree (F := F) (L := L) degree w vecOf :=
  rfl

/-- **The decoded sets of `codeInnerDomWithDegree2 d d' w` and `codeInnerDomWithDegree d' w`
coincide** (both are the degree-`≤ d'` RM ⋄ Had codewords).  This lets the degree-`d'`
decoded transport lemmas transfer to the two-degree domain; the full domains are not equal,
since the encoded sets differ when `d ≠ d'`. -/
theorem codeInnerDomWithDegree2_decoded_eq (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) :
    (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).decoded =
      (codeInnerDomWithDegree (F := F) (L := L) d' w vecOf).decoded :=
  rfl

/-- The decoded-message transport `(codeInnerDomWithDegree d' w).Decoded ≃
(codeInnerDomWithDegree2 d d' w).Decoded` from the decoded-set coincidence. -/
def codeInnerDomWithDegree2_decodedEquiv (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) :
    (codeInnerDomWithDegree (F := F) (L := L) d' w vecOf).Decoded ≃
      (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Decoded :=
  FunctionDomain.decodedEquivOfDecodedEq (P := (Fin w → F) × (Fin τ → L)) (V := L)
    (codeInnerDomWithDegree2_decoded_eq (F := F) (L := L) d d' w hdd' vecOf).symm

/-- The decoded-set equivalence is the identity on the underlying decoded function. -/
theorem codeInnerDomWithDegree2_decodedEquiv_apply (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L))
    (m : (codeInnerDomWithDegree (F := F) (L := L) d' w vecOf).Decoded) :
    (codeInnerDomWithDegree2_decodedEquiv (F := F) (L := L) d d' w hdd' vecOf m).1 = m.1 :=
  rfl

/-- **The encoded sets of `codeInnerDomWithDegree2 d d' w` and `codeInnerDomWithDegree d w`
coincide** (both are the degree-`≤ d` RM ⋄ Had codewords).  This is the dual of
`codeInnerDomWithDegree2_decoded_eq`: at the encoding degree `d`, the encoded set of the
two-degree domain is exactly the single-degree-`d` encoded set, so the single-degree-`d`
encoded transport lemmas (the `associatedHadamard*Encoded*` query laws over
`boundedMonomialIndex w d`) apply verbatim to the two-degree domain's encoded codewords. -/
theorem codeInnerDomWithDegree2_encoded_eq (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) :
    (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).encoded =
      (codeInnerDomWithDegree (F := F) (L := L) d w vecOf).encoded :=
  rfl

/-- The encoded-message transport `(codeInnerDomWithDegree d w).Encoded ≃
(codeInnerDomWithDegree2 d d' w).Encoded` from the encoded-set coincidence.  The two
`FunctionDomain`s are not equal (their decoded sets differ when `d ≠ d'`), so this is built
directly from the encoded-set equality rather than via `encodedEquivOfEq`. -/
def codeInnerDomWithDegree2_encodedEquiv (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L)) :
    (codeInnerDomWithDegree (F := F) (L := L) d w vecOf).Encoded ≃
      (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded where
  toFun m := ⟨m.1, m.2⟩
  invFun m := ⟨m.1, m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoded-set equivalence is the identity on the underlying encoded function. -/
theorem codeInnerDomWithDegree2_encodedEquiv_apply (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L))
    (m : (codeInnerDomWithDegree (F := F) (L := L) d w vecOf).Encoded) :
    (codeInnerDomWithDegree2_encodedEquiv (F := F) (L := L) d d' w hdd' vecOf m).1 = m.1 :=
  rfl

/-- **The degree-`≤ d` decoded inclusion** `(codeInnerDomWithDegree d w).Decoded →
(codeInnerDomWithDegree2 d d' w).Decoded`: a degree-`≤ d` RM ⋄ Had codeword is, in particular,
a degree-`≤ d'` codeword (since `d ≤ d'`), identical on the underlying function.  This places
the single-degree-`d` list-decoder output (which produces degree-`≤ d` codewords,
`f₁..fₗ ∈ 𝒟_enc` in the list-decoding step of §15) into the larger decoded set
`{deg ≤ d'} = 𝒟_dec` of the two-degree inner domain. -/
def codeInnerDomWithDegree2_decodedInclusion (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L))
    (m : (codeInnerDomWithDegree (F := F) (L := L) d w vecOf).Decoded) :
    (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Decoded :=
  ⟨m.1, by
    obtain ⟨P, hP, hf⟩ := m.2
    exact ⟨P, hP.trans hdd', hf⟩⟩

/-- The decoded inclusion is the identity on the underlying decoded function. -/
theorem codeInnerDomWithDegree2_decodedInclusion_apply (d d' w : ℕ) (hdd' : d ≤ d')
    (vecOf : F → (Fin τ → L))
    (m : (codeInnerDomWithDegree (F := F) (L := L) d w vecOf).Decoded) :
    (codeInnerDomWithDegree2_decodedInclusion (F := F) (L := L) d d' w hdd' vecOf m).1 = m.1 :=
  rfl

/-- The Reed-Muller code domain over `F^w` of polynomials of total degree `≤ degree` (both
encoded and decoded sets).  This is the outer source/target RM domain that §15 maps to and
from the RM ◇ Had domain. -/
def rmCodeDomWithDegree (degree w : ℕ) : FunctionDomain where
  Point := Fin w → F
  Value := F
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := {f | ∃ P : MvPolynomial (Fin w) F, P.totalDegree ≤ degree ∧
    f = rmEncode (K := F) (n := w) P}
  decoded := {f | ∃ P : MvPolynomial (Fin w) F, P.totalDegree ≤ degree ∧
    f = rmEncode (K := F) (n := w) P}
  encoded_subset_decoded := fun _ h => h

/-- The decoded RM message represented by a degree-bounded polynomial. -/
def rmCodeDecodedWithDegree (degree w : ℕ) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
  ⟨rmEncode (K := F) (n := w) P, ⟨P, hPdeg, rfl⟩⟩

/-- The encoded RM message represented by a degree-bounded polynomial. -/
def rmCodeEncodedWithDegree (degree w : ℕ) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) : (rmCodeDomWithDegree (F := F) degree w).Encoded :=
  ⟨rmEncode (K := F) (n := w) P, ⟨P, hPdeg, rfl⟩⟩

/-- The decoded RM-Had message represented by a degree-bounded polynomial. -/
def codeTransportDecodedWithDegree (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded :=
  ⟨fun xy =>
      hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2,
    ⟨P, hPdeg, rfl⟩⟩

/-- The encoded RM ◇ Had message represented by a degree-bounded polynomial. -/
def codeTransportEncodedWithDegree (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Encoded :=
  ⟨fun xy =>
      hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2,
    ⟨P, hPdeg, rfl⟩⟩

/-- The RM ◇ Had codeword of a polynomial of degree `≤ d`, as an encoded message of the
two-degree inner domain. -/
def codeTransportEncodedWithDegree2 (d d' w : ℕ) (hdd' : d ≤ d') (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ d) :
    (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded :=
  ⟨fun xy =>
      hadEncode (ι := Fin τ) (K := L)
        (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2,
    ⟨P, hPdeg, rfl⟩⟩

/-- Extract a polynomial witness from a degree-`≤ d` encoded message on the two-degree inner
domain.  The witness has degree `≤ d` (`extractEncodedRMHadPolynomial2_deg`), the encoding
degree. -/
noncomputable def extractEncodedRMHadPolynomial2 {d d' w : ℕ} {hdd' : d ≤ d'}
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded) :
    MvPolynomial (Fin w) F :=
  Classical.choose f.2

theorem extractEncodedRMHadPolynomial2_deg {d d' w : ℕ} {hdd' : d ≤ d'}
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded) :
    (extractEncodedRMHadPolynomial2 vecOf f).totalDegree ≤ d :=
  (Classical.choose_spec f.2).1

theorem extractEncodedRMHadPolynomial2_eq {d d' w : ℕ} {hdd' : d ≤ d'}
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree2 (F := F) (L := L) d d' w hdd' vecOf).Encoded) :
    f.1 =
      fun xy =>
        hadEncode (ι := Fin τ) (K := L)
          (vecOf (rmEncode (K := F) (n := w)
            (extractEncodedRMHadPolynomial2 vecOf f) xy.1)) xy.2 :=
  (Classical.choose_spec f.2).2

theorem rmCodeDecodedWithDegree_apply (degree w : ℕ) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) (x : Fin w → F) :
    (rmCodeDecodedWithDegree degree w P hPdeg).1 x = MvPolynomial.eval x P := by
  rfl

theorem codeTransportDecodedWithDegree_apply (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (codeTransportDecodedWithDegree degree w vecOf P hPdeg).1 xy =
      hadEncode (vecOf (MvPolynomial.eval xy.1 P)) xy.2 := by
  rfl

/-- Extract the polynomial witness from a decoded degree-restricted RM message. -/
noncomputable def extractRMPolynomialWithDegree {degree w : ℕ}
    (f : (rmCodeDomWithDegree (F := F) degree w).Decoded) :
    MvPolynomial (Fin w) F :=
  Classical.choose f.2

theorem extractRMPolynomialWithDegree_eq {degree w : ℕ}
    (f : (rmCodeDomWithDegree (F := F) degree w).Decoded) :
    f.1 = rmEncode (K := F) (n := w) (extractRMPolynomialWithDegree f) :=
  (Classical.choose_spec f.2).2

theorem extractRMPolynomialWithDegree_deg {degree w : ℕ}
    (f : (rmCodeDomWithDegree (F := F) degree w).Decoded) :
    (extractRMPolynomialWithDegree f).totalDegree ≤ degree :=
  (Classical.choose_spec f.2).1

/-- Extract the polynomial witness from a decoded degree-restricted RM-Had message. -/
noncomputable def extractRMHadPolynomialWithDegree {degree w : ℕ}
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    MvPolynomial (Fin w) F :=
  Classical.choose f.2

theorem extractRMHadPolynomialWithDegree_eq {degree w : ℕ}
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    f.1 =
      fun xy =>
        hadEncode (ι := Fin τ) (K := L)
          (vecOf (rmEncode (K := F) (n := w)
            (extractRMHadPolynomialWithDegree vecOf f) xy.1)) xy.2 :=
  (Classical.choose_spec f.2).2

theorem extractRMHadPolynomialWithDegree_deg {degree w : ℕ}
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    (extractRMHadPolynomialWithDegree vecOf f).totalDegree ≤ degree :=
  (Classical.choose_spec f.2).1

/-- §15 `messageTransport`: an outer RM decoded message becomes its RM-Had concatenation. -/
noncomputable def messageTransportDecodedWithDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (fout : (rmCodeDomWithDegree (F := F) degree w).Decoded) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded :=
  codeTransportDecodedWithDegree degree w vecOf (extractRMPolynomialWithDegree fout)
    (extractRMPolynomialWithDegree_deg fout)

theorem messageTransportDecodedWithDegree_apply (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (fout : (rmCodeDomWithDegree (F := F) degree w).Decoded)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (messageTransportDecodedWithDegree degree w vecOf fout).1 xy =
      messageTransport vecOf (extractRMPolynomialWithDegree fout) xy := by
  rfl

/-- **The `L`-linear coefficient coordinate equivalence** of §15, at the encoding degree
(`M = binom(m+d,m)` with `d` the encoding degree).  The associated Hadamard ambient space
`Fin (M·τ) → L` is `L`-linearly equivalent to the coefficient-block space
`boundedMonomialIndex m encDeg × Fin τ → L`, since both are `L`-function spaces over index
types of cardinality `M·τ` (`boundedMonomialIndex_card` gives
`|boundedMonomialIndex m encDeg| = binom(m+encDeg,m) = rmHadMonomialCount`).  No relation
between `encodingDegree` and `decodingDegree` is assumed. -/
def coefficientCoordEncEquiv (source : PCP.MRTwoQuery.RMHadamardDomainProfile) :
    (Fin (PCP.MRTwoQuery.rmHadAssociatedHadamardDimension source) → L) ≃ₗ[L]
      (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex
          source.rm.dimension source.rm.encodingDegree ×
        Fin source.extensionDegree → L) := by
  have hcard :
      Fintype.card
          (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex
              source.rm.dimension source.rm.encodingDegree ×
            Fin source.extensionDegree) =
        PCP.MRTwoQuery.rmHadAssociatedHadamardDimension source := by
    rw [Fintype.card_prod,
      PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex_card,
      Fintype.card_fin]
    rfl
  exact LinearEquiv.funCongrLeft L L (Fintype.equivFinOfCardEq hcard)

end ConcreteInnerRMHad

end

end
end PCP.MRTwoQuery
