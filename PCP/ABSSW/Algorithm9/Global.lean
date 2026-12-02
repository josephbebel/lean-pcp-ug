import PCP.ABSSW.Algorithm9.Verifier

/-!
# Appendix E, Algorithm 9: the shared random tape

The predicate `appendixEAlgorithm9Reject` takes separate samples for the four pair checks and
for the special lines, which is convenient for completeness proofs. Algorithm 9 itself samples
one common `(u, v, λ, R, P_i, s, L)` for its four pair checks and the four `θ` lines. This file
defines that shared tape `AppendixEAlgorithm9GlobalSample`, its projections to the separate
samples, the rejection predicate on the shared tape, and its perfect completeness
(`appendixEAlgorithm9GlobalReject_honest_not`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The base points `(a', b')` sampled separately for each pair check in Algorithm 9's loop. The
other randomness of the loop is shared and lives in `AppendixEAlgorithm9GlobalSample`. -/
structure AppendixEAlgorithm9PairAddress (m : ℕ) where
  a : Fin m → F
  b : Fin m → F

/-- The full random tape of corrected Algorithm 9.

The coordinates `(a, b, α, β)` are used by Lines 17–23. The four pair addresses are the
independently sampled `(a', b')` of the loop in Line 10, one for each of the tables `χ`, `χ'`,
validity certificate and properness certificate. The remaining coordinates are sampled once and
shared by every pair check and `θ` line, as in Appendix E; `nodes` is the extra choice of `c + 2`
distinct field elements used by the barycentric low-degree test of the corrected verifier.
-/
structure AppendixEAlgorithm9GlobalSample (m m1 c t : ℕ) where
  a : Fin m → F
  b : Fin m → F
  alpha : Fin (m + m) → F
  beta : Fin ((m + m) + (m + m)) → F
  u : Fin c × Fin m1 → F
  v : Fin c × Fin m1 → F
  nodes : Fin (c + 2) ↪ F
  lambda : Fˣ
  hadamard : AppendixEAlgorithm9HadamardSample t
  chiAddress : AppendixEAlgorithm9PairAddress (F := F) m
  colorDifferenceAddress : AppendixEAlgorithm9PairAddress (F := F) (m + m)
  validityCertificateAddress : AppendixEAlgorithm9PairAddress (F := F) (m + m)
  propernessCertificateAddress :
    AppendixEAlgorithm9PairAddress (F := F) ((m + m) + (m + m))

/-- The pair-check sample obtained from the shared tape and one pair address. -/
def appendixEAlgorithm9GlobalPairSample
    {m k m1 c t : ℕ}
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t)
    (address : AppendixEAlgorithm9PairAddress (F := F) k) :
    AppendixEAlgorithm9PairSample (F := F) k m1 c t where
  a := address.a
  b := address.b
  u := s.u
  v := s.v
  nodes := s.nodes
  lambda := s.lambda
  L := s.hadamard.L
  hadamard := s.hadamard

/-- The four pair-check samples of the shared tape, in the order of Algorithm 9. -/
def appendixEAlgorithm9GlobalPairSamples
    {m m1 c t : ℕ}
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) :
    AppendixEAlgorithm9PairSamples (F := F) m m1 c t where
  chi := appendixEAlgorithm9GlobalPairSample s s.chiAddress
  colorDifference := appendixEAlgorithm9GlobalPairSample s s.colorDifferenceAddress
  validityCertificate := appendixEAlgorithm9GlobalPairSample s
    s.validityCertificateAddress
  propernessCertificate := appendixEAlgorithm9GlobalPairSample s
    s.propernessCertificateAddress

/-- The shared `(u, v, R, P_i, s, L)` sample used by Lines 17–20. -/
def appendixEAlgorithm9GlobalThetaSample
    {m m1 c t : ℕ}
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) :
    AppendixEAlgorithm9ThetaSample (F := F) m1 c t where
  u := s.u
  v := s.v
  hadamard := s.hadamard

/-- The special-line sample `(a, b, α, β, λ, θ)` used by Lines 17–23. -/
def appendixEAlgorithm9GlobalSpecialSample
    {m m1 c t : ℕ}
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) :
    AppendixEAlgorithm9SpecialSample (F := F) m m1 c t where
  a := s.a
  b := s.b
  alpha := s.alpha
  beta := s.beta
  lambda := s.lambda
  theta := appendixEAlgorithm9GlobalThetaSample s

/-- The rejection predicate of corrected Algorithm 9 on the shared tape:
`appendixEAlgorithm9Reject` applied to the projections
`appendixEAlgorithm9GlobalPairSamples` and `appendixEAlgorithm9GlobalSpecialSample`. -/
def appendixEAlgorithm9GlobalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9Reject basis zeta H edgeIndicator T
    (appendixEAlgorithm9GlobalPairSamples s)
    (appendixEAlgorithm9GlobalSpecialSample s)

/-- Perfect completeness of Algorithm 9 on the shared tape: for a colouring polynomial `χ` and
certificates of total degree at most `d` satisfying the origin and graph identities, the honest
Algorithm 10 tables are never rejected. -/
theorem appendixEAlgorithm9GlobalReject_honest_not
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
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) :
    ¬ appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator
      (appendixEAlgorithm10HonestTables basis hm1 hd chi hchi
        (threeColorDifferencePolynomial chi)
        ((threeColorDifferencePolynomial_totalDegree_le chi).trans hchi)
        validityCertificate hvalidityCertificate
        propernessCertificate hpropernessCertificate) s := by
  change ¬ appendixEAlgorithm9Reject basis zeta H edgeIndicator
    (appendixEAlgorithm10HonestTables basis hm1 hd chi hchi
      (threeColorDifferencePolynomial chi)
      ((threeColorDifferencePolynomial_totalDegree_le chi).trans hchi)
      validityCertificate hvalidityCertificate
      propernessCertificate hpropernessCertificate)
    (appendixEAlgorithm9GlobalPairSamples s)
    (appendixEAlgorithm9GlobalSpecialSample s)
  exact appendixEAlgorithm9Reject_honest_not basis hc hzeta hm1 hd H
    edgeIndicator chi hchi validityCertificate hvalidityCertificate
    propernessCertificate hpropernessCertificate hvalidityOrigin hvalidityGraph
    hpropernessOrigin hpropernessGraph
    (appendixEAlgorithm9GlobalPairSamples s)
    (appendixEAlgorithm9GlobalSpecialSample s)

end

end
end PCP.ABSSW
