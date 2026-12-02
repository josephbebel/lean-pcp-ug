import PCP.ABSSW.Algorithm9.Comparison

/-!
# Algorithm 9: marginals of the global random tape

Appendix E of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (ABSSW), *A simple algebraic proof
of the PCP theorem*, analyses Algorithm 9 on one global random tape whose coordinates are shared
by all of its checks. This file splits that tape as a product of its other coordinates and the
shared degree-Hadamard sample, and transfers the fixed-word comparison of
`PCP.ABSSW.Algorithm9.Comparison` (Algorithm 3's HadTest against the shared `SC` check) to the
global tape. The pair address stays a coordinate of the tape and is not averaged out.

## Main results

* `appendixEAlgorithm9GlobalSplitEquiv`: the global tape is the product of
  `AppendixEAlgorithm9GlobalRest` and `AppendixEAlgorithm9HadamardSample`.
* `appendixEAlgorithm9GlobalPairHadTestReject_eventProb_le_fortyEight_mul_globalReject`: the
  probability that HadTest rejects one of the four pair tables is at most `48` times the
  rejection probability of Algorithm 9.
* `appendixEAlgorithm9GlobalReject_eventProb_le_pair_add_thetaCertificate`: the union bound
  splitting Algorithm 9's rejection into the pair checks and the theta/certificate checks.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

attribute [local instance] degreeHadamardQueryFintype

/-- The pair addresses `AppendixEAlgorithm9PairAddress k` form a finite type when `F` is finite. -/
@[local instance] noncomputable def appendixEAlgorithm9PairAddressFintype
    [Fintype F] (k : ℕ) :
    Fintype (AppendixEAlgorithm9PairAddress (F := F) k) := by
  letI : Fintype (Fin k → F) := Fintype.ofFinite _
  exact Fintype.ofInjective (fun s => (s.a, s.b)) (by
    intro s₁ s₂ h
    cases s₁
    cases s₂
    cases h
    rfl)

/-- The coordinates of Algorithm 9's global random tape other than the shared Hadamard sample. -/
structure AppendixEAlgorithm9GlobalRest (m m1 c t : ℕ) where
  a : Fin m → F
  b : Fin m → F
  alpha : Fin (m + m) → F
  beta : Fin ((m + m) + (m + m)) → F
  u : Fin c × Fin m1 → F
  v : Fin c × Fin m1 → F
  nodes : Fin (c + 2) ↪ F
  lambda : Fˣ
  chiAddress : AppendixEAlgorithm9PairAddress (F := F) m
  colorDifferenceAddress : AppendixEAlgorithm9PairAddress (F := F) (m + m)
  validityCertificateAddress : AppendixEAlgorithm9PairAddress (F := F) (m + m)
  propernessCertificateAddress :
    AppendixEAlgorithm9PairAddress (F := F) ((m + m) + (m + m))

/-- The global tape of Algorithm 9 is the product of its remaining coordinates
`AppendixEAlgorithm9GlobalRest` and the one shared Hadamard sample. The marginal
event-probability theorems below compute through this equivalence. -/
noncomputable def appendixEAlgorithm9GlobalSplitEquiv
    (m m1 c t : ℕ) :
    AppendixEAlgorithm9GlobalSample (F := F) m m1 c t ≃
      AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
        AppendixEAlgorithm9HadamardSample t where
  toFun s :=
    ({ a := s.a
       b := s.b
       alpha := s.alpha
       beta := s.beta
       u := s.u
       v := s.v
       nodes := s.nodes
       lambda := s.lambda
       chiAddress := s.chiAddress
       colorDifferenceAddress := s.colorDifferenceAddress
       validityCertificateAddress := s.validityCertificateAddress
       propernessCertificateAddress := s.propernessCertificateAddress }, s.hadamard)
  invFun p :=
    { a := p.1.a
      b := p.1.b
      alpha := p.1.alpha
      beta := p.1.beta
      u := p.1.u
      v := p.1.v
      nodes := p.1.nodes
      lambda := p.1.lambda
      hadamard := p.2
      chiAddress := p.1.chiAddress
      colorDifferenceAddress := p.1.colorDifferenceAddress
      validityCertificateAddress := p.1.validityCertificateAddress
      propernessCertificateAddress := p.1.propernessCertificateAddress }
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro p
    cases p with
    | mk rest hadamard =>
      cases rest
      rfl

/-- The remaining coordinates of the global tape form a finite type when `F` is finite. -/
@[instance] noncomputable def appendixEAlgorithm9GlobalRestFintype
    [Fintype F] (m m1 c t : ℕ) :
    Fintype (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t) := by
  letI : Fintype (Fin (c + 2) ↪ F) := Fintype.ofFinite _
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (AppendixEAlgorithm9PairAddress (F := F) m) :=
    appendixEAlgorithm9PairAddressFintype m
  letI : Fintype (AppendixEAlgorithm9PairAddress (F := F) (m + m)) :=
    appendixEAlgorithm9PairAddressFintype (m + m)
  letI : Fintype (AppendixEAlgorithm9PairAddress (F := F) ((m + m) + (m + m))) :=
    appendixEAlgorithm9PairAddressFintype ((m + m) + (m + m))
  exact Fintype.ofInjective
    (fun r => (r.a, r.b, r.alpha, r.beta, r.u, r.v, r.nodes, r.lambda,
      r.chiAddress, r.colorDifferenceAddress, r.validityCertificateAddress,
      r.propernessCertificateAddress)) (by
      intro r₁ r₂ h
      cases r₁
      cases r₂
      cases h
      rfl)

/-- The global tape of Algorithm 9 is finite when `F` is finite. -/
@[instance] noncomputable def appendixEAlgorithm9GlobalSampleFintype
    [Fintype F] (m m1 c t : ℕ) :
    Fintype (AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) := by
  letI : Fintype (Fin (c + 2) ↪ F) := Fintype.ofFinite _
  letI : Fintype (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t) :=
    appendixEAlgorithm9GlobalRestFintype m m1 c t
  exact Fintype.ofEquiv _ (appendixEAlgorithm9GlobalSplitEquiv m m1 c t).symm

/-- The shared `SC` rejection event on the global tape for a table word `g` that may depend
on the remaining coordinates (in particular on a pair address stored there). Because `g` sees the
rest coordinate, the fixed-word comparison can keep the address fixed while averaging over the
Hadamard coordinate only. -/
def appendixEAlgorithm9GlobalSharedSCReject
    {m m1 c t : ℕ}
    (g : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t →
      DegreeHadamardQuery t 3 → ZMod 2)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9SharedSCReject
    (g (appendixEAlgorithm9GlobalSplitEquiv m m1 c t s).1) s.hadamard

/-- The shared `SC` rejection event for the `chi` table, read at the tape's `chi` pair address.
The other three tables are handled the same way by the definitions that follow. -/
def appendixEAlgorithm9GlobalChiSharedSCReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9GlobalSharedSCReject
    (fun r W => T.chi r.chiAddress.a W) s

/-- The shared `SC` rejection event for the `colorDifference` table, read at the tape's
color-difference pair address. -/
def appendixEAlgorithm9GlobalColorDifferenceSharedSCReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9GlobalSharedSCReject
    (fun r W => T.colorDifference r.colorDifferenceAddress.a W) s

/-- The shared `SC` rejection event for the `validityCertificate` table, read at the tape's
validity-certificate pair address. -/
def appendixEAlgorithm9GlobalValiditySharedSCReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9GlobalSharedSCReject
    (fun r W => T.validityCertificate r.validityCertificateAddress.a W) s

/-- The shared `SC` rejection event for the `propernessCertificate` table, read at the tape's
properness-certificate pair address. -/
def appendixEAlgorithm9GlobalPropernessSharedSCReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9GlobalSharedSCReject
    (fun r W => T.propernessCertificate r.propernessCertificateAddress.a W) s

/-- The theta check of Algorithm 9 on the validity-certificate line table at the origin point
`zeroGridOrigin a`, with the theta sample projected from the global tape. This and the next three
definitions are the four theta slices; `appendixEAlgorithm9GlobalCertificateReject` is the
certificate check. -/
def appendixEAlgorithm9GlobalThetaValidityOriginReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (zeta : F) (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9ThetaReject zeta
    (T.validityCertificateLines (zeroGridOrigin s.a, s.alpha))
    (appendixEAlgorithm9GlobalThetaSample s)

/-- The theta check on the validity-certificate line table at the graph point of the vanishing
map of `H` over `a`. -/
def appendixEAlgorithm9GlobalThetaValidityGraphReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (zeta : F) (H : Finset F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9ThetaReject zeta
    (T.validityCertificateLines
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) s.a,
        s.alpha))
    (appendixEAlgorithm9GlobalThetaSample s)

/-- The theta check on the properness-certificate line table at the origin point over the
concatenation of `a` and `b`. -/
def appendixEAlgorithm9GlobalThetaPropernessOriginReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (zeta : F) (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9ThetaReject zeta
    (T.propernessCertificateLines
      (zeroGridOrigin (Fin.addCases s.a s.b), s.beta))
    (appendixEAlgorithm9GlobalThetaSample s)

/-- The theta check on the properness-certificate line table at the graph point of the vanishing
map of `H` over the concatenation of `a` and `b`. -/
def appendixEAlgorithm9GlobalThetaPropernessGraphReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (zeta : F) (H : Finset F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9ThetaReject zeta
    (T.propernessCertificateLines
      (zeroGridGraphPoint
        (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
        (Fin.addCases s.a s.b), s.beta))
    (appendixEAlgorithm9GlobalThetaSample s)

/-- The certificate check of Algorithm 9, evaluated on the special sample projected from the
global tape. -/
def appendixEAlgorithm9GlobalCertificateReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9CertificateReject basis zeta H edgeIndicator T
    (appendixEAlgorithm9GlobalSpecialSample s)

/-- The disjunction of the four theta checks and the certificate check: the part of Algorithm 9's
rejection that is not a pair check. -/
def appendixEAlgorithm9GlobalThetaCertificateReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) : Prop :=
  appendixEAlgorithm9GlobalThetaValidityOriginReject zeta T s ∨
  appendixEAlgorithm9GlobalThetaValidityGraphReject zeta H T s ∨
  appendixEAlgorithm9GlobalThetaPropernessOriginReject zeta T s ∨
  appendixEAlgorithm9GlobalThetaPropernessGraphReject zeta H T s ∨
  appendixEAlgorithm9GlobalCertificateReject basis zeta H edgeIndicator T s

theorem appendixEAlgorithm9GlobalReject_iff_pair_or_thetaCertificate
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t) :
    appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T s ↔
      appendixEAlgorithm9PairRejects basis zeta T
          (appendixEAlgorithm9GlobalPairSamples s) ∨
        appendixEAlgorithm9GlobalThetaCertificateReject basis zeta H
          edgeIndicator T s := by
  rfl

/-- Union bound: Algorithm 9 rejects with probability at most the probability that a pair check
rejects plus the probability that a theta or certificate check rejects. -/
theorem appendixEAlgorithm9GlobalReject_eventProb_le_pair_add_thetaCertificate
    {m m1 c t : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t) :
    Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) ≤
      Probability.eventProb (fun s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t =>
        appendixEAlgorithm9PairRejects basis zeta T
          (appendixEAlgorithm9GlobalPairSamples s)) +
      Probability.eventProb
        (appendixEAlgorithm9GlobalThetaCertificateReject basis zeta H
          edgeIndicator T) := by
  calc
    Probability.eventProb
          (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) =
        Probability.eventProb (fun s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t =>
          appendixEAlgorithm9PairRejects basis zeta T
              (appendixEAlgorithm9GlobalPairSamples s) ∨
            appendixEAlgorithm9GlobalThetaCertificateReject basis zeta H
              edgeIndicator T s) := by
      congr 1
    _ ≤ Probability.eventProb (fun s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t =>
          appendixEAlgorithm9PairRejects basis zeta T
            (appendixEAlgorithm9GlobalPairSamples s)) +
        Probability.eventProb
          (appendixEAlgorithm9GlobalThetaCertificateReject basis zeta H
            edgeIndicator T) := by
      exact Probability.eventProb_or_le _ _

theorem appendixEAlgorithm9GlobalChiSharedSCReject_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t)
    (h : appendixEAlgorithm9GlobalChiSharedSCReject T s) :
    appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T s := by
  unfold appendixEAlgorithm9GlobalChiSharedSCReject
    appendixEAlgorithm9GlobalSharedSCReject at h
  change appendixEAlgorithm9SharedSCReject
      (fun W => T.chi s.chiAddress.a W) s.hadamard at h
  change s.hadamard.reject (T.chi s.chiAddress.a) at h
  unfold appendixEAlgorithm9GlobalReject appendixEAlgorithm9Reject
  apply Or.inl
  unfold appendixEAlgorithm9PairRejects
  apply Or.inl
  unfold appendixEAlgorithm9PairReject
  apply Or.inl
  simpa [appendixEAlgorithm9GlobalPairSamples,
    appendixEAlgorithm9GlobalPairSample] using h

theorem appendixEAlgorithm9GlobalColorDifferenceSharedSCReject_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t)
    (h : appendixEAlgorithm9GlobalColorDifferenceSharedSCReject T s) :
    appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T s := by
  unfold appendixEAlgorithm9GlobalColorDifferenceSharedSCReject
    appendixEAlgorithm9GlobalSharedSCReject at h
  change appendixEAlgorithm9SharedSCReject
      (fun W => T.colorDifference s.colorDifferenceAddress.a W) s.hadamard at h
  change s.hadamard.reject (T.colorDifference s.colorDifferenceAddress.a) at h
  unfold appendixEAlgorithm9GlobalReject appendixEAlgorithm9Reject
  apply Or.inl
  unfold appendixEAlgorithm9PairRejects
  apply Or.inr
  apply Or.inl
  unfold appendixEAlgorithm9PairReject
  apply Or.inl
  simpa [appendixEAlgorithm9GlobalPairSamples,
    appendixEAlgorithm9GlobalPairSample] using h

theorem appendixEAlgorithm9GlobalValiditySharedSCReject_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t)
    (h : appendixEAlgorithm9GlobalValiditySharedSCReject T s) :
    appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T s := by
  unfold appendixEAlgorithm9GlobalValiditySharedSCReject
    appendixEAlgorithm9GlobalSharedSCReject at h
  change appendixEAlgorithm9SharedSCReject
      (fun W => T.validityCertificate s.validityCertificateAddress.a W) s.hadamard at h
  change s.hadamard.reject
      (T.validityCertificate s.validityCertificateAddress.a) at h
  unfold appendixEAlgorithm9GlobalReject appendixEAlgorithm9Reject
  apply Or.inl
  unfold appendixEAlgorithm9PairRejects
  apply Or.inr
  apply Or.inr
  apply Or.inl
  unfold appendixEAlgorithm9PairReject
  apply Or.inl
  simpa [appendixEAlgorithm9GlobalPairSamples,
    appendixEAlgorithm9GlobalPairSample] using h

theorem appendixEAlgorithm9GlobalPropernessSharedSCReject_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t)
    (h : appendixEAlgorithm9GlobalPropernessSharedSCReject T s) :
    appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T s := by
  unfold appendixEAlgorithm9GlobalPropernessSharedSCReject
    appendixEAlgorithm9GlobalSharedSCReject at h
  change appendixEAlgorithm9SharedSCReject
      (fun W => T.propernessCertificate s.propernessCertificateAddress.a W) s.hadamard at h
  change s.hadamard.reject
      (T.propernessCertificate s.propernessCertificateAddress.a) at h
  unfold appendixEAlgorithm9GlobalReject appendixEAlgorithm9Reject
  apply Or.inl
  unfold appendixEAlgorithm9PairRejects
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inl
  simpa [appendixEAlgorithm9GlobalPairSamples,
    appendixEAlgorithm9GlobalPairSample] using h

/-- For the `chi` table: HadTest on an independent sample rejects the word read at the tape's
`chi` address with probability at most `12` times the rejection probability of Algorithm 9. -/
theorem appendixEAlgorithm9GlobalChiHadTest_eventProb_le_twelve_mul_globalReject
    [Fintype F] [Algebra (ZMod 2) F]
    [Nonempty (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t) :
    Probability.eventProb
        (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
            DegreeHadamardTestSample t 3 =>
          appendixEAlgorithm9HadTestReject
            (fun W => T.chi p.1.chiAddress.a W) p.2) ≤
      12 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
  letI : Fintype (Fin (c + 2) ↪ F) := Fintype.ofFinite _
  letI : Fintype (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t) :=
    appendixEAlgorithm9GlobalRestFintype m m1 c t
  have hfamily :=
    appendixEAlgorithm9HadTestReject_family_eventProb_le_twelve_mul_shared
      (A := AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)
      (fun r W => T.chi r.chiAddress.a W)
  calc
    Probability.eventProb
          (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              DegreeHadamardTestSample t 3 =>
            appendixEAlgorithm9HadTestReject
              (fun W => T.chi p.1.chiAddress.a W) p.2) ≤
        12 * Probability.eventProb
          (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              AppendixEAlgorithm9HadamardSample t =>
            appendixEAlgorithm9SharedSCReject
              (fun W => T.chi p.1.chiAddress.a W) p.2) := hfamily
    _ = 12 * Probability.eventProb
        (appendixEAlgorithm9GlobalChiSharedSCReject T) := by
      congr 1
      symm
      exact PCP.DFKRS.DHK.eventProb_comp_equiv
        (appendixEAlgorithm9GlobalSplitEquiv m m1 c t)
        (fun p => appendixEAlgorithm9SharedSCReject
          (fun W => T.chi p.1.chiAddress.a W) p.2)
    _ ≤ 12 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
      gcongr
      apply Probability.eventProb_mono
      intro s hs
      exact appendixEAlgorithm9GlobalChiSharedSCReject_subset_globalReject
        basis zeta H edgeIndicator T s hs

/-- For any table word `g` depending on the remaining tape coordinates, Algorithm 3's HadTest
on an independent sample rejects `g` with probability at most `12` times the probability that the
shared `SC` check of the global tape rejects it. -/
theorem appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_shared
    [Fintype F]
    [Nonempty (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)]
    (g : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t →
      DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb
        (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
            DegreeHadamardTestSample t 3 =>
          appendixEAlgorithm9HadTestReject (g p.1) p.2) ≤
      12 * Probability.eventProb
        (appendixEAlgorithm9GlobalSharedSCReject (F := F) (m := m)
          (m1 := m1) (c := c) (t := t) g) := by
  letI : Fintype (Fin (c + 2) ↪ F) := Fintype.ofFinite _
  letI : Fintype (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t) :=
    appendixEAlgorithm9GlobalRestFintype m m1 c t
  have hfamily :=
    appendixEAlgorithm9HadTestReject_family_eventProb_le_twelve_mul_shared
      (A := AppendixEAlgorithm9GlobalRest (F := F) m m1 c t) g
  calc
    Probability.eventProb
          (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              DegreeHadamardTestSample t 3 =>
            appendixEAlgorithm9HadTestReject (g p.1) p.2) ≤
        12 * Probability.eventProb
          (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              AppendixEAlgorithm9HadamardSample t =>
            appendixEAlgorithm9SharedSCReject (g p.1) p.2) := hfamily
    _ = 12 * Probability.eventProb
        (appendixEAlgorithm9GlobalSharedSCReject (F := F) (m := m)
          (m1 := m1) (c := c) (t := t) g) := by
      congr 1
      symm
      exact PCP.DFKRS.DHK.eventProb_comp_equiv
        (appendixEAlgorithm9GlobalSplitEquiv m m1 c t)
        (fun p => appendixEAlgorithm9SharedSCReject (g p.1) p.2)

/-- The bound of `appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_shared`, with the
shared `SC` event replaced by Algorithm 9's rejection event, assuming the former implies the
latter. It is applied to each of Algorithm 9's four pair tables. -/
theorem appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_globalReject_of_subset
    [Fintype F] [Algebra (ZMod 2) F]
    [Nonempty (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (g : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t →
      DegreeHadamardQuery t 3 → ZMod 2)
    (hsubset : ∀ s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t,
      appendixEAlgorithm9GlobalSharedSCReject (F := F) (m := m) (m1 := m1)
        (c := c) (t := t) g s →
      appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T s) :
    Probability.eventProb
        (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
            DegreeHadamardTestSample t 3 =>
          appendixEAlgorithm9HadTestReject (g p.1) p.2) ≤
      12 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
  have hfamily := appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_shared
    (F := F) (m := m) (m1 := m1) (c := c) (t := t) g
  calc
    Probability.eventProb
          (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              DegreeHadamardTestSample t 3 =>
            appendixEAlgorithm9HadTestReject (g p.1) p.2) ≤
        12 * Probability.eventProb
          (appendixEAlgorithm9GlobalSharedSCReject (F := F) (m := m)
            (m1 := m1) (c := c) (t := t) g) := hfamily
    _ ≤ 12 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
      gcongr
      apply Probability.eventProb_mono
      intro s hs
      exact hsubset s hs

/-- The event that Algorithm 3's HadTest rejects at least one of the four pair tables (`chi`,
`colorDifference`, `validityCertificate`, `propernessCertificate`), each read at its pair address
from the remaining tape coordinates. -/
def appendixEAlgorithm9GlobalPairHadTestReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t)
    (p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
      DegreeHadamardTestSample t 3) : Prop :=
  appendixEAlgorithm9HadTestReject
      (fun W => T.chi p.1.chiAddress.a W) p.2 ∨
    appendixEAlgorithm9HadTestReject
      (fun W => T.colorDifference p.1.colorDifferenceAddress.a W) p.2 ∨
    appendixEAlgorithm9HadTestReject
      (fun W => T.validityCertificate p.1.validityCertificateAddress.a W) p.2 ∨
    appendixEAlgorithm9HadTestReject
      (fun W => T.propernessCertificate p.1.propernessCertificateAddress.a W) p.2

/-- HadTest rejects one of the four pair tables with probability at most `48` times the rejection
probability of Algorithm 9 (four applications of the factor-`12` comparison and a union bound). -/
theorem appendixEAlgorithm9GlobalPairHadTestReject_eventProb_le_fortyEight_mul_globalReject
    [Fintype F] [Algebra (ZMod 2) F]
    [Nonempty (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (H : Finset F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (T : AppendixEAlgorithm10Tables (F := F) m m1 c t) :
    Probability.eventProb
        (appendixEAlgorithm9GlobalPairHadTestReject T) ≤
      48 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
  let A : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
      DegreeHadamardTestSample t 3 → Prop := fun p =>
    appendixEAlgorithm9HadTestReject
      (fun W => T.chi p.1.chiAddress.a W) p.2
  let B : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
      DegreeHadamardTestSample t 3 → Prop := fun p =>
    appendixEAlgorithm9HadTestReject
      (fun W => T.colorDifference p.1.colorDifferenceAddress.a W) p.2
  let C : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
      DegreeHadamardTestSample t 3 → Prop := fun p =>
    appendixEAlgorithm9HadTestReject
      (fun W => T.validityCertificate p.1.validityCertificateAddress.a W) p.2
  let D : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
      DegreeHadamardTestSample t 3 → Prop := fun p =>
    appendixEAlgorithm9HadTestReject
      (fun W => T.propernessCertificate p.1.propernessCertificateAddress.a W) p.2
  have hA := appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_globalReject_of_subset
    (F := F) (m := m) (m1 := m1) (c := c) (t := t) basis zeta H edgeIndicator T
    (fun r W => T.chi r.chiAddress.a W)
    (fun s hs => appendixEAlgorithm9GlobalChiSharedSCReject_subset_globalReject
      basis zeta H edgeIndicator T s hs)
  have hB := appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_globalReject_of_subset
    (F := F) (m := m) (m1 := m1) (c := c) (t := t) basis zeta H edgeIndicator T
    (fun r W => T.colorDifference r.colorDifferenceAddress.a W)
    (fun s hs => appendixEAlgorithm9GlobalColorDifferenceSharedSCReject_subset_globalReject
      basis zeta H edgeIndicator T s hs)
  have hC := appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_globalReject_of_subset
    (F := F) (m := m) (m1 := m1) (c := c) (t := t) basis zeta H edgeIndicator T
    (fun r W => T.validityCertificate r.validityCertificateAddress.a W)
    (fun s hs => appendixEAlgorithm9GlobalValiditySharedSCReject_subset_globalReject
      basis zeta H edgeIndicator T s hs)
  have hD := appendixEAlgorithm9Global_family_eventProb_le_twelve_mul_globalReject_of_subset
    (F := F) (m := m) (m1 := m1) (c := c) (t := t) basis zeta H edgeIndicator T
    (fun r W => T.propernessCertificate r.propernessCertificateAddress.a W)
    (fun s hs => appendixEAlgorithm9GlobalPropernessSharedSCReject_subset_globalReject
      basis zeta H edgeIndicator T s hs)
  have hu : Probability.eventProb (fun p => A p ∨ B p ∨ C p ∨ D p) ≤
      Probability.eventProb A + Probability.eventProb B + Probability.eventProb C + Probability.eventProb D := by
    calc
      Probability.eventProb (fun p => A p ∨ B p ∨ C p ∨ D p) ≤
          Probability.eventProb A + Probability.eventProb (fun p => B p ∨ C p ∨ D p) :=
        Probability.eventProb_or_le A (fun p => B p ∨ C p ∨ D p)
      _ ≤ Probability.eventProb A +
          (Probability.eventProb B + Probability.eventProb (fun p => C p ∨ D p)) := by
        gcongr
        exact Probability.eventProb_or_le B (fun p => C p ∨ D p)
      _ ≤ Probability.eventProb A +
          (Probability.eventProb B + (Probability.eventProb C + Probability.eventProb D)) := by
        gcongr
        exact Probability.eventProb_or_le C D
      _ = Probability.eventProb A + Probability.eventProb B + Probability.eventProb C + Probability.eventProb D := by
        ring
  have hsum : Probability.eventProb (fun p => A p ∨ B p ∨ C p ∨ D p) ≤
      48 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
    calc
      Probability.eventProb (fun p => A p ∨ B p ∨ C p ∨ D p) ≤
          Probability.eventProb A + Probability.eventProb B + Probability.eventProb C + Probability.eventProb D := hu
      _ ≤ 48 * Probability.eventProb
          (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T) := by
        dsimp [A, B, C, D] at hA hB hC hD ⊢
        linarith
  change Probability.eventProb (fun p => A p ∨ B p ∨ C p ∨ D p) ≤
      48 * Probability.eventProb
        (appendixEAlgorithm9GlobalReject basis zeta H edgeIndicator T)
  exact hsum

/-- A global-tape event that depends only on the Hadamard coordinate has the same probability as
the corresponding event for the Hadamard sample alone. -/
theorem appendixEAlgorithm9GlobalHadamard_eventProb_comp
    [Fintype F]
    [Nonempty (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)]
    (E : AppendixEAlgorithm9HadamardSample t → Prop) :
    Probability.eventProb
        (fun s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t =>
          E s.hadamard) =
      Probability.eventProb E := by
  letI : Fintype (Fin (c + 2) ↪ F) := Fintype.ofFinite _
  letI : Fintype (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t) :=
    appendixEAlgorithm9GlobalRestFintype m m1 c t
  calc
    Probability.eventProb
          (fun s : AppendixEAlgorithm9GlobalSample (F := F) m m1 c t =>
            E s.hadamard) =
        Probability.eventProb
          (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              AppendixEAlgorithm9HadamardSample t => E p.2) := by
      exact PCP.DFKRS.DHK.eventProb_comp_equiv
        (appendixEAlgorithm9GlobalSplitEquiv m m1 c t)
        (fun p => E p.2)
    _ = Probability.eventProb E := by
      calc
        Probability.eventProb
            (fun p : AppendixEAlgorithm9GlobalRest (F := F) m m1 c t ×
              AppendixEAlgorithm9HadamardSample t => E p.2) =
            Probability.eventProb
              (fun p : AppendixEAlgorithm9HadamardSample t ×
                AppendixEAlgorithm9GlobalRest (F := F) m m1 c t => E p.1) := by
          exact PCP.DFKRS.DHK.eventProb_comp_equiv
            (Equiv.prodComm
              (AppendixEAlgorithm9GlobalRest (F := F) m m1 c t)
              (AppendixEAlgorithm9HadamardSample t))
            (fun p => E p.1)
        _ = Probability.eventProb E := by
          exact PCP.DFKRS.DHK.eventProb_fst E

end

end
end PCP.ABSSW
