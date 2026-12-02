import Games.FeigeKilian.McKayWormald.DoubleLinks.Tail

/-!
# McKay--Wormald: the factorial multiplicity of double-link witnesses

A pairing in the event `rDoubleLinksInDistinctCells` is witnessed by an ordered family of `r`
double-link blocks, each prescribing two pairs between its two cells. Permuting the blocks of one
witness gives `r!` distinct witnesses (`doubleLinkFamilyWitness_card_ge_factorial`). Counting
(pairing, witness) incidences in two ways then bounds the probability of the event by the
number of ordered patterns times the probability of `2 r` prescribed pairs, divided by `r!`
(`doubleLinkFamilyPairingProbability_le_factorial`). The bound
`(4 d²)^r / r!` for `16 ≤ n d` and `8 r ≤ n d` is
`doubleLinkFamilyPairingProbability_le_factorial_regular_scale`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The permutation `σ` of the blocks, acting on the point indices of a double-link family. -/
def doubleLinkFamilyIndexPermute {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    DoubleLinkFamilyIndex r → DoubleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ => Sum.inl ⟨σ a, i⟩
  | Sum.inr ⟨a, i⟩ => Sum.inr ⟨σ a, i⟩

lemma doubleLinkFamilyIndexPermute_injective {r : ℕ}
    (σ : Equiv.Perm (Fin r)) :
    Function.Injective (doubleLinkFamilyIndexPermute σ) := by
  intro i j h
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hp : (σ i.1, i.2) = (σ j.1, j.2) := Sum.inl.inj h
          have hfirst : i.1 = j.1 := by
            apply σ.injective
            exact congrArg Prod.fst hp
          have hsecond : i.2 = j.2 := by
            have hs := congrArg (fun x => x.2) hp
            exact hs
          exact congrArg Sum.inl (Prod.ext hfirst hsecond)
      | inr j =>
          cases h
  | inr i =>
      cases j with
      | inl j =>
          cases h
      | inr j =>
          have hp : (σ i.1, i.2) = (σ j.1, j.2) := Sum.inr.inj h
          have hfirst : i.1 = j.1 := by
            apply σ.injective
            exact congrArg Prod.fst hp
          have hsecond : i.2 = j.2 := by
            have hs := congrArg (fun x => x.2) hp
            exact hs
          exact congrArg Sum.inr (Prod.ext hfirst hsecond)

lemma doubleLinkFamilyPointsRaw_permute {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (z : DoubleLinkFamilyData n d r)
    (i : DoubleLinkFamilyIndex r) :
    doubleLinkFamilyPointsRaw (fun a => z (σ a)) i =
      doubleLinkFamilyPointsRaw z (doubleLinkFamilyIndexPermute σ i) := by
  cases i <;> rfl

/-- Reordering the blocks of a double-link family pattern by `σ`. -/
def doubleLinkFamilyPermute {n d r : ℕ} (σ : Equiv.Perm (Fin r))
    (P : DoubleLinkFamilyPattern n d r) :
    DoubleLinkFamilyPattern n d r :=
  ⟨fun a => P.1 (σ a), by
    constructor
    · intro a
      exact P.2.1 (σ a)
    · intro i j hij
      apply doubleLinkFamilyIndexPermute_injective σ
      apply P.2.2
      calc
        doubleLinkFamilyPointsRaw P.1
              (doubleLinkFamilyIndexPermute σ i) =
            doubleLinkFamilyPointsRaw (fun a => P.1 (σ a)) i :=
          (doubleLinkFamilyPointsRaw_permute σ P.1 i).symm
        _ = doubleLinkFamilyPointsRaw (fun a => P.1 (σ a)) j := hij
        _ = doubleLinkFamilyPointsRaw P.1
              (doubleLinkFamilyIndexPermute σ j) :=
          doubleLinkFamilyPointsRaw_permute σ P.1 j⟩

lemma doubleLinkFamilyData_injective {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    Function.Injective P.1 := by
  intro a b hab
  have hp :
      doubleLinkFamilyPointsRaw P.1 (Sum.inl (a, (0 : Fin 2))) =
        doubleLinkFamilyPointsRaw P.1 (Sum.inl (b, (0 : Fin 2))) := by
    exact congrArg (fun z : DoubleLinkData n d =>
      (z.1.1, z.2.1 (0 : Fin 2))) hab
  exact congrArg Prod.fst (Sum.inl.inj (P.2.2 hp))

lemma doubleLinkFamilyPermute_injective {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    Function.Injective (fun σ : Equiv.Perm (Fin r) =>
      doubleLinkFamilyPermute σ P) := by
  intro σ τ h
  apply Equiv.ext
  intro a
  apply doubleLinkFamilyData_injective P
  exact congrFun (congrArg Subtype.val h) a

lemma doubleLinkFamilyPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : DoubleLinkFamilyPattern n d r}
    (hP : ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i)))
    (σ : Equiv.Perm (Fin r)) :
    ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints (doubleLinkFamilyPermute σ P)
        (Sum.inl (a, i))) =
        doubleLinkFamilyPoints (doubleLinkFamilyPermute σ P)
          (Sum.inr (a, i)) := by
  intro a i
  simpa [doubleLinkFamilyPermute, doubleLinkFamilyPoints,
    doubleLinkFamilyPointsRaw] using hP (σ a) i

/-- The double-link family patterns all of whose `2 r` prescribed pairs are pairs of `p`. -/
noncomputable def doubleLinkFamilyWitnessFinset {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Finset (DoubleLinkFamilyPattern n d r) := by
  classical
  exact (Finset.univ : Finset (DoubleLinkFamilyPattern n d r)).filter
    (fun P => ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i)))

/-- A pairing with one double-link witness has at least `r!` of them, obtained by reordering the
blocks. -/
theorem doubleLinkFamilyWitness_card_ge_factorial
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : ∃ P : DoubleLinkFamilyPattern n d r,
      ∀ a : Fin r, ∀ i : Fin 2,
        p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
          doubleLinkFamilyPoints P (Sum.inr (a, i))) :
    r.factorial ≤ (doubleLinkFamilyWitnessFinset (r := r) p).card := by
  rcases hevent with ⟨P, hP⟩
  let f : Equiv.Perm (Fin r) → doubleLinkFamilyWitnessFinset p := fun σ =>
    ⟨doubleLinkFamilyPermute σ P, by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, doubleLinkFamilyPermute_preserves_event hP σ⟩⟩
  have hf : Function.Injective f := by
    intro σ τ h
    apply doubleLinkFamilyPermute_injective P
    exact congrArg Subtype.val h
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_perm] using hcard

/-- The pairings containing an ordered family of `r` double-link blocks. -/
def doubleLinkFamilyEventType (n d r : ℕ) :=
  {p : FinitePairingOn (Fin n × Fin d) //
    rDoubleLinksInDistinctCells (r := r) p}

noncomputable instance doubleLinkFamilyEventTypeFintype
    (n d r : ℕ) : Fintype (doubleLinkFamilyEventType n d r) := by
  unfold doubleLinkFamilyEventType
  infer_instance

/-- The double-link family patterns witnessed by `p`, as a type. -/
def doubleLinkFamilyWitnessType {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {P : DoubleLinkFamilyPattern n d r //
    ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i))}

noncomputable instance doubleLinkFamilyWitnessTypeFintype
    (n d r : ℕ) (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (doubleLinkFamilyWitnessType (r := r) p) := by
  unfold doubleLinkFamilyWitnessType
  infer_instance

/-- The witness type of `p` agrees with the witness finset of `p`. -/
noncomputable def doubleLinkFamilyWitnessTypeEquiv
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    doubleLinkFamilyWitnessType (r := r) p ≃
      {P // P ∈ doubleLinkFamilyWitnessFinset (r := r) p} where
  toFun P :=
    ⟨P.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩⟩
  invFun P :=
    ⟨P.1, (Finset.mem_filter.mp P.2).2⟩
  left_inv P := by
    apply Subtype.ext
    rfl
  right_inv P := by
    apply Subtype.ext
    rfl

theorem doubleLinkFamilyWitnessType_card_eq_finset_card
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (doubleLinkFamilyWitnessType (r := r) p) =
      (doubleLinkFamilyWitnessFinset (r := r) p).card := by
  rw [Fintype.card_congr (doubleLinkFamilyWitnessTypeEquiv p)]
  simp

/-- Swapping the order of the incidence pairs (pairing in the event, pattern witnessed by it). -/
noncomputable def doubleLinkFamilyWitnessIncidenceEquiv (n d r : ℕ) :
  (Σ p : doubleLinkFamilyEventType n d r,
      doubleLinkFamilyWitnessType (r := r) p.1) ≃
      (Σ P : DoubleLinkFamilyPattern n d r,
        {p : doubleLinkFamilyEventType n d r //
          ∀ a : Fin r, ∀ i : Fin 2,
            p.1.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
              doubleLinkFamilyPoints P (Sum.inr (a, i))}) where
  toFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

/-- The pairings in the event that witness a given pattern `P` are exactly the extensions of the
partial pairing prescribed by `P`. -/
noncomputable def doubleLinkFamilyExtensionFiberEquiv
    {n d r : ℕ} (P : DoubleLinkFamilyPattern n d r) :
    {p : doubleLinkFamilyEventType n d r //
        ∀ a : Fin r, ∀ i : Fin 2,
          p.1.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
            doubleLinkFamilyPoints P (Sum.inr (a, i))} ≃
      pairingExtensions (doubleLinkFamilyPartialPairing P) where
  toFun p :=
    ⟨p.1.1, (doubleLinkFamilySemanticExtension_iff_pairingExtends).mp p.2⟩
  invFun q :=
    ⟨⟨q.1, ⟨P, (doubleLinkFamilySemanticExtension_iff_pairingExtends).mpr q.2⟩⟩,
      (doubleLinkFamilySemanticExtension_iff_pairingExtends).mpr q.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem doubleLinkFamilyIncidence_card_ge_factorial
    (n d r : ℕ) :
    r.factorial * Fintype.card (doubleLinkFamilyEventType n d r) ≤
      Fintype.card (Σ p : doubleLinkFamilyEventType n d r,
        doubleLinkFamilyWitnessType (r := r) p.1) := by
  have hsum :
      ∑ p : doubleLinkFamilyEventType n d r, r.factorial ≤
        ∑ p : doubleLinkFamilyEventType n d r,
          Fintype.card (doubleLinkFamilyWitnessType (r := r) p.1) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := doubleLinkFamilyWitness_card_ge_factorial (p := p.1) p.2
    rw [doubleLinkFamilyWitnessType_card_eq_finset_card]
    exact h
  calc
    r.factorial * Fintype.card (doubleLinkFamilyEventType n d r) =
        ∑ p : doubleLinkFamilyEventType n d r, r.factorial := by
      simp [Nat.mul_comm]
    _ ≤ ∑ p : doubleLinkFamilyEventType n d r,
          Fintype.card (doubleLinkFamilyWitnessType (r := r) p.1) := hsum
    _ = Fintype.card (Σ p : doubleLinkFamilyEventType n d r,
        doubleLinkFamilyWitnessType (r := r) p.1) := by
      rw [Fintype.card_sigma]

theorem doubleLinkFamilyIncidence_card_eq_extension_sum
    (n d r : ℕ) :
    Fintype.card (Σ p : doubleLinkFamilyEventType n d r,
        doubleLinkFamilyWitnessType (r := r) p.1) =
      ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (doubleLinkFamilyPartialPairing P)) := by
  calc
    Fintype.card (Σ p : doubleLinkFamilyEventType n d r,
        doubleLinkFamilyWitnessType (r := r) p.1) =
        Fintype.card (Σ P : DoubleLinkFamilyPattern n d r,
          {p : doubleLinkFamilyEventType n d r //
            ∀ a : Fin r, ∀ i : Fin 2,
              p.1.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
                doubleLinkFamilyPoints P (Sum.inr (a, i))}) :=
      Fintype.card_congr (doubleLinkFamilyWitnessIncidenceEquiv n d r)
    _ = ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card {p : doubleLinkFamilyEventType n d r //
          ∀ a : Fin r, ∀ i : Fin 2,
            p.1.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
              doubleLinkFamilyPoints P (Sum.inr (a, i))} := by
      rw [Fintype.card_sigma]
    _ = ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (doubleLinkFamilyPartialPairing P)) := by
      apply Finset.sum_congr rfl
      intro P hP
      exact Fintype.card_congr (doubleLinkFamilyExtensionFiberEquiv P)

/-- `r!` times the number of pairings in the event is at most the total number of extensions of
the partial pairings prescribed by all patterns. -/
theorem doubleLinkFamilyExtension_sum_card_ge_factorial
    (n d r : ℕ) :
    r.factorial * Fintype.card (doubleLinkFamilyEventType n d r) ≤
      ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (doubleLinkFamilyPartialPairing P)) := by
  calc
    r.factorial * Fintype.card (doubleLinkFamilyEventType n d r) ≤
        Fintype.card (Σ p : doubleLinkFamilyEventType n d r,
          doubleLinkFamilyWitnessType (r := r) p.1) :=
      doubleLinkFamilyIncidence_card_ge_factorial n d r
    _ = ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (doubleLinkFamilyPartialPairing P)) :=
      doubleLinkFamilyIncidence_card_eq_extension_sum n d r

/-- The pairings in the event are the union of the extension sets of all patterns. -/
noncomputable def doubleLinkFamilyPairingCarrierEquiv (n d r : ℕ) :
    {p : FinitePairingOn (Fin n × Fin d) //
      rDoubleLinksInDistinctCells (r := r) p} ≃
      pairingExtensionUnion (doubleLinkFamilyPatternFinset n d r) where
  toFun p :=
    ⟨p.1, (rDoubleLinksInDistinctCells_iff_pairingExtensionUnion p.1).mp p.2⟩
  invFun p :=
    ⟨p.1, (rDoubleLinksInDistinctCells_iff_pairingExtensionUnion p.1).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The probability that a uniformly random pairing contains an ordered family of `r` double-link
blocks. -/
def doubleLinkFamilyPairingProbability (n d r : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      rDoubleLinksInDistinctCells (r := r) p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- The probability that a uniformly random pairing extends some double-link family pattern. -/
def doubleLinkFamilyPatternProbability (n d r : ℕ) : ℝ :=
  pairingExtensionUnionProbability (doubleLinkFamilyPatternFinset n d r)

theorem doubleLinkFamilyPairingProbability_eq_patternProbability (n d r : ℕ) :
    doubleLinkFamilyPairingProbability n d r =
      doubleLinkFamilyPatternProbability n d r := by
  unfold doubleLinkFamilyPairingProbability doubleLinkFamilyPatternProbability
    pairingExtensionUnionProbability
  rw [Fintype.card_congr (doubleLinkFamilyPairingCarrierEquiv n d r)]

lemma doubleLinkFamilyPattern_card_le (n d r : ℕ) :
    Fintype.card (DoubleLinkFamilyPattern n d r) ≤
      (n * n * d ^ 2 * d ^ 2) ^ r := by
  calc
    Fintype.card (DoubleLinkFamilyPattern n d r) ≤
        Fintype.card (DoubleLinkFamilyData n d r) :=
      Fintype.card_subtype_le _
    _ = (n * n * d ^ 2 * d ^ 2) ^ r := by
      change Fintype.card (Fin r → DoubleLinkData n d) =
        (n * n * d ^ 2 * d ^ 2) ^ r
      rw [Fintype.card_fun]
      simp [DoubleLinkData, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The probability of `r` double-link blocks is at most the number `(n² d⁴)^r` of patterns times
`(1 / (2 (n d / 2 - 2 r)))^(2 r)`, divided by `r!`, when `n d` is even and `2 r < n d / 2`. -/
theorem doubleLinkFamilyPairingProbability_le_factorial
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 2 * r) :
    doubleLinkFamilyPairingProbability n d r ≤
      ((((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r)) /
        (r.factorial : ℝ) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := doubleLinkFamilyExtension_sum_card_ge_factorial n d r
  have hincR :
      ((r.factorial : ℕ) : ℝ) *
          (Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) ≤
        ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) := by
    exact_mod_cast hinc
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hposM : 0 < M - 2 * r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    calc
      ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : DoubleLinkFamilyPattern n d r,
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (doubleLinkFamilyPartialPairing P).support.card = 2 * (2 * r) := by
          change (doubleLinkFamilySupport P).card = 2 * (2 * r)
          rw [doubleLinkFamilySupport_card P]
          ring
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (doubleLinkFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
        simp
  have hpattern :
      Fintype.card (DoubleLinkFamilyPattern n d r) ≤
        (n * n * d ^ 2 * d ^ 2) ^ r :=
    doubleLinkFamilyPattern_card_le n d r
  have hpatternR :
      (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) ≤
        ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    positivity
  have hsumProb' :
      ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    calc
      ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := hsumProb
      _ ≤ ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) *
          ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) *
            ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) *
              ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) *
                (Fintype.card (doubleLinkFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : DoubleLinkFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : DoubleLinkFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n d r ≤
        ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    simpa [doubleLinkFamilyPairingProbability,
      doubleLinkFamilyEventType] using hnormalized
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  apply (le_div_iff₀ hfactorial).2
  simpa [M, mul_comm] using hnormalized'

/-- For `n > 0`, `n d` even, `16 ≤ n d` and `8 r ≤ n d`, the probability of `r` double-link
blocks is at most `(4 d²)^r / r!`. -/
theorem doubleLinkFamilyPairingProbability_le_factorial_regular_scale
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 8 * r ≤ n * d) :
    doubleLinkFamilyPairingProbability n d r ≤
      (4 * (d : ℝ) ^ 2) ^ r / (r.factorial : ℝ) := by
  have hpos : 0 < n * d / 2 - 2 * r := by
    omega
  have hbase := doubleLinkFamilyPairingProbability_le_factorial hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 2 * r) := by
    omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r) ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (2 * r) := by
    have hMnat : 0 < n * d / 2 := by
      omega
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv (2 * r)
  have hcard :
      ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r ≥ 0 := by
    positivity
  have hhalfNat : 2 * (n * d / 2) = n * d := by
    omega
  have hhalf :
      (2 : ℝ) * ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hhalfNat
  have hM_eq :
      ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) / 2 := by
    linarith [hhalf]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hscale :
      ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r) ≤
        (4 * (d : ℝ) ^ 2) ^ r := by
    calc
      ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r) ≤
          ((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (2 * r) := by
        exact mul_le_mul_of_nonneg_left hpow hcard
      _ = (4 * (d : ℝ) ^ 2) ^ r := by
        rw [pow_mul]
        rw [← mul_pow]
        norm_num [Nat.cast_mul, Nat.cast_pow]
        rw [hM_eq]
        field_simp [hnreal]
        ring
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  calc
    doubleLinkFamilyPairingProbability n d r ≤
        ((((n * n * d ^ 2 * d ^ 2 : ℕ) : ℝ) ^ r) *
            (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r)) /
          (r.factorial : ℝ) := hbase
    _ ≤ (4 * (d : ℝ) ^ 2) ^ r / (r.factorial : ℝ) :=
      div_le_div_of_nonneg_right hscale (le_of_lt hfactorial)

end
end
end Games.FeigeKilian
