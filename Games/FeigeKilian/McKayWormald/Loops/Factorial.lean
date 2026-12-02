import Games.FeigeKilian.McKayWormald.Loops.Tail

/-!
# McKay--Wormald: factorial multiplicity of loop families

In the proof of Lemma 3.2 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), the probability that a random `d`-regular pairing has `r` loops is
bounded by counting ordered families of `r` loops. A loop-family pattern is ordered by its
`Fin r` coordinate, so every pairing containing `r` loops is witnessed by at least `r!` ordered
patterns (`loopFamilyWitness_card_ge_factorial`). Dividing the prescribed-pair estimate by this
multiplicity gives `loopFamilyPairingProbability_le_factorial`:
`P(r loops) ≤ (n (d choose 2))^r (1 / (2(nd/2 - r)))^r / r!`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Reindex the blocks of a loop family by a permutation. -/
def loopFamilyIndexPermute {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    LoopFamilyIndex r → LoopFamilyIndex r
  | Sum.inl a => Sum.inl (σ a)
  | Sum.inr a => Sum.inr (σ a)

lemma loopFamilyIndexPermute_injective {r : ℕ}
    (σ : Equiv.Perm (Fin r)) :
    Function.Injective (loopFamilyIndexPermute σ) := by
  intro i j h
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          exact congrArg Sum.inl (σ.injective (Sum.inl.inj h))
      | inr j =>
          cases h
  | inr i =>
      cases j with
      | inl j =>
          cases h
      | inr j =>
          exact congrArg Sum.inr (σ.injective (Sum.inr.inj h))

lemma loopFamilyPointsRaw_permute {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (z : LoopFamilyData n d r)
    (i : LoopFamilyIndex r) :
    loopFamilyPointsRaw (fun a => z (σ a)) i =
      loopFamilyPointsRaw z (loopFamilyIndexPermute σ i) := by
  cases i <;> rfl

/-- The pattern obtained by permuting the ordered loop blocks. -/
def loopFamilyPermute {n d r : ℕ} (σ : Equiv.Perm (Fin r))
    (P : LoopFamilyPattern n d r) :
    LoopFamilyPattern n d r :=
  ⟨fun a => P.1 (σ a), by
    constructor
    · intro a
      exact P.2.1 (σ a)
    · intro i j hij
      apply loopFamilyIndexPermute_injective σ
      apply P.2.2
      calc
        loopFamilyPointsRaw P.1
              (loopFamilyIndexPermute σ i) =
            loopFamilyPointsRaw (fun a => P.1 (σ a)) i :=
          (loopFamilyPointsRaw_permute σ P.1 i).symm
        _ = loopFamilyPointsRaw (fun a => P.1 (σ a)) j := hij
        _ = loopFamilyPointsRaw P.1
              (loopFamilyIndexPermute σ j) :=
          loopFamilyPointsRaw_permute σ P.1 j⟩

lemma loopFamilyIndex_points {n d r : ℕ}
    (P : LoopFamilyPattern n d r)
    (i : LoopFamilyIndex r) :
    loopFamilyIndex P
        (⟨loopFamilyPoints P i, loopFamilyPoints_mem_support P i⟩ :
          loopFamilySupport P) = i := by
  apply loopFamilyPoints_injective P
  exact loopFamilyIndex_spec P
    (⟨loopFamilyPoints P i, loopFamilyPoints_mem_support P i⟩ :
      loopFamilySupport P)

lemma loopFamilyData_injective {n d r : ℕ}
    (P : LoopFamilyPattern n d r) :
    Function.Injective P.1 := by
  intro a b hab
  have hp :
      loopFamilyPointsRaw P.1 (Sum.inl a) =
        loopFamilyPointsRaw P.1 (Sum.inl b) := by
    exact congrArg (fun z : Fin n × (Fin d × Fin d) =>
      (z.1, z.2.1)) hab
  exact Sum.inl.inj (P.2.2 hp)

lemma loopFamilyPermute_injective {n d r : ℕ}
    (P : LoopFamilyPattern n d r) :
    Function.Injective (fun σ : Equiv.Perm (Fin r) =>
      loopFamilyPermute σ P) := by
  intro σ τ h
  apply Equiv.ext
  intro a
  apply loopFamilyData_injective P
  exact congrFun (congrArg Subtype.val h) a

/-- The pairing `p` contains the `r` loops of the pattern `P`: for each `a`, the two ports of the
`a`-th loop are paired by `p`. -/
def loopFamilySemanticExtension {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (P : LoopFamilyPattern n d r) : Prop :=
  ∀ a : Fin r,
    p.val (loopFamilyPoints P (Sum.inl a)) =
      loopFamilyPoints P (Sum.inr a)

lemma loopFamilyExtension_at {n d r : ℕ}
    {P : LoopFamilyPattern n d r}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hP : pairingExtends (loopFamilyPartialPairing P) p)
    (i : LoopFamilyIndex r) :
    p.val (loopFamilyPoints P i) =
      loopFamilyPoints P (loopFamilyMateIndex i) := by
  have h := hP ⟨loopFamilyPoints P i,
    loopFamilyPoints_mem_support P i⟩
  simpa [loopFamilyPartialPairing, loopFamilyMateOnSupport,
    loopFamilyIndex_points] using h

lemma loopFamilySemanticExtension_iff_pairingExtends
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    {P : LoopFamilyPattern n d r} :
    loopFamilySemanticExtension p P ↔
      pairingExtends (loopFamilyPartialPairing P) p := by
  constructor
  · intro hP
    have hAll : ∀ i : LoopFamilyIndex r,
        p.val (loopFamilyPoints P i) =
          loopFamilyPoints P (loopFamilyMateIndex i) := by
      intro i
      cases i with
      | inl x =>
          exact hP x
      | inr x =>
          have h := p.property.1
            (loopFamilyPoints P (Sum.inl x))
          rw [hP x] at h
          exact h
    intro x
    have hx := hAll (loopFamilyIndex P x)
    rw [← loopFamilyIndex_spec P x]
    simpa [loopFamilyPartialPairing, loopFamilyMateOnSupport] using hx
  · intro hP a
    have h := loopFamilyExtension_at hP (Sum.inl a)
    simpa [loopFamilyMateIndex] using h

lemma loopFamilyPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : LoopFamilyPattern n d r}
    (hP : loopFamilySemanticExtension p P)
    (σ : Equiv.Perm (Fin r)) :
    loopFamilySemanticExtension p (loopFamilyPermute σ P) := by
  intro a
  simpa [loopFamilyPermute, loopFamilyPoints,
    loopFamilyPointsRaw] using hP (σ a)

/-- The ordered loop-family patterns whose loops are all contained in the pairing `p`. -/
noncomputable def loopFamilyWitnessFinset {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Finset (LoopFamilyPattern n d r) := by
  classical
  exact (Finset.univ : Finset (LoopFamilyPattern n d r)).filter
    (loopFamilySemanticExtension p)

/-- If `p` contains the loops of some ordered pattern of `r` loops, then at least `r!` ordered
patterns have their loops in `p` (the reorderings of one of them). -/
theorem loopFamilyWitness_card_ge_factorial
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : ∃ P : LoopFamilyPattern n d r,
      loopFamilySemanticExtension p P) :
    r.factorial ≤ (loopFamilyWitnessFinset (r := r) p).card := by
  rcases hevent with ⟨P, hP⟩
  let f : Equiv.Perm (Fin r) → loopFamilyWitnessFinset p := fun σ =>
    ⟨loopFamilyPermute σ P, by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, loopFamilyPermute_preserves_event hP σ⟩⟩
  have hf : Function.Injective f := by
    intro σ τ h
    apply loopFamilyPermute_injective P
    exact congrArg Subtype.val h
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_perm] using hcard

/-! ## Incidence count

Counting pairs (pairing, ordered pattern) to divide the ordered witness count by the factorial
multiplicity. -/

/-- The pairing `p` contains `r` loops at distinct ports: some ordered loop-family pattern has all
its loops in `p`. -/
def rLoopPairsInDistinctPorts {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ P : LoopFamilyPattern n d r,
    loopFamilySemanticExtension p P

/-- The pairings on `Fin n × Fin d` containing `r` loops at distinct ports. -/
def loopFamilyEventType (n d r : ℕ) :=
  {p : FinitePairingOn (Fin n × Fin d) //
    rLoopPairsInDistinctPorts (r := r) p}

noncomputable instance loopFamilyEventTypeFintype
    (n d r : ℕ) : Fintype (loopFamilyEventType n d r) := by
  unfold loopFamilyEventType
  infer_instance

/-- The ordered loop-family patterns whose loops are all contained in `p`, as a subtype. -/
def loopFamilyWitnessType {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {P : LoopFamilyPattern n d r //
    loopFamilySemanticExtension p P}

noncomputable instance loopFamilyWitnessTypeFintype
    (n d r : ℕ) (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (loopFamilyWitnessType (r := r) p) := by
  unfold loopFamilyWitnessType
  infer_instance

/-- `loopFamilyWitnessType p` is equivalent to the finset `loopFamilyWitnessFinset p`. -/
noncomputable def loopFamilyWitnessTypeEquiv
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    loopFamilyWitnessType (r := r) p ≃
      {P // P ∈ loopFamilyWitnessFinset (r := r) p} where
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

theorem loopFamilyWitnessType_card_eq_finset_card
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (loopFamilyWitnessType (r := r) p) =
      (loopFamilyWitnessFinset (r := r) p).card := by
  rw [Fintype.card_congr (loopFamilyWitnessTypeEquiv p)]
  simp

/-- Swapping the order of the double sum over (pairing, ordered pattern) incidences. -/
noncomputable def loopFamilyWitnessIncidenceEquiv (n d r : ℕ) :
  (Σ p : loopFamilyEventType n d r,
      loopFamilyWitnessType (r := r) p.1) ≃
      (Σ P : LoopFamilyPattern n d r,
        {p : loopFamilyEventType n d r //
          loopFamilySemanticExtension p.1 P}) where
  toFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

/-- The pairings of the event whose loops include those of `P` are the extensions of the partial
pairing `loopFamilyPartialPairing P`. -/
noncomputable def loopFamilyExtensionFiberEquiv
    {n d r : ℕ} (P : LoopFamilyPattern n d r) :
    {p : loopFamilyEventType n d r //
        loopFamilySemanticExtension p.1 P} ≃
      pairingExtensions (loopFamilyPartialPairing P) where
  toFun p :=
    ⟨p.1.1, (loopFamilySemanticExtension_iff_pairingExtends).mp p.2⟩
  invFun q :=
    ⟨⟨q.1, ⟨P, (loopFamilySemanticExtension_iff_pairingExtends).mpr q.2⟩⟩,
      (loopFamilySemanticExtension_iff_pairingExtends).mpr q.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

/-- Each pairing of the event has at least `r!` witnesses, so the incidence count is at least
`r!` times the size of the event. -/
theorem loopFamilyIncidence_card_ge_factorial
    (n d r : ℕ) :
    r.factorial * Fintype.card (loopFamilyEventType n d r) ≤
      Fintype.card (Σ p : loopFamilyEventType n d r,
        loopFamilyWitnessType (r := r) p.1) := by
  have hsum :
      ∑ p : loopFamilyEventType n d r, r.factorial ≤
        ∑ p : loopFamilyEventType n d r,
          Fintype.card (loopFamilyWitnessType (r := r) p.1) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := loopFamilyWitness_card_ge_factorial (p := p.1) p.2
    rw [loopFamilyWitnessType_card_eq_finset_card]
    exact h
  calc
    r.factorial * Fintype.card (loopFamilyEventType n d r) =
        ∑ p : loopFamilyEventType n d r, r.factorial := by
      simp [Nat.mul_comm]
    _ ≤ ∑ p : loopFamilyEventType n d r,
          Fintype.card (loopFamilyWitnessType (r := r) p.1) := hsum
    _ = Fintype.card (Σ p : loopFamilyEventType n d r,
        loopFamilyWitnessType (r := r) p.1) := by
      rw [Fintype.card_sigma]

theorem loopFamilyIncidence_card_eq_extension_sum
    (n d r : ℕ) :
    Fintype.card (Σ p : loopFamilyEventType n d r,
        loopFamilyWitnessType (r := r) p.1) =
      ∑ P : LoopFamilyPattern n d r,
        Fintype.card (pairingExtensions (loopFamilyPartialPairing P)) := by
  calc
    Fintype.card (Σ p : loopFamilyEventType n d r,
        loopFamilyWitnessType (r := r) p.1) =
        Fintype.card (Σ P : LoopFamilyPattern n d r,
          {p : loopFamilyEventType n d r //
            loopFamilySemanticExtension p.1 P}) :=
      Fintype.card_congr (loopFamilyWitnessIncidenceEquiv n d r)
    _ = ∑ P : LoopFamilyPattern n d r,
        Fintype.card {p : loopFamilyEventType n d r //
          loopFamilySemanticExtension p.1 P} := by
      rw [Fintype.card_sigma]
    _ = ∑ P : LoopFamilyPattern n d r,
        Fintype.card (pairingExtensions (loopFamilyPartialPairing P)) := by
      apply Finset.sum_congr rfl
      intro P hP
      exact Fintype.card_congr (loopFamilyExtensionFiberEquiv P)

/-- `r!` times the number of pairings with `r` loops is at most the sum over ordered patterns of the
number of extensions of the pattern. -/
theorem loopFamilyExtension_sum_card_ge_factorial
    (n d r : ℕ) :
    r.factorial * Fintype.card (loopFamilyEventType n d r) ≤
      ∑ P : LoopFamilyPattern n d r,
        Fintype.card (pairingExtensions (loopFamilyPartialPairing P)) := by
  calc
    r.factorial * Fintype.card (loopFamilyEventType n d r) ≤
        Fintype.card (Σ p : loopFamilyEventType n d r,
          loopFamilyWitnessType (r := r) p.1) :=
      loopFamilyIncidence_card_ge_factorial n d r
    _ = ∑ P : LoopFamilyPattern n d r,
        Fintype.card (pairingExtensions (loopFamilyPartialPairing P)) :=
      loopFamilyIncidence_card_eq_extension_sum n d r

theorem rLoopPairsInDistinctPorts_iff_pairingExtensionUnion
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    rLoopPairsInDistinctPorts (r := r) p ↔
      ∃ q : loopFamilyPatternFinset n d r,
        pairingExtends q.1 p := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨⟨loopFamilyPartialPairing P,
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩⟩,
      (loopFamilySemanticExtension_iff_pairingExtends).mp hP⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_image.mp q.2 with ⟨P, -, hqeq⟩
    refine ⟨P, ?_⟩
    apply (loopFamilySemanticExtension_iff_pairingExtends).mpr
    rw [hqeq]
    exact hq

/-- The equivalence between pairings with `r` loops at distinct ports and the union of the
pattern extension events. -/
noncomputable def loopFamilyPairingCarrierEquiv (n d r : ℕ) :
    {p : FinitePairingOn (Fin n × Fin d) //
      rLoopPairsInDistinctPorts (r := r) p} ≃
      pairingExtensionUnion (loopFamilyPatternFinset n d r) where
  toFun p :=
    ⟨p.1, (rLoopPairsInDistinctPorts_iff_pairingExtensionUnion p.1).mp p.2⟩
  invFun p :=
    ⟨p.1, (rLoopPairsInDistinctPorts_iff_pairingExtensionUnion p.1).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The probability that a uniform random pairing on `Fin n × Fin d` contains `r` loops at distinct
ports. -/
def loopFamilyPairingProbability (n d r : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      rLoopPairsInDistinctPorts (r := r) p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- The probability that a uniform random pairing extends some ordered loop-family pattern. -/
def loopFamilyPatternProbability (n d r : ℕ) : ℝ :=
  pairingExtensionUnionProbability (loopFamilyPatternFinset n d r)

theorem loopFamilyPairingProbability_eq_patternProbability (n d r : ℕ) :
    loopFamilyPairingProbability n d r =
      loopFamilyPatternProbability n d r := by
  unfold loopFamilyPairingProbability loopFamilyPatternProbability
    pairingExtensionUnionProbability
  rw [Fintype.card_congr (loopFamilyPairingCarrierEquiv n d r)]

/-- There are at most `(n (d choose 2))^r` ordered loop-family patterns. -/
lemma loopFamilyPattern_card_le (n d r : ℕ) :
    Fintype.card (LoopFamilyPattern n d r) ≤
      (n * Nat.choose d 2) ^ r := by
  let S := {x : Fin d × Fin d // x.1 < x.2}
  let g : S → {z : Sym2 (Fin d) // ¬z.IsDiag} := fun x =>
    ⟨s(x.1.1, x.1.2), by
      rw [Sym2.mk_isDiag_iff]
      exact ne_of_lt x.2⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hxy' : s(x.1.1, x.1.2) = s(y.1.1, y.1.2) :=
      congrArg Subtype.val hxy
    rw [Sym2.eq_iff] at hxy'
    rcases hxy' with hxy' | hxy'
    · apply Subtype.ext
      apply Prod.ext
      · exact hxy'.1
      · exact hxy'.2
    · exfalso
      have hlt : x.1.1 < x.1.2 := x.2
      have hlt' : x.1.2 < x.1.1 := by
        rw [hxy'.2, hxy'.1]
        exact y.2
      exact (lt_asymm hlt hlt')
  have hS : Fintype.card S ≤ Nat.choose d 2 := by
    calc
      Fintype.card S ≤ Fintype.card {z : Sym2 (Fin d) // ¬z.IsDiag} :=
        Fintype.card_le_of_injective g hg
      _ = Nat.choose d 2 := by
        simpa [S] using (Sym2.card_subtype_not_diag (α := Fin d))
  let f : LoopFamilyPattern n d r →
      (Fin r → (Fin n × S)) := fun P a =>
    ((P.1 a).1, ⟨(P.1 a).2, P.2.1 a⟩)
  have hf : Function.Injective f := by
    intro P Q hPQ
    apply Subtype.ext
    funext a
    have hcell : (P.1 a).1 = (Q.1 a).1 := by
      simpa [f] using congrArg Prod.fst (congrFun hPQ a)
    have hports : (P.1 a).2 = (Q.1 a).2 := by
      have hs := congrArg (fun z : Fin n × S => (z.2).1) (congrFun hPQ a)
      simpa [f] using hs
    exact Prod.ext hcell hports
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card (LoopFamilyPattern n d r) ≤
        Fintype.card (Fin r → (Fin n × S)) := hcard
    _ = Fintype.card (Fin n × S) ^ r := by
      rw [Fintype.card_fun]
      simp only [Fintype.card_fin]
    _ = (Fintype.card (Fin n) * Fintype.card S) ^ r := by
      rw [Fintype.card_prod]
    _ ≤ (n * Nat.choose d 2) ^ r := by
      apply Nat.pow_le_pow_left
      rw [Fintype.card_fin]
      exact Nat.mul_le_mul_left n hS

/-- The probability of `r` loops at distinct ports is at most
`(n (d choose 2))^r (1 / (2(nd/2 - r)))^r / r!`. -/
theorem loopFamilyPairingProbability_le_factorial
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - r) :
    loopFamilyPairingProbability n d r ≤
      ((((n * Nat.choose d 2 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) ^ r) /
        (r.factorial : ℝ) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := loopFamilyExtension_sum_card_ge_factorial n d r
  have hincR :
      ((r.factorial : ℕ) : ℝ) *
          (Fintype.card (loopFamilyEventType n d r) : ℝ) ≤
        ∑ P : LoopFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) := by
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
  have hposM : 0 < M - r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : LoopFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (LoopFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
    calc
      ∑ P : LoopFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : LoopFamilyPattern n d r,
            (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (loopFamilyPartialPairing P).support.card = 2 * r := by
          change (loopFamilySupport P).card = 2 * r
          exact loopFamilySupport_card P
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (loopFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (LoopFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
        simp
  have hpattern :
      Fintype.card (LoopFamilyPattern n d r) ≤
        (n * Nat.choose d 2) ^ r :=
    loopFamilyPattern_card_le n d r
  have hpatternR :
      (Fintype.card (LoopFamilyPattern n d r) : ℝ) ≤
        ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
    positivity
  have hsumProb' :
      ∑ P : LoopFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
    calc
      ∑ P : LoopFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (LoopFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := hsumProb
      _ ≤ ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) *
          ((Fintype.card (loopFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) *
            ((Fintype.card (loopFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : LoopFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) *
              ((Fintype.card (loopFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) *
                (Fintype.card (loopFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : LoopFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (loopFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : LoopFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (loopFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) *
          loopFamilyPairingProbability n d r ≤
        ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - r) : ℕ) : ℝ)) ^ r := by
    simpa [loopFamilyPairingProbability, loopFamilyEventType,
      rLoopPairsInDistinctPorts] using hnormalized
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  apply (le_div_iff₀ hfactorial).2
  simpa [M, mul_comm] using hnormalized'

end
end
end Games.FeigeKilian
