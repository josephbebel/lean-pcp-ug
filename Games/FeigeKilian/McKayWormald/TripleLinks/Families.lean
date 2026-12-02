import Games.FeigeKilian.McKayWormald.TripleLinks.Patterns

/-!
# McKay–Wormald: several triple-link patterns

Lemma 3.2 of McKay–Wormald ("Asymptotic enumeration by degree sequence of graphs with degrees
`o(n^(1/2))`") also truncates the number of triple links.  This file defines the finite family of
`r` triple-link patterns, in which cells may be shared but all `6 r` prescribed ports are distinct,
and proves the union bound for the event `rTripleLinksInDistinctPorts` that a pairing contains such
a family.  At the regular scale the bound is `(8 d³ / n)^r`
(`tripleLinkFamilyPairingProbability_le_regular_scale`); the threshold `N₃` is chosen afterwards,
in `Games.FeigeKilian.McKayWormald.TripleLinks.N3`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Indices of the `6 r` ports of an `r`-family of triple links: left and right copies of
`Fin r × Fin 3`. -/
def TripleLinkFamilyIndex (r : ℕ) :=
  Sum (Fin r × Fin 3) (Fin r × Fin 3)

noncomputable instance tripleLinkFamilyIndexFintype (r : ℕ) :
    Fintype (TripleLinkFamilyIndex r) := by
  unfold TripleLinkFamilyIndex
  infer_instance

/-- The involution swapping the left and right copies of each index `(a, i)`. -/
def tripleLinkFamilyMateIndex {r : ℕ} :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r
  | Sum.inl x => Sum.inr x
  | Sum.inr x => Sum.inl x

lemma tripleLinkFamilyMateIndex_involutive {r : ℕ} :
    Function.Involutive (tripleLinkFamilyMateIndex (r := r)) := by
  intro i
  cases i <;> rfl

lemma tripleLinkFamilyMateIndex_fixedFree {r : ℕ} :
    ∀ i, tripleLinkFamilyMateIndex (r := r) i ≠ i := by
  intro i
  cases i with
  | inl x =>
      intro h
      cases h
  | inr x =>
      intro h
      cases h

/-- Raw data of an `r`-family of triple links: one `TripleLinkData` for each `a : Fin r`. -/
def TripleLinkFamilyData (n d r : ℕ) :=
  Fin r → TripleLinkData n d

/-- The ports of raw family data: `(u_a, f_a i)` on the left and `(v_a, g_a i)` on the right. -/
def tripleLinkFamilyPointsRaw {n d r : ℕ}
    (z : TripleLinkFamilyData n d r) :
    TripleLinkFamilyIndex r → Fin n × Fin d
  | Sum.inl ⟨a, i⟩ => ((z a).1.1, (z a).2.1 i)
  | Sum.inr ⟨a, i⟩ => ((z a).1.2, (z a).2.2 i)

/-- An `r`-family of triple-link patterns: each link joins two distinct cells, and all `6 r` ports
are distinct. -/
def TripleLinkFamilyPattern (n d r : ℕ) :=
  {z : TripleLinkFamilyData n d r //
    (∀ a, (z a).1.1 ≠ (z a).1.2) ∧
      Function.Injective (tripleLinkFamilyPointsRaw z)}

noncomputable instance tripleLinkFamilyDataFintype (n d r : ℕ) :
    Fintype (TripleLinkFamilyData n d r) := by
  unfold TripleLinkFamilyData
  infer_instance

noncomputable instance tripleLinkFamilyPatternFintype (n d r : ℕ) :
    Fintype (TripleLinkFamilyPattern n d r) := by
  unfold TripleLinkFamilyPattern
  infer_instance

/-- The `6 r` ports of a family pattern. -/
def tripleLinkFamilyPoints {n d r : ℕ} (P : TripleLinkFamilyPattern n d r) :
    TripleLinkFamilyIndex r → Fin n × Fin d :=
  tripleLinkFamilyPointsRaw P.1

lemma tripleLinkFamilyPoints_injective {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    Function.Injective (tripleLinkFamilyPoints P) := by
  exact P.2.2

/-- The `6 r`-point support of a family pattern. -/
def tripleLinkFamilySupport {n d r : ℕ} (P : TripleLinkFamilyPattern n d r) :
    Finset (Fin n × Fin d) :=
  Finset.univ.image (tripleLinkFamilyPoints P)

lemma tripleLinkFamilyPoints_mem_support {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPoints P i ∈ tripleLinkFamilySupport P := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma tripleLinkFamilySupport_card {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    (tripleLinkFamilySupport P).card = 6 * r := by
  rw [tripleLinkFamilySupport,
    Finset.card_image_of_injective _ (tripleLinkFamilyPoints_injective P)]
  change Fintype.card (TripleLinkFamilyIndex r) = 6 * r
  simp only [TripleLinkFamilyIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- The index of a support point (unique by `tripleLinkFamilyPoints_injective`). -/
noncomputable def tripleLinkFamilyIndex {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r)
    (x : tripleLinkFamilySupport P) : TripleLinkFamilyIndex r :=
  by
    have hx :
        x.1 ∈ (Finset.univ : Finset (TripleLinkFamilyIndex r)).image
          (tripleLinkFamilyPoints P) := by
      simpa [tripleLinkFamilySupport] using x.2
    exact Classical.choose (Finset.mem_image.mp hx)

lemma tripleLinkFamilyIndex_spec {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r)
    (x : tripleLinkFamilySupport P) :
    tripleLinkFamilyPoints P (tripleLinkFamilyIndex P x) = x.1 :=
  by
    have hx :
        x.1 ∈ (Finset.univ : Finset (TripleLinkFamilyIndex r)).image
          (tripleLinkFamilyPoints P) := by
      simpa [tripleLinkFamilySupport] using x.2
    exact (Classical.choose_spec (Finset.mem_image.mp hx)).2

lemma tripleLinkFamilyIndex_points {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyIndex P
        (⟨tripleLinkFamilyPoints P i, tripleLinkFamilyPoints_mem_support P i⟩ :
          tripleLinkFamilySupport P) = i := by
  apply tripleLinkFamilyPoints_injective P
  exact tripleLinkFamilyIndex_spec P
    (⟨tripleLinkFamilyPoints P i, tripleLinkFamilyPoints_mem_support P i⟩ :
      tripleLinkFamilySupport P)

/-- The mate of a support point under the family pattern. -/
def tripleLinkFamilyMateOnSupport {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r)
    (x : tripleLinkFamilySupport P) : tripleLinkFamilySupport P :=
  ⟨tripleLinkFamilyPoints P
      (tripleLinkFamilyMateIndex (tripleLinkFamilyIndex P x)),
    tripleLinkFamilyPoints_mem_support P _⟩

lemma tripleLinkFamilyIndex_mate {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r)
    (x : tripleLinkFamilySupport P) :
    tripleLinkFamilyIndex P (tripleLinkFamilyMateOnSupport P x) =
      tripleLinkFamilyMateIndex (tripleLinkFamilyIndex P x) := by
  apply tripleLinkFamilyPoints_injective P
  simpa [tripleLinkFamilyMateOnSupport] using
    tripleLinkFamilyIndex_spec P (tripleLinkFamilyMateOnSupport P x)

/-- The partial pairing on `6 r` points prescribed by a family pattern. -/
def tripleLinkFamilyPartialPairing {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    PartialPairing (Fin n × Fin d) where
  support := tripleLinkFamilySupport P
  mate := tripleLinkFamilyMateOnSupport P
  involutive := by
    intro x
    apply Subtype.ext
    change tripleLinkFamilyPoints P
        (tripleLinkFamilyMateIndex
          (tripleLinkFamilyIndex P (tripleLinkFamilyMateOnSupport P x))) = x.1
    rw [tripleLinkFamilyIndex_mate, tripleLinkFamilyMateIndex_involutive]
    exact tripleLinkFamilyIndex_spec P x
  fixedFree := by
    intro x h
    apply tripleLinkFamilyMateIndex_fixedFree (tripleLinkFamilyIndex P x)
    apply tripleLinkFamilyPoints_injective P
    have hx :
        tripleLinkFamilyPoints P
            (tripleLinkFamilyMateIndex (tripleLinkFamilyIndex P x)) =
          tripleLinkFamilyPoints P (tripleLinkFamilyIndex P x) := by
      calc
        tripleLinkFamilyPoints P
              (tripleLinkFamilyMateIndex (tripleLinkFamilyIndex P x)) =
            (tripleLinkFamilyMateOnSupport P x).1 := rfl
        _ = x.1 := congrArg Subtype.val h
        _ = tripleLinkFamilyPoints P (tripleLinkFamilyIndex P x) :=
          (tripleLinkFamilyIndex_spec P x).symm
    exact hx

/-- The finite set of partial pairings prescribed by all `r`-family patterns. -/
noncomputable def tripleLinkFamilyPatternFinset (n d r : ℕ) :
    Finset (PartialPairing (Fin n × Fin d)) := by
  classical
  exact Finset.univ.image
    (tripleLinkFamilyPartialPairing (n := n) (d := d) (r := r))

lemma tripleLinkFamilyPatternFinset_support_card {n d r : ℕ}
    {q : PartialPairing (Fin n × Fin d)}
    (hq : q ∈ tripleLinkFamilyPatternFinset n d r) :
    q.support.card = 6 * r := by
  change q ∈ (Finset.univ : Finset (TripleLinkFamilyPattern n d r)).image
    (tripleLinkFamilyPartialPairing (n := n) (d := d) (r := r)) at hq
  rcases Finset.mem_image.mp hq with ⟨P, -, rfl⟩
  exact tripleLinkFamilySupport_card P

lemma tripleLinkFamilyPatternFinset_card_le (n d r : ℕ) :
    (tripleLinkFamilyPatternFinset n d r).card ≤
      (n * n * d ^ 3 * d ^ 3) ^ r := by
  classical
  unfold tripleLinkFamilyPatternFinset
  calc
    (Finset.univ.image tripleLinkFamilyPartialPairing).card ≤
        (Finset.univ : Finset (TripleLinkFamilyPattern n d r)).card :=
      Finset.card_image_le
    _ = Fintype.card (TripleLinkFamilyPattern n d r) := by simp
    _ ≤ Fintype.card (TripleLinkFamilyData n d r) :=
      Fintype.card_subtype_le _
    _ = (n * n * d ^ 3 * d ^ 3) ^ r := by
      change Fintype.card (Fin r → TripleLinkData n d) =
        (n * n * d ^ 3 * d ^ 3) ^ r
      rw [Fintype.card_fun]
      simp [TripleLinkData, Nat.mul_assoc,
        Nat.mul_left_comm, Nat.mul_comm]

/-- The probability that a uniform pairing of `Fin n × Fin d` extends some `r`-family pattern. -/
def tripleLinkFamilyPatternProbability (n d r : ℕ) : ℝ :=
  pairingExtensionUnionProbability (tripleLinkFamilyPatternFinset n d r)

/-- Union bound for `r`-family patterns: with `M = n*d/2`, the probability is at most
`(n² d⁶)^r / (2(M - 3r))^(3r)`. -/
theorem tripleLinkFamilyPatternProbability_le
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3 * r) :
    tripleLinkFamilyPatternProbability n d r ≤
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
        (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hbound :=
    pairingExtensionUnionProbability_le_card_mul_pow_inv_of_card_eq
      (M := M) (t := 3 * r) (tripleLinkFamilyPatternFinset n d r) hα
      (fun q hq => by
        have hqcard := tripleLinkFamilyPatternFinset_support_card hq
        omega)
      (by simpa [M] using hpos)
  have hcard :
      (tripleLinkFamilyPatternFinset n d r).card ≤
        (n * n * d ^ 3 * d ^ 3) ^ r :=
    tripleLinkFamilyPatternFinset_card_le n d r
  have hcardR :
      ((tripleLinkFamilyPatternFinset n d r).card : ℝ) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hcard
  have hpow :
      0 ≤ (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    positivity
  unfold tripleLinkFamilyPatternProbability
  calc
    pairingExtensionUnionProbability (tripleLinkFamilyPatternFinset n d r) ≤
        ((tripleLinkFamilyPatternFinset n d r).card : ℝ) *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := hbound
    _ ≤ ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) :=
      mul_le_mul_of_nonneg_right hcardR hpow
    _ = ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
      rfl

/-- The pairing `p` contains `r` triple links on pairwise distinct ports: some family pattern `P`
has all its prescribed links present in `p`. -/
def rTripleLinksInDistinctPorts {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ P : TripleLinkFamilyPattern n d r,
    ∀ a : Fin r, ∀ i : Fin 3,
      p.val (tripleLinkFamilyPoints P (Sum.inl (a, i))) =
        tripleLinkFamilyPoints P (Sum.inr (a, i))

lemma tripleLinkFamilyExtension_at {n d r : ℕ}
    {P : TripleLinkFamilyPattern n d r}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hP : pairingExtends (tripleLinkFamilyPartialPairing P) p)
    (i : TripleLinkFamilyIndex r) :
    p.val (tripleLinkFamilyPoints P i) =
      tripleLinkFamilyPoints P (tripleLinkFamilyMateIndex i) := by
  have h := hP ⟨tripleLinkFamilyPoints P i,
    tripleLinkFamilyPoints_mem_support P i⟩
  simpa [tripleLinkFamilyPartialPairing, tripleLinkFamilyMateOnSupport,
    tripleLinkFamilyIndex_points] using h

theorem rTripleLinksInDistinctPorts_iff_exists_familyExtension
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    rTripleLinksInDistinctPorts (r := r) p ↔
      ∃ P : TripleLinkFamilyPattern n d r,
        pairingExtends (tripleLinkFamilyPartialPairing P) p := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, ?_⟩
    have hAll : ∀ i : TripleLinkFamilyIndex r,
        p.val (tripleLinkFamilyPoints P i) =
          tripleLinkFamilyPoints P (tripleLinkFamilyMateIndex i) := by
      intro i
      cases i with
      | inl x =>
          exact hP x.1 x.2
      | inr x =>
          have h := p.property.1
            (tripleLinkFamilyPoints P (Sum.inl x))
          rw [hP x.1 x.2] at h
          exact h
    intro x
    have hx := hAll (tripleLinkFamilyIndex P x)
    rw [← tripleLinkFamilyIndex_spec P x]
    simpa [tripleLinkFamilyPartialPairing, tripleLinkFamilyMateOnSupport] using hx
  · rintro ⟨P, hP⟩
    refine ⟨P, ?_⟩
    intro a i
    have h := tripleLinkFamilyExtension_at hP (Sum.inl (a, i))
    simpa [tripleLinkFamilyMateIndex] using h

theorem rTripleLinksInDistinctPorts_iff_pairingExtensionUnion
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    rTripleLinksInDistinctPorts (r := r) p ↔
      ∃ q : tripleLinkFamilyPatternFinset n d r,
        pairingExtends q.1 p := by
  rw [rTripleLinksInDistinctPorts_iff_exists_familyExtension]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨⟨tripleLinkFamilyPartialPairing P,
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩⟩, hP⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_image.mp q.2 with ⟨P, -, hqeq⟩
    refine ⟨P, ?_⟩
    rw [hqeq]
    exact hq

/-- Pairings containing an `r`-family correspond to pairings extending a member of
`tripleLinkFamilyPatternFinset`. -/
noncomputable def tripleLinkFamilyPairingCarrierEquiv (n d r : ℕ) :
    {p : FinitePairingOn (Fin n × Fin d) //
      rTripleLinksInDistinctPorts (r := r) p} ≃
      pairingExtensionUnion (tripleLinkFamilyPatternFinset n d r) where
  toFun p :=
    ⟨p.1, (rTripleLinksInDistinctPorts_iff_pairingExtensionUnion p.1).mp p.2⟩
  invFun p :=
    ⟨p.1, (rTripleLinksInDistinctPorts_iff_pairingExtensionUnion p.1).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The probability that a uniform pairing of `Fin n × Fin d` contains `r` triple links on
pairwise distinct ports. -/
def tripleLinkFamilyPairingProbability (n d r : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      rTripleLinksInDistinctPorts (r := r) p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

theorem tripleLinkFamilyPairingProbability_eq_patternProbability (n d r : ℕ) :
    tripleLinkFamilyPairingProbability n d r =
      tripleLinkFamilyPatternProbability n d r := by
  unfold tripleLinkFamilyPairingProbability tripleLinkFamilyPatternProbability
    pairingExtensionUnionProbability
  rw [Fintype.card_congr (tripleLinkFamilyPairingCarrierEquiv n d r)]

/-- The union bound of `tripleLinkFamilyPatternProbability_le`, for the configuration-model
event. -/
theorem tripleLinkFamilyPairingProbability_le
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3 * r) :
    tripleLinkFamilyPairingProbability n d r ≤
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
        (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
  rw [tripleLinkFamilyPairingProbability_eq_patternProbability]
  exact tripleLinkFamilyPatternProbability_le hparity hpos

/-- The `r`-family union bound at the regular scale: when `n * d` is even, `n > 0`, `n * d ≥ 16`
and `12 r ≤ n * d`, the probability that a uniform pairing contains `r` triple links on distinct
ports is at most `(8 d³ / n)^r`. -/

theorem tripleLinkFamilyPairingProbability_le_regular_scale
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 12 * r ≤ n * d) :
    tripleLinkFamilyPairingProbability n d r ≤
      (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r := by
  have hpos : 0 < n * d / 2 - 3 * r := by omega
  have hbase := tripleLinkFamilyPairingProbability_le hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 3 * r) := by omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (3 * r) := by
    have hMnat : 0 < n * d / 2 := by omega
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv (3 * r)
  have hcard :
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r ≥ 0 := by
    positivity
  have hhalfNat : 2 * (n * d / 2) = n * d := by omega
  have hhalf :
      (2 : ℝ) * ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hhalfNat
  have hM_eq :
      ((n * d / 2 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) / 2 := by
    linarith [hhalf]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  calc
    tripleLinkFamilyPairingProbability n d r ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := hbase
    _ ≤ ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (3 * r) := by
      exact mul_le_mul_of_nonneg_left hpow hcard
    _ = (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r := by
      rw [pow_mul]
      rw [← mul_pow]
      norm_num [Nat.cast_mul, Nat.cast_pow]
      rw [hM_eq]
      field_simp [hnreal]
      ring

end
end
end Games.FeigeKilian
