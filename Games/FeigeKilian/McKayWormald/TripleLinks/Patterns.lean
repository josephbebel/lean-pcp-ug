import Games.FeigeKilian.McKayWormald.PrescribedPairs

/-!
# McKay–Wormald: candidate triple-link patterns

The truncation argument in Lemma 3.2 of McKay–Wormald ("Asymptotic enumeration by degree sequence
of graphs with degrees `o(n^(1/2))`") also bounds the number of triple links.  This file defines
the six-point prescribed-pair family for a triple link between two distinct cells, identifies it
with the configuration-model event `threeParallelLinksInDistinctCells`, and bounds the probability
of that event by `8 * d^3 / n` (`tripleLinkPairingProbability_le_regular_scale`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The involution of `Fin 3 ⊕ Fin 3` that swaps the two copies of each index: the `i`-th point of
the first cell is linked to the `i`-th point of the second. -/
def tripleLinkMateIndex : Sum (Fin 3) (Fin 3) → Sum (Fin 3) (Fin 3)
  | Sum.inl i => Sum.inr i
  | Sum.inr i => Sum.inl i

lemma tripleLinkMateIndex_involutive :
    Function.Involutive tripleLinkMateIndex := by
  intro i
  cases i <;> rfl

lemma tripleLinkMateIndex_fixedFree :
    ∀ i, tripleLinkMateIndex i ≠ i := by
  intro i
  cases i <;> simp [tripleLinkMateIndex]

/-- Raw data of a triple link: an ordered pair of cells `(u, v)` and two maps `Fin 3 → Fin d`
choosing three points in each. -/
def TripleLinkData (n d : ℕ) :=
  (Fin n × Fin n) × ((Fin 3 → Fin d) × (Fin 3 → Fin d))

/-- A triple-link pattern: data `((u, v), (f, g))` with `u ≠ v` and `f`, `g` injective, describing
the three links `(u, f i) — (v, g i)`. -/
def TripleLinkPattern (n d : ℕ) :=
  {z : TripleLinkData n d //
    z.1.1 ≠ z.1.2 ∧ Function.Injective z.2.1 ∧ Function.Injective z.2.2}

noncomputable instance tripleLinkDataFintype (n d : ℕ) :
    Fintype (TripleLinkData n d) := by
  unfold TripleLinkData
  infer_instance

noncomputable instance tripleLinkPatternFintype (n d : ℕ) :
    Fintype (TripleLinkPattern n d) := by
  unfold TripleLinkPattern TripleLinkData
  infer_instance

/-- The six points of a triple-link pattern, indexed by `Fin 3 ⊕ Fin 3`: `(u, f i)` on the left and
`(v, g i)` on the right. -/
def tripleLinkPoints {n d : ℕ} (P : TripleLinkPattern n d) :
    Sum (Fin 3) (Fin 3) → Fin n × Fin d
  | Sum.inl i => (P.1.1.1, P.1.2.1 i)
  | Sum.inr i => (P.1.1.2, P.1.2.2 i)

lemma tripleLinkPoints_injective {n d : ℕ} (P : TripleLinkPattern n d) :
    Function.Injective (tripleLinkPoints P) := by
  intro i j h
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hij : i = j := P.2.2.1 (congrArg Prod.snd h)
          exact congrArg
            (fun k : Fin 3 => (Sum.inl k : Sum (Fin 3) (Fin 3))) hij
      | inr j =>
          exfalso
          apply P.2.1
          exact congrArg Prod.fst h
  | inr i =>
      cases j with
      | inl j =>
          exfalso
          apply P.2.1
          exact (congrArg Prod.fst h).symm
      | inr j =>
          have hij : i = j := P.2.2.2 (congrArg Prod.snd h)
          exact congrArg
            (fun k : Fin 3 => (Sum.inr k : Sum (Fin 3) (Fin 3))) hij

/-- The six-point support of a triple-link pattern. -/
def tripleLinkSupport {n d : ℕ} (P : TripleLinkPattern n d) :
    Finset (Fin n × Fin d) :=
  Finset.univ.image (tripleLinkPoints P)

lemma tripleLinkPoints_mem_support {n d : ℕ} (P : TripleLinkPattern n d)
    (i : Sum (Fin 3) (Fin 3)) :
    tripleLinkPoints P i ∈ tripleLinkSupport P := by
  simp [tripleLinkSupport]

lemma tripleLinkSupport_card {n d : ℕ} (P : TripleLinkPattern n d) :
    (tripleLinkSupport P).card = 6 := by
  rw [tripleLinkSupport,
    Finset.card_image_of_injective _ (tripleLinkPoints_injective P)]
  simp

/-- The index in `Fin 3 ⊕ Fin 3` of a point of the support (unique by
`tripleLinkPoints_injective`). -/
noncomputable def tripleLinkIndex {n d : ℕ} (P : TripleLinkPattern n d)
    (x : tripleLinkSupport P) : Sum (Fin 3) (Fin 3) :=
  Classical.choose (Finset.mem_image.mp x.2)

lemma tripleLinkIndex_spec {n d : ℕ} (P : TripleLinkPattern n d)
    (x : tripleLinkSupport P) :
    tripleLinkPoints P (tripleLinkIndex P x) = x.1 :=
  (Classical.choose_spec (Finset.mem_image.mp x.2)).2

lemma tripleLinkIndex_points {n d : ℕ} (P : TripleLinkPattern n d)
    (i : Sum (Fin 3) (Fin 3)) :
    tripleLinkIndex P
        (⟨tripleLinkPoints P i, tripleLinkPoints_mem_support P i⟩ :
          tripleLinkSupport P) = i := by
  apply tripleLinkPoints_injective P
  exact tripleLinkIndex_spec P
    (⟨tripleLinkPoints P i, tripleLinkPoints_mem_support P i⟩ :
      tripleLinkSupport P)

/-- The mate of a support point under the pattern: `(u, f i) ↔ (v, g i)`. -/
def tripleLinkMateOnSupport {n d : ℕ} (P : TripleLinkPattern n d)
    (x : tripleLinkSupport P) : tripleLinkSupport P :=
  ⟨tripleLinkPoints P (tripleLinkMateIndex (tripleLinkIndex P x)),
    tripleLinkPoints_mem_support P _⟩

lemma tripleLinkIndex_mate {n d : ℕ} (P : TripleLinkPattern n d)
    (x : tripleLinkSupport P) :
    tripleLinkIndex P (tripleLinkMateOnSupport P x) =
      tripleLinkMateIndex (tripleLinkIndex P x) := by
  apply tripleLinkPoints_injective P
  simpa [tripleLinkMateOnSupport] using
    tripleLinkIndex_spec P (tripleLinkMateOnSupport P x)

/-- The partial pairing on six points prescribed by a triple-link pattern. -/
def tripleLinkPartialPairing {n d : ℕ} (P : TripleLinkPattern n d) :
    PartialPairing (Fin n × Fin d) where
  support := tripleLinkSupport P
  mate := tripleLinkMateOnSupport P
  involutive := by
    intro x
    apply Subtype.ext
    change tripleLinkPoints P
        (tripleLinkMateIndex
          (tripleLinkIndex P (tripleLinkMateOnSupport P x))) = x.1
    rw [tripleLinkIndex_mate, tripleLinkMateIndex_involutive]
    exact tripleLinkIndex_spec P x
  fixedFree := by
    intro x h
    apply tripleLinkMateIndex_fixedFree (tripleLinkIndex P x)
    apply tripleLinkPoints_injective P
    have hx :
        tripleLinkPoints P (tripleLinkMateIndex (tripleLinkIndex P x)) =
          tripleLinkPoints P (tripleLinkIndex P x) := by
      calc
        tripleLinkPoints P (tripleLinkMateIndex (tripleLinkIndex P x)) =
            (tripleLinkMateOnSupport P x).1 := rfl
        _ = x.1 := congrArg Subtype.val h
        _ = tripleLinkPoints P (tripleLinkIndex P x) :=
          (tripleLinkIndex_spec P x).symm
    exact hx

/-- The finite family of partial pairings prescribed by all triple-link patterns. -/
noncomputable def tripleLinkPatternFinset (n d : ℕ) :
    Finset (PartialPairing (Fin n × Fin d)) := by
  classical
  exact Finset.univ.image tripleLinkPartialPairing

lemma tripleLinkPatternFinset_support_card {n d : ℕ}
    {q : PartialPairing (Fin n × Fin d)}
    (hq : q ∈ tripleLinkPatternFinset n d) : q.support.card = 6 := by
  rcases Finset.mem_image.mp hq with ⟨P, -, rfl⟩
  exact tripleLinkSupport_card P

lemma tripleLinkPatternFinset_card_le (n d : ℕ) :
    (tripleLinkPatternFinset n d).card ≤ n * n * d ^ 3 * d ^ 3 := by
  classical
  unfold tripleLinkPatternFinset
  calc
    (Finset.univ.image tripleLinkPartialPairing).card ≤
        (Finset.univ : Finset (TripleLinkPattern n d)).card :=
      Finset.card_image_le
    _ = Fintype.card (TripleLinkPattern n d) := by simp
    _ ≤ Fintype.card (TripleLinkData n d) :=
      Fintype.card_subtype_le _
    _ = n * n * d ^ 3 * d ^ 3 := by
      simp [TripleLinkData, Nat.mul_assoc]

/-- The probability that a uniform pairing of `Fin n × Fin d` extends some triple-link pattern. -/
def tripleLinkPatternProbability (n d : ℕ) : ℝ :=
  pairingExtensionUnionProbability (tripleLinkPatternFinset n d)

/-- Union bound for triple-link patterns: with `M = n*d/2`, the probability is at most
`n² d⁶ / (2(M - 3))³`. -/
theorem tripleLinkPatternProbability_le
    {n d : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3) :
    tripleLinkPatternProbability n d ≤
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) *
        (1 / ((2 * (n * d / 2 - 3) : ℕ) : ℝ)) ^ 3 := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hbound :=
    pairingExtensionUnionProbability_le_card_mul_pow_inv_of_card_eq
      (M := M) (t := 3) (tripleLinkPatternFinset n d) hα
      (fun q hq => by
        simpa using tripleLinkPatternFinset_support_card hq)
      (by simpa [M] using hpos)
  have hcard : (tripleLinkPatternFinset n d).card ≤ n * n * d ^ 3 * d ^ 3 :=
    tripleLinkPatternFinset_card_le n d
  have hcardR :
      ((tripleLinkPatternFinset n d).card : ℝ) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hpow : 0 ≤ (1 / ((2 * (M - 3) : ℕ) : ℝ)) ^ 3 := by positivity
  unfold tripleLinkPatternProbability
  calc
    pairingExtensionUnionProbability (tripleLinkPatternFinset n d) ≤
        ((tripleLinkPatternFinset n d).card : ℝ) *
          (1 / ((2 * (M - 3) : ℕ) : ℝ)) ^ 3 := hbound
    _ ≤ ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) *
          (1 / ((2 * (M - 3) : ℕ) : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right hcardR hpow
    _ = ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - 3) : ℕ) : ℝ)) ^ 3 := by
      rfl

/-- The pairing `p` contains three parallel links between two distinct cells: there are `u ≠ v`
and injective `f g : Fin 3 → Fin d` with `p (u, f i) = (v, g i)` for all `i`. -/
def threeParallelLinksInDistinctCells {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ u v : Fin n, ∃ f g : Fin 3 → Fin d,
    u ≠ v ∧ Function.Injective f ∧ Function.Injective g ∧
      ∀ i, p.val (u, f i) = (v, g i)

lemma tripleLinkMateOnSupport_val_at {n d : ℕ}
    (P : TripleLinkPattern n d) (i : Sum (Fin 3) (Fin 3)) :
    (tripleLinkMateOnSupport P
      (⟨tripleLinkPoints P i, tripleLinkPoints_mem_support P i⟩ :
        tripleLinkSupport P)).1 =
      tripleLinkPoints P (tripleLinkMateIndex i) := by
  simp [tripleLinkMateOnSupport, tripleLinkIndex_points]

lemma tripleLinkExtension_at {n d : ℕ}
    {P : TripleLinkPattern n d} {p : FinitePairingOn (Fin n × Fin d)}
    (hP : pairingExtends (tripleLinkPartialPairing P) p)
    (i : Sum (Fin 3) (Fin 3)) :
    p.val (tripleLinkPoints P i) =
      tripleLinkPoints P (tripleLinkMateIndex i) := by
  have h := hP ⟨tripleLinkPoints P i, tripleLinkPoints_mem_support P i⟩
  simpa [tripleLinkPartialPairing, tripleLinkMateOnSupport,
    tripleLinkIndex_points] using h

theorem threeParallelLinksInDistinctCells_iff_exists_tripleLinkExtension
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    threeParallelLinksInDistinctCells p ↔
      ∃ P : TripleLinkPattern n d,
        pairingExtends (tripleLinkPartialPairing P) p := by
  constructor
  · rintro ⟨u, v, f, g, huv, hf, hg, hpair⟩
    have hreverse : ∀ i, p.val (v, g i) = (u, f i) := by
      intro i
      calc
        p.val (v, g i) = p.val (p.val (u, f i)) := by rw [hpair i]
        _ = (u, f i) := p.property.1 _
    let P : TripleLinkPattern n d :=
      ⟨((u, v), (f, g)), ⟨huv, hf, hg⟩⟩
    refine ⟨P, ?_⟩
    intro x
    change p.val x.1 = (tripleLinkMateOnSupport P x).1
    have hxmem : x.1 ∈ tripleLinkSupport P := by
      have hxmem' := x.2
      change x.1 ∈ tripleLinkSupport P at hxmem'
      exact hxmem'
    rw [tripleLinkSupport] at hxmem
    rcases Finset.mem_image.mp hxmem with ⟨i, -, hxi⟩
    have hx : x =
        (⟨tripleLinkPoints P i, tripleLinkPoints_mem_support P i⟩ :
          tripleLinkSupport P) := by
      apply Subtype.ext
      exact hxi.symm
    rw [hx]
    cases i with
    | inl i =>
        rw [tripleLinkMateOnSupport_val_at]
        simpa [P, tripleLinkPoints, tripleLinkMateIndex] using hpair i
    | inr i =>
        rw [tripleLinkMateOnSupport_val_at]
        simpa [P, tripleLinkPoints, tripleLinkMateIndex] using hreverse i
  · rintro ⟨P, hP⟩
    refine ⟨P.1.1.1, P.1.1.2, P.1.2.1, P.1.2.2,
      P.2.1, P.2.2.1, P.2.2.2, ?_⟩
    intro i
    have h := tripleLinkExtension_at hP (Sum.inl i)
    simpa [tripleLinkPoints, tripleLinkMateIndex] using h

theorem threeParallelLinksInDistinctCells_iff_pairingExtensionUnion
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    threeParallelLinksInDistinctCells p ↔
      ∃ q : tripleLinkPatternFinset n d, pairingExtends q.1 p := by
  rw [threeParallelLinksInDistinctCells_iff_exists_tripleLinkExtension]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨⟨tripleLinkPartialPairing P,
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩⟩, hP⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_image.mp q.2 with ⟨P, -, hqeq⟩
    refine ⟨P, ?_⟩
    rw [hqeq]
    exact hq

/-- Pairings with three parallel links between distinct cells correspond to pairings extending a
member of `tripleLinkPatternFinset`. -/
noncomputable def tripleLinkPairingCarrierEquiv (n d : ℕ) :
    {p : FinitePairingOn (Fin n × Fin d) // threeParallelLinksInDistinctCells p} ≃
      pairingExtensionUnion (tripleLinkPatternFinset n d) where
  toFun p :=
    ⟨p.1, (threeParallelLinksInDistinctCells_iff_pairingExtensionUnion p.1).mp p.2⟩
  invFun p :=
    ⟨p.1, (threeParallelLinksInDistinctCells_iff_pairingExtensionUnion p.1).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The probability that a uniform pairing of `Fin n × Fin d` has three parallel links between two
distinct cells. -/
def tripleLinkPairingProbability (n d : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      threeParallelLinksInDistinctCells p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

theorem tripleLinkPairingProbability_eq_patternProbability (n d : ℕ) :
    tripleLinkPairingProbability n d = tripleLinkPatternProbability n d := by
  unfold tripleLinkPairingProbability tripleLinkPatternProbability
    pairingExtensionUnionProbability
  rw [Fintype.card_congr (tripleLinkPairingCarrierEquiv n d)]

/-- The union bound of `tripleLinkPatternProbability_le`, for the configuration-model event. -/
theorem tripleLinkPairingProbability_le
    {n d : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3) :
    tripleLinkPairingProbability n d ≤
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) *
        (1 / ((2 * (n * d / 2 - 3) : ℕ) : ℝ)) ^ 3 := by
  rw [tripleLinkPairingProbability_eq_patternProbability]
  exact tripleLinkPatternProbability_le hparity hpos

/-- The triple-link estimate used in Lemma 3.2: when `n * d` is even, `n > 0` and `n * d ≥ 16`, the
probability that a uniform pairing of `Fin n × Fin d` has three parallel links between two distinct
cells is at most `8 * d^3 / n`. -/

theorem tripleLinkPairingProbability_le_regular_scale
    {n d : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) :
    tripleLinkPairingProbability n d ≤
      8 * ((d : ℝ) ^ 3 / (n : ℝ)) := by
  have hpos : 0 < n * d / 2 - 3 := by omega
  have hbase := tripleLinkPairingProbability_le hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 3) := by omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 3) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 3) : ℕ) : ℝ)) ^ 3 ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ 3 := by
    have hMnat : 0 < n * d / 2 := by omega
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - 3) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv 3
  have hcard :
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ≥ 0 := by positivity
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
    tripleLinkPairingProbability n d ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - 3) : ℕ) : ℝ)) ^ 3 := hbase
    _ ≤ ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) *
          (1 / ((n * d / 2 : ℕ) : ℝ)) ^ 3 := by
      exact mul_le_mul_of_nonneg_left hpow hcard
    _ = 8 * ((d : ℝ) ^ 3 / (n : ℝ)) := by
      norm_num [Nat.cast_mul, Nat.cast_pow]
      rw [hM_eq]
      field_simp [hnreal]
      ring

end
end
end Games.FeigeKilian
