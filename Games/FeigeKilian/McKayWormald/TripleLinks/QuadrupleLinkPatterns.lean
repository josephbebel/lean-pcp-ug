import Games.FeigeKilian.McKayWormald.PrescribedPairs

/-!
# McKay–Wormald: four parallel links between two cells

In the configuration model on `n` cells of `d` points each (the type `Fin n × Fin d`), a
uniformly random pairing has, with small probability, two distinct cells joined by four or more
parallel links. Lemma 3.2 of McKay–Wormald discards such link multiplicities. This file bounds
the probability of that event.

A four-link pattern (`QuadrupleLinkPattern`) is a pair of distinct cells `u ≠ v` with four
distinct points in each; it determines a partial pairing of eight points. The event
`fourParallelLinksInDistinctCells` holds exactly when the pairing extends one of these partial
pairings, so a union bound over at most `n² d⁸` patterns gives
`quadrupleLinkPairingProbability n d ≤ 16 d⁴ / n²` when `16 ≤ n d`
(`quadrupleLinkPairingProbability_le_regular_scale`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The matching of the eight indices `Fin 4 ⊕ Fin 4` that pairs `inl i` with `inr i`: the `i`-th
link joins the `i`-th chosen point of the first cell to the `i`-th chosen point of the second. -/
def quadrupleLinkMateIndex : Sum (Fin 4) (Fin 4) → Sum (Fin 4) (Fin 4)
  | Sum.inl i => Sum.inr i
  | Sum.inr i => Sum.inl i

lemma quadrupleLinkMateIndex_involutive :
    Function.Involutive quadrupleLinkMateIndex := by
  intro i
  cases i <;> rfl

lemma quadrupleLinkMateIndex_fixedFree :
    ∀ i, quadrupleLinkMateIndex i ≠ i := by
  intro i
  cases i <;> simp [quadrupleLinkMateIndex]

/-- Raw data of a four-link pattern on `n` cells of `d` points: an ordered pair of cells `(u, v)`
and two maps `f g : Fin 4 → Fin d` choosing four points in each cell. -/
def QuadrupleLinkData (n d : ℕ) :=
  (Fin n × Fin n) × ((Fin 4 → Fin d) × (Fin 4 → Fin d))

/-- A four-link pattern: data `((u, v), (f, g))` with `u ≠ v` and `f`, `g` injective, describing
four links joining point `(u, f i)` to point `(v, g i)` for `i : Fin 4`. -/
def QuadrupleLinkPattern (n d : ℕ) :=
  {z : QuadrupleLinkData n d //
    z.1.1 ≠ z.1.2 ∧ Function.Injective z.2.1 ∧ Function.Injective z.2.2}

noncomputable instance quadrupleLinkPatternFintype (n d : ℕ) :
    Fintype (QuadrupleLinkPattern n d) := by
  unfold QuadrupleLinkPattern QuadrupleLinkData
  infer_instance

/-- The eight points of a pattern: `inl i ↦ (u, f i)` and `inr i ↦ (v, g i)`. -/
def quadrupleLinkPoints {n d : ℕ} (P : QuadrupleLinkPattern n d) :
    Sum (Fin 4) (Fin 4) → Fin n × Fin d
  | Sum.inl i => (P.1.1.1, P.1.2.1 i)
  | Sum.inr i => (P.1.1.2, P.1.2.2 i)

lemma quadrupleLinkPoints_injective {n d : ℕ} (P : QuadrupleLinkPattern n d) :
    Function.Injective (quadrupleLinkPoints P) := by
  intro i j h
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hij : i = j := P.2.2.1 (congrArg Prod.snd h)
          exact congrArg
            (fun k : Fin 4 => (Sum.inl k : Sum (Fin 4) (Fin 4))) hij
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
            (fun k : Fin 4 => (Sum.inr k : Sum (Fin 4) (Fin 4))) hij

noncomputable instance quadrupleLinkDataFintype (n d : ℕ) :
    Fintype (QuadrupleLinkData n d) := by
  unfold QuadrupleLinkData
  infer_instance

/-- The set of the eight points of a pattern (see `quadrupleLinkSupport_card`). -/
def quadrupleLinkSupport {n d : ℕ} (P : QuadrupleLinkPattern n d) :
    Finset (Fin n × Fin d) :=
  Finset.univ.image (quadrupleLinkPoints P)

lemma quadrupleLinkPoints_mem_support {n d : ℕ} (P : QuadrupleLinkPattern n d)
    (i : Sum (Fin 4) (Fin 4)) :
    quadrupleLinkPoints P i ∈ quadrupleLinkSupport P := by
  simp [quadrupleLinkSupport]

lemma quadrupleLinkSupport_card {n d : ℕ} (P : QuadrupleLinkPattern n d) :
    (quadrupleLinkSupport P).card = 8 := by
  rw [quadrupleLinkSupport,
    Finset.card_image_of_injective _ (quadrupleLinkPoints_injective P)]
  simp

/-- The index in `Fin 4 ⊕ Fin 4` of a point of the support of a pattern, a chosen inverse of
`quadrupleLinkPoints` (which is injective). -/
noncomputable def quadrupleLinkIndex {n d : ℕ} (P : QuadrupleLinkPattern n d)
    (x : quadrupleLinkSupport P) : Sum (Fin 4) (Fin 4) :=
  Classical.choose (Finset.mem_image.mp x.2)

lemma quadrupleLinkIndex_spec {n d : ℕ} (P : QuadrupleLinkPattern n d)
    (x : quadrupleLinkSupport P) :
    quadrupleLinkPoints P (quadrupleLinkIndex P x) = x.1 :=
  (Classical.choose_spec (Finset.mem_image.mp x.2)).2

lemma quadrupleLinkIndex_points {n d : ℕ} (P : QuadrupleLinkPattern n d)
    (i : Sum (Fin 4) (Fin 4)) :
    quadrupleLinkIndex P
        (⟨quadrupleLinkPoints P i, quadrupleLinkPoints_mem_support P i⟩ :
          quadrupleLinkSupport P) = i := by
  apply quadrupleLinkPoints_injective P
  exact quadrupleLinkIndex_spec P
    (⟨quadrupleLinkPoints P i, quadrupleLinkPoints_mem_support P i⟩ :
      quadrupleLinkSupport P)

/-- The mate of a support point of a pattern: the other endpoint of its link. -/
def quadrupleLinkMateOnSupport {n d : ℕ} (P : QuadrupleLinkPattern n d)
    (x : quadrupleLinkSupport P) : quadrupleLinkSupport P :=
  ⟨quadrupleLinkPoints P (quadrupleLinkMateIndex (quadrupleLinkIndex P x)),
    quadrupleLinkPoints_mem_support P _⟩

lemma quadrupleLinkIndex_mate {n d : ℕ} (P : QuadrupleLinkPattern n d)
    (x : quadrupleLinkSupport P) :
    quadrupleLinkIndex P (quadrupleLinkMateOnSupport P x) =
      quadrupleLinkMateIndex (quadrupleLinkIndex P x) := by
  apply quadrupleLinkPoints_injective P
  simpa [quadrupleLinkMateOnSupport] using
    quadrupleLinkIndex_spec P (quadrupleLinkMateOnSupport P x)

/-- The partial pairing of the eight points of a pattern that matches `(u, f i)` with `(v, g i)`
for each `i : Fin 4`. -/
def quadrupleLinkPartialPairing {n d : ℕ} (P : QuadrupleLinkPattern n d) :
    PartialPairing (Fin n × Fin d) where
  support := quadrupleLinkSupport P
  mate := quadrupleLinkMateOnSupport P
  involutive := by
    intro x
    apply Subtype.ext
    change quadrupleLinkPoints P
        (quadrupleLinkMateIndex
          (quadrupleLinkIndex P (quadrupleLinkMateOnSupport P x))) = x.1
    rw [quadrupleLinkIndex_mate, quadrupleLinkMateIndex_involutive]
    exact quadrupleLinkIndex_spec P x
  fixedFree := by
    intro x h
    apply quadrupleLinkMateIndex_fixedFree (quadrupleLinkIndex P x)
    apply quadrupleLinkPoints_injective P
    have hx :
        quadrupleLinkPoints P (quadrupleLinkMateIndex (quadrupleLinkIndex P x)) =
          quadrupleLinkPoints P (quadrupleLinkIndex P x) := by
      calc
        quadrupleLinkPoints P (quadrupleLinkMateIndex (quadrupleLinkIndex P x)) =
            (quadrupleLinkMateOnSupport P x).1 := rfl
        _ = x.1 := congrArg Subtype.val h
        _ = quadrupleLinkPoints P (quadrupleLinkIndex P x) :=
          (quadrupleLinkIndex_spec P x).symm
    exact hx

/-- The finite family of partial pairings coming from all four-link patterns. -/
noncomputable def quadrupleLinkPatternFinset (n d : ℕ) :
    Finset (PartialPairing (Fin n × Fin d)) := by
  classical
  exact Finset.univ.image quadrupleLinkPartialPairing

lemma quadrupleLinkPatternFinset_support_card {n d : ℕ}
    {q : PartialPairing (Fin n × Fin d)}
    (hq : q ∈ quadrupleLinkPatternFinset n d) : q.support.card = 8 := by
  rcases Finset.mem_image.mp hq with ⟨P, -, rfl⟩
  exact quadrupleLinkSupport_card P

lemma quadrupleLinkPatternFinset_card_le (n d : ℕ) :
    (quadrupleLinkPatternFinset n d).card ≤ n * n * d ^ 4 * d ^ 4 := by
  classical
  unfold quadrupleLinkPatternFinset
  calc
    (Finset.univ.image quadrupleLinkPartialPairing).card ≤
        (Finset.univ : Finset (QuadrupleLinkPattern n d)).card :=
      Finset.card_image_le
    _ = Fintype.card (QuadrupleLinkPattern n d) := by simp
    _ ≤ Fintype.card (QuadrupleLinkData n d) :=
      Fintype.card_subtype_le _
    _ = n * n * d ^ 4 * d ^ 4 := by
      simp [QuadrupleLinkData, Nat.mul_assoc]

/-- The probability that a uniform pairing of `Fin n × Fin d` extends some partial pairing in
`quadrupleLinkPatternFinset n d`. -/
def quadrupleLinkPatternProbability (n d : ℕ) : ℝ :=
  pairingExtensionUnionProbability (quadrupleLinkPatternFinset n d)

/-- Union bound over four-link patterns: with `M = n d / 2` and `0 < M - 4`, the probability
that a uniform pairing extends some pattern is at most `n² d⁸ · (1 / (2 (M - 4)))⁴`. -/
theorem quadrupleLinkPatternProbability_le
    {n d : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 4) :
    quadrupleLinkPatternProbability n d ≤
      ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) *
        (1 / ((2 * (n * d / 2 - 4) : ℕ) : ℝ)) ^ 4 := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hbound :=
    pairingExtensionUnionProbability_le_card_mul_pow_inv_of_card_eq
      (M := M) (t := 4) (quadrupleLinkPatternFinset n d) hα
      (fun q hq => by
        simpa using quadrupleLinkPatternFinset_support_card hq)
      (by simpa [M] using hpos)
  have hcard : (quadrupleLinkPatternFinset n d).card ≤ n * n * d ^ 4 * d ^ 4 :=
    quadrupleLinkPatternFinset_card_le n d
  have hcardR :
      ((quadrupleLinkPatternFinset n d).card : ℝ) ≤
        ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hpow : 0 ≤ (1 / ((2 * (M - 4) : ℕ) : ℝ)) ^ 4 := by positivity
  unfold quadrupleLinkPatternProbability
  calc
    pairingExtensionUnionProbability (quadrupleLinkPatternFinset n d) ≤
        ((quadrupleLinkPatternFinset n d).card : ℝ) *
          (1 / ((2 * (M - 4) : ℕ) : ℝ)) ^ 4 := hbound
    _ ≤ ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) *
          (1 / ((2 * (M - 4) : ℕ) : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_right hcardR hpow
    _ = ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - 4) : ℕ) : ℝ)) ^ 4 := by
      rfl

/-- The pairing `p` of `Fin n × Fin d` has four parallel links between two distinct cells: there
are cells `u ≠ v` and four distinct points `f i` of `u` and `g i` of `v` with `p` matching
`(u, f i)` to `(v, g i)` for every `i`. -/
def fourParallelLinksInDistinctCells {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ u v : Fin n, ∃ f g : Fin 4 → Fin d,
    u ≠ v ∧ Function.Injective f ∧ Function.Injective g ∧
      ∀ i, p.val (u, f i) = (v, g i)

lemma quadrupleLinkMateOnSupport_val_at {n d : ℕ}
    (P : QuadrupleLinkPattern n d) (i : Sum (Fin 4) (Fin 4)) :
    (quadrupleLinkMateOnSupport P
      (⟨quadrupleLinkPoints P i, quadrupleLinkPoints_mem_support P i⟩ :
        quadrupleLinkSupport P)).1 =
      quadrupleLinkPoints P (quadrupleLinkMateIndex i) := by
  simp [quadrupleLinkMateOnSupport, quadrupleLinkIndex_points]

lemma quadrupleLinkExtension_at {n d : ℕ}
    {P : QuadrupleLinkPattern n d} {p : FinitePairingOn (Fin n × Fin d)}
    (hP : pairingExtends (quadrupleLinkPartialPairing P) p)
    (i : Sum (Fin 4) (Fin 4)) :
    p.val (quadrupleLinkPoints P i) =
      quadrupleLinkPoints P (quadrupleLinkMateIndex i) := by
  have h := hP ⟨quadrupleLinkPoints P i, quadrupleLinkPoints_mem_support P i⟩
  simpa [quadrupleLinkPartialPairing, quadrupleLinkMateOnSupport,
    quadrupleLinkIndex_points] using h

/-- A pairing has four parallel links between distinct cells iff it extends the partial pairing
of some four-link pattern. -/
theorem fourParallelLinksInDistinctCells_iff_exists_quadrupleLinkExtension
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    fourParallelLinksInDistinctCells p ↔
      ∃ P : QuadrupleLinkPattern n d,
        pairingExtends (quadrupleLinkPartialPairing P) p := by
  constructor
  · rintro ⟨u, v, f, g, huv, hf, hg, hpair⟩
    have hreverse : ∀ i, p.val (v, g i) = (u, f i) := by
      intro i
      calc
        p.val (v, g i) = p.val (p.val (u, f i)) := by rw [hpair i]
        _ = (u, f i) := p.property.1 _
    let P : QuadrupleLinkPattern n d :=
      ⟨((u, v), (f, g)), ⟨huv, hf, hg⟩⟩
    refine ⟨P, ?_⟩
    intro x
    change p.val x.1 = (quadrupleLinkMateOnSupport P x).1
    have hxmem : x.1 ∈ quadrupleLinkSupport P := by
      have hxmem' := x.2
      change x.1 ∈ quadrupleLinkSupport P at hxmem'
      exact hxmem'
    rw [quadrupleLinkSupport] at hxmem
    rcases Finset.mem_image.mp hxmem with ⟨i, -, hxi⟩
    have hx : x =
        (⟨quadrupleLinkPoints P i, quadrupleLinkPoints_mem_support P i⟩ :
          quadrupleLinkSupport P) := by
      apply Subtype.ext
      exact hxi.symm
    rw [hx]
    cases i with
    | inl i =>
        rw [quadrupleLinkMateOnSupport_val_at]
        simpa [P, quadrupleLinkPoints, quadrupleLinkMateIndex] using hpair i
    | inr i =>
        rw [quadrupleLinkMateOnSupport_val_at]
        simpa [P, quadrupleLinkPoints, quadrupleLinkMateIndex] using hreverse i
  · rintro ⟨P, hP⟩
    refine ⟨P.1.1.1, P.1.1.2, P.1.2.1, P.1.2.2,
      P.2.1, P.2.2.1, P.2.2.2, ?_⟩
    intro i
    have h := quadrupleLinkExtension_at hP (Sum.inl i)
    simpa [quadrupleLinkPoints, quadrupleLinkMateIndex] using h

/-- A pairing has four parallel links between distinct cells iff it lies in the union of the
extension events of `quadrupleLinkPatternFinset n d`. -/
theorem fourParallelLinksInDistinctCells_iff_pairingExtensionUnion
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    fourParallelLinksInDistinctCells p ↔
      ∃ q : quadrupleLinkPatternFinset n d, pairingExtends q.1 p := by
  rw [fourParallelLinksInDistinctCells_iff_exists_quadrupleLinkExtension]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨⟨quadrupleLinkPartialPairing P,
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩⟩, hP⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_image.mp q.2 with ⟨P, -, hqeq⟩
    refine ⟨P, ?_⟩
    rw [hqeq]
    exact hq

/-- The pairings with four parallel links between distinct cells are exactly the pairings in
`pairingExtensionUnion (quadrupleLinkPatternFinset n d)`, as an equivalence of subtypes. -/
noncomputable def quadrupleLinkPairingCarrierEquiv (n d : ℕ) :
    {p : FinitePairingOn (Fin n × Fin d) // fourParallelLinksInDistinctCells p} ≃
      pairingExtensionUnion (quadrupleLinkPatternFinset n d) where
  toFun p :=
    ⟨p.1, (fourParallelLinksInDistinctCells_iff_pairingExtensionUnion p.1).mp p.2⟩
  invFun p :=
    ⟨p.1, (fourParallelLinksInDistinctCells_iff_pairingExtensionUnion p.1).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The probability that a uniform pairing of `Fin n × Fin d` has four parallel links between
two distinct cells. -/
def quadrupleLinkPairingProbability (n d : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      fourParallelLinksInDistinctCells p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- The probability of four parallel links between distinct cells equals the probability of
extending some four-link pattern. -/
theorem quadrupleLinkPairingProbability_eq_patternProbability (n d : ℕ) :
    quadrupleLinkPairingProbability n d = quadrupleLinkPatternProbability n d := by
  unfold quadrupleLinkPairingProbability quadrupleLinkPatternProbability
    pairingExtensionUnionProbability
  rw [Fintype.card_congr (quadrupleLinkPairingCarrierEquiv n d)]

/-- The bound of `quadrupleLinkPatternProbability_le` for the probability of four parallel links
between two distinct cells. -/
theorem quadrupleLinkPairingProbability_le
    {n d : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 4) :
    quadrupleLinkPairingProbability n d ≤
      ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) *
        (1 / ((2 * (n * d / 2 - 4) : ℕ) : ℝ)) ^ 4 := by
  rw [quadrupleLinkPairingProbability_eq_patternProbability]
  exact quadrupleLinkPatternProbability_le hparity hpos

/-- The four-link estimate in the scale used in Lemma 3.2: if `n d` is even, `0 < n` and
`16 ≤ n d`, the probability that a uniform pairing of `Fin n × Fin d` has four parallel links
between two distinct cells is at most `16 d⁴ / n²`. -/

theorem quadrupleLinkPairingProbability_le_regular_scale
    {n d : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) :
    quadrupleLinkPairingProbability n d ≤
      16 * ((d : ℝ) ^ 4 / (n : ℝ) ^ 2) := by
  have hpos : 0 < n * d / 2 - 4 := by omega
  have hbase := quadrupleLinkPairingProbability_le hparity hpos
  have hM : 8 ≤ n * d / 2 := by omega
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 4) := by omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 4) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 4) : ℕ) : ℝ)) ^ 4 ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ 4 := by
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by positivity
    have hinv :
        1 / ((2 * (n * d / 2 - 4) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv 4
  have hcard :
      ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) ≥ 0 := by positivity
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
    quadrupleLinkPairingProbability n d ≤
        ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - 4) : ℕ) : ℝ)) ^ 4 := hbase
    _ ≤ ((n * n * d ^ 4 * d ^ 4 : ℕ) : ℝ) *
          (1 / ((n * d / 2 : ℕ) : ℝ)) ^ 4 := by
      exact mul_le_mul_of_nonneg_left hpow hcard
    _ = 16 * ((d : ℝ) ^ 4 / (n : ℝ) ^ 2) := by
      norm_num [Nat.cast_mul, Nat.cast_pow]
      rw [hM_eq]
      field_simp [hnreal]
      ring

end
end
end Games.FeigeKilian
