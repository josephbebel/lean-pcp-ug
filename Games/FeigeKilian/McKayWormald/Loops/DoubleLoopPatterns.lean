import Games.FeigeKilian.McKayWormald.PrescribedPairs

/-!
# McKay--Wormald: double-loop patterns

In the proof of Lemma 3.2 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), pairings containing a loop of multiplicity greater than one are
discarded. On the configuration space `Fin n × Fin d` of a `d`-regular pairing, such a pairing
contains two loops at one cell. This file encodes the candidate patterns (one cell and four
distinct ports, paired as `(0,1)` and `(2,3)`) as partial pairings, identifies the event
`twoLoopsInCell` with the union of their extension events, and bounds its probability by
`n d⁴ / (2(nd/2 - 2))²`, hence by `4 d² / n` (`doubleLoopPairingProbability_le_regular_scale`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The pairing `0 ↔ 1`, `2 ↔ 3` of the four pattern indices. -/
def loopPairMateIndex : Fin 4 → Fin 4 := ![1, 0, 3, 2]

lemma loopPairMateIndex_involutive : Function.Involutive loopPairMateIndex := by
  intro i
  fin_cases i <;> decide

lemma loopPairMateIndex_fixedFree : ∀ i, loopPairMateIndex i ≠ i := by
  intro i
  fin_cases i <;> decide

/-- A double-loop pattern: a cell `v` and four distinct ports `f 0, …, f 3` of `v`. -/
def LoopPairPattern (n d : ℕ) :=
  {z : Fin n × (Fin 4 → Fin d) // Function.Injective z.2}

noncomputable instance loopPairPatternFintype (n d : ℕ) :
    Fintype (LoopPairPattern n d) := by
  unfold LoopPairPattern
  infer_instance

/-- The `i`-th point `(v, f i)` of a double-loop pattern. -/
def loopPairPoints {n d : ℕ} (P : LoopPairPattern n d) (i : Fin 4) :
    Fin n × Fin d :=
  (P.1.1, P.1.2 i)

/-- The four points of a double-loop pattern. -/
def loopPairSupport {n d : ℕ} (P : LoopPairPattern n d) :
    Finset (Fin n × Fin d) :=
  Finset.univ.image (loopPairPoints P)

lemma loopPairPoints_mem_support {n d : ℕ} (P : LoopPairPattern n d) (i : Fin 4) :
    loopPairPoints P i ∈ loopPairSupport P := by
  simp [loopPairSupport]

lemma loopPairPoints_injective {n d : ℕ} (P : LoopPairPattern n d) :
    Function.Injective (loopPairPoints P) := by
  intro i j h
  apply P.2
  exact congrArg Prod.snd h

lemma loopPairSupport_card {n d : ℕ} (P : LoopPairPattern n d) :
    (loopPairSupport P).card = 4 := by
  rw [loopPairSupport, Finset.card_image_of_injective _ (loopPairPoints_injective P)]
  simp

/-- The index in `Fin 4` of a point of the support of a pattern. -/
noncomputable def loopPairIndex {n d : ℕ} (P : LoopPairPattern n d)
    (x : loopPairSupport P) : Fin 4 :=
  Classical.choose (Finset.mem_image.mp x.2)

lemma loopPairIndex_spec {n d : ℕ} (P : LoopPairPattern n d)
    (x : loopPairSupport P) :
    loopPairPoints P (loopPairIndex P x) = x.1 :=
  (Classical.choose_spec (Finset.mem_image.mp x.2)).2

lemma loopPairIndex_points {n d : ℕ} (P : LoopPairPattern n d) (i : Fin 4) :
    loopPairIndex P (⟨loopPairPoints P i, loopPairPoints_mem_support P i⟩ :
      loopPairSupport P) = i := by
  apply P.2
  have h := congrArg Prod.snd (loopPairIndex_spec P
    (⟨loopPairPoints P i, loopPairPoints_mem_support P i⟩ : loopPairSupport P))
  simpa [loopPairPoints] using h

/-- The mate of a support point of a pattern under the pairing `0 ↔ 1`, `2 ↔ 3`. -/
def loopPairMateOnSupport {n d : ℕ} (P : LoopPairPattern n d)
    (x : loopPairSupport P) : loopPairSupport P :=
  ⟨loopPairPoints P (loopPairMateIndex (loopPairIndex P x)),
    loopPairPoints_mem_support P _⟩

lemma loopPairIndex_mate {n d : ℕ} (P : LoopPairPattern n d)
    (x : loopPairSupport P) :
    loopPairIndex P (loopPairMateOnSupport P x) =
      loopPairMateIndex (loopPairIndex P x) := by
  apply P.2
  have h := congrArg Prod.snd (loopPairIndex_spec P (loopPairMateOnSupport P x))
  simpa [loopPairMateOnSupport, loopPairPoints] using h

/-- A double-loop pattern as a partial pairing on four points: `(v, f 0) ↔ (v, f 1)` and
`(v, f 2) ↔ (v, f 3)`. -/
def loopPairPartialPairing {n d : ℕ} (P : LoopPairPattern n d) :
    PartialPairing (Fin n × Fin d) where
  support := loopPairSupport P
  mate := loopPairMateOnSupport P
  involutive := by
    intro x
    apply Subtype.ext
    rw [show (loopPairMateOnSupport P (loopPairMateOnSupport P x)).1 =
        loopPairPoints P
          (loopPairMateIndex (loopPairIndex P (loopPairMateOnSupport P x))) by rfl]
    rw [loopPairIndex_mate]
    rw [loopPairMateIndex_involutive]
    exact loopPairIndex_spec P x
  fixedFree := by
    intro x h
    apply loopPairMateIndex_fixedFree (loopPairIndex P x)
    apply P.2
    have hx : loopPairPoints P (loopPairMateIndex (loopPairIndex P x)) =
        loopPairPoints P (loopPairIndex P x) := by
      calc
        loopPairPoints P (loopPairMateIndex (loopPairIndex P x)) =
            (loopPairMateOnSupport P x).1 := rfl
        _ = x.1 := congrArg Subtype.val h
        _ = loopPairPoints P (loopPairIndex P x) := (loopPairIndex_spec P x).symm
    exact congrArg Prod.snd hx

/-- The finite family of partial pairings given by all double-loop patterns. -/
noncomputable def loopPairPatternFinset (n d : ℕ) :
    Finset (PartialPairing (Fin n × Fin d)) := by
  classical
  exact Finset.univ.image loopPairPartialPairing

lemma loopPairPatternFinset_support_card {n d : ℕ}
    {q : PartialPairing (Fin n × Fin d)}
    (hq : q ∈ loopPairPatternFinset n d) : q.support.card = 4 := by
  rcases Finset.mem_image.mp hq with ⟨P, -, rfl⟩
  exact loopPairSupport_card P

lemma loopPairPatternFinset_card_le (n d : ℕ) :
    (loopPairPatternFinset n d).card ≤ n * d ^ 4 := by
  classical
  unfold loopPairPatternFinset
  calc
    (Finset.univ.image loopPairPartialPairing).card ≤
        (Finset.univ : Finset (LoopPairPattern n d)).card :=
      Finset.card_image_le
    _ = Fintype.card (LoopPairPattern n d) := by simp
    _ ≤ Fintype.card (Fin n × (Fin 4 → Fin d)) :=
      Fintype.card_subtype_le _
    _ = n * d ^ 4 := by simp

/-- The probability that a uniform random pairing extends some double-loop pattern. -/
def doubleLoopPatternProbability (n d : ℕ) : ℝ :=
  pairingExtensionUnionProbability (loopPairPatternFinset n d)

/-- The pattern probability is at most `n d⁴ (1 / (2(nd/2 - 2)))²`: there are at most `n d⁴`
patterns, each prescribing two pairs. -/
theorem doubleLoopPatternProbability_le
    {n d : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 2) :
    doubleLoopPatternProbability n d ≤
      ((n * d ^ 4 : ℕ) : ℝ) *
        (1 / ((2 * (n * d / 2 - 2) : ℕ) : ℝ)) ^ 2 := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hbound :=
    pairingExtensionUnionProbability_le_card_mul_pow_inv_of_card_eq
      (M := M) (t := 2) (loopPairPatternFinset n d) hα
      (fun q hq => by
        simpa using loopPairPatternFinset_support_card hq)
      (by simpa [M] using hpos)
  have hcard : (loopPairPatternFinset n d).card ≤ n * d ^ 4 :=
    loopPairPatternFinset_card_le n d
  have hcardR :
      ((loopPairPatternFinset n d).card : ℝ) ≤
        ((n * d ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hpow : 0 ≤ (1 / ((2 * (M - 2) : ℕ) : ℝ)) ^ 2 := by positivity
  unfold doubleLoopPatternProbability
  calc
    pairingExtensionUnionProbability (loopPairPatternFinset n d) ≤
        ((loopPairPatternFinset n d).card : ℝ) *
          (1 / ((2 * (M - 2) : ℕ) : ℝ)) ^ 2 := hbound
    _ ≤ ((n * d ^ 4 : ℕ) : ℝ) *
          (1 / ((2 * (M - 2) : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hcardR hpow
    _ = ((n * d ^ 4 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - 2) : ℕ) : ℝ)) ^ 2 := by
      rfl

/-- The pairing `p` has two loops at one cell: there are a cell `v` and four distinct ports
`f 0, …, f 3` with `f 0 ↔ f 1` and `f 2 ↔ f 3` in `p`. -/
def twoLoopsInCell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ v : Fin n, ∃ f : Fin 4 → Fin d,
    Function.Injective f ∧
      p.val (v, f 0) = (v, f 1) ∧
      p.val (v, f 2) = (v, f 3)

lemma loopPairMateOnSupport_val_at {n d : ℕ} (P : LoopPairPattern n d) (i : Fin 4) :
    (loopPairMateOnSupport P
      (⟨loopPairPoints P i, loopPairPoints_mem_support P i⟩ :
        loopPairSupport P)).1 =
      loopPairPoints P (loopPairMateIndex i) := by
  simp [loopPairMateOnSupport, loopPairIndex_points]

lemma loopPairExtension_at {n d : ℕ}
    {P : LoopPairPattern n d} {p : FinitePairingOn (Fin n × Fin d)}
    (hP : pairingExtends (loopPairPartialPairing P) p) (i : Fin 4) :
    p.val (loopPairPoints P i) =
      loopPairPoints P (loopPairMateIndex i) := by
  have h := hP ⟨loopPairPoints P i, loopPairPoints_mem_support P i⟩
  simpa [loopPairPartialPairing, loopPairMateOnSupport, loopPairIndex_points] using h

/-- A pairing has two loops at one cell iff it extends some double-loop pattern. -/
theorem twoLoopsInCell_iff_exists_loopPairExtension
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    twoLoopsInCell p ↔
      ∃ P : LoopPairPattern n d,
        pairingExtends (loopPairPartialPairing P) p := by
  constructor
  · rintro ⟨v, f, hf, h01, h23⟩
    have h10 : p.val (v, f 1) = (v, f 0) := by
      calc
        p.val (v, f 1) = p.val (p.val (v, f 0)) := by rw [h01]
        _ = (v, f 0) := p.property.1 _
    have h32 : p.val (v, f 3) = (v, f 2) := by
      calc
        p.val (v, f 3) = p.val (p.val (v, f 2)) := by rw [h23]
        _ = (v, f 2) := p.property.1 _
    let P : LoopPairPattern n d := ⟨(v, f), hf⟩
    refine ⟨P, ?_⟩
    intro x
    change p.val x.1 = (loopPairMateOnSupport P x).1
    have hxmem : x.1 ∈ loopPairSupport P := by
      have hxmem' := x.2
      change x.1 ∈ loopPairSupport P at hxmem'
      exact hxmem'
    rw [loopPairSupport] at hxmem
    rcases Finset.mem_image.mp hxmem with ⟨i, -, hxi⟩
    have hx : x =
        (⟨loopPairPoints P i, loopPairPoints_mem_support P i⟩ :
          loopPairSupport P) := by
      apply Subtype.ext
      exact hxi.symm
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hx, loopPairMateOnSupport_val_at]
      simpa [P, loopPairPoints, loopPairMateIndex] using h01
    · rw [hx, loopPairMateOnSupport_val_at]
      simpa [P, loopPairPoints, loopPairMateIndex] using h10
    · rw [hx, loopPairMateOnSupport_val_at]
      simpa [P, loopPairPoints, loopPairMateIndex] using h23
    · rw [hx, loopPairMateOnSupport_val_at]
      simpa [P, loopPairPoints, loopPairMateIndex] using h32
  · rintro ⟨P, hP⟩
    refine ⟨P.1.1, P.1.2, P.2, ?_, ?_⟩
    · have h := loopPairExtension_at hP 0
      simpa [loopPairPoints, loopPairMateIndex] using h
    · have h := loopPairExtension_at hP 2
      simpa [loopPairPoints, loopPairMateIndex] using h

theorem twoLoopsInCell_iff_pairingExtensionUnion
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    twoLoopsInCell p ↔
      ∃ q : loopPairPatternFinset n d, pairingExtends q.1 p := by
  rw [twoLoopsInCell_iff_exists_loopPairExtension]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨⟨loopPairPartialPairing P,
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩⟩, hP⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_image.mp q.2 with ⟨P, -, hqeq⟩
    refine ⟨P, ?_⟩
    rw [hqeq]
    exact hq

/-- The equivalence between pairings with two loops at one cell and the union of the pattern
extension events. -/
noncomputable def doubleLoopPairingCarrierEquiv (n d : ℕ) :
    {p : FinitePairingOn (Fin n × Fin d) // twoLoopsInCell p} ≃
      pairingExtensionUnion (loopPairPatternFinset n d) where
  toFun p :=
    ⟨p.1, (twoLoopsInCell_iff_pairingExtensionUnion p.1).mp p.2⟩
  invFun p :=
    ⟨p.1, (twoLoopsInCell_iff_pairingExtensionUnion p.1).mpr p.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The probability that a uniform random pairing on `Fin n × Fin d` has two loops at one cell. -/
def doubleLoopPairingProbability (n d : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) // twoLoopsInCell p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

theorem doubleLoopPairingProbability_eq_patternProbability (n d : ℕ) :
    doubleLoopPairingProbability n d = doubleLoopPatternProbability n d := by
  unfold doubleLoopPairingProbability doubleLoopPatternProbability
    pairingExtensionUnionProbability
  rw [Fintype.card_congr (doubleLoopPairingCarrierEquiv n d)]

/-- The probability of two loops at one cell is at most `n d⁴ (1 / (2(nd/2 - 2)))²`. -/
theorem doubleLoopPairingProbability_le
    {n d : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 2) :
    doubleLoopPairingProbability n d ≤
      ((n * d ^ 4 : ℕ) : ℝ) *
        (1 / ((2 * (n * d / 2 - 2) : ℕ) : ℝ)) ^ 2 := by
  rw [doubleLoopPairingProbability_eq_patternProbability]
  exact doubleLoopPatternProbability_le hparity hpos

/-- The estimate for loops of multiplicity greater than one in Lemma 3.2, for `d`-regular pairings:
if `nd` is even and at least `16`, the probability of two loops at one cell is at most
`4 d² / n`. -/
theorem doubleLoopPairingProbability_le_regular_scale
    {n d : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) :
    doubleLoopPairingProbability n d ≤
      4 * ((d : ℝ) ^ 2 / (n : ℝ)) := by
  have hpos : 0 < n * d / 2 - 2 := by omega
  have hbase := doubleLoopPairingProbability_le hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 2) := by omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 2) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 2) : ℕ) : ℝ)) ^ 2 ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ 2 := by
    have hMnat : 0 < n * d / 2 := by omega
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - 2) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hcard :
      ((n * d ^ 4 : ℕ) : ℝ) ≥ 0 := by positivity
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
    doubleLoopPairingProbability n d ≤
        ((n * d ^ 4 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - 2) : ℕ) : ℝ)) ^ 2 := hbase
    _ ≤ ((n * d ^ 4 : ℕ) : ℝ) *
          (1 / ((n * d / 2 : ℕ) : ℝ)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hpow hcard
    _ = 4 * ((d : ℝ) ^ 2 / (n : ℝ)) := by
      norm_num [Nat.cast_mul, Nat.cast_pow]
      rw [hM_eq]
      field_simp [hnreal]
      ring

end
end
end Games.FeigeKilian
