import Games.FeigeKilian.McKayWormald.SwitchingRatios

/-!
# McKay–Wormald: ordered loop-family patterns

A loop-family pattern is an ordered list of `r` loops `(v, i, j)` with `i < j`, each pairing the
half-edges `(v, i)` and `(v, j)`, with all `2 r` half-edges distinct. Its partial pairing
(`loopFamilyPartialPairing`) pairs the two half-edges of each loop. This file defines these
patterns, counts them (at most `(n d²)^r`), and shows that a pairing in
`mckayWormaldNoTripleCarrier` with more than `L` loops extends the partial pairing of some pattern
with `L + 1` loops. This is the first step of the loop-tail estimate: the probability of many loops
is bounded by a union over prescribed pairs.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The `2 r` ports of an ordered family of `r` loops: `Sum.inl a` and `Sum.inr a` are the two
half-edges of the `a`-th loop. -/
def LoopFamilyIndex (r : ℕ) := Sum (Fin r) (Fin r)

noncomputable instance loopFamilyIndexFintype (r : ℕ) :
    Fintype (LoopFamilyIndex r) := by
  unfold LoopFamilyIndex
  infer_instance

/-- The other port of the same loop: `Sum.inl a ↔ Sum.inr a`. -/
def loopFamilyMateIndex {r : ℕ} :
    LoopFamilyIndex r → LoopFamilyIndex r
  | Sum.inl a => Sum.inr a
  | Sum.inr a => Sum.inl a

lemma loopFamilyMateIndex_involutive {r : ℕ} :
    Function.Involutive (loopFamilyMateIndex (r := r)) := by
  intro i
  cases i <;> rfl

lemma loopFamilyMateIndex_fixedFree {r : ℕ} :
    ∀ i, loopFamilyMateIndex (r := r) i ≠ i := by
  intro i
  cases i with
  | inl a => intro h; cases h
  | inr a => intro h; cases h

/-- Raw data for an ordered list of `r` loops: for each `a`, a vertex and two of its ports. -/
def LoopFamilyData (n d r : ℕ) :=
  Fin r → (Fin n × (Fin d × Fin d))

noncomputable instance loopFamilyDataFintype (n d r : ℕ) :
    Fintype (LoopFamilyData n d r) := by
  unfold LoopFamilyData
  infer_instance

/-- The half-edge at a port: `Sum.inl a` gives `(v, i)` and `Sum.inr a` gives `(v, j)` for the
`a`-th entry `(v, i, j)`. -/
def loopFamilyPointsRaw {n d r : ℕ}
    (z : LoopFamilyData n d r) :
    LoopFamilyIndex r → Fin n × Fin d
  | Sum.inl a => ((z a).1, (z a).2.1)
  | Sum.inr a => ((z a).1, (z a).2.2)

/-- An ordered loop family: loop data `(v, i, j)` with `i < j` in every entry and all `2 r`
half-edges distinct. -/
def LoopFamilyPattern (n d r : ℕ) :=
  {z : LoopFamilyData n d r //
    (∀ a, (z a).2.1 < (z a).2.2) ∧
      Function.Injective (loopFamilyPointsRaw z)}

noncomputable instance loopFamilyPatternFintype (n d r : ℕ) :
    Fintype (LoopFamilyPattern n d r) := by
  unfold LoopFamilyPattern
  infer_instance

/-- The half-edge at each port of a loop-family pattern. -/
def loopFamilyPoints {n d r : ℕ} (P : LoopFamilyPattern n d r) :
    LoopFamilyIndex r → Fin n × Fin d :=
  loopFamilyPointsRaw P.1

lemma loopFamilyPoints_injective {n d r : ℕ}
    (P : LoopFamilyPattern n d r) :
    Function.Injective (loopFamilyPoints P) :=
  P.2.2

/-- The `2 r` half-edges used by a loop-family pattern. -/
def loopFamilySupport {n d r : ℕ} (P : LoopFamilyPattern n d r) :
    Finset (Fin n × Fin d) :=
  Finset.univ.image (loopFamilyPoints P)

lemma loopFamilyPoints_mem_support {n d r : ℕ}
    (P : LoopFamilyPattern n d r) (i : LoopFamilyIndex r) :
    loopFamilyPoints P i ∈ loopFamilySupport P := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma loopFamilySupport_card {n d r : ℕ}
    (P : LoopFamilyPattern n d r) :
    (loopFamilySupport P).card = 2 * r := by
  rw [loopFamilySupport,
    Finset.card_image_of_injective _ (loopFamilyPoints_injective P)]
  change Fintype.card (LoopFamilyIndex r) = 2 * r
  simp only [LoopFamilyIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Recover the port index of a point in a pattern support. -/
noncomputable def loopFamilyIndex {n d r : ℕ}
    (P : LoopFamilyPattern n d r)
    (x : loopFamilySupport P) : LoopFamilyIndex r := by
  have hx :
      x.1 ∈ (Finset.univ : Finset (LoopFamilyIndex r)).image
        (loopFamilyPoints P) := by
    simpa [loopFamilySupport] using x.2
  exact Classical.choose (Finset.mem_image.mp hx)

lemma loopFamilyIndex_spec {n d r : ℕ}
    (P : LoopFamilyPattern n d r)
    (x : loopFamilySupport P) :
    loopFamilyPoints P (loopFamilyIndex P x) = x.1 := by
  have hx :
      x.1 ∈ (Finset.univ : Finset (LoopFamilyIndex r)).image
        (loopFamilyPoints P) := by
    simpa [loopFamilySupport] using x.2
  exact (Classical.choose_spec (Finset.mem_image.mp hx)).2

/-- The mate of a support half-edge: the other half-edge of the same loop. -/
def loopFamilyMateOnSupport {n d r : ℕ}
    (P : LoopFamilyPattern n d r)
    (x : loopFamilySupport P) : loopFamilySupport P :=
  ⟨loopFamilyPoints P
      (loopFamilyMateIndex (loopFamilyIndex P x)),
    loopFamilyPoints_mem_support P _⟩

lemma loopFamilyIndex_mate {n d r : ℕ}
    (P : LoopFamilyPattern n d r)
    (x : loopFamilySupport P) :
    loopFamilyIndex P (loopFamilyMateOnSupport P x) =
      loopFamilyMateIndex (loopFamilyIndex P x) := by
  apply loopFamilyPoints_injective P
  simpa [loopFamilyMateOnSupport] using
    loopFamilyIndex_spec P (loopFamilyMateOnSupport P x)

/-- The partial pairing induced by the selected loop-family blocks. -/
def loopFamilyPartialPairing {n d r : ℕ}
    (P : LoopFamilyPattern n d r) :
    PartialPairing (Fin n × Fin d) where
  support := loopFamilySupport P
  mate := loopFamilyMateOnSupport P
  involutive := by
    intro x
    apply Subtype.ext
    change loopFamilyPoints P
        (loopFamilyMateIndex
          (loopFamilyIndex P (loopFamilyMateOnSupport P x))) = x.1
    rw [loopFamilyIndex_mate, loopFamilyMateIndex_involutive]
    exact loopFamilyIndex_spec P x
  fixedFree := by
    intro x h
    apply loopFamilyMateIndex_fixedFree (loopFamilyIndex P x)
    apply loopFamilyPoints_injective P
    have hx :
        loopFamilyPoints P
            (loopFamilyMateIndex (loopFamilyIndex P x)) =
          loopFamilyPoints P (loopFamilyIndex P x) := by
      calc
        loopFamilyPoints P
              (loopFamilyMateIndex (loopFamilyIndex P x)) =
            (loopFamilyMateOnSupport P x).1 := rfl
        _ = x.1 := congrArg Subtype.val h
        _ = loopFamilyPoints P (loopFamilyIndex P x) :=
          (loopFamilyIndex_spec P x).symm
    exact hx

/-- The finite image of ordered loop-family patterns. -/
noncomputable def loopFamilyPatternFinset (n d r : ℕ) :
    Finset (PartialPairing (Fin n × Fin d)) := by
  classical
  exact Finset.univ.image
    (loopFamilyPartialPairing (n := n) (d := d) (r := r))

lemma loopFamilyPatternFinset_support_card {n d r : ℕ}
    {q : PartialPairing (Fin n × Fin d)}
    (hq : q ∈ loopFamilyPatternFinset n d r) :
    q.support.card = 2 * r := by
  change q ∈ (Finset.univ : Finset (LoopFamilyPattern n d r)).image
    (loopFamilyPartialPairing (n := n) (d := d) (r := r)) at hq
  rcases Finset.mem_image.mp hq with ⟨P, -, rfl⟩
  exact loopFamilySupport_card P

/-- The number of loop-family partial pairings is at most `(n d²)^r`, counting ordered families
before dividing by the `r!` orderings. -/
lemma loopFamilyPatternFinset_card_le (n d r : ℕ) :
    (loopFamilyPatternFinset n d r).card ≤
      (n * d ^ 2) ^ r := by
  classical
  unfold loopFamilyPatternFinset
  calc
    (Finset.univ.image loopFamilyPartialPairing).card ≤
        (Finset.univ : Finset (LoopFamilyPattern n d r)).card :=
      Finset.card_image_le
    _ = Fintype.card (LoopFamilyPattern n d r) := by simp
    _ ≤ Fintype.card (LoopFamilyData n d r) :=
      Fintype.card_subtype_le _
    _ = (n * d ^ 2) ^ r := by
      change Fintype.card (Fin r → (Fin n × (Fin d × Fin d))) =
        (n * d ^ 2) ^ r
      simp [pow_two]

/-- A pairing in `mckayWormaldNoTripleCarrier` with more than `L` loops extends the partial pairing
of some ordered family of `L + 1` loops. -/
theorem mckayWormaldNoTripleLoopTail_implies_loopFamilyExtension
    {n d L : ℕ}
    {p : mckayWormaldNoTripleCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1.1 > L) :
    ∃ P : LoopFamilyPattern n d (L + 1),
      pairingExtends (loopFamilyPartialPairing P) p.1.1 := by
  obtain ⟨s, hs, hscard⟩ :=
    mckayWormaldNoTripleLoopTail_exists_subset hL
  let p0 : FinitePairingOn (Fin n × Fin d) := p.1.1
  have hs0 : s ⊆ mckayWormaldLoopPairFinset p0 := by
    exact hs
  have hdisj : Disjoint s (s.image p0.1) := by
    apply Finset.disjoint_of_subset_left hs0
    apply Finset.disjoint_of_subset_right
      (Finset.image_subset_image hs0)
    exact mckayWormaldLoopPairFinset_disjoint_image p0
  let e : Fin (L + 1) ≃ {x // x ∈ s} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hscard.symm)
  let z : LoopFamilyData n d (L + 1) := fun a =>
    let x := (e a).1
    (x.1, (x.2, (p0.1 x).2))
  have hz_cells : ∀ a, (z a).2.1 < (z a).2.2 := by
    intro a
    have hx := Finset.mem_filter.mp (hs (e a).2)
    have hcell : (p0.1 (e a).1).1 = (e a).1.1 := hx.2.1
    have hport : (e a).1 < p0.1 (e a).1 := hx.2.2
    rcases Prod.mk_lt_mk.mp hport with hcell' | hport'
    · exfalso
      exact lt_irrefl _ (hcell'.1.trans_eq hcell)
    · exact hport'.2
  have hz_points : Function.Injective (loopFamilyPointsRaw z) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            have hxy : (e i).1 = (e j).1 := by
              apply Prod.ext
              · exact congrArg Prod.fst hij
              · exact congrArg Prod.snd hij
            exact congrArg Sum.inl (e.injective (Subtype.ext hxy))
        | inr j =>
            exfalso
            have hxi : (e i).1 ∈ s := (e i).2
            have hxj : (e j).1 ∈ s := (e j).2
            have hcellj :
                (p0.1 (e j).1).1 = (e j).1.1 :=
              (Finset.mem_filter.mp (hs (e j).2)).2.1
            have hcross' :
                ((e j).1.1, (p0.1 (e j).1).2) = (e i).1 := by
              simpa [loopFamilyPointsRaw, z] using hij.symm
            have hcross_cell :
                (e j).1.1 = (e i).1.1 :=
              (Prod.ext_iff.mp hcross').1
            have hcross_port :
                (p0.1 (e j).1).2 = (e i).1.2 :=
              (Prod.ext_iff.mp hcross').2
            have hcross : p0.1 (e j).1 = (e i).1 := by
              apply Prod.ext
              · exact hcellj.trans hcross_cell
              · exact hcross_port
            exact Finset.disjoint_left.mp hdisj hxi
              (Finset.mem_image.mpr ⟨(e j).1, hxj, hcross⟩)
    | inr i =>
        cases j with
        | inl j =>
            exfalso
            have hxi : (e i).1 ∈ s := (e i).2
            have hxj : (e j).1 ∈ s := (e j).2
            have hcelli :
                (p0.1 (e i).1).1 = (e i).1.1 :=
              (Finset.mem_filter.mp (hs (e i).2)).2.1
            have hcross' :
                ((e i).1.1, (p0.1 (e i).1).2) = (e j).1 := by
              simpa [loopFamilyPointsRaw, z] using hij
            have hcross_cell :
                (e i).1.1 = (e j).1.1 :=
              (Prod.ext_iff.mp hcross').1
            have hcross_port :
                (p0.1 (e i).1).2 = (e j).1.2 :=
              (Prod.ext_iff.mp hcross').2
            have hcross : p0.1 (e i).1 = (e j).1 := by
              apply Prod.ext
              · exact hcelli.trans hcross_cell
              · exact hcross_port
            exact Finset.disjoint_left.mp hdisj hxj
              (Finset.mem_image.mpr ⟨(e i).1, hxi, hcross⟩)
        | inr j =>
            have hxi := Finset.mem_filter.mp (hs (e i).2)
            have hxj := Finset.mem_filter.mp (hs (e j).2)
            have hcelli :
                (p0.1 (e i).1).1 = (e i).1.1 := hxi.2.1
            have hcellj :
                (p0.1 (e j).1).1 = (e j).1.1 := hxj.2.1
            have hcell_eq :
                (e i).1.1 = (e j).1.1 := by
              simpa [loopFamilyPointsRaw, z] using
                congrArg Prod.fst hij
            have hport_eq :
                (p0.1 (e i).1).2 = (p0.1 (e j).1).2 := by
              simpa [loopFamilyPointsRaw, z] using
                congrArg Prod.snd hij
            have hmate : p0.1 (e i).1 = p0.1 (e j).1 := by
              apply Prod.ext
              · exact hcelli.trans (hcell_eq.trans hcellj.symm)
              · exact hport_eq
            have hxy : (e i).1 = (e j).1 :=
              mckayWormaldPairing_injective p0 hmate
            exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  let P : LoopFamilyPattern n d (L + 1) :=
    ⟨z, ⟨hz_cells, hz_points⟩⟩
  refine ⟨P, ?_⟩
  intro a
  cases hindex : loopFamilyIndex P a with
  | inl i =>
      have hleft :
          loopFamilyPoints P (Sum.inl i) = a.1 := by
        rw [← hindex]
        exact loopFamilyIndex_spec P a
      have hx := Finset.mem_filter.mp (hs (e i).2)
      have hcell :
          (p0.1 (e i).1).1 = (e i).1.1 := hx.2.1
      have hpair :
          p0.1 (e i).1 = loopFamilyPoints P (Sum.inr i) := by
        apply Prod.ext
        · exact hcell
        · rfl
      calc
        p.1.1.1 a.1 = p0.1 a.1 := rfl
        _ = p0.1 (loopFamilyPoints P (Sum.inl i)) :=
          congrArg p0.1 hleft.symm
        _ = p0.1 (e i).1 := by rfl
        _ = loopFamilyPoints P (Sum.inr i) := hpair
        _ = (loopFamilyPartialPairing P).mate a := by
          change loopFamilyPoints P (Sum.inr i) =
            loopFamilyPoints P
              (loopFamilyMateIndex (loopFamilyIndex P a))
          rw [hindex]
          rfl
  | inr i =>
      have hright :
          loopFamilyPoints P (Sum.inr i) = a.1 := by
        rw [← hindex]
        exact loopFamilyIndex_spec P a
      have hx := Finset.mem_filter.mp (hs (e i).2)
      have hcell :
          (p0.1 (e i).1).1 = (e i).1.1 := hx.2.1
      have hpair :
          p0.1 (e i).1 = loopFamilyPoints P (Sum.inr i) := by
        apply Prod.ext
        · exact hcell
        · rfl
      have hleft :
          loopFamilyPoints P (Sum.inl i) = (e i).1 := by
        rfl
      calc
        p.1.1.1 a.1 = p0.1 a.1 := rfl
        _ = p0.1 (loopFamilyPoints P (Sum.inr i)) :=
          congrArg p0.1 hright.symm
        _ = p0.1 (p0.1 (e i).1) := by rw [hpair]
        _ = (e i).1 := p0.property.1 _
        _ = loopFamilyPoints P (Sum.inl i) := hleft.symm
        _ = (loopFamilyPartialPairing P).mate a := by
          change loopFamilyPoints P (Sum.inl i) =
            loopFamilyPoints P
              (loopFamilyMateIndex (loopFamilyIndex P a))
          rw [hindex]
          rfl

end
end
end Games.FeigeKilian
