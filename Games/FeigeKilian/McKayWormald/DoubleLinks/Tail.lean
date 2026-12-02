import Games.FeigeKilian.McKayWormald.Loops.Probability

/-!
# McKay--Wormald: ordered double-link families

In the configuration model with `n` cells of `d` ports each, a double link is a pair of cells
`u < v` joined by exactly two links. This file defines ordered families of `r` double links as
prescribed partial pairings: each block has two ports in each of its two cells, so it prescribes
two pairs and four support points. The main results are that a pairing contains such a family iff
it extends one of the prescribed partial pairings
(`rDoubleLinksInDistinctCells_iff_pairingExtensionUnion`), and that `r` double links in a
configuration produce a family (`rDoubleCellPairs_implies_rDoubleLinksInDistinctCells`). The
family is ordered by its block index, so the probability estimate keeps the factor `r!` from the
orderings of an unordered set of double links.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Index set of the `4 r` points of an `r`-block double-link family: `Sum.inl (a, i)` is the
`i`-th port of block `a` in its left cell, `Sum.inr (a, i)` its mate in the right cell. -/
def DoubleLinkFamilyIndex (r : ℕ) :=
  Sum (Fin r × Fin 2) (Fin r × Fin 2)

noncomputable instance doubleLinkFamilyIndexFintype (r : ℕ) :
    Fintype (DoubleLinkFamilyIndex r) := by
  unfold DoubleLinkFamilyIndex
  infer_instance

/-- Swaps the left and right copy of an index: the prescribed mate of each point. -/
def doubleLinkFamilyMateIndex {r : ℕ} :
    DoubleLinkFamilyIndex r → DoubleLinkFamilyIndex r
  | Sum.inl x => Sum.inr x
  | Sum.inr x => Sum.inl x

lemma doubleLinkFamilyMateIndex_involutive {r : ℕ} :
    Function.Involutive (doubleLinkFamilyMateIndex (r := r)) := by
  intro i
  cases i <;> rfl

lemma doubleLinkFamilyMateIndex_fixedFree {r : ℕ} :
    ∀ i, doubleLinkFamilyMateIndex (r := r) i ≠ i := by
  intro i
  cases i with
  | inl x => intro h; cases h
  | inr x => intro h; cases h

/-- Data of one double-link block: a cell pair `(u, v)`, two ports of `u` and two ports of `v`. -/
def DoubleLinkData (n d : ℕ) :=
  (Fin n × Fin n) × ((Fin 2 → Fin d) × (Fin 2 → Fin d))

noncomputable instance doubleLinkDataFintype (n d : ℕ) :
    Fintype (DoubleLinkData n d) := by
  unfold DoubleLinkData
  infer_instance

/-- Data of an ordered family of `r` double-link blocks. -/
def DoubleLinkFamilyData (n d r : ℕ) :=
  Fin r → DoubleLinkData n d

/-- The points named by family data: `Sum.inl (a, i)` is port `i` of block `a` in its left cell,
`Sum.inr (a, i)` the corresponding port in its right cell. -/
def doubleLinkFamilyPointsRaw {n d r : ℕ}
    (z : DoubleLinkFamilyData n d r) :
    DoubleLinkFamilyIndex r → Fin n × Fin d
  | Sum.inl ⟨a, i⟩ => ((z a).1.1, (z a).2.1 i)
  | Sum.inr ⟨a, i⟩ => ((z a).1.2, (z a).2.2 i)

/-- An admissible ordered `r`-block double-link family: in every block the left cell is smaller
than the right cell, and the `4 r` named points are pairwise distinct. -/
def DoubleLinkFamilyPattern (n d r : ℕ) :=
  {z : DoubleLinkFamilyData n d r //
    (∀ a, (z a).1.1 < (z a).1.2) ∧
      Function.Injective (doubleLinkFamilyPointsRaw z)}

noncomputable instance doubleLinkFamilyDataFintype (n d r : ℕ) :
    Fintype (DoubleLinkFamilyData n d r) := by
  unfold DoubleLinkFamilyData DoubleLinkData
  infer_instance

noncomputable instance doubleLinkFamilyPatternFintype (n d r : ℕ) :
    Fintype (DoubleLinkFamilyPattern n d r) := by
  unfold DoubleLinkFamilyPattern
  infer_instance

/-- The `4 r` points named by a double-link family pattern. -/
def doubleLinkFamilyPoints {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    DoubleLinkFamilyIndex r → Fin n × Fin d :=
  doubleLinkFamilyPointsRaw P.1

lemma doubleLinkFamilyPoints_injective {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    Function.Injective (doubleLinkFamilyPoints P) := by
  exact P.2.2

/-- The set of `4 r` points used by a double-link family pattern. -/
def doubleLinkFamilySupport {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    Finset (Fin n × Fin d) :=
  Finset.univ.image (doubleLinkFamilyPoints P)

lemma doubleLinkFamilyPoints_mem_support {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r)
    (i : DoubleLinkFamilyIndex r) :
    doubleLinkFamilyPoints P i ∈ doubleLinkFamilySupport P := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma doubleLinkFamilySupport_card {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    (doubleLinkFamilySupport P).card = 4 * r := by
  rw [doubleLinkFamilySupport,
    Finset.card_image_of_injective _ (doubleLinkFamilyPoints_injective P)]
  change Fintype.card (DoubleLinkFamilyIndex r) = 4 * r
  simp only [DoubleLinkFamilyIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- The index of a support point of a pattern (the inverse of `doubleLinkFamilyPoints` on its
image). -/
noncomputable def doubleLinkFamilyIndex {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r)
    (x : doubleLinkFamilySupport P) : DoubleLinkFamilyIndex r := by
  have hx :
      x.1 ∈ (Finset.univ : Finset (DoubleLinkFamilyIndex r)).image
        (doubleLinkFamilyPoints P) := by
    simpa [doubleLinkFamilySupport] using x.2
  exact Classical.choose (Finset.mem_image.mp hx)

lemma doubleLinkFamilyIndex_spec {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r)
    (x : doubleLinkFamilySupport P) :
    doubleLinkFamilyPoints P (doubleLinkFamilyIndex P x) = x.1 := by
  have hx :
      x.1 ∈ (Finset.univ : Finset (DoubleLinkFamilyIndex r)).image
        (doubleLinkFamilyPoints P) := by
    simpa [doubleLinkFamilySupport] using x.2
  exact (Classical.choose_spec (Finset.mem_image.mp hx)).2

lemma doubleLinkFamilyIndex_points {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r)
    (i : DoubleLinkFamilyIndex r) :
    doubleLinkFamilyIndex P
        (⟨doubleLinkFamilyPoints P i,
          doubleLinkFamilyPoints_mem_support P i⟩ :
          doubleLinkFamilySupport P) = i := by
  apply doubleLinkFamilyPoints_injective P
  exact doubleLinkFamilyIndex_spec P
    (⟨doubleLinkFamilyPoints P i,
      doubleLinkFamilyPoints_mem_support P i⟩ :
      doubleLinkFamilySupport P)

/-- The prescribed mate of a support point: the point with the swapped index. -/
def doubleLinkFamilyMateOnSupport {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r)
    (x : doubleLinkFamilySupport P) : doubleLinkFamilySupport P :=
  ⟨doubleLinkFamilyPoints P
      (doubleLinkFamilyMateIndex (doubleLinkFamilyIndex P x)),
    doubleLinkFamilyPoints_mem_support P _⟩

lemma doubleLinkFamilyIndex_mate {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r)
    (x : doubleLinkFamilySupport P) :
    doubleLinkFamilyIndex P (doubleLinkFamilyMateOnSupport P x) =
      doubleLinkFamilyMateIndex (doubleLinkFamilyIndex P x) := by
  apply doubleLinkFamilyPoints_injective P
  simpa [doubleLinkFamilyMateOnSupport] using
    doubleLinkFamilyIndex_spec P (doubleLinkFamilyMateOnSupport P x)

/-- The partial pairing prescribed by a double-link family pattern: each left port is paired
with the corresponding right port. -/
def doubleLinkFamilyPartialPairing {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    PartialPairing (Fin n × Fin d) where
  support := doubleLinkFamilySupport P
  mate := doubleLinkFamilyMateOnSupport P
  involutive := by
    intro x
    apply Subtype.ext
    change doubleLinkFamilyPoints P
        (doubleLinkFamilyMateIndex
          (doubleLinkFamilyIndex P (doubleLinkFamilyMateOnSupport P x))) = x.1
    rw [doubleLinkFamilyIndex_mate,
      doubleLinkFamilyMateIndex_involutive]
    exact doubleLinkFamilyIndex_spec P x
  fixedFree := by
    intro x h
    apply doubleLinkFamilyMateIndex_fixedFree
      (doubleLinkFamilyIndex P x)
    apply doubleLinkFamilyPoints_injective P
    calc
      doubleLinkFamilyPoints P
          (doubleLinkFamilyMateIndex (doubleLinkFamilyIndex P x)) =
          (doubleLinkFamilyMateOnSupport P x).1 := rfl
      _ = x.1 := congrArg Subtype.val h
      _ = doubleLinkFamilyPoints P (doubleLinkFamilyIndex P x) :=
        (doubleLinkFamilyIndex_spec P x).symm

/-- The set of partial pairings prescribed by all ordered `r`-block double-link family
patterns. -/
noncomputable def doubleLinkFamilyPatternFinset (n d r : ℕ) :
    Finset (PartialPairing (Fin n × Fin d)) := by
  classical
  exact Finset.univ.image
    (doubleLinkFamilyPartialPairing (n := n) (d := d) (r := r))

lemma doubleLinkFamilyPatternFinset_support_card {n d r : ℕ}
    {q : PartialPairing (Fin n × Fin d)}
    (hq : q ∈ doubleLinkFamilyPatternFinset n d r) :
    q.support.card = 4 * r := by
  change q ∈ (Finset.univ : Finset (DoubleLinkFamilyPattern n d r)).image
    (doubleLinkFamilyPartialPairing (n := n) (d := d) (r := r)) at hq
  rcases Finset.mem_image.mp hq with ⟨P, -, rfl⟩
  exact doubleLinkFamilySupport_card P

lemma doubleLinkFamilyPatternFinset_card_le (n d r : ℕ) :
    (doubleLinkFamilyPatternFinset n d r).card ≤
      (n * n * d ^ 2 * d ^ 2) ^ r := by
  classical
  unfold doubleLinkFamilyPatternFinset
  calc
    (Finset.univ.image doubleLinkFamilyPartialPairing).card ≤
        (Finset.univ : Finset (DoubleLinkFamilyPattern n d r)).card :=
      Finset.card_image_le
    _ = Fintype.card (DoubleLinkFamilyPattern n d r) := by simp
    _ ≤ Fintype.card (DoubleLinkFamilyData n d r) :=
      Fintype.card_subtype_le _
    _ = (n * n * d ^ 2 * d ^ 2) ^ r := by
      change Fintype.card (Fin r → DoubleLinkData n d) =
        (n * n * d ^ 2 * d ^ 2) ^ r
      rw [Fintype.card_fun]
      simp [DoubleLinkData, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The pairing `p` contains an ordered family of `r` double-link blocks: there is a pattern
whose `4 r` points are distinct and whose `2 r` prescribed pairs are all links of `p`. Different
blocks may use the same cell pair, provided their ports differ. -/
def rDoubleLinksInDistinctCells {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ P : DoubleLinkFamilyPattern n d r,
    ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i))

lemma doubleLinkFamilyExtension_at {n d r : ℕ}
    {P : DoubleLinkFamilyPattern n d r}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hP : pairingExtends (doubleLinkFamilyPartialPairing P) p)
    (i : DoubleLinkFamilyIndex r) :
    p.val (doubleLinkFamilyPoints P i) =
      doubleLinkFamilyPoints P (doubleLinkFamilyMateIndex i) := by
  have h := hP ⟨doubleLinkFamilyPoints P i,
    doubleLinkFamilyPoints_mem_support P i⟩
  simpa [doubleLinkFamilyPartialPairing, doubleLinkFamilyMateOnSupport,
    doubleLinkFamilyIndex_points] using h

theorem doubleLinkFamilySemanticExtension_iff_pairingExtends
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    {P : DoubleLinkFamilyPattern n d r} :
    (∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i))) ↔
      pairingExtends (doubleLinkFamilyPartialPairing P) p := by
  constructor
  · intro hP
    have hAll : ∀ i : DoubleLinkFamilyIndex r,
        p.val (doubleLinkFamilyPoints P i) =
          doubleLinkFamilyPoints P (doubleLinkFamilyMateIndex i) := by
      intro i
      cases i with
      | inl x => exact hP x.1 x.2
      | inr x =>
          have h := p.property.1
            (doubleLinkFamilyPoints P (Sum.inl x))
          rw [hP x.1 x.2] at h
          exact h
    intro x
    have hx := hAll (doubleLinkFamilyIndex P x)
    rw [← doubleLinkFamilyIndex_spec P x]
    simpa [doubleLinkFamilyPartialPairing,
      doubleLinkFamilyMateOnSupport] using hx
  · intro hP a i
    have h := doubleLinkFamilyExtension_at hP (Sum.inl (a, i))
    simpa [doubleLinkFamilyMateIndex] using h

/-- A pairing contains an ordered `r`-block double-link family iff it extends one of the
partial pairings in `doubleLinkFamilyPatternFinset n d r`. -/
theorem rDoubleLinksInDistinctCells_iff_pairingExtensionUnion
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    rDoubleLinksInDistinctCells (r := r) p ↔
      ∃ q : doubleLinkFamilyPatternFinset n d r,
        pairingExtends q.1 p := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨⟨doubleLinkFamilyPartialPairing P,
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩⟩,
      (doubleLinkFamilySemanticExtension_iff_pairingExtends).mp hP⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_image.mp q.2 with ⟨P, -, hqeq⟩
    refine ⟨P, ?_⟩
    apply (doubleLinkFamilySemanticExtension_iff_pairingExtends).mpr
    rw [hqeq]
    exact hq

/-- The pairing `p` has `r` distinct cell pairs `u < v`, listed in order, each joined by exactly
two links. -/
def rDoubleCellPairs {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ c : Fin r → Fin n × Fin n,
    Function.Injective c ∧
      ∀ a, (c a).1 < (c a).2 ∧
        pairingCellMultiplicity p (c a).1 (c a).2 = 2

/-- `rDoubleCellPairs (r := r) p` holds iff `p` has at least `r` double links. -/
theorem rDoubleCellPairs_iff_card_le {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    rDoubleCellPairs (r := r) p ↔
      r ≤ (mckayWormaldDoubleLinkFinset p).card := by
  constructor
  · rintro ⟨c, hc, hdouble⟩
    let f : Fin r → {uv // uv ∈ mckayWormaldDoubleLinkFinset p} :=
      fun a =>
        ⟨c a, by
          simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact hdouble a⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply hc
      exact congrArg Subtype.val hab
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hcard
    simpa using hcard
  · intro hcard
    let e : {uv // uv ∈ mckayWormaldDoubleLinkFinset p} ≃
        Fin ((mckayWormaldDoubleLinkFinset p).card) := by
      apply Fintype.equivOfCardEq
      simp
    let f : Fin r → {uv // uv ∈ mckayWormaldDoubleLinkFinset p} := fun a =>
      e.symm (Fin.castLE hcard a)
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.castLE_injective hcard
      exact e.symm.injective (by simpa [f] using hab)
    refine ⟨fun a => (f a).1, ?_, ?_⟩
    · intro a b hab
      apply hf
      apply Subtype.ext
      exact hab
    · intro a
      exact Finset.mem_filter.mp (f a).2 |>.2

/-- The double-link block read off a cell pair `(u, v)` joined by exactly two links: the two
ports of `u` paired into `v` and their mates in `v`. -/
noncomputable def doubleLinkCellPairData {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 2) : DoubleLinkData n d :=
  let e : Fin 2 ≃ pairingCellFiber p u v := by
    apply Fintype.equivOfCardEq
    simpa [pairingCellMultiplicity] using hcard.symm
  let f : Fin 2 → Fin d := fun i => (e i).1
  let g : Fin 2 → Fin d := fun i => (p.1 (u, f i)).2
  ((u, v), (f, g))

lemma doubleLinkCellPairData_left_cell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 2) :
    (doubleLinkCellPairData p u v hcard).1.1 = u := by
  simp [doubleLinkCellPairData]

lemma doubleLinkCellPairData_right_cell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 2) :
    (doubleLinkCellPairData p u v hcard).1.2 = v := by
  simp [doubleLinkCellPairData]

lemma doubleLinkCellPairData_left_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 2) :
    Function.Injective (doubleLinkCellPairData p u v hcard).2.1 := by
  intro i j hij
  unfold doubleLinkCellPairData at hij
  dsimp at hij
  apply (Fintype.equivOfCardEq (α := Fin 2)
    (β := pairingCellFiber p u v) (by
      simpa [pairingCellMultiplicity] using hcard.symm)).injective
  apply Subtype.ext
  exact hij

lemma doubleLinkCellPortMap_right_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (e : Fin 2 ≃ pairingCellFiber p u v) :
    Function.Injective (fun i : Fin 2 => (p.1 (u, (e i).1)).2) := by
  intro i j hij
  have hpoint : p.1 (u, (e i).1) = p.1 (u, (e j).1) := by
    apply Prod.ext
    · exact (e i).2.trans (e j).2.symm
    · exact hij
  have hsource := (Function.Involutive.injective p.property.1) hpoint
  have hports : (e i).1 = (e j).1 := congrArg Prod.snd hsource
  apply e.injective
  exact Subtype.ext hports

lemma doubleLinkCellPairData_right_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 2) :
    Function.Injective (doubleLinkCellPairData p u v hcard).2.2 := by
  let e : Fin 2 ≃ pairingCellFiber p u v := by
    apply Fintype.equivOfCardEq
    simpa [pairingCellMultiplicity] using hcard.symm
  simpa [doubleLinkCellPairData, e] using
    doubleLinkCellPortMap_right_injective p u v e

lemma doubleLinkCellPairData_pair_eval {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 2) (i : Fin 2) :
    p.1 (u, (doubleLinkCellPairData p u v hcard).2.1 i) =
      (v, (doubleLinkCellPairData p u v hcard).2.2 i) := by
  unfold doubleLinkCellPairData
  dsimp
  apply Prod.ext
  · exact (Fintype.equivOfCardEq (α := Fin 2)
      (β := pairingCellFiber p u v) (by
        simpa [pairingCellMultiplicity] using hcard.symm) i).2
  · rfl

/-- `r` distinct double-link cell pairs give an ordered `r`-block double-link family. -/
theorem rDoubleCellPairs_implies_rDoubleLinksInDistinctCells
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : rDoubleCellPairs (r := r) p) :
    rDoubleLinksInDistinctCells (r := r) p := by
  rcases hevent with ⟨c, hc, hdouble⟩
  let z : DoubleLinkFamilyData n d r := fun a =>
    doubleLinkCellPairData p (c a).1 (c a).2 (hdouble a).2
  have hz_cells : ∀ a, (z a).1.1 < (z a).1.2 := by
    intro a
    simpa [z, doubleLinkCellPairData] using (hdouble a).1
  have heval : ∀ (a : Fin r) (i : Fin 2),
      p.1 (doubleLinkFamilyPointsRaw z (Sum.inl (a, i))) =
        doubleLinkFamilyPointsRaw z (Sum.inr (a, i)) := by
    intro a i
    have hleft := doubleLinkCellPairData_left_cell
      p (c a).1 (c a).2 (hdouble a).2
    have hright := doubleLinkCellPairData_right_cell
      p (c a).1 (c a).2 (hdouble a).2
    change p.1 ((z a).1.1, (z a).2.1 i) =
      ((z a).1.2, (z a).2.2 i)
    rw [show (z a).1.1 = (c a).1 by simpa [z] using hleft,
      show (z a).1.2 = (c a).2 by simpa [z] using hright]
    exact doubleLinkCellPairData_pair_eval p
      (c a).1 (c a).2 (hdouble a).2 i
  have hcross : ∀ (a b : Fin r) (i j : Fin 2),
      doubleLinkFamilyPointsRaw z (Sum.inl (a, i)) ≠
        doubleLinkFamilyPointsRaw z (Sum.inr (b, j)) := by
    intro a b i j hij
    have hreverse :
        doubleLinkFamilyPointsRaw z (Sum.inr (a, i)) =
          doubleLinkFamilyPointsRaw z (Sum.inl (b, j)) := by
      calc
        doubleLinkFamilyPointsRaw z (Sum.inr (a, i)) =
            p.1 (doubleLinkFamilyPointsRaw z (Sum.inl (a, i))) :=
          (heval a i).symm
        _ = p.1 (doubleLinkFamilyPointsRaw z (Sum.inr (b, j))) :=
          congrArg p.1 hij
        _ = doubleLinkFamilyPointsRaw z (Sum.inl (b, j)) := by
          rw [← heval b j]
          exact p.property.1 _
    have hleft : (c a).1 = (c b).2 := by
      simpa [z, doubleLinkFamilyPointsRaw, doubleLinkCellPairData] using
        congrArg Prod.fst hij
    have hright : (c a).2 = (c b).1 := by
      simpa [z, doubleLinkFamilyPointsRaw, doubleLinkCellPairData] using
        congrArg (fun x : Fin n × Fin d => x.1) hreverse
    have hbad : (c b).2 < (c b).1 := by
      calc
        (c b).2 = (c a).1 := hleft.symm
        _ < (c a).2 := (hdouble a).1
        _ = (c b).1 := hright
    exact (not_lt_of_ge (hdouble b).1.le) hbad
  have hz_points : Function.Injective (doubleLinkFamilyPointsRaw z) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            have hright :
                doubleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2)) =
                  doubleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2)) := by
              calc
                doubleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2)) =
                    p.1 (doubleLinkFamilyPointsRaw z
                      (Sum.inl (i.1, i.2))) :=
                  (heval i.1 i.2).symm
                _ = p.1 (doubleLinkFamilyPointsRaw z
                      (Sum.inl (j.1, j.2))) := congrArg p.1 hij
                _ = doubleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2)) :=
                  heval j.1 j.2
            have hleftCell : (c i.1).1 = (c j.1).1 := by
              simpa [z, doubleLinkFamilyPointsRaw, doubleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hij
            have hrightCell : (c i.1).2 = (c j.1).2 := by
              simpa [z, doubleLinkFamilyPointsRaw, doubleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hright
            have hcell : c i.1 = c j.1 :=
              Prod.ext hleftCell hrightCell
            have hab : i.1 = j.1 := hc hcell
            have hport :
                (z i.1).2.1 i.2 = (z i.1).2.1 j.2 := by
              have hport0 :
                  (z i.1).2.1 i.2 = (z j.1).2.1 j.2 := by
                simpa [doubleLinkFamilyPointsRaw] using
                  congrArg (fun x : Fin n × Fin d => x.2) hij
              simpa [hab] using hport0
            have hij' : i.2 = j.2 := by
              apply doubleLinkCellPairData_left_injective
                p (c i.1).1 (c i.1).2 (hdouble i.1).2
              simpa [z] using hport
            exact congrArg (fun k : Fin r × Fin 2 =>
              (Sum.inl k : DoubleLinkFamilyIndex r))
              (Prod.ext hab hij')
        | inr j =>
            exact (hcross i.1 j.1 i.2 j.2 hij).elim
    | inr i =>
        cases j with
        | inl j =>
            exact (hcross j.1 i.1 j.2 i.2 hij.symm).elim
        | inr j =>
            have hleft :
                doubleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) =
                  doubleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) := by
              calc
                doubleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) =
                    p.1 (doubleLinkFamilyPointsRaw z
                      (Sum.inr (i.1, i.2))) := by
                  rw [← heval i.1 i.2]
                  exact (p.property.1 _).symm
                _ = p.1 (doubleLinkFamilyPointsRaw z
                      (Sum.inr (j.1, j.2))) := congrArg p.1 hij
                _ = doubleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) := by
                  rw [← heval j.1 j.2]
                  exact p.property.1 _
            have hleftCell : (c i.1).1 = (c j.1).1 := by
              simpa [z, doubleLinkFamilyPointsRaw, doubleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hleft
            have hrightCell : (c i.1).2 = (c j.1).2 := by
              simpa [z, doubleLinkFamilyPointsRaw, doubleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hij
            have hcell : c i.1 = c j.1 :=
              Prod.ext hleftCell hrightCell
            have hab : i.1 = j.1 := hc hcell
            have hport :
                (z i.1).2.2 i.2 = (z i.1).2.2 j.2 := by
              have hport0 :
                  (z i.1).2.2 i.2 = (z j.1).2.2 j.2 := by
                simpa [doubleLinkFamilyPointsRaw] using
                  congrArg (fun x : Fin n × Fin d => x.2) hij
              simpa [hab] using hport0
            have hij' : i.2 = j.2 := by
              apply doubleLinkCellPairData_right_injective
                p (c i.1).1 (c i.1).2 (hdouble i.1).2
              simpa [z] using hport
            exact congrArg (fun k : Fin r × Fin 2 =>
              (Sum.inr k : DoubleLinkFamilyIndex r))
              (Prod.ext hab hij')
  exact ⟨⟨z, ⟨hz_cells, hz_points⟩⟩, heval⟩

/-- On configurations without triple links, more than `D` double links give an ordered family
of `D + 1` double-link blocks. -/
theorem mckayWormaldNoTripleDoubleLinkTail_implies_rDoubleLinksInDistinctCells
    {n d D : ℕ}
    {p : mckayWormaldNoTripleCarrier n d}
    (hD : mckayWormaldDoubleLinkCount p.1.1 > D) :
    rDoubleLinksInDistinctCells (r := D + 1) p.1.1 := by
  have hcard : D + 1 ≤ (mckayWormaldDoubleLinkFinset p.1.1).card := by
    unfold mckayWormaldDoubleLinkCount at hD
    omega
  have hevent : rDoubleCellPairs (r := D + 1) p.1.1 :=
    (rDoubleCellPairs_iff_card_le p.1.1).mpr hcard
  exact rDoubleCellPairs_implies_rDoubleLinksInDistinctCells hevent

end
end
end Games.FeigeKilian
