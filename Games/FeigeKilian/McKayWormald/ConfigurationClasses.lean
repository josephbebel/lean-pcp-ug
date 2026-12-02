import Games.FeigeKilian.McKayWormald.TripleLinks.N3Scale

/-!
# McKay--Wormald: the finite configuration classes

McKay and Wormald (*Asymptotic enumeration by degree sequence of graphs with degrees
`o(n^(1/2))`*, Section 3) partition the pairings of the configuration model with no loop of
multiplicity greater than one and no link of multiplicity greater than three into classes
`C_{ell,delta,t}`, indexed by the numbers of loops, double links and triple links. This file
defines these classes for `d`-regular pairings on `Fin n × Fin d`, proves that they partition the
truncated pairings (`mckayWormaldTruncated_card_eq_sum_classes`), and identifies the class
`C_{0,0,0}` with the simple pairings. The switching estimates between adjacent classes are proved
elsewhere.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- One canonical half-edge (the smaller one) for every loop of a configuration. -/
def mckayWormaldLoopPairFinset {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Finset (Fin n × Fin d) :=
  (Finset.univ : Finset (Fin n × Fin d)).filter
    (fun x => (p.1 x).1 = x.1 ∧ x < p.1 x)

/-- The number of loops of a configuration. -/
def mckayWormaldLoopPairCount {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  (mckayWormaldLoopPairFinset p).card

/-- The vertex pairs `u < v` joined by exactly two links. -/
def mckayWormaldDoubleLinkFinset {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun uv => uv.1 < uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 2)

/-- The vertex pairs `u < v` joined by exactly three links. -/
def mckayWormaldTripleLinkFinset {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun uv => uv.1 < uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 3)

/-- The number of double links of a configuration. -/
def mckayWormaldDoubleLinkCount {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  (mckayWormaldDoubleLinkFinset p).card

/-- The number of triple links of a configuration. -/
def mckayWormaldTripleLinkCount {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : ℕ :=
  (mckayWormaldTripleLinkFinset p).card

/-- The pairings with at most one loop at each vertex and at most three links between any two
vertices: the multiplicity restrictions of McKay--Wormald Lemma 3.2. (The lemma's further bounds
`N₁, N₂, N₃` on the numbers of loops and links are not imposed here.) -/
def mckayWormaldTruncated {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  (∀ v : Fin n, pairingCellMultiplicity p v v ≤ 2) ∧
    ∀ u v : Fin n, u < v → pairingCellMultiplicity p u v ≤ 3

/-- The half-edges at `u` paired to `v` correspond, through the pairing, to the half-edges at `v`
paired to `u`. -/
def mckayWormaldPairingCellFiberEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n) :
    pairingCellFiber p u v ≃ pairingCellFiber p v u where
  toFun x :=
    ⟨(p.1 (u, x.1)).2, by
      have hpair : p.1 (u, x.1) = (v, (p.1 (u, x.1)).2) := by
        apply Prod.ext
        · exact x.2
        · rfl
      have hback : p.1 (v, (p.1 (u, x.1)).2) = (u, x.1) := by
        rw [← hpair]
        exact p.property.1 (u, x.1)
      exact congrArg Prod.fst hback⟩
  invFun y :=
    ⟨(p.1 (v, y.1)).2, by
      have hpair : p.1 (v, y.1) = (u, (p.1 (v, y.1)).2) := by
        apply Prod.ext
        · exact y.2
        · rfl
      have hback : p.1 (u, (p.1 (v, y.1)).2) = (v, y.1) := by
        rw [← hpair]
        exact p.property.1 (v, y.1)
      exact congrArg Prod.fst hback⟩
  left_inv x := by
    apply Subtype.ext
    have hpair : p.1 (u, x.1) = (v, (p.1 (u, x.1)).2) := by
      apply Prod.ext
      · exact x.2
      · rfl
    have hback : p.1 (v, (p.1 (u, x.1)).2) = (u, x.1) := by
      rw [← hpair]
      exact p.property.1 (u, x.1)
    simpa using congrArg Prod.snd hback
  right_inv y := by
    apply Subtype.ext
    have hpair : p.1 (v, y.1) = (u, (p.1 (v, y.1)).2) := by
      apply Prod.ext
      · exact y.2
      · rfl
    have hback : p.1 (u, (p.1 (v, y.1)).2) = (v, y.1) := by
      rw [← hpair]
      exact p.property.1 (v, y.1)
    simpa using congrArg Prod.snd hback

lemma mckayWormald_pairingCellMultiplicity_comm {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n) :
    pairingCellMultiplicity p u v = pairingCellMultiplicity p v u := by
  exact Fintype.card_congr (mckayWormaldPairingCellFiberEquiv p u v)

lemma mckayWormald_no_loop_of_loopPairCount_eq_zero {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hcount : mckayWormaldLoopPairCount p = 0)
    (v : Fin n) (i : Fin d) :
    pairingEndpoint p v i ≠ v := by
  intro hloop
  have hempty : mckayWormaldLoopPairFinset p = ∅ := by
    apply Finset.card_eq_zero.mp
    exact hcount
  let x : Fin n × Fin d := (v, i)
  have hfirst : x.1 = (p.1 x).1 := by
    simpa [x, pairingEndpoint] using hloop.symm
  have hne_port : (p.1 x).2 ≠ x.2 := by
    intro heq
    apply p.property.2 x
    apply Prod.ext
    · exact hfirst.symm
    · exact heq
  rcases lt_or_gt_of_ne hne_port with hlt | hgt
  · let y : Fin n × Fin d := p.1 x
    have hpair : p.1 y = x := by
      dsimp [y]
      exact p.property.1 x
    have hcell : (p.1 y).1 = y.1 := by
      rw [hpair]
      exact hfirst
    have hylt : y < p.1 y := by
      dsimp [y]
      rw [hpair, Prod.lt_iff]
      exact Or.inr ⟨hfirst.symm.le, hlt⟩
    have hmem : y ∈ mckayWormaldLoopPairFinset p := by
      simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hcell, hylt⟩
    rw [hempty] at hmem
    simp at hmem
  · have hlt' : x < p.1 x := by
      rw [Prod.lt_iff]
      exact Or.inr ⟨hfirst.le, hgt⟩
    have hmem : x ∈ mckayWormaldLoopPairFinset p := by
      simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hfirst.symm, hlt'⟩
    rw [hempty] at hmem
    simp at hmem

lemma mckayWormald_pairingCellMultiplicity_le_one_of_simple {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} (hs : pairingIsSimple p)
    (u v : Fin n) :
    pairingCellMultiplicity p u v ≤ 1 := by
  apply (Fintype.card_le_one_iff).2
  intro i j
  apply Subtype.ext
  apply hs.2 u
  change pairingEndpoint p u i.1 = pairingEndpoint p u j.1
  exact i.2.trans j.2.symm

lemma mckayWormald_pairingCellMultiplicity_le_one_of_truncated_zero_link_counts
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hd : mckayWormaldDoubleLinkCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (u v : Fin n) (hne : u ≠ v) :
    pairingCellMultiplicity p u v ≤ 1 := by
  have hdouble_empty : mckayWormaldDoubleLinkFinset p = ∅ := by
    apply Finset.card_eq_zero.mp
    exact hd
  have htriple_empty : mckayWormaldTripleLinkFinset p = ∅ := by
    apply Finset.card_eq_zero.mp
    exact htr
  by_contra hnot
  have hmge : 2 ≤ pairingCellMultiplicity p u v := by omega
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have hmle : pairingCellMultiplicity p u v ≤ 3 := ht.2 u v huv
    have hcases : pairingCellMultiplicity p u v = 2 ∨
        pairingCellMultiplicity p u v = 3 := by omega
    rcases hcases with htwo | hthree
    · have hmem : (u, v) ∈ mckayWormaldDoubleLinkFinset p := by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨huv, htwo⟩
      rw [hdouble_empty] at hmem
      simp at hmem
    · have hmem : (u, v) ∈ mckayWormaldTripleLinkFinset p := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨huv, hthree⟩
      rw [htriple_empty] at hmem
      simp at hmem
  · have hmle : pairingCellMultiplicity p v u ≤ 3 := ht.2 v u hvu
    have hcomm := mckayWormald_pairingCellMultiplicity_comm p u v
    have hmge' : 2 ≤ pairingCellMultiplicity p v u := by
      rw [← hcomm]
      exact hmge
    have hcases : pairingCellMultiplicity p v u = 2 ∨
        pairingCellMultiplicity p v u = 3 := by omega
    rcases hcases with htwo | hthree
    · have hmem : (v, u) ∈ mckayWormaldDoubleLinkFinset p := by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hvu, htwo⟩
      rw [hdouble_empty] at hmem
      simp at hmem
    · have hmem : (v, u) ∈ mckayWormaldTripleLinkFinset p := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hvu, hthree⟩
      rw [htriple_empty] at hmem
      simp at hmem

lemma mckayWormaldLoopPairFinset_eq_empty_of_simple {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} (hs : pairingIsSimple p) :
    mckayWormaldLoopPairFinset p = ∅ := by
  ext x
  simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have hnot : ¬ (p.1 x).1 = x.1 := hs.1 x.1 x.2
    exact (hnot hx.1).elim
  · intro hx
    simp at hx

lemma mckayWormaldDoubleLinkFinset_eq_empty_of_simple {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} (hs : pairingIsSimple p) :
    mckayWormaldDoubleLinkFinset p = ∅ := by
  ext uv
  simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hle := mckayWormald_pairingCellMultiplicity_le_one_of_simple hs uv.1 uv.2
    omega
  · intro h
    simp at h

lemma mckayWormaldTripleLinkFinset_eq_empty_of_simple {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} (hs : pairingIsSimple p) :
    mckayWormaldTripleLinkFinset p = ∅ := by
  ext uv
  simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hle := mckayWormald_pairingCellMultiplicity_le_one_of_simple hs uv.1 uv.2
    omega
  · intro h
    simp at h

lemma mckayWormaldTruncated_of_simple {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} (hs : pairingIsSimple p) :
    mckayWormaldTruncated p := by
  constructor
  · intro v
    exact (mckayWormald_pairingCellMultiplicity_le_one_of_simple hs v v).trans (by omega)
  · intro u v huv
    exact (mckayWormald_pairingCellMultiplicity_le_one_of_simple hs u v).trans (by omega)

lemma mckayWormaldLoopPairCount_le {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldLoopPairCount p ≤ Fintype.card (Fin n × Fin d) := by
  unfold mckayWormaldLoopPairCount
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma mckayWormaldDoubleLinkCount_le {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldDoubleLinkCount p ≤ Fintype.card (Fin n × Fin n) := by
  unfold mckayWormaldDoubleLinkCount
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma mckayWormaldTripleLinkCount_le {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldTripleLinkCount p ≤ Fintype.card (Fin n × Fin n) := by
  unfold mckayWormaldTripleLinkCount
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The pairings satisfying `mckayWormaldTruncated`. -/
def mckayWormaldTruncatedCarrier (n d : ℕ) :=
  {p : FinitePairingOn (Fin n × Fin d) // mckayWormaldTruncated p}

noncomputable instance mckayWormaldTruncatedCarrierFintype (n d : ℕ) :
    Fintype (mckayWormaldTruncatedCarrier n d) := by
  unfold mckayWormaldTruncatedCarrier
  infer_instance

/-- The index type for classes: a loop count, a double-link count and a triple-link count. -/
def mckayWormaldClassIndex (n d : ℕ) :=
  Fin (Fintype.card (Fin n × Fin d) + 1) ×
    Fin (Fintype.card (Fin n × Fin n) + 1) ×
      Fin (Fintype.card (Fin n × Fin n) + 1)

/-- The class indices with no triple links, the ones used in the paper's recurrence. -/
def mckayWormaldNoTripleClassIndex (n d : ℕ) :=
  {i : mckayWormaldClassIndex n d // i.2.2.1 = 0}

/-- Decrease the loop count of a class index by one (truncated at zero). -/
def mckayWormaldClassIndexPred {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : mckayWormaldClassIndex n d :=
  ⟨⟨i.1.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.1.2⟩, i.2⟩

/-- Decrease the double-link count of a class index by one (truncated at zero). -/
def mckayWormaldClassIndexDoublePred {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : mckayWormaldClassIndex n d :=
  ⟨i.1, ⟨⟨i.2.1.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2.1.2⟩, i.2.2⟩⟩

/-- Decrease the triple-link count of a class index by one (truncated at zero). -/
def mckayWormaldClassIndexTriplePred {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : mckayWormaldClassIndex n d :=
  ⟨i.1, ⟨i.2.1, ⟨i.2.2.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2.2.2⟩⟩⟩

noncomputable instance mckayWormaldClassIndexFintype (n d : ℕ) :
    Fintype (mckayWormaldClassIndex n d) := by
  unfold mckayWormaldClassIndex
  infer_instance

noncomputable instance mckayWormaldNoTripleClassIndexFintype (n d : ℕ) :
    Fintype (mckayWormaldNoTripleClassIndex n d) := by
  classical
  unfold mckayWormaldNoTripleClassIndex
  infer_instance

/-- The index `(0, 0, 0)` of the class of simple pairings. -/
def mckayWormaldZeroClassIndex (n d : ℕ) : mckayWormaldClassIndex n d :=
  ⟨⟨0, Nat.zero_lt_succ _⟩,
    ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩⟩

/-- The class index `(ell, delta, t)` of a truncated pairing: its numbers of loops, double links and
triple links. -/
def mckayWormaldClassIndexOf {n d : ℕ}
    (p : mckayWormaldTruncatedCarrier n d) : mckayWormaldClassIndex n d :=
  ⟨⟨mckayWormaldLoopPairCount p.1,
      Nat.lt_succ_of_le (mckayWormaldLoopPairCount_le p.1)⟩,
    ⟨mckayWormaldDoubleLinkCount p.1,
      Nat.lt_succ_of_le (mckayWormaldDoubleLinkCount_le p.1)⟩,
    ⟨mckayWormaldTripleLinkCount p.1,
      Nat.lt_succ_of_le (mckayWormaldTripleLinkCount_le p.1)⟩⟩

lemma mckayWormaldClassIndexOf_eq_zero_of_simple {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} (hs : pairingIsSimple p) :
    mckayWormaldClassIndexOf
        (⟨p, mckayWormaldTruncated_of_simple hs⟩ :
          mckayWormaldTruncatedCarrier n d) = mckayWormaldZeroClassIndex n d := by
  apply Prod.ext
  · apply Fin.ext
    simp [mckayWormaldClassIndexOf, mckayWormaldZeroClassIndex,
      mckayWormaldLoopPairCount, mckayWormaldLoopPairFinset_eq_empty_of_simple hs]
  · apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexOf, mckayWormaldZeroClassIndex,
        mckayWormaldDoubleLinkCount, mckayWormaldDoubleLinkFinset_eq_empty_of_simple hs]
    · apply Fin.ext
      simp [mckayWormaldClassIndexOf, mckayWormaldZeroClassIndex,
        mckayWormaldTripleLinkCount, mckayWormaldTripleLinkFinset_eq_empty_of_simple hs]

/-- The McKay--Wormald class `C_{ell,delta,t}` as a fiber of the exact count map. -/
def mckayWormaldConfigurationClass {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :=
  {p : mckayWormaldTruncatedCarrier n d // mckayWormaldClassIndexOf p = i}

noncomputable instance mckayWormaldConfigurationClassFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldConfigurationClass i) := by
  unfold mckayWormaldConfigurationClass
  infer_instance

/-! The class coordinates recover the three counts as natural numbers. -/
lemma mckayWormaldConfigurationClass_loopCount_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (p : mckayWormaldConfigurationClass i) :
    mckayWormaldLoopPairCount p.1.1 = i.1.1 := by
  have h := congrArg (fun j : mckayWormaldClassIndex n d => j.1.1)
    p.2
  simpa [mckayWormaldClassIndexOf] using h

lemma mckayWormaldConfigurationClass_doubleLinkCount_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (p : mckayWormaldConfigurationClass i) :
    mckayWormaldDoubleLinkCount p.1.1 = i.2.1.1 := by
  have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.2.1 : ℕ))
    p.2
  simpa [mckayWormaldClassIndexOf] using h

lemma mckayWormaldConfigurationClass_tripleLinkCount_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (p : mckayWormaldConfigurationClass i) :
    mckayWormaldTripleLinkCount p.1.1 = i.2.2.1 := by
  have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.2.2 : ℕ))
    p.2
  simpa [mckayWormaldClassIndexOf] using h

/-- The truncated pairings with no triple link, on which the paper's loop and double-link
recurrence acts. -/
def mckayWormaldNoTripleCarrier (n d : ℕ) :=
  {p : mckayWormaldTruncatedCarrier n d //
    mckayWormaldTripleLinkCount p.1 = 0}

noncomputable instance mckayWormaldNoTripleCarrierFintype (n d : ℕ) :
    Fintype (mckayWormaldNoTripleCarrier n d) := by
  classical
  unfold mckayWormaldNoTripleCarrier
  infer_instance

/-- The count map restricted to the paper's zero-triple classes. -/
def mckayWormaldNoTripleClassIndexOf {n d : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) :
    mckayWormaldNoTripleClassIndex n d := by
  have hcount := mckayWormaldConfigurationClass_tripleLinkCount_eq
    (mckayWormaldClassIndexOf p.1)
    (⟨p.1, rfl⟩ : mckayWormaldConfigurationClass (mckayWormaldClassIndexOf p.1))
  exact ⟨mckayWormaldClassIndexOf p.1, hcount.symm.trans p.2⟩

/-- The no-triple pairings with class index `i` are exactly the class `C_i`. -/
noncomputable def mckayWormaldNoTripleFiberEquiv {n d : ℕ}
    (i : mckayWormaldNoTripleClassIndex n d) :
    {p : mckayWormaldNoTripleCarrier n d //
        mckayWormaldNoTripleClassIndexOf p = i} ≃
      mckayWormaldConfigurationClass i.1 where
  toFun p :=
    ⟨p.1.1, congrArg Subtype.val p.2⟩
  invFun q :=
    let hcount :=
      (mckayWormaldConfigurationClass_tripleLinkCount_eq i.1 q).trans i.2
    let p : mckayWormaldNoTripleCarrier n d := ⟨q.1, hcount⟩
    ⟨p, by
      apply Subtype.ext
      exact q.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The no-triple pairings are partitioned by the classes with no triple links. -/
theorem mckayWormaldNoTripleCarrier_card_eq_sum_zeroTriple_classes
    (n d : ℕ) :
    Fintype.card (mckayWormaldNoTripleCarrier n d) =
      ∑ i : mckayWormaldNoTripleClassIndex n d,
        Fintype.card (mckayWormaldConfigurationClass i.1) := by
  let f : mckayWormaldNoTripleCarrier n d →
      mckayWormaldNoTripleClassIndex n d :=
    mckayWormaldNoTripleClassIndexOf
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  exact Fintype.card_congr (mckayWormaldNoTripleFiberEquiv i)

/-- The partition of the no-triple pairings, divided by the total number of pairings. -/
theorem mckayWormaldNoTripleCarrier_card_div_pairing_card_eq_sum_class_ratios
    (n d : ℕ) :
    (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      ∑ i : mckayWormaldNoTripleClassIndex n d,
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  have hcard := mckayWormaldNoTripleCarrier_card_eq_sum_zeroTriple_classes n d
  have hcardR :
      (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) =
        ∑ i : mckayWormaldNoTripleClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) := by
    exact_mod_cast hcard
  rw [hcardR, Finset.sum_div]

lemma mckayWormald_zeroClass_isSimple {n d : ℕ}
    (p : mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) :
    pairingIsSimple p.1.1 := by
  have hloops : mckayWormaldLoopPairCount p.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq
      (mckayWormaldZeroClassIndex n d) p
    simpa [mckayWormaldZeroClassIndex] using h
  have hdouble : mckayWormaldDoubleLinkCount p.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_doubleLinkCount_eq
      (mckayWormaldZeroClassIndex n d) p
    simpa [mckayWormaldZeroClassIndex] using h
  have htriple : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_tripleLinkCount_eq
      (mckayWormaldZeroClassIndex n d) p
    simpa [mckayWormaldZeroClassIndex] using h
  have hno_loop : ∀ v : Fin n, ∀ i : Fin d,
      pairingEndpoint p.1.1 v i ≠ v :=
    fun v i => mckayWormald_no_loop_of_loopPairCount_eq_zero hloops v i
  constructor
  · exact hno_loop
  · intro v i j hij
    let w : Fin n := pairingEndpoint p.1.1 v i
    have hvw : v ≠ w := by
      intro hvw
      apply hno_loop v i
      simpa [w] using hvw.symm
    have hle :=
      mckayWormald_pairingCellMultiplicity_le_one_of_truncated_zero_link_counts
        p.1.2 hdouble htriple v w hvw
    have hcard := (Fintype.card_le_one_iff.mp hle)
      (⟨i, rfl⟩ : pairingCellFiber p.1.1 v w)
      (⟨j, by
        change pairingEndpoint p.1.1 v j = w
        simpa [w] using hij.symm⟩ : pairingCellFiber p.1.1 v w)
    exact congrArg Subtype.val hcard

/-- The simple pairings are exactly the class `C_{0,0,0}`. -/
noncomputable def mckayWormaldSimplePairingZeroClassEquiv (n d : ℕ) :
    simplePairingCarrier n d ≃
      mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d) where
  toFun p :=
    ⟨⟨p.1, mckayWormaldTruncated_of_simple p.2⟩,
      mckayWormaldClassIndexOf_eq_zero_of_simple p.2⟩
  invFun p := ⟨p.1.1, mckayWormald_zeroClass_isSimple p⟩
  left_inv p := by
    rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem mckayWormaldZeroClass_card_eq_simplePairingCarrier_card (n d : ℕ) :
    Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) =
      Fintype.card (simplePairingCarrier n d) := by
  exact Fintype.card_congr (mckayWormaldSimplePairingZeroClassEquiv n d).symm

/-- The probability that a uniformly random pairing is simple is `|C_{0,0,0}|` divided by the
number of pairings. -/
theorem simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card
    (n d : ℕ) :
    simplePairingProbability n d =
      (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  unfold simplePairingProbability
  rw [mckayWormaldZeroClass_card_eq_simplePairingCarrier_card]

/-- The truncated pairings are partitioned by the classes `C_{ell,delta,t}`. -/
theorem mckayWormaldTruncated_card_eq_sum_classes (n d : ℕ) :
    Fintype.card (mckayWormaldTruncatedCarrier n d) =
      ∑ i : mckayWormaldClassIndex n d,
        Fintype.card (mckayWormaldConfigurationClass i) := by
  let f : mckayWormaldTruncatedCarrier n d → mckayWormaldClassIndex n d :=
    mckayWormaldClassIndexOf
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  rfl

theorem mckayWormaldTruncated_card_div_pairing_card_eq_sum_class_ratios
    (n d : ℕ) :
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      ∑ i : mckayWormaldClassIndex n d,
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  have hcard := mckayWormaldTruncated_card_eq_sum_classes n d
  have hcardR :
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) =
        ∑ i : mckayWormaldClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  rw [hcardR, Finset.sum_div]

/-- The probability of simplicity is at most the total probability of the classes with no triple
links, since `C_{0,0,0}` is one of them. -/
theorem simplePairingProbability_le_mckayWormaldNoTripleClass_sum
    (n d : ℕ)
    (hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d))) :
    simplePairingProbability n d ≤
      ∑ i : mckayWormaldNoTripleClassIndex n d,
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let f : mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d) →
      mckayWormaldNoTripleCarrier n d := fun p =>
    ⟨p.1, by
      have h := mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldZeroClassIndex n d) p
      simpa [mckayWormaldZeroClassIndex] using h⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : mckayWormaldNoTripleCarrier n d => z.1) hpq
  have hcard :=
    Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) ≤
        (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) := by
    exact_mod_cast hcard
  have hdenR : (0 : ℝ) <
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hratio :
      (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact div_le_div_of_nonneg_right hcardR (le_of_lt hdenR)
  calc
    simplePairingProbability n d =
        (Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) :=
      simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card n d
    _ ≤
        (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hratio
    _ =
        ∑ i : mckayWormaldNoTripleClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) :=
      mckayWormaldNoTripleCarrier_card_div_pairing_card_eq_sum_class_ratios n d

end
end
end Games.FeigeKilian
