import UniqueGames.KMS.ExplicitGame.Weights.CloudTable

/-!
# Loopless clone graph for the fixed weight table

`Attic.KMS.FixedWeightUnweighting` uses a self-looped ballast vertex so that every target graph has a
nonempty edge set.  For the computational endpoint this is the wrong terminal representation: a
self-conflicting Boolean-cube label must be represented by a clique of distinct clones, not by
deleting its conflict.  This file records the loopless clone graph and the semantic lemmas needed by
the downstream density estimate.  The clone counts are still the fixed, witness-independent table from
`FixedWeightCloudTable`.

The graph is parameterized by a positive source game and by a count function with at least two
copies per BLC vertex.  The positivity hypotheses are used only to exhibit a genuine edge from a
self-conflicting label; they are not computational inputs.
-/

namespace UniqueGames.KMS

open UniqueGames.DKKMS Hardness
open BiasedLongCodeReduction
open scoped Classical BigOperators

noncomputable section

section LooplessClone

variable (H : BLCGraph) (c : BLCVertex H → ℕ)

/-! ## The finite clone index -/

def looplessCloneEquiv : CopyVertex H c ≃ Fin (copyCard H c) := copyEquiv H c

def looplessCloneBase (v : Fin (copyCard H c)) : BLCVertex H :=
  (looplessCloneEquiv H c).symm v |>.1

/-! ## The loopless graph -/

/-- The graph obtained by replacing every BLC vertex by `c z` clones and retaining every conflict
between distinct clones.  In particular, a self-conflicting BLC vertex gives a clique inside its
clone group. -/
def looplessBlowup (hN : 0 < H.game.vertexCard)
    (hc : ∀ z : BLCVertex H, 2 ≤ c z) : BundledGraph where
  n := copyCard H c
  edges :=
    ((Finset.univ.filter (fun q : CopyVertex H c × CopyVertex H c =>
      q.1 ≠ q.2 ∧ conflict H q.1.1 q.2.1)).image
      (fun q => ((looplessCloneEquiv H c) q.1, (looplessCloneEquiv H c) q.2)))
  edges_nonempty := by
    obtain ⟨z, hz⟩ := exists_selfConflict H hN
    have hcz : 1 < c z := hc z
    let x : CopyVertex H c := ⟨z, ⟨0, by omega⟩⟩
    let y : CopyVertex H c := ⟨z, ⟨1, by omega⟩⟩
    have hxy : x ≠ y := by
      simp [x, y]
    have hq : (x, y) ∈ Finset.univ.filter (fun q : CopyVertex H c × CopyVertex H c =>
        q.1 ≠ q.2 ∧ conflict H q.1.1 q.2.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy, (mem_relationTable_iff H (z, z)).1 hz⟩
    exact ⟨_, Finset.mem_image.mpr ⟨(x, y), hq, rfl⟩⟩

@[simp] theorem looplessBlowup_n (hN : 0 < H.game.vertexCard)
    (hc : ∀ z : BLCVertex H, 2 ≤ c z) :
    (looplessBlowup H c hN hc).n = copyCard H c := rfl

theorem looplessConflict_mem_edges (hN : 0 < H.game.vertexCard)
    (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {x y : CopyVertex H c} (hxy : x ≠ y) (hconf : conflict H x.1 y.1) :
    ((looplessCloneEquiv H c) x, (looplessCloneEquiv H c) y) ∈
      (looplessBlowup H c hN hc).edges := by
  change ((looplessCloneEquiv H c) x, (looplessCloneEquiv H c) y) ∈
    ((Finset.univ.filter (fun q : CopyVertex H c × CopyVertex H c =>
      q.1 ≠ q.2 ∧ conflict H q.1.1 q.2.1)).image
      (fun q => ((looplessCloneEquiv H c) q.1, (looplessCloneEquiv H c) q.2)))
  exact Finset.mem_image.mpr ⟨(x, y), by simp [hxy, hconf], rfl⟩

/-! ## Copy sets and the completeness direction -/

def looplessCopySet (I : Finset (BLCVertex H)) : Finset (Fin (copyCard H c)) :=
  (I.sigma (fun z => (Finset.univ : Finset (Fin (c z))))).image (looplessCloneEquiv H c)

theorem mem_looplessCopySet_iff (I : Finset (BLCVertex H))
    (v : Fin (copyCard H c)) :
    v ∈ looplessCopySet H c I ↔
      ∃ x : CopyVertex H c, x.1 ∈ I ∧ (looplessCloneEquiv H c) x = v := by
  constructor
  · intro hv
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
    exact ⟨x, (Finset.mem_sigma.mp hx).1, hxv⟩
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr
      ⟨x, Finset.mem_sigma.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩

theorem card_looplessCopySet (I : Finset (BLCVertex H)) :
    (looplessCopySet H c I).card = ∑ z ∈ I, c z := by
  rw [looplessCopySet,
    Finset.card_image_of_injective _ (looplessCloneEquiv H c).injective,
    Finset.card_sigma]
  simp

theorem loopless_isIndependent_copySet
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {I : Finset (BLCVertex H)}
    (hI : relationTableIndependentSet H I) :
    IsIndependent (looplessBlowup H c hN hc) (looplessCopySet H c I) := by
  intro e he hmem
  change e ∈
    ((Finset.univ.filter (fun q : CopyVertex H c × CopyVertex H c =>
      q.1 ≠ q.2 ∧ conflict H q.1.1 q.2.1)).image
      (fun q => ((looplessCloneEquiv H c) q.1, (looplessCloneEquiv H c) q.2))) at he
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp he
  have hconf : conflict H q.1.1 q.2.1 := (Finset.mem_filter.mp hq).2.2
  obtain ⟨x, hxI, hxe⟩ := (mem_looplessCopySet_iff H c I e.1).1 hmem.1
  obtain ⟨y, hyI, hye⟩ := (mem_looplessCopySet_iff H c I e.2).1 hmem.2
  have hxq : x = q.1 := (looplessCloneEquiv H c).injective
    (hxe.trans (congrArg Prod.fst hqe).symm)
  have hyq : y = q.2 := (looplessCloneEquiv H c).injective
    (hye.trans (congrArg Prod.snd hqe).symm)
  have htab : (q.1.1, q.2.1) ∈ relationTable H :=
    (mem_relationTable_iff H (q.1.1, q.2.1)).2 hconf
  exact hI (by simpa [hxq] using hxI) (by simpa [hyq] using hyI) htab

theorem gapISYes_looplessBlowup {a : ℝ}
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {I : Finset (BLCVertex H)}
    (hI : relationTableIndependentSet H I)
    (hcard : a * (copyCard H c : ℝ) ≤ ∑ z ∈ I, (c z : ℝ)) :
    GapISYes a (looplessBlowup H c hN hc) := by
  change ∃ S : Finset (Fin (copyCard H c)),
    IsIndependent (looplessBlowup H c hN hc) S ∧
      a * (copyCard H c : ℝ) ≤ (S.card : ℝ)
  refine ⟨looplessCopySet H c I, loopless_isIndependent_copySet H c hN hc hI, ?_⟩
  have hcard' : ((looplessCopySet H c I).card : ℝ) =
      ∑ z ∈ I, (c z : ℝ) := by
    rw [card_looplessCopySet]
    push_cast
    ring
  rw [hcard']
  exact hcard

theorem weightOnlyCopyCount_pos (H : BLCGraph) (D : ℕ) (z : BLCVertex H) :
    0 < weightOnlyCopyCount H D z := by
  simp [weightOnlyCopyCount]

def fixedWeightLooplessBlowup (H : BLCGraph) (D M : ℕ)
    (hN : 0 < H.game.vertexCard) (hM : 2 ≤ M) : BundledGraph :=
  looplessBlowup H (fun z => M * weightOnlyCopyCount H D z) hN
    (fun z => by
      have hw := weightOnlyCopyCount_pos H D z
      calc
        2 ≤ M := hM
        _ ≤ M * weightOnlyCopyCount H D z := Nat.le_mul_of_pos_right M hw)

@[simp] theorem fixedWeightLooplessBlowup_n (H : BLCGraph) (D M : ℕ)
    (hN : 0 < H.game.vertexCard) (hM : 2 ≤ M) :
    (fixedWeightLooplessBlowup H D M hN hM).n =
      copyCard H (fun z => M * weightOnlyCopyCount H D z) := rfl

theorem gapISYes_weightOnly_loopless
    (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {a eta : ℝ} {D M : ℕ} (ha : 0 ≤ a) (hM : 2 ≤ M)
    {I : Finset (BLCVertex H)} (hI : relationTableIndependentSet H I)
    (hN : 0 < H.game.vertexCard)
    (hmass : a + eta ≤ independentSetMass H I)
    (hscale : a * (2 * (Fintype.card (BLCVertex H) : ℝ) + 1) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ)) :
    GapISYes a (fixedWeightLooplessBlowup H D M hN hM) := by
  let cM : BLCVertex H → ℕ := fun z => M * weightOnlyCopyCount H D z
  have hcM : ∀ z : BLCVertex H, 2 ≤ cM z := by
    intro z
    dsimp [cM]
    have hw := weightOnlyCopyCount_pos H D z
    calc
      2 ≤ M := hM
      _ ≤ M * weightOnlyCopyCount H D z := Nat.le_mul_of_pos_right M hw
  have hsum := le_sum_vertexWeight_of_le_mass H hN hmass
  have hcopy := weightOnlyCopyCard_upper H hp0 hp1 D
  have hIcount := weightOnlyCopyCount_sum_lower H D I
  have hscale' : a * (2 * (Fintype.card (BLCVertex H) : ℝ)) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ) := by
    nlinarith
  have hden : a * (copyCard H (weightOnlyCopyCount H D) : ℝ) ≤
      a * ((D : ℝ) * (H.game.vertexCard : ℝ) +
        2 * (Fintype.card (BLCVertex H) : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hcopy ha
    simpa [mul_add, mul_assoc] using h
  have hmain : a * ((D : ℝ) * (H.game.vertexCard : ℝ) +
        2 * (Fintype.card (BLCVertex H) : ℝ)) ≤
      (D : ℝ) * (∑ z ∈ I, vertexWeight H z) := by
    have hD : (D : ℝ) * (a + eta) * (H.game.vertexCard : ℝ) ≤
        (D : ℝ) * (∑ z ∈ I, vertexWeight H z) := by
      have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    nlinarith [hscale']
  have hIcount' : (D : ℝ) * (∑ z ∈ I, vertexWeight H z) ≤
      ∑ z ∈ I, (weightOnlyCopyCount H D z : ℝ) := by
    linarith [hIcount]
  have hbase : a * (copyCard H (weightOnlyCopyCount H D) : ℝ) ≤
      ∑ z ∈ I, (weightOnlyCopyCount H D z : ℝ) :=
    hden.trans (hmain.trans hIcount')
  have hcopyCard : copyCard H cM = M * copyCard H (weightOnlyCopyCount H D) := by
    simp [cM, copyCard, Finset.mul_sum]
  have hIcounts : ∑ z ∈ I, (cM z : ℝ) =
      (M : ℝ) * ∑ z ∈ I, (weightOnlyCopyCount H D z : ℝ) := by
    simp [cM, Nat.cast_mul, Finset.mul_sum]
  have hscaled := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg M)
  have hcard : a * (copyCard H cM : ℝ) ≤ ∑ z ∈ I, (cM z : ℝ) := by
    simpa [hcopyCard, hIcounts, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
      using hscaled
  change GapISYes a (looplessBlowup H cM hN hcM)
  exact gapISYes_looplessBlowup H cM hN hcM hI hcard

/-! ## Projection and the self-conflict clique invariant -/

def looplessProjSet (S : Finset (Fin (copyCard H c))) : Finset (BLCVertex H) :=
  Finset.univ.filter (fun z => ∃ i : Fin (c z), (looplessCloneEquiv H c) ⟨z, i⟩ ∈ S)

theorem mem_looplessProjSet_iff (S : Finset (Fin (copyCard H c)))
    (z : BLCVertex H) :
    z ∈ looplessProjSet H c S ↔
      ∃ i : Fin (c z), (looplessCloneEquiv H c) ⟨z, i⟩ ∈ S := by
  simp [looplessProjSet]

def looplessSafeProjSet (S : Finset (Fin (copyCard H c))) : Finset (BLCVertex H) :=
  (looplessProjSet H c S).filter (fun z => (z, z) ∉ relationTable H)

def looplessSelfConflictSet : Finset (BLCVertex H) :=
  Finset.univ.filter (fun z => (z, z) ∈ relationTable H)

def looplessSafeCloneSet (S : Finset (Fin (copyCard H c))) :
    Finset (Fin (copyCard H c)) :=
  S.filter (fun v => looplessCloneBase H c v ∉ looplessSelfConflictSet H)

def looplessUnsafeCloneSet (S : Finset (Fin (copyCard H c))) :
    Finset (Fin (copyCard H c)) :=
  S.filter (fun v => looplessCloneBase H c v ∈ looplessSelfConflictSet H)

theorem mem_looplessSelfConflictSet_iff (z : BLCVertex H) :
    z ∈ looplessSelfConflictSet H ↔ (z, z) ∈ relationTable H := by
  simp [looplessSelfConflictSet]

theorem mem_looplessSafeProjSet_iff (S : Finset (Fin (copyCard H c)))
    (z : BLCVertex H) :
    z ∈ looplessSafeProjSet H c S ↔
      (∃ i : Fin (c z), (looplessCloneEquiv H c) ⟨z, i⟩ ∈ S) ∧
        (z, z) ∉ relationTable H := by
  simp [looplessSafeProjSet, looplessProjSet]

theorem looplessSafeCloneSet_subset_copySet
    (S : Finset (Fin (copyCard H c))) :
    looplessSafeCloneSet H c S ⊆
      looplessCopySet H c (looplessSafeProjSet H c S) := by
  intro v hv
  have hv' := Finset.mem_filter.mp hv
  let q : CopyVertex H c := (looplessCloneEquiv H c).symm v
  have hqmem : q.1 ∈ looplessSafeProjSet H c S := by
    apply (mem_looplessSafeProjSet_iff H c S q.1).2
    constructor
    · exact ⟨q.2, by simpa [q] using hv'.1⟩
    · intro hmem
      apply hv'.2
      exact (mem_looplessSelfConflictSet_iff H q.1).2 hmem
  apply (mem_looplessCopySet_iff H c _ v).2
  exact ⟨q, hqmem, by simp [q]⟩

theorem loopless_card_safeCloneSet_le
    (S : Finset (Fin (copyCard H c))) :
    (looplessSafeCloneSet H c S).card ≤
      ∑ z ∈ looplessSafeProjSet H c S, c z := by
  have hcard := Finset.card_le_card (looplessSafeCloneSet_subset_copySet H c S)
  rw [card_looplessCopySet] at hcard
  exact hcard

theorem relationTableIndependentSet_looplessSafeProjSet
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {S : Finset (Fin (copyCard H c))}
    (hS : IsIndependent (looplessBlowup H c hN hc) S) :
    relationTableIndependentSet H (looplessSafeProjSet H c S) := by
  intro z z' hz hz' htab
  rcases (mem_looplessSafeProjSet_iff H c S z).1 hz with ⟨⟨i, hi⟩, hzi⟩
  rcases (mem_looplessSafeProjSet_iff H c S z').1 hz' with ⟨⟨j, hj⟩, hz'j⟩
  by_cases hzz : z = z'
  · subst z'
    exact hzi htab
  · have hxy : (⟨z, i⟩ : CopyVertex H c) ≠ ⟨z', j⟩ := by
      intro h
      exact hzz (Sigma.ext_iff.mp h).1
    have hedge := looplessConflict_mem_edges H c hN hc hxy
      ((mem_relationTable_iff H (z, z')).1 htab)
    exact hS _ hedge ⟨hi, hj⟩

/-- Distinct clones of a self-conflicting label are adjacent. -/
theorem loopless_selfConflict_clone_edge
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {z : BLCVertex H} (hz : (z, z) ∈ relationTable H)
    {i j : Fin (c z)} (hij : i ≠ j) :
    ((looplessCloneEquiv H c) ⟨z, i⟩, (looplessCloneEquiv H c) ⟨z, j⟩) ∈
      (looplessBlowup H c hN hc).edges := by
  apply looplessConflict_mem_edges H c hN hc
  · intro h
    have h' := congrArg (fun q : CopyVertex H c =>
      (looplessCloneEquiv H c) q) h
    have hcopy : (⟨z, i⟩ : CopyVertex H c) = ⟨z, j⟩ :=
      (looplessCloneEquiv H c).injective h'
    have hparts := (Sigma.mk.inj_iff.mp hcopy).2
    exact hij (eq_of_heq hparts)
  · exact (mem_relationTable_iff H (z, z)).1 hz

theorem loopless_selfConflict_group_card_le_one
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {S : Finset (Fin (copyCard H c))}
    (hS : IsIndependent (looplessBlowup H c hN hc) S)
    {z : BLCVertex H} (hz : (z, z) ∈ relationTable H) :
    (S.filter (fun v => looplessCloneBase H c v = z)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have hxbase : looplessCloneBase H c x = z := hx'.2
  have hybase : looplessCloneBase H c y = z := hy'.2
  let qx : CopyVertex H c := (looplessCloneEquiv H c).symm x
  let qy : CopyVertex H c := (looplessCloneEquiv H c).symm y
  have hqxy : qx ≠ qy := by
    intro hq
    apply hxy
    have hq' := congrArg (looplessCloneEquiv H c) hq
    simpa [qx, qy] using hq'
  have hqbase : qx.1 = z := by simpa [qx, looplessCloneBase] using hxbase
  have hqbase' : qy.1 = z := by simpa [qy, looplessCloneBase] using hybase
  have hconf : conflict H qx.1 qy.1 := by
    have hzconf := (mem_relationTable_iff H (z, z)).1 hz
    simpa [hqbase, hqbase'] using hzconf
  have hedge := looplessConflict_mem_edges H c hN hc hqxy hconf
  have hxm : (looplessCloneEquiv H c) qx ∈ S := by simpa [qx] using hx'.1
  have hym : (looplessCloneEquiv H c) qy ∈ S := by simpa [qy] using hy'.1
  exact hS _ hedge ⟨hxm, hym⟩

theorem loopless_unsafeCloneSet_card_le_selfConflictSet_card
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {S : Finset (Fin (copyCard H c))}
    (hS : IsIndependent (looplessBlowup H c hN hc) S) :
    (looplessUnsafeCloneSet H c S).card ≤ (looplessSelfConflictSet H).card := by
  let U : Finset (Fin (copyCard H c)) := looplessUnsafeCloneSet H c S
  let V : Finset (BLCVertex H) := looplessSelfConflictSet H
  let f : U → V := fun x =>
    ⟨looplessCloneBase H c x.1, (Finset.mem_filter.mp x.2).2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hbase : looplessCloneBase H c x.1 = looplessCloneBase H c y.1 :=
      congrArg Subtype.val hxy
    by_contra hne
    have hx' := Finset.mem_filter.mp x.2
    have hy' := Finset.mem_filter.mp y.2
    let qx : CopyVertex H c := (looplessCloneEquiv H c).symm x.1
    let qy : CopyVertex H c := (looplessCloneEquiv H c).symm y.1
    have hqxy : qx ≠ qy := by
      intro hq
      apply hne
      have hq' := congrArg (looplessCloneEquiv H c) hq
      simpa [qx, qy] using hq'
    have hqxconf : (qx.1, qx.1) ∈ relationTable H := by
      apply (mem_looplessSelfConflictSet_iff H qx.1).1
      exact hx'.2
    have hbase' : qx.1 = qy.1 := by
      simpa [qx, qy, looplessCloneBase] using hbase
    have hconf : conflict H qx.1 qy.1 := by
      have h := (mem_relationTable_iff H (qx.1, qx.1)).1 hqxconf
      simpa [hbase'] using h
    have hedge := looplessConflict_mem_edges H c hN hc hqxy hconf
    have hxm : (looplessCloneEquiv H c) qx ∈ S := by simpa [qx] using hx'.1
    have hym : (looplessCloneEquiv H c) qy ∈ S := by simpa [qy] using hy'.1
    exact (hS _ hedge ⟨hxm, hym⟩).elim
  have hcard := Fintype.card_le_of_injective f hf
  simpa [U, V, Fintype.card_coe] using hcard

theorem loopless_independentSet_card_le_safe_plus_selfConflict
    (hN : 0 < H.game.vertexCard) (hc : ∀ z : BLCVertex H, 2 ≤ c z)
    {S : Finset (Fin (copyCard H c))}
    (hS : IsIndependent (looplessBlowup H c hN hc) S) :
    S.card ≤
      (∑ z ∈ looplessSafeProjSet H c S, c z) +
        (looplessSelfConflictSet H).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S) (fun v => looplessCloneBase H c v ∉ looplessSelfConflictSet H)
  have hsafe := loopless_card_safeCloneSet_le H c S
  have hunsafe := loopless_unsafeCloneSet_card_le_selfConflictSet_card H c hN hc hS
  have hsplit' :
      (looplessSafeCloneSet H c S).card + (looplessUnsafeCloneSet H c S).card = S.card := by
    simpa [looplessSafeCloneSet, looplessUnsafeCloneSet] using hsplit
  omega

theorem loopless_independentSet_card_le_weighted_no
    (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {b eta : ℝ} {D M : ℕ} (hM : 2 ≤ M)
    (hN : 0 < H.game.vertexCard)
    (hmass : ∀ I : Finset (BLCVertex H), relationTableIndependentSet H I →
      independentSetMass H I < b - eta)
    (hscale : 2 * (Fintype.card (BLCVertex H) : ℝ) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ))
    {S : Finset (Fin (copyCard H (fun z => M * weightOnlyCopyCount H D z)))}
    (hS : IsIndependent
      (looplessBlowup H (fun z => M * weightOnlyCopyCount H D z) hN
        (by
          intro z
          have hw := weightOnlyCopyCount_pos H D z
          calc
            2 ≤ M := hM
            _ ≤ M * weightOnlyCopyCount H D z := Nat.le_mul_of_pos_right M hw)) S) :
    (S.card : ℝ) ≤
      b * ((M : ℝ) * ((D : ℝ) * (H.game.vertexCard : ℝ))) +
        (looplessSelfConflictSet H).card := by
  let cM : BLCVertex H → ℕ := fun z => M * weightOnlyCopyCount H D z
  have hcM : ∀ z : BLCVertex H, 2 ≤ cM z := by
    intro z
    dsimp [cM]
    have hw := weightOnlyCopyCount_pos H D z
    calc
      2 ≤ M := hM
      _ ≤ M * weightOnlyCopyCount H D z := Nat.le_mul_of_pos_right M hw
  have hS' : IsIndependent (looplessBlowup H cM hN hcM) S := by
    simpa [cM] using hS
  have hI : relationTableIndependentSet H (looplessSafeProjSet H cM S) :=
    relationTableIndependentSet_looplessSafeProjSet H cM hN hcM hS'
  have hmassI := hmass _ hI
  have hsumlt := sum_vertexWeight_lt_of_mass_lt H hN hmassI
  have hsumle : ∑ z ∈ looplessSafeProjSet H cM S, vertexWeight H z ≤
      (b - eta) * (H.game.vertexCard : ℝ) := by
    have h := le_of_lt hsumlt
    simpa [mul_comm] using h
  have hsafeCount := weightOnlyCopyCount_sum_upper H hp0 hp1 D
    (looplessSafeProjSet H cM S)
  have hsafeCard :
      ((looplessSafeProjSet H cM S).card : ℝ) ≤
        (Fintype.card (BLCVertex H) : ℝ) := by
    exact_mod_cast Finset.card_le_univ (looplessSafeProjSet H cM S)
  have hsafeCountM :
      ∑ z ∈ looplessSafeProjSet H cM S, (cM z : ℝ) ≤
        (M : ℝ) * ((D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
          2 * (Fintype.card (BLCVertex H) : ℝ)) := by
    calc
      ∑ z ∈ looplessSafeProjSet H cM S, (cM z : ℝ) =
          (M : ℝ) * ∑ z ∈ looplessSafeProjSet H cM S,
            (weightOnlyCopyCount H D z : ℝ) := by
        simp [cM, Nat.cast_mul, Finset.mul_sum]
      _ ≤ (M : ℝ) *
          ((D : ℝ) * ∑ z ∈ looplessSafeProjSet H cM S, vertexWeight H z +
            2 * (looplessSafeProjSet H cM S).card) :=
        mul_le_mul_of_nonneg_left hsafeCount (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * ((D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
          2 * (Fintype.card (BLCVertex H) : ℝ)) := by
        have hinner :
            (D : ℝ) * ∑ z ∈ looplessSafeProjSet H cM S, vertexWeight H z +
                2 * (looplessSafeProjSet H cM S).card ≤
              (D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
                2 * (Fintype.card (BLCVertex H) : ℝ) := by
          have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
          nlinarith [hsumle, hsafeCard]
        exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg M)
  have hcardNat := loopless_independentSet_card_le_safe_plus_selfConflict H cM hN hcM hS'
  have hcard' : (S.card : ℝ) ≤
      (∑ z ∈ looplessSafeProjSet H cM S, (cM z : ℝ)) +
        (looplessSelfConflictSet H).card := by
    exact_mod_cast hcardNat
  have hself : (looplessSelfConflictSet H).card ≤
      Fintype.card (BLCVertex H) := by
    exact Finset.card_le_univ _
  have hscale' :
      (M : ℝ) * (2 * (Fintype.card (BLCVertex H) : ℝ)) ≤
        (M : ℝ) * ((D : ℝ) * eta * (H.game.vertexCard : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg M)
  have hmain : (S.card : ℝ) ≤
      (M : ℝ) * ((D : ℝ) * ((b - eta) * (H.game.vertexCard : ℝ)) +
        2 * (Fintype.card (BLCVertex H) : ℝ)) +
        (looplessSelfConflictSet H).card := by
    have hadd := add_le_add_right hsafeCountM
      ((looplessSelfConflictSet H).card : ℝ)
    linarith [hadd]
  nlinarith [hmain, hscale', hself]

theorem gapISNo_weightOnly_loopless
    (H : BLCGraph) (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {b eta : ℝ} {D M : ℕ} (hb : 0 ≤ b) (hBM : 1 ≤ b * (M : ℝ))
    (hM : 2 ≤ M) (hN : 0 < H.game.vertexCard)
    (hmass : ∀ I : Finset (BLCVertex H), relationTableIndependentSet H I →
      independentSetMass H I < b - eta)
    (hscale : 2 * (Fintype.card (BLCVertex H) : ℝ) ≤
      (D : ℝ) * eta * (H.game.vertexCard : ℝ)) :
    GapISNo b (fixedWeightLooplessBlowup H D M hN hM) := by
  let cM : BLCVertex H → ℕ := fun z => M * weightOnlyCopyCount H D z
  have hcM : ∀ z : BLCVertex H, 2 ≤ cM z := by
    intro z
    dsimp [cM]
    have hw := weightOnlyCopyCount_pos H D z
    calc
      2 ≤ M := hM
      _ ≤ M * weightOnlyCopyCount H D z := Nat.le_mul_of_pos_right M hw
  change ∀ S : Finset (Fin (copyCard H cM)),
    IsIndependent (looplessBlowup H cM hN hcM) S →
      (S.card : ℝ) ≤ b * (copyCard H cM : ℝ)
  intro S hS
  have hbound := loopless_independentSet_card_le_weighted_no H hp0 hp1 hM hN
    hmass hscale hS
  have hcopyLower0 : (D : ℝ) * (H.game.vertexCard : ℝ) +
      (Fintype.card (BLCVertex H) : ℝ) ≤
      (copyCard H (weightOnlyCopyCount H D) : ℝ) := by
    have h := weightOnlyCopyCard_lower H D
    linarith
  have hcopyCard : copyCard H cM = M * copyCard H (weightOnlyCopyCount H D) := by
    simp [cM, copyCard, Finset.mul_sum]
  have hcopyLowerM :
      (M : ℝ) * ((D : ℝ) * (H.game.vertexCard : ℝ) +
        (Fintype.card (BLCVertex H) : ℝ)) ≤
      (copyCard H cM : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hcopyLower0 (Nat.cast_nonneg M)
    simpa [hcopyCard, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have hCmul : (Fintype.card (BLCVertex H) : ℝ) ≤
      b * (M : ℝ) * (Fintype.card (BLCVertex H) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hBM
      (Nat.cast_nonneg (Fintype.card (BLCVertex H)))
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hself : (looplessSelfConflictSet H).card ≤
      Fintype.card (BLCVertex H) := by
    exact Finset.card_le_univ _
  have hselfR : ((looplessSelfConflictSet H).card : ℝ) ≤
      (Fintype.card (BLCVertex H) : ℝ) := by
    exact_mod_cast hself
  have hbq := mul_le_mul_of_nonneg_left hcopyLowerM hb
  nlinarith [hbound, hselfR, hCmul, hbq]

end LooplessClone

end
end UniqueGames.KMS
