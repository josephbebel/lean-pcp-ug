import Games.FeigeKilian.FixedSet.Equiv

/-!
# Feige--Kilian: transporting fixed-set pairings to product half-edges

The fixed-set pairing counts are stated for pairings of `Fin a ⊕ Fin b`, with the fixed set
being the left summand. In the configuration model on `n` vertices of degree `d` the half-edges
are `Fin n × Fin d`, and the fixed set is `Q × Fin d` for a vertex set `Q`. This file transports
pairings along an equivalence of half-edge types and shows that the number of half-edges of the
fixed set paired inside it is preserved. The result is `productFixedSetPairingEventEquiv`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Transport of a pairing along an equivalence `e : α ≃ β`: the conjugate `e ∘ p ∘ e⁻¹`. -/
def pairingTransport {α β : Type*}
    (e : α ≃ β) (p : FinitePairingOn α) : FinitePairingOn β :=
  ⟨fun y => e (p.val (e.symm y)), by
    constructor
    · intro y
      simp only [Equiv.symm_apply_apply]
      rw [p.property.1]
      simp
    · intro y h
      apply p.property.2 (e.symm y)
      apply e.injective
      simpa using h⟩

/-- Transport along `e` as an equivalence between the pairings of `α` and of `β`. -/
noncomputable def pairingTransportEquiv {α β : Type*}
    (e : α ≃ β) : FinitePairingOn α ≃ FinitePairingOn β where
  toFun := pairingTransport e
  invFun := pairingTransport e.symm
  left_inv p := by
    apply Subtype.ext
    funext x
    simp [pairingTransport]
  right_inv p := by
    apply Subtype.ext
    funext x
    simp [pairingTransport]

/-- The elements of `S` whose partner under `p` also lies in `S`. -/
def pairingInternalSet {α : Type*} (S : Finset α) (p : FinitePairingOn α) : Finset α :=
  S.filter (fun x => p.val x ∈ S)

/-- The equivalence `Fin a ⊕ Fin b ≃ α` that sends the left summand onto `S` (via `eI`) and
the right summand onto the complement of `S` (via `eC`). -/
noncomputable def sumCarrierEquiv {α : Type*} {a b : ℕ}
    (S : Finset α) (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S}) :
    Sum (Fin a) (Fin b) ≃ α :=
  (eI.sumCongr eC).trans (Equiv.sumCompl (fun x : α => x ∈ S))

lemma sumCarrierEquiv_mem_left_iff {α : Type*} {a b : ℕ}
    (S : Finset α) (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S})
    (z : Sum (Fin a) (Fin b)) :
    sumCarrierEquiv S eI eC z ∈ S ↔ ∃ x, z = Sum.inl x := by
  cases z with
  | inl x =>
      simp [sumCarrierEquiv]
  | inr y =>
      simp [sumCarrierEquiv]
      exact (eC y).2

lemma sumCarrierEquiv_left_apply {α : Type*} {a b : ℕ}
    (S : Finset α) (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S})
    (x : Fin a) :
    sumCarrierEquiv S eI eC (Sum.inl x) = (eI x).1 := by
  simp [sumCarrierEquiv]

lemma sumCarrierEquiv_symm_left_apply {α : Type*} {a b : ℕ}
    (S : Finset α) (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S})
    (x : Fin a) :
    (sumCarrierEquiv S eI eC).symm (eI x).1 = Sum.inl x := by
  apply (sumCarrierEquiv S eI eC).injective
  simp [sumCarrierEquiv]

lemma sumCarrierEquiv_left_symm_apply {α : Type*} {a b : ℕ}
    (S : Finset α) (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S})
    (z : ↥S) :
    sumCarrierEquiv S eI eC (Sum.inl (eI.symm z)) = z.1 := by
  rw [sumCarrierEquiv_left_apply]
  exact congrArg Subtype.val (eI.apply_symm_apply z)

/-- Transport along `sumCarrierEquiv` identifies the internal left half-edges of `p` with the
elements of `S` paired inside `S` by the transported pairing. -/
noncomputable def internalSetTransportEquiv
    {α : Type*} {a b : ℕ} (S : Finset α)
    (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S})
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    internalLeftSet p ≃
      pairingInternalSet S (pairingTransport (sumCarrierEquiv S eI eC) p) where
  toFun x := by
    let e := sumCarrierEquiv S eI eC
    refine ⟨(eI x.1).1, ?_⟩
    simp only [pairingInternalSet, Finset.mem_filter]
    constructor
    · exact (eI x.1).2
    · change e (p.val (e.symm (eI x.1).1)) ∈ S
      rw [sumCarrierEquiv_symm_left_apply]
      rcases (mem_internalLeftSet_iff p x.1).mp x.2 with ⟨y, hy⟩
      rw [hy]
      simp [e, sumCarrierEquiv]
  invFun y := by
    let e := sumCarrierEquiv S eI eC
    let z : ↥S := ⟨y.1, (Finset.mem_filter.mp y.2).1⟩
    let x : Fin a := eI.symm z
    refine ⟨x, ?_⟩
    apply (mem_internalLeftSet_iff p x).mpr
    have hmate : e (p.val (Sum.inl x)) ∈ S := by
      have hy := (Finset.mem_filter.mp y.2).2
      change e (p.val (e.symm y.1)) ∈ S at hy
      have hsymm : e.symm y.1 = Sum.inl x := by
        have h := sumCarrierEquiv_symm_left_apply S eI eC (eI.symm z)
        simpa [e, x, z] using h
      rw [hsymm] at hy
      exact hy
    exact (sumCarrierEquiv_mem_left_iff S eI eC (p.val (Sum.inl x))).mp hmate
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

/-- Pairings of `Fin a ⊕ Fin b` with `2j` internal left half-edges correspond to pairings of
`α` in which exactly `2j` elements of `S` are paired inside `S`. -/
noncomputable def fixedSetEventTransportEquiv
    {α : Type*} {a b j : ℕ} (S : Finset α)
    (eI : Fin a ≃ ↥S) (eC : Fin b ≃ {x : α // ¬x ∈ S}) :
    fixedSetPairingWithInternalCard a j b ≃
      {p : FinitePairingOn α // (pairingInternalSet S p).card = 2 * j} where
  toFun p := by
    refine ⟨pairingTransport (sumCarrierEquiv S eI eC) p.1, ?_⟩
    have hcard := Fintype.card_congr
      (internalSetTransportEquiv S eI eC p.1)
    have hcard' :
        (internalLeftSet p.1).card =
          (pairingInternalSet S
            (pairingTransport (sumCarrierEquiv S eI eC) p.1)).card := by
      simpa only [Fintype.card_coe] using hcard
    exact hcard'.symm.trans p.2
  invFun p := by
    let e := sumCarrierEquiv S eI eC
    let q := pairingTransport e.symm p.1
    refine ⟨q, ?_⟩
    have hcard := Fintype.card_congr (internalSetTransportEquiv S eI eC q)
    have hcard' :
        (internalLeftSet q).card =
          (pairingInternalSet S (pairingTransport e q)).card := by
      simpa only [Fintype.card_coe] using hcard
    have hpair : pairingTransport e q = p.1 := by
      apply Subtype.ext
      funext y
      simp [q, e, pairingTransport]
    rw [hpair] at hcard'
    exact hcard'.trans p.2
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    simp [pairingTransport]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    simp [pairingTransport]

/-- The pairings of the half-edges `Fin n × Fin d` in which exactly `2j` half-edges at
vertices of `Q` are paired with half-edges at vertices of `Q`. -/
def productFixedSetPairingEvent (n d j : ℕ) (Q : Finset (Fin n)) :=
  {p : FinitePairingOn (Fin n × Fin d) //
    (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card = 2 * j}

noncomputable instance productFixedSetPairingEventFintype (n d j : ℕ)
    (Q : Finset (Fin n)) : Fintype (productFixedSetPairingEvent n d j Q) := by
  unfold productFixedSetPairingEvent
  infer_instance

/-- The event `productFixedSetPairingEvent n d j Q` is equivalent to the canonical fixed-set
event with `|Q| · d` left half-edges and `(n - |Q|) · d` right half-edges. -/
noncomputable def productFixedSetPairingEventEquiv {n d j : ℕ} (Q : Finset (Fin n)) :
    productFixedSetPairingEvent n d j Q ≃
      fixedSetPairingWithInternalCard (Q.card * d) j ((n - Q.card) * d) := by
  let S : Finset (Fin n × Fin d) :=
    Q.product (Finset.univ : Finset (Fin d))
  have hprod : S.card = Q.card * d := by
    simp [S]
  have hI : Fintype.card (Fin (Q.card * d)) = Fintype.card (↥S) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hprod.symm
  have hC : Fintype.card (Fin ((n - Q.card) * d)) =
      Fintype.card {x : Fin n × Fin d // ¬x ∈ S} := by
    rw [Fintype.card_fin]
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [hprod, Nat.sub_mul]
  let eI : Fin (Q.card * d) ≃ ↥S := Fintype.equivOfCardEq hI
  let eC : Fin ((n - Q.card) * d) ≃ {x : Fin n × Fin d // ¬x ∈ S} :=
    Fintype.equivOfCardEq hC
  simpa [productFixedSetPairingEvent, S] using
    (fixedSetEventTransportEquiv S eI eC).symm

end
end
end Games.FeigeKilian
