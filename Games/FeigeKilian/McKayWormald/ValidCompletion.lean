import Games.FeigeKilian.McKayWormald.GraphClass

/-!
# McKay--Wormald: valid completions of a marked copy of `J`

Fix a pairing `p` in the graph class `𝒞(L, H + J; k)` and a marked copy `m` of `J` in it. McKay's
completion argument works with the pairings of the ports not covered by the marked partial
pairing. This file shows that a full extension of the marked partial pairing lies in the graph
class exactly when its restriction to the complement does, and that this happens exactly when the
restriction has the cell-pair profile of `H` on the edges of `L` and is simple off `L`. It ends
with the counting identity splitting all completions into valid ones and the rest. The asymptotic
estimate for the number of valid completions is a separate step (McKay 1985, Theorems 3.3
and 3.6).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The pairings `r` of the ports outside the marked partial pairing of `m` such that combining
the marked partial pairing with `r` gives a pairing in the graph class `𝒞(L, H + J; k)`. -/
def mckayWormaldPairOccurrenceValidCompletion {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :=
  {r : FinitePairingOn
      (PartialPairing.complement
        (mckayWormaldPairOccurrencePartialPairing m)) //
    ∃ z : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H J) k,
      z.1 = combinePairings
        (mckayWormaldPairOccurrencePartialPairing m) r}

noncomputable instance mckayWormaldPairOccurrenceValidCompletionFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :
    Fintype (mckayWormaldPairOccurrenceValidCompletion p m) := by
  unfold mckayWormaldPairOccurrenceValidCompletion
  infer_instance

/-- Restriction to the complement, with inverse given by combining, identifies the extensions of
the marked partial pairing that lie in `𝒞(L, H + J; k)` with the valid completions. -/
noncomputable def mckayWormaldPairOccurrenceValidCompletionEquiv {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :
    {r : pairingExtensions
        (mckayWormaldPairOccurrencePartialPairing m) //
      ∃ z : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H J) k,
        z.1 = r.1} ≃
      mckayWormaldPairOccurrenceValidCompletion p m where
  toFun r := by
    refine ⟨restrictPairingExtension
      (mckayWormaldPairOccurrencePartialPairing m) r.1, ?_⟩
    have h :=
      combinePairings_restrictPairingExtension
        (mckayWormaldPairOccurrencePartialPairing m) r.1
    have hfull :
        combinePairings
            (mckayWormaldPairOccurrencePartialPairing m)
            (restrictPairingExtension
              (mckayWormaldPairOccurrencePartialPairing m) r.1) =
          r.1.1 :=
      congrArg Subtype.val h
    rw [hfull]
    exact r.2
  invFun r := by
    refine ⟨⟨combinePairings
      (mckayWormaldPairOccurrencePartialPairing m) r.1,
      combinePairings_extends
        (mckayWormaldPairOccurrencePartialPairing m) r.1⟩, ?_⟩
    exact r.2
  left_inv r := by
    apply Subtype.ext
    exact combinePairings_restrictPairingExtension
      (mckayWormaldPairOccurrencePartialPairing m) r.1
  right_inv r := by
    apply Subtype.ext
    exact restrictPairingExtension_combine
      (mckayWormaldPairOccurrencePartialPairing m) r.1

/-- The number of extensions of the marked partial pairing lying in `𝒞(L, H + J; k)` equals the
number of valid completions. -/
theorem mckayWormaldPairOccurrenceValidCompletion_card_eq {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :
    Fintype.card
        {r : pairingExtensions
            (mckayWormaldPairOccurrencePartialPairing m) //
          ∃ z : mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H J) k,
            z.1 = r.1} =
      Fintype.card (mckayWormaldPairOccurrenceValidCompletion p m) := by
  exact Fintype.card_congr
    (mckayWormaldPairOccurrenceValidCompletionEquiv p m)

/-- The points in the support of the partial pairing `q` that lie in cell `u` and are paired by
`q` into cell `v`. -/
def mckayWormaldPairOccurrencePartialCellPairFiber {n : ℕ} {k : Fin n → ℕ}
    (q : PartialPairing (mckayWormaldPort k)) (u v : Fin n) :=
  {x : q.support // x.1.1 = u ∧ (q.mate x).1.1 = v}

noncomputable instance mckayWormaldPairOccurrencePartialCellPairFiberFintype
    {n : ℕ} {k : Fin n → ℕ}
    (q : PartialPairing (mckayWormaldPort k)) (u v : Fin n) :
    Fintype (mckayWormaldPairOccurrencePartialCellPairFiber q u v) := by
  unfold mckayWormaldPairOccurrencePartialCellPairFiber
  infer_instance

lemma mckayWormaldPairOccurrenceEndpointCellPair_fst_eq_cell {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    (mckayWormaldPairOccurrenceEndpointCellPair a).1 =
      mckayWormaldPairOccurrenceEndpointCell a := by
  rcases a with a | a
  · rcases a with a | a <;> rfl
  · rcases a with a | a <;> rfl

/-- The map sending an endpoint label of `J` with cell pair `(u, v)` to the port that the
marking `m` assigns to it, a point of the marked partial pairing in cell `u` paired into cell
`v`. It is a bijection (`mckayWormaldPairOccurrencePartialCellPairFiberMap_injective` and
`mckayWormaldPairOccurrencePartialCellPairFiberMap_surjective`). -/
def mckayWormaldPairOccurrencePartialCellPairFiberMap {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} →
      mckayWormaldPairOccurrencePartialCellPairFiber
        (mckayWormaldPairOccurrencePartialPairing m) u v := by
  intro a
  have hpoint : (mckayWormaldPairOccurrenceEndpointPoint m a.1).1 = u := by
    calc
      (mckayWormaldPairOccurrenceEndpointPoint m a.1).1 =
          mckayWormaldPairOccurrenceEndpointCell a.1 :=
        mckayWormaldPairOccurrenceEndpointPoint_cell m a.1
      _ = (mckayWormaldPairOccurrenceEndpointCellPair a.1).1 :=
        (mckayWormaldPairOccurrenceEndpointCellPair_fst_eq_cell a.1).symm
      _ = (u, v).1 := congrArg Prod.fst a.2
      _ = u := rfl
  have hmate :
      (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a.1)).1 = v := by
    calc
      (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a.1)).1 =
          (mckayWormaldPairOccurrenceEndpointCellPair a.1).2 := by
        exact congrArg Prod.snd
          (mckayWormaldPairOccurrenceEndpointCellPair_eq_point_pair
            m a.1).symm
      _ = (u, v).2 := congrArg Prod.snd a.2
      _ = v := rfl
  refine ⟨⟨mckayWormaldPairOccurrenceEndpointPoint m a.1, ?_⟩, hpoint, ?_⟩
  · have hmem :
        mckayWormaldPairOccurrenceEndpointPoint m a.1 ∈
          mckayWormaldPairOccurrenceEndpointPointSet m :=
      Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩
    exact (mckayWormaldPairOccurrenceEndpointPointSet_eq_support m).symm ▸ hmem
  · exact hmate

theorem mckayWormaldPairOccurrencePartialCellPairFiberMap_injective
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Function.Injective
      (mckayWormaldPairOccurrencePartialCellPairFiberMap m u v) := by
  intro a b hab
  apply Subtype.ext
  apply mckayWormaldPairOccurrenceEndpointPoint_injective m
  exact congrArg (fun x => x.1.1) hab

theorem mckayWormaldPairOccurrencePartialCellPairFiberMap_surjective
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Function.Surjective
      (mckayWormaldPairOccurrencePartialCellPairFiberMap m u v) := by
  intro x
  have hsupport : x.1.1 ∈
      (mckayWormaldPairOccurrencePartialPairing m).support :=
    x.1.2
  have hx : x.1.1 ∈
      mckayWormaldPairOccurrenceEndpointPointSet m :=
    (mckayWormaldPairOccurrenceEndpointPointSet_eq_support m).symm ▸ hsupport
  rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
  have hcell : mckayWormaldPairOccurrenceEndpointCell a = u := by
    calc
      mckayWormaldPairOccurrenceEndpointCell a =
          (mckayWormaldPairOccurrenceEndpointPoint m a).1 :=
        (mckayWormaldPairOccurrenceEndpointPoint_cell m a).symm
      _ = x.1.1.1 := congrArg (fun y : mckayWormaldPort k => y.1) hax
      _ = u := x.2.1
  have hpair :
      ((mckayWormaldPairOccurrenceEndpointPoint m a).1,
        (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a)).1) = (u, v) := by
    apply Prod.ext
    · simpa using
        (mckayWormaldPairOccurrenceEndpointPoint_cell m a).trans hcell
    · have hq : (p.1 x.1.1).1 = v := x.2.2
      rw [hax]
      exact hq
  have hcellpair :
      mckayWormaldPairOccurrenceEndpointCellPair a = (u, v) := by
    rw [mckayWormaldPairOccurrenceEndpointCellPair_eq_point_pair m a]
    exact hpair
  refine ⟨⟨a, hcellpair⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hax

/-- In the marked partial pairing of `m`, the number of points in cell `u` paired into cell `v`
is the multiplicity `mckayWormaldRequiredCellMultiplicity J u v` required by `J`. -/
theorem mckayWormaldPairOccurrencePartialCellPairFiber_card {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Fintype.card
        (mckayWormaldPairOccurrencePartialCellPairFiber
          (mckayWormaldPairOccurrencePartialPairing m) u v) =
      mckayWormaldRequiredCellMultiplicity J u v := by
  have hEquiv :
      {a : mckayWormaldPairOccurrenceEndpointIndex J //
          mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} ≃
        mckayWormaldPairOccurrencePartialCellPairFiber
          (mckayWormaldPairOccurrencePartialPairing m) u v :=
    Equiv.ofBijective (mckayWormaldPairOccurrencePartialCellPairFiberMap m u v)
      ⟨mckayWormaldPairOccurrencePartialCellPairFiberMap_injective m u v,
        mckayWormaldPairOccurrencePartialCellPairFiberMap_surjective m u v⟩
  calc
    Fintype.card
        (mckayWormaldPairOccurrencePartialCellPairFiber
          (mckayWormaldPairOccurrencePartialPairing m) u v) =
        Fintype.card
          {a : mckayWormaldPairOccurrenceEndpointIndex J //
            mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} :=
      (Fintype.card_congr hEquiv).symm
    _ = mckayWormaldRequiredCellMultiplicity J u v :=
      mckayWormaldPairOccurrenceEndpointCellPair_card u v

/-- The points of cell `u` paired into cell `v` by the combined pairing `combinePairings q r` split
into those in the support of `q` and those of the complement, paired into `v` by `r`. -/
def mckayWormaldPairOccurrenceCombinedCellPairFiberEquiv
    {n : ℕ} {k : Fin n → ℕ}
    (q : PartialPairing (mckayWormaldPort k))
    (r : FinitePairingOn (PartialPairing.complement q)) (u v : Fin n) :
    mckayWormaldCellPairFiber k (combinePairings q r) u v ≃
      mckayWormaldPairOccurrencePartialCellPairFiber q u v ⊕
        {x : PartialPairing.complement q //
          x.1.1 = u ∧ (r.1 x).1.1 = v} where
  toFun x := by
    by_cases hx : x.1 ∈ q.support
    · refine Sum.inl ⟨⟨x.1, hx⟩, x.2.1, ?_⟩
      simpa [combinePairings, combinePairingsVal, hx] using x.2.2
    · refine Sum.inr ⟨⟨x.1, hx⟩, x.2.1, ?_⟩
      simpa [combinePairings, combinePairingsVal, hx] using x.2.2
  invFun x := by
    rcases x with x | x
    · refine ⟨x.1.1, x.2.1, ?_⟩
      simpa [combinePairings, combinePairingsVal, x.1.2] using x.2.2
    · refine ⟨x.1.1, x.2.1, ?_⟩
      have harg :
          (⟨x.1.1, x.1.2⟩ : PartialPairing.complement q) = x.1 := by
        apply Subtype.ext
        rfl
      simp only [combinePairings, combinePairingsVal, dite_eq_right x.1.2]
      rw [harg]
      exact x.2.2
  left_inv x := by
    rcases x with ⟨x, hxpair⟩
    by_cases hmem : x ∈ q.support
    · (simp [hmem]; rfl)
    · (simp [hmem]; rfl)
  right_inv x := by
    rcases x with x | x
    · (simp [x.1.2]; rfl)
    · (simp [x.1.2]; rfl)

theorem mckayWormaldPairOccurrenceCombinedCellPairFiber_card
    {n : ℕ} {k : Fin n → ℕ}
    (q : PartialPairing (mckayWormaldPort k))
    (r : FinitePairingOn (PartialPairing.complement q)) (u v : Fin n) :
    Fintype.card (mckayWormaldCellPairFiber k (combinePairings q r) u v) =
      Fintype.card
          (mckayWormaldPairOccurrencePartialCellPairFiber q u v) +
        Fintype.card
          {x : PartialPairing.complement q //
            x.1.1 = u ∧ (r.1 x).1.1 = v} := by
  rw [Fintype.card_congr
    (mckayWormaldPairOccurrenceCombinedCellPairFiberEquiv q r u v)]
  simp only [Fintype.card_sum]

/-- If the combination of the marked partial pairing with `r` lies in `𝒞(L, H + J; k)` and
`H + J` is supported by `L`, then `r` has the cell-pair profile of `H` on the edges of `L` and has
at most one point of cell `u` paired into cell `v` whenever `u v` is not an edge of `L`. -/
theorem mckayWormaldPairOccurrenceValidCompletion_residualGraphClass
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J)
    (r : FinitePairingOn
      (PartialPairing.complement
        (mckayWormaldPairOccurrencePartialPairing m)))
    (hvalid :
      ∃ z : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H J) k,
        z.1 = combinePairings
          (mckayWormaldPairOccurrencePartialPairing m) r)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    (∀ u v : Fin n, L.Adj u v →
      Fintype.card
          {x : PartialPairing.complement
              (mckayWormaldPairOccurrencePartialPairing m) //
            x.1.1 = u ∧ (r.1 x).1.1 = v} =
        mckayWormaldRequiredCellMultiplicity H u v) ∧
    (∀ u v : Fin n, ¬ L.Adj u v →
      Fintype.card
          {x : PartialPairing.complement
              (mckayWormaldPairOccurrencePartialPairing m) //
            x.1.1 = u ∧ (r.1 x).1.1 = v} ≤ 1) := by
  rcases hvalid with ⟨z, hz⟩
  constructor
  · intro u v huv
    have hcombined := z.2.1 u v huv
    rw [hz] at hcombined
    change Fintype.card
        (mckayWormaldCellPairFiber k
          (combinePairings (mckayWormaldPairOccurrencePartialPairing m) r) u v) =
      mckayWormaldRequiredCellMultiplicity
        (mckayWormaldMultigraphAdd H J) u v at hcombined
    have hsplit :=
      mckayWormaldPairOccurrenceCombinedCellPairFiber_card
        (mckayWormaldPairOccurrencePartialPairing m) r u v
    rw [mckayWormaldPairOccurrencePartialCellPairFiber_card m u v] at hsplit
    rw [hcombined] at hsplit
    by_cases huv' : u = v
    · simp [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, huv'] at hsplit ⊢
      omega
    · simp [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, huv'] at hsplit ⊢
      omega
  · intro u v huv
    have hJzero : J.multiplicity u v = 0 := by
      by_contra hJ
      apply huv
      apply hHJsupport
      simp only [mckayWormaldMultigraphAdd]
      omega
    have hcombined := z.2.2 u v huv
    rw [hz] at hcombined
    change Fintype.card
        (mckayWormaldCellPairFiber k
          (combinePairings (mckayWormaldPairOccurrencePartialPairing m) r) u v) ≤
      1 at hcombined
    have hsplit :=
      mckayWormaldPairOccurrenceCombinedCellPairFiber_card
        (mckayWormaldPairOccurrencePartialPairing m) r u v
    rw [mckayWormaldPairOccurrencePartialCellPairFiber_card m u v] at hsplit
    simp [mckayWormaldRequiredCellMultiplicity, hJzero] at hsplit
    omega

/-- The pairing `r` of the complement of the marked partial pairing has, for every edge `u v` of
`L`, exactly `mckayWormaldRequiredCellMultiplicity H u v` points of cell `u` paired into cell `v`,
and at most one such point when `u v` is not an edge of `L`. -/
def mckayWormaldPairOccurrenceResidualGraphClassPredicate
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :=
  fun r : FinitePairingOn
      (PartialPairing.complement
        (mckayWormaldPairOccurrencePartialPairing m)) =>
    (∀ u v : Fin n, L.Adj u v →
      Fintype.card
          {x : PartialPairing.complement
              (mckayWormaldPairOccurrencePartialPairing m) //
            x.1.1 = u ∧ (r.1 x).1.1 = v} =
        mckayWormaldRequiredCellMultiplicity H u v) ∧
    (∀ u v : Fin n, ¬ L.Adj u v →
      Fintype.card
          {x : PartialPairing.complement
              (mckayWormaldPairOccurrencePartialPairing m) //
            x.1.1 = u ∧ (r.1 x).1.1 = v} ≤ 1)

/-- The pairings of the complement of the marked partial pairing that satisfy
`mckayWormaldPairOccurrenceResidualGraphClassPredicate`. -/
def mckayWormaldPairOccurrenceResidualGraphClass {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :=
  {r : FinitePairingOn
      (PartialPairing.complement
        (mckayWormaldPairOccurrencePartialPairing m)) //
    mckayWormaldPairOccurrenceResidualGraphClassPredicate p m r}

noncomputable instance mckayWormaldPairOccurrenceResidualGraphClassFintype
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :
    Fintype (mckayWormaldPairOccurrenceResidualGraphClass p m) := by
  unfold mckayWormaldPairOccurrenceResidualGraphClass
  infer_instance

/-- The pairings of the complement of the marked partial pairing that do not satisfy
`mckayWormaldPairOccurrenceResidualGraphClassPredicate`. -/
def mckayWormaldPairOccurrenceInvalidResidualGraphClass
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :=
  {r : FinitePairingOn
      (PartialPairing.complement
        (mckayWormaldPairOccurrencePartialPairing m)) //
    ¬ mckayWormaldPairOccurrenceResidualGraphClassPredicate p m r}

noncomputable instance mckayWormaldPairOccurrenceInvalidResidualGraphClassFintype
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J) :
    Fintype (mckayWormaldPairOccurrenceInvalidResidualGraphClass p m) := by
  unfold mckayWormaldPairOccurrenceInvalidResidualGraphClass
  infer_instance

/-- When `H + J` is supported by `L`, the valid completions are exactly the pairings of the
complement with the residual profile of `H`. -/
noncomputable def mckayWormaldPairOccurrenceValidCompletionEquivResidualGraphClass
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    mckayWormaldPairOccurrenceValidCompletion p m ≃
      mckayWormaldPairOccurrenceResidualGraphClass p m where
  toFun r := by
    exact ⟨r.1,
      mckayWormaldPairOccurrenceValidCompletion_residualGraphClass
        p m r.1 r.2 hHJsupport⟩
  invFun r := by
    refine ⟨r.1, ?_⟩
    refine ⟨⟨combinePairings
      (mckayWormaldPairOccurrencePartialPairing m) r.1, ?_⟩, rfl⟩
    constructor
    · intro u v huv
      change Fintype.card
          (mckayWormaldCellPairFiber k
            (combinePairings
              (mckayWormaldPairOccurrencePartialPairing m) r.1) u v) =
        mckayWormaldRequiredCellMultiplicity
          (mckayWormaldMultigraphAdd H J) u v
      have hsplit :=
        mckayWormaldPairOccurrenceCombinedCellPairFiber_card
          (mckayWormaldPairOccurrencePartialPairing m) r.1 u v
      rw [mckayWormaldPairOccurrencePartialCellPairFiber_card m u v] at hsplit
      rw [r.2.1 u v huv] at hsplit
      by_cases huv' : u = v
      · simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, huv'] at hsplit ⊢
        omega
      · simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, huv'] at hsplit ⊢
        omega
    · intro u v huv
      change Fintype.card
          (mckayWormaldCellPairFiber k
            (combinePairings
              (mckayWormaldPairOccurrencePartialPairing m) r.1) u v) ≤
        1
      have hJzero : J.multiplicity u v = 0 := by
        by_contra hJ
        apply huv
        apply hHJsupport
        simp only [mckayWormaldMultigraphAdd]
        omega
      have hsplit :=
        mckayWormaldPairOccurrenceCombinedCellPairFiber_card
          (mckayWormaldPairOccurrencePartialPairing m) r.1 u v
      rw [mckayWormaldPairOccurrencePartialCellPairFiber_card m u v] at hsplit
      have hres := r.2.2 u v huv
      simp [mckayWormaldRequiredCellMultiplicity, hJzero] at hsplit
      omega
  left_inv r := by
    apply Subtype.ext
    rfl
  right_inv r := by
    apply Subtype.ext
    rfl

/-- When `H + J` is supported by `L`, the number of valid completions plus the number of invalid
residual pairings equals the number of all pairings of the complement of the marked partial
pairing. This exact identity is the counting step of McKay's estimate for the completions. -/
theorem mckayWormaldPairOccurrenceValidCompletion_card_add_invalidResidual_eq_unrestricted
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    Fintype.card (mckayWormaldPairOccurrenceValidCompletion p m) +
        Fintype.card (mckayWormaldPairOccurrenceInvalidResidualGraphClass p m) =
      Fintype.card
        (FinitePairingOn
          (PartialPairing.complement
            (mckayWormaldPairOccurrencePartialPairing m))) := by
  have hcomp :
      Fintype.card (mckayWormaldPairOccurrenceInvalidResidualGraphClass p m) =
        Fintype.card
            (FinitePairingOn
              (PartialPairing.complement
                (mckayWormaldPairOccurrencePartialPairing m))) -
          Fintype.card (mckayWormaldPairOccurrenceResidualGraphClass p m) := by
    exact Fintype.card_subtype_compl
      (mckayWormaldPairOccurrenceResidualGraphClassPredicate p m)
  have hle :
      Fintype.card (mckayWormaldPairOccurrenceResidualGraphClass p m) ≤
        Fintype.card
          (FinitePairingOn
            (PartialPairing.complement
              (mckayWormaldPairOccurrencePartialPairing m))) :=
    Fintype.card_subtype_le _
  have hsplit :
      Fintype.card (mckayWormaldPairOccurrenceResidualGraphClass p m) +
          Fintype.card (mckayWormaldPairOccurrenceInvalidResidualGraphClass p m) =
        Fintype.card
          (FinitePairingOn
            (PartialPairing.complement
              (mckayWormaldPairOccurrencePartialPairing m))) := by
    rw [hcomp]
    omega
  rw [Fintype.card_congr
    (mckayWormaldPairOccurrenceValidCompletionEquivResidualGraphClass
      p m hHJsupport)]
  exact hsplit

/-- Summing `mckayWormaldPairOccurrenceValidCompletion_card_add_invalidResidual_eq_unrestricted`
over all `p ∈ 𝒞(L, H + J; k)` and all markings `m` of `J` in `p`: the number of valid
completions plus the number of invalid residual pairings equals the number of
triples `(p, m, extension of the marked partial pairing of m)`. -/
theorem mckayWormaldPairOccurrenceValidCompletion_sigma_card_add_invalidResidual_sigma_card_eq_unrestricted
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    Fintype.card
          (Σ p : mckayWormaldGraphClass
              L (mckayWormaldMultigraphAdd H J) k,
            Σ m : mckayWormaldPairOccurrenceMarking k p.1 J,
              mckayWormaldPairOccurrenceValidCompletion p m) +
        Fintype.card
          (Σ p : mckayWormaldGraphClass
              L (mckayWormaldMultigraphAdd H J) k,
            Σ m : mckayWormaldPairOccurrenceMarking k p.1 J,
              mckayWormaldPairOccurrenceInvalidResidualGraphClass p m) =
      Fintype.card
        (Σ p : mckayWormaldGraphClass
            L (mckayWormaldMultigraphAdd H J) k,
          Σ m : mckayWormaldPairOccurrenceMarking k p.1 J,
            pairingExtensions
              (mckayWormaldPairOccurrencePartialPairing m)) := by
  have hpoint (p : mckayWormaldGraphClass
      L (mckayWormaldMultigraphAdd H J) k)
      (m : mckayWormaldPairOccurrenceMarking k p.1 J) :
      Fintype.card (mckayWormaldPairOccurrenceValidCompletion p m) +
          Fintype.card (mckayWormaldPairOccurrenceInvalidResidualGraphClass p m) =
        Fintype.card
          (pairingExtensions
            (mckayWormaldPairOccurrencePartialPairing m)) := by
    rw [pairingExtensions_card_eq_complement_card]
    exact mckayWormaldPairOccurrenceValidCompletion_card_add_invalidResidual_eq_unrestricted
      p m hHJsupport
  simp only [Fintype.card_sigma]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  exact hpoint p m

end
end
end Games.FeigeKilian
