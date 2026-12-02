import Games.FeigeKilian.RandomRegular.PairingEvent

/-!
# Feige–Kilian: counting simple pairings by their graphs

The projection from simple configuration pairings of `Fin n × Fin d` to labeled `d`-regular simple
graphs on `Fin n` has fibers of size exactly `(d!)^n`, so the number of simple pairings is
`(d!)^n` times the number of such graphs (`simplePairing_card_eq_graph_card_mul`). This is the
unrestricted version of `simplePairingBad_card_eq_graph_card_mul`. The file also records the
total number of pairings, `(nd)! / ((nd/2)! 2^(nd/2))`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The projection of a simple pairing to its `d`-regular simple graph. -/
noncomputable def simplePairingRegularGraphMap {n d : ℕ}
    (p : simplePairingCarrier n d) : simpleRegularGraphCarrier n d :=
  ⟨pairingGraph p.1, pairingGraph_isRegularOfDegree p.1 p.2⟩

/-- The simple pairings that project to the regular graph `G`. -/
noncomputable def simplePairingRegularGraphFiber {n d : ℕ}
    (G : simpleRegularGraphCarrier n d) :=
  {p : simplePairingCarrier n d // simplePairingRegularGraphMap p = G}

/-- The fiber of `simplePairingRegularGraphMap` over `G` is the simple-pairing fiber over the
underlying graph `G.1`. -/
noncomputable def simplePairingRegularGraphFiberEquiv {n d : ℕ}
    (G : simpleRegularGraphCarrier n d) :
    simplePairingRegularGraphFiber G ≃ simplePairingFiber G.1 d where
  toFun p :=
    ⟨p.1.1, p.1.2, by
      exact congrArg (fun H : simpleRegularGraphCarrier n d => H.1) p.2⟩
  invFun p :=
    ⟨⟨p.1, p.2.1⟩, by
      apply Subtype.ext
      exact p.2.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

noncomputable instance simplePairingRegularGraphFiberFintype {n d : ℕ}
    (G : simpleRegularGraphCarrier n d) :
    Fintype (simplePairingRegularGraphFiber G) := by
  unfold simplePairingRegularGraphFiber
  infer_instance

theorem simplePairingRegularGraphFiber_card {n d : ℕ}
    (G : simpleRegularGraphCarrier n d) :
    Fintype.card (simplePairingRegularGraphFiber G) = (Nat.factorial d) ^ n := by
  rw [Fintype.card_congr (simplePairingRegularGraphFiberEquiv G),
    simplePairingFiber_card G.1 G.2]

theorem simplePairing_card_eq_sum_regularGraphFibers {n d : ℕ} :
    Fintype.card (simplePairingCarrier n d) =
      ∑ G : simpleRegularGraphCarrier n d,
        Fintype.card (simplePairingRegularGraphFiber G) := by
  let f : simplePairingCarrier n d → simpleRegularGraphCarrier n d :=
    simplePairingRegularGraphMap
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  rfl

/-- The number of simple pairings of `Fin n × Fin d` is `(d!)^n` times the number of labeled
`d`-regular simple graphs on `Fin n`. -/
theorem simplePairing_card_eq_graph_card_mul {n d : ℕ} :
    Fintype.card (simplePairingCarrier n d) =
      Fintype.card (simpleRegularGraphCarrier n d) * (Nat.factorial d) ^ n := by
  rw [simplePairing_card_eq_sum_regularGraphFibers]
  calc
    (∑ G : simpleRegularGraphCarrier n d,
        Fintype.card (simplePairingRegularGraphFiber G)) =
        ∑ _G : simpleRegularGraphCarrier n d, (Nat.factorial d) ^ n := by
      apply Finset.sum_congr rfl
      intro G hG
      rw [simplePairingRegularGraphFiber_card G]
    _ = Fintype.card (simpleRegularGraphCarrier n d) * (Nat.factorial d) ^ n := by
      simp

/-! The total number of pairings of the `n d` ports, the configuration-model denominator. -/

/-- When `n d` is even, the number of perfect matchings of `Fin n × Fin d` is
`(nd)! / ((nd/2)! 2^(nd/2))`. -/
theorem finitePairingOn_product_card_cast_eq_internalPairingFactor
    {n d : ℕ} (hN : 2 ∣ n * d) :
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℚ) =
      (Nat.factorial (n * d) : ℚ) /
        ((Nat.factorial (n * d / 2) : ℚ) * (2 : ℚ) ^ (n * d / 2)) := by
  let e : Fin (2 * (n * d / 2)) ≃ Fin n × Fin d := by
    apply Fintype.equivOfCardEq
    simp only [Fintype.card_fin, Fintype.card_prod]
    omega
  have hfactor :=
    finitePairingOn_card_cast_eq_internalPairingFactor
      (α := Fin n × Fin d) (n * d / 2) e
  have hhalf : 2 * (n * d / 2) = n * d := by
    omega
  rw [hhalf] at hfactor
  simpa using hfactor

end
end
end Games.FeigeKilian
