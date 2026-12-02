import Games.FeigeKilian.RandomRegular.Strata

/-!
# Feige–Kilian: the unrestricted strata as a sum over internal counts

The unrestricted strata `unrestrictedFixedSetBadStratumProduct n d k Q` are partitioned by their
index `j`. For a bad index (`k |Q| < 8 j`) the fiber is the event
`productFixedSetPairingEvent n d j Q` that exactly `2 j` ports of `Q` are paired inside `Q`; for a
good index the fiber is empty. The resulting finite sum
(`unrestrictedFixedSetBadStratumProduct_card_eq_sum`) is the form in which the fixed-set pairing
formula is applied.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The elements of the unrestricted strata with index `j`. -/
def unrestrictedFixedSetBadStratumFiber (n d k : ℕ) (Q : Finset (Fin n))
    (j : Fin (Q.card * d + 1)) :=
  {z : unrestrictedFixedSetBadStratumProduct n d k Q // z.1.1 = j}

noncomputable instance unrestrictedFixedSetBadStratumFiberFintype (n d k : ℕ)
    (Q : Finset (Fin n)) (j : Fin (Q.card * d + 1)) :
    Fintype (unrestrictedFixedSetBadStratumFiber n d k Q j) := by
  unfold unrestrictedFixedSetBadStratumFiber
  infer_instance

/-- For a bad index `j`, the stratum fiber over `j` is the event that exactly `2 j` ports of `Q`
are paired inside `Q`. -/
noncomputable def unrestrictedFixedSetBadStratumFiberEquiv
    {n d k : ℕ} (Q : Finset (Fin n)) {j : Fin (Q.card * d + 1)}
    (hbad : ¬ (8 * (j : ℕ) ≤ k * Q.card)) :
    unrestrictedFixedSetBadStratumFiber n d k Q j ≃
      productFixedSetPairingEvent n d j.1 Q where
  toFun z := by
    refine ⟨z.1.1.2, ?_⟩
    have hcard := z.1.2.2
    have hindex := z.2
    omega
  invFun p := by
    refine ⟨⟨⟨j, p.1⟩, ⟨hbad, p.2⟩⟩, ?_⟩
    rfl
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    change (j, z.1.1.2) = z.1.1
    apply Prod.ext
    · exact z.2.symm
    · rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The size of the unrestricted strata is the sum, over bad indices `j ≤ |Q| d`, of the number of
pairings with exactly `2 j` ports of `Q` paired inside `Q`. -/
theorem unrestrictedFixedSetBadStratumProduct_card_eq_sum
    {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) =
      ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          Fintype.card (productFixedSetPairingEvent n d j.1 Q)
        else 0 := by
  let U := unrestrictedFixedSetBadStratumProduct n d k Q
  let f : U → Fin (Q.card * d + 1) := fun z => z.1.1
  calc
    Fintype.card U =
        Fintype.card (Σ j : Fin (Q.card * d + 1), {z : U // f z = j}) := by
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ j : Fin (Q.card * d + 1),
        Fintype.card {z : U // f z = j} := by
      rw [Fintype.card_sigma]
    _ = ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          Fintype.card (productFixedSetPairingEvent n d j.1 Q)
        else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hbad : ¬ (8 * (j : ℕ) ≤ k * Q.card)
      · simp only [hbad]
        exact Fintype.card_congr
          (unrestrictedFixedSetBadStratumFiberEquiv Q hbad)
      · simp only [hbad]
        exact Fintype.card_eq_zero_iff.mpr
          ⟨fun z => by
            apply hbad
            have hindex : z.1.1.1 = j := by
              simpa [f] using z.2
            have hval := congrArg Fin.val hindex
            have hnot := z.1.2.1
            omega⟩

end
end
end Games.FeigeKilian
