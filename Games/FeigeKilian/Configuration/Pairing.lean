import Games.FeigeKilian.Configuration.Mate

/-!
# Feige--Kilian: decomposition of configuration-model pairings

This file identifies the recursive pairing code `ConfigurationPairingCode` with the usual finite
configuration model `FiniteConfigurationPairing n`, the fixed-point-free involutions of the
`2 * n` half-edges.  Removing half-edge `0` and its mate leaves a pairing of the remaining
`2 * n - 2` half-edges (`tailPairing`), and `insertPairing` is the inverse operation.  The
resulting bijection `pairingDecompositionEquiv` gives the count `(2n - 1)!! = (2n)! / (n! 2^n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The perfect matchings of the configuration model on `2 * n` half-edges, as fixed-point-free
involutions of `Fin (2 * n)`. -/
def FiniteConfigurationPairing (n : ℕ) :=
  {f : Fin (2 * n) → Fin (2 * n) //
    Function.Involutive f ∧ ∀ x, f x ≠ x}

noncomputable instance finiteConfigurationPairingFintype (n : ℕ) :
    Fintype (FiniteConfigurationPairing n) := by
  unfold FiniteConfigurationPairing
  infer_instance

/-- For `i ≠ p` in `Fin (n + 1)`, the index `j : Fin n` with `p.succAbove j = i`: the position of
`i` once `p` is deleted. -/
noncomputable def removeIndex {n : ℕ} (p i : Fin (n + 1)) (h : i ≠ p) : Fin n :=
  Classical.choose (show ∃ j, finSuccEquiv' p i = some j by
    have hnone : finSuccEquiv' p i ≠ none := by
      intro hnone
      apply h
      exact (finSuccEquiv'_eq_none.mp hnone).symm
    simpa only [Option.ne_none_iff_exists'] using hnone)

lemma removeIndex_spec {n : ℕ} (p i : Fin (n + 1)) (h : i ≠ p) :
    finSuccEquiv' p i = some (removeIndex p i h) :=
  Classical.choose_spec (show ∃ j, finSuccEquiv' p i = some j by
    have hnone : finSuccEquiv' p i ≠ none := by
      intro hnone
      apply h
      exact (finSuccEquiv'_eq_none.mp hnone).symm
    simpa only [Option.ne_none_iff_exists'] using hnone)

lemma removeIndex_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    removeIndex p (p.succAbove i) (Fin.succAbove_ne p i) = i := by
  have hs := removeIndex_spec p (p.succAbove i) (Fin.succAbove_ne p i)
  rw [finSuccEquiv'_succAbove] at hs
  exact Option.some.inj hs.symm

lemma succAbove_removeIndex {n : ℕ} (p i : Fin (n + 1)) (h : i ≠ p) :
    p.succAbove (removeIndex p i h) = i := by
  have hs := removeIndex_spec p i h
  have hi := congrArg (finSuccEquiv' p).symm hs
  simpa using hi.symm

/-- The mate of half-edge `0` in a pairing of `2 * (n + 1)` half-edges, shifted down by one into
`Fin (2 * n + 1)`. -/
def pairingPartnerIndex {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    Fin (2 * n + 1) :=
  (r.val 0).pred (r.property.2 0)

lemma pairingPartnerIndex_succ {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    Fin.succ (pairingPartnerIndex r) = r.val 0 := by
  exact Fin.succ_pred (r.val 0) (r.property.2 0)

lemma mate_rest_ne_zero {n : ℕ} (r : FiniteConfigurationPairing (n + 1))
    (i : Fin (2 * n)) :
    r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) ≠ 0 := by
  intro hzero
  have hinv := r.property.1 (Fin.succ ((pairingPartnerIndex r).succAbove i))
  have hsp :
      Fin.succ (pairingPartnerIndex r) =
        Fin.succ ((pairingPartnerIndex r).succAbove i) := by
    calc
      Fin.succ (pairingPartnerIndex r) = r.val 0 := pairingPartnerIndex_succ r
      _ = Fin.succ ((pairingPartnerIndex r).succAbove i) := by
        rw [← hinv, hzero]
  exact Fin.succAbove_ne (pairingPartnerIndex r) i (Fin.succ_inj.mp hsp.symm)

lemma mate_rest_ne_partner {n : ℕ} (r : FiniteConfigurationPairing (n + 1))
    (i : Fin (2 * n)) :
    r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) ≠
      Fin.succ (pairingPartnerIndex r) := by
  intro hpartner
  have hzero : r.val (Fin.succ (pairingPartnerIndex r)) = 0 := by
    calc
      r.val (Fin.succ (pairingPartnerIndex r)) = r.val (r.val 0) := by
        rw [pairingPartnerIndex_succ]
      _ = 0 := r.property.1 0
  have hinv := r.property.1 (Fin.succ ((pairingPartnerIndex r).succAbove i))
  have hxzero :
      (0 : Fin (2 * (n + 1))) =
        Fin.succ ((pairingPartnerIndex r).succAbove i) := by
    calc
      0 = r.val (Fin.succ (pairingPartnerIndex r)) := hzero.symm
      _ = Fin.succ ((pairingPartnerIndex r).succAbove i) := by
        rw [← hinv, hpartner]
  exact Fin.succ_ne_zero _ hxzero.symm

lemma mate_rest_pred_ne_partner {n : ℕ} (r : FiniteConfigurationPairing (n + 1))
    (i : Fin (2 * n)) :
    (r.val (Fin.succ ((pairingPartnerIndex r).succAbove i))).pred
        (mate_rest_ne_zero r i) ≠ pairingPartnerIndex r := by
  intro hpred
  apply mate_rest_ne_partner r i
  have hsucc := Fin.succ_pred
    (r.val (Fin.succ ((pairingPartnerIndex r).succAbove i))) (mate_rest_ne_zero r i)
  have hy_eq :
      r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) =
        Fin.succ (pairingPartnerIndex r) := by
    calc
      r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) =
          Fin.succ ((r.val (Fin.succ ((pairingPartnerIndex r).succAbove i))).pred
            (mate_rest_ne_zero r i)) := hsucc.symm
      _ = Fin.succ (pairingPartnerIndex r) := by rw [hpred]
  exact hy_eq

/-- The mate map that a pairing induces on the `2 * n` half-edges other than `0` and its mate,
reindexed to `Fin (2 * n)`. -/
noncomputable def tailMate {n : ℕ} (r : FiniteConfigurationPairing (n + 1))
    (i : Fin (2 * n)) : Fin (2 * n) :=
  removeIndex (pairingPartnerIndex r)
    ((r.val (Fin.succ ((pairingPartnerIndex r).succAbove i))).pred
      (mate_rest_ne_zero r i))
    (mate_rest_pred_ne_partner r i)

lemma tailMate_embed {n : ℕ} (r : FiniteConfigurationPairing (n + 1))
    (i : Fin (2 * n)) :
    Fin.succ ((pairingPartnerIndex r).succAbove (tailMate r i)) =
      r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) := by
  unfold tailMate
  rw [succAbove_removeIndex]
  exact Fin.succ_pred _ _

lemma restEmbed_injective {n : ℕ} (p : Fin (2 * n + 1)) :
    Function.Injective (fun i : Fin (2 * n) => Fin.succ (p.succAbove i)) := by
  intro i j h
  apply p.succAbove_right_injective
  exact Fin.succ_inj.mp h

lemma tailMate_involutive {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    Function.Involutive (tailMate r) := by
  intro i
  have hfirst := tailMate_embed r i
  have hsecond := tailMate_embed r (tailMate r i)
  apply restEmbed_injective (pairingPartnerIndex r)
  calc
    Fin.succ ((pairingPartnerIndex r).succAbove (tailMate r (tailMate r i))) =
        r.val (Fin.succ ((pairingPartnerIndex r).succAbove (tailMate r i))) := hsecond
    _ = r.val (r.val (Fin.succ ((pairingPartnerIndex r).succAbove i))) := by
      rw [hfirst]
    _ = Fin.succ ((pairingPartnerIndex r).succAbove i) := r.property.1 _

lemma tailMate_fixedFree {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    ∀ i, tailMate r i ≠ i := by
  intro i hi
  have hembed := tailMate_embed r i
  have hmate :
      r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) =
        Fin.succ ((pairingPartnerIndex r).succAbove i) := by
    calc
      r.val (Fin.succ ((pairingPartnerIndex r).succAbove i)) =
          Fin.succ ((pairingPartnerIndex r).succAbove (tailMate r i)) := hembed.symm
      _ = Fin.succ ((pairingPartnerIndex r).succAbove i) := by rw [hi]
  exact r.property.2 _ hmate

/-- The pairing of `2 * n` half-edges left after removing half-edge `0` and its mate. -/
def tailPairing {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    FiniteConfigurationPairing n :=
  ⟨tailMate r, tailMate_involutive r, tailMate_fixedFree r⟩

/-- The pairing of `2 * (n + 1)` half-edges that matches `0` with `p.succ` and matches the other
half-edges according to `q`. -/
def insertPairing {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) : FiniteConfigurationPairing (n + 1) :=
  ⟨extendPairingMate p q.val, extendPairingMate_involutive p q.val q.property.1,
    extendPairingMate_fixedFree p q.val q.property.2⟩

/-- A pairing split into the partner of half-edge `0` and the pairing of the rest. -/
def decomposePairing {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    Fin (2 * n + 1) × FiniteConfigurationPairing n :=
  (pairingPartnerIndex r, tailPairing r)

lemma insertPairing_zero {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) :
    (insertPairing p q).val 0 = Fin.succ p := by
  change extendPairingMate p q.val 0 = Fin.succ p
  exact extendPairingMate_zero p q.val

lemma insertPairing_partner {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) :
    (insertPairing p q).val (Fin.succ p) = 0 := by
  change extendPairingMate p q.val (Fin.succ p) = 0
  exact extendPairingMate_partner p q.val

lemma insertPairing_rest {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) (i : Fin (2 * n)) :
    (insertPairing p q).val (Fin.succ (p.succAbove i)) =
      Fin.succ (p.succAbove (q.val i)) := by
  change extendPairingMate p q.val (Fin.succ (p.succAbove i)) = _
  exact extendPairingMate_rest p q.val i

lemma pairingPartnerIndex_insertPairing {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) :
    pairingPartnerIndex (insertPairing p q) = p := by
  unfold pairingPartnerIndex
  have hzero := insertPairing_zero p q
  simpa only [hzero] using (Fin.pred_succ p)

lemma tailMate_insertPairing {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) (i : Fin (2 * n)) :
    tailMate (insertPairing p q) i = q.val i := by
  unfold tailMate
  simp only [pairingPartnerIndex_insertPairing, insertPairing_rest]
  exact removeIndex_succAbove p (q.val i)

lemma tailPairing_insertPairing {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) :
    tailPairing (insertPairing p q) = q := by
  apply Subtype.ext
  funext i
  exact tailMate_insertPairing p q i

lemma extendPairingMate_decompose {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    extendPairingMate (pairingPartnerIndex r) (tailMate r) = r.val := by
  funext x
  by_cases hx0 : x = 0
  · subst x
    rw [extendPairingMate_zero, pairingPartnerIndex_succ]
  · have houter : finSuccEquiv' (0 : Fin (2 * (n + 1))) x ≠ none := by
      intro hnone
      apply hx0
      exact (finSuccEquiv'_eq_none.mp hnone).symm
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp houter
    have hxy : x = Fin.succ y := by
      have h := congrArg (finSuccEquiv' (0 : Fin (2 * (n + 1)))).symm hy
      simpa using h
    by_cases hyp : y = pairingPartnerIndex r
    · subst y
      rw [hxy, extendPairingMate_partner]
      have hzero : r.val (Fin.succ (pairingPartnerIndex r)) = 0 := by
        calc
          r.val (Fin.succ (pairingPartnerIndex r)) = r.val (r.val 0) := by
            rw [pairingPartnerIndex_succ]
          _ = 0 := r.property.1 0
      exact hzero.symm
    · have hinner : finSuccEquiv' (pairingPartnerIndex r) y ≠ none := by
        intro hnone
        apply hyp
        exact (finSuccEquiv'_eq_none.mp hnone).symm
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hinner
      have hyi : y = (pairingPartnerIndex r).succAbove i := by
        have h := congrArg (finSuccEquiv' (pairingPartnerIndex r)).symm hi
        simpa using h
      rw [hxy, hyi, extendPairingMate_rest]
      exact tailMate_embed r i

lemma insertPairing_decompose {n : ℕ} (r : FiniteConfigurationPairing (n + 1)) :
    insertPairing (pairingPartnerIndex r) (tailPairing r) = r := by
  apply Subtype.ext
  exact extendPairingMate_decompose r

lemma decomposePairing_insertPairing {n : ℕ} (p : Fin (2 * n + 1))
    (q : FiniteConfigurationPairing n) :
    decomposePairing (insertPairing p q) = (p, q) := by
  apply Prod.ext
  · exact pairingPartnerIndex_insertPairing p q
  · exact tailPairing_insertPairing p q

/-- Pairings of `2 * (n + 1)` half-edges correspond to a choice of partner for `0` together with a
pairing of the remaining `2 * n` half-edges. -/
def pairingDecompositionEquiv (n : ℕ) :
    FiniteConfigurationPairing (n + 1) ≃
      Fin (2 * n + 1) × FiniteConfigurationPairing n where
  toFun := decomposePairing
  invFun x := insertPairing x.1 x.2
  left_inv r := insertPairing_decompose r
  right_inv x := decomposePairing_insertPairing x.1 x.2

/-- The number of pairings satisfies `P(n + 1) = (2n + 1) P(n)`. -/
theorem finiteConfigurationPairing_card_succ (n : ℕ) :
    Fintype.card (FiniteConfigurationPairing (n + 1)) =
      (2 * n + 1) * Fintype.card (FiniteConfigurationPairing n) := by
  rw [Fintype.card_congr (pairingDecompositionEquiv n), Fintype.card_prod,
    Fintype.card_fin]

/-- There are `(2n - 1)!!` perfect matchings of `2 * n` half-edges. -/
theorem finiteConfigurationPairing_card_eq_doubleFactorial (n : ℕ) :
    Fintype.card (FiniteConfigurationPairing n) = (2 * n - 1).doubleFactorial := by
  induction n with
  | zero =>
      let e : FiniteConfigurationPairing 0 ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ =>
            ⟨fun x => Fin.elim0 x, by
              constructor <;> intro x <;> exact Fin.elim0 x⟩
          left_inv := by
            intro r
            apply Subtype.ext
            funext x
            exact Fin.elim0 x
          right_inv := by
            intro x
            apply Fin.ext
            omega }
      rw [Fintype.card_congr e]
      norm_num [Nat.doubleFactorial]
  | succ n ih =>
      rw [finiteConfigurationPairing_card_succ, ih]
      rw [show 2 * (n + 1) - 1 = (2 * n) + 1 by omega]
      rw [Nat.doubleFactorial_add_one]

theorem finiteConfigurationPairing_card_eq_code_card (n : ℕ) :
    Fintype.card (FiniteConfigurationPairing n) =
      Fintype.card (ConfigurationPairingCode n) := by
  rw [finiteConfigurationPairing_card_eq_doubleFactorial,
    ConfigurationPairingCode.card_eq_doubleFactorial]

/-- There are `(2n)! / (n! 2^n)` perfect matchings of `2 * n` half-edges. -/
theorem finiteConfigurationPairing_card_cast_eq_internalPairingFactor (n : ℕ) :
    (Fintype.card (FiniteConfigurationPairing n) : ℚ) =
      (Nat.factorial (2 * n) : ℚ) /
        ((Nat.factorial n : ℚ) * (2 : ℚ) ^ n) := by
  rw [finiteConfigurationPairing_card_eq_code_card]
  exact ConfigurationPairingCode.card_cast_eq_internalPairingFactor n

end
end
end Games.FeigeKilian
