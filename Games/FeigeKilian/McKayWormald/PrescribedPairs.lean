import Games.FeigeKilian.Configuration.PairingOn

/-!
# McKay--Wormald: prescribed pairs in the configuration model

Section 3, Lemma 3.1 of McKay--Wormald counts pairings containing a prescribed collection of
disjoint pairs.  The finite statement below is the exact completion bijection behind that lemma:
after fixing a partial matching, a pairing is determined by a pairing on the complementary points.
The probability and asymptotic switching arguments build on this identity; no estimate is used in
the completion count itself.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- A partial pairing of `α`: a perfect matching (a fixed-point-free involution `mate`) on a
subset `support` of `α`. -/
structure PartialPairing (α : Type*) [Fintype α] where
  support : Finset α
  mate : support → support
  involutive : Function.Involutive mate
  fixedFree : ∀ x, mate x ≠ x

namespace PartialPairing

/-- The points of `α` not covered by the partial pairing `q`. -/
def complement {α : Type*} [Fintype α] (q : PartialPairing α) :=
  {x : α // x ∉ q.support}

/-- The partial pairing `q` viewed as a perfect pairing of its own support. -/
def supportPairing {α : Type*} [Fintype α] (q : PartialPairing α) :
    FinitePairingOn q.support :=
  ⟨q.mate, q.involutive, q.fixedFree⟩

end PartialPairing

/-- The pairing `p` of `α` extends `q`: every point of `q`'s support has the same mate in `p`
as in `q`. -/
def pairingExtends {α : Type*} [Fintype α] (q : PartialPairing α)
    (p : FinitePairingOn α) : Prop :=
  ∀ x : q.support, p.val x.1 = (q.mate x).1

/-- The pairings of `α` that extend the partial pairing `q`. -/
def pairingExtensions {α : Type*} [Fintype α] (q : PartialPairing α) :=
  {p : FinitePairingOn α // pairingExtends q p}

noncomputable instance pairingExtensionsFintype {α : Type*} [Fintype α]
    (q : PartialPairing α) : Fintype (pairingExtensions q) := by
  unfold pairingExtensions
  infer_instance

noncomputable instance partialPairingComplementFintype {α : Type*} [Fintype α]
    (q : PartialPairing α) : Fintype (PartialPairing.complement q) := by
  unfold PartialPairing.complement
  infer_instance

lemma pairingExtension_val_not_mem_support {α : Type*} [Fintype α]
    (q : PartialPairing α) (p : pairingExtensions q)
    (x : PartialPairing.complement q) : p.1.val x.1 ∉ q.support := by
  intro hmem
  let y : q.support := ⟨p.1.val x.1, hmem⟩
  have hxy : x.1 = (q.mate y).1 := by
    calc
      x.1 = p.1.val (p.1.val x.1) := (p.1.property.1 x.1).symm
      _ = p.1.val y.1 := rfl
      _ = (q.mate y).1 := p.2 y
  exact x.2 (by rw [hxy]; exact (q.mate y).2)

/-- The restriction of a pairing extending `q` to the complement of `q`'s support. -/
def restrictPairingExtension {α : Type*} [Fintype α]
    (q : PartialPairing α) (p : pairingExtensions q) :
    FinitePairingOn (PartialPairing.complement q) :=
  ⟨fun x =>
      ⟨p.1.val x.1, pairingExtension_val_not_mem_support q p x⟩,
    by
      intro x
      apply Subtype.ext
      exact p.1.property.1 x.1,
    by
      intro x h
      apply p.1.property.2 x.1
      exact congrArg Subtype.val h⟩

/-- The mate function of the pairing that agrees with `q` on its support and with `r` on the
complement. -/
def combinePairingsVal {α : Type*} [Fintype α] (q : PartialPairing α)
    (r : FinitePairingOn (PartialPairing.complement q)) : α → α :=
  fun x =>
    if hx : x ∈ q.support then
      (q.mate ⟨x, hx⟩).1
    else
      (r.val ⟨x, hx⟩).1

lemma combinePairingsVal_involutive {α : Type*} [Fintype α]
    (q : PartialPairing α) (r : FinitePairingOn (PartialPairing.complement q)) :
    Function.Involutive (combinePairingsVal q r) := by
  intro x
  by_cases hx : x ∈ q.support
  · have hmx : (q.mate ⟨x, hx⟩).1 ∈ q.support :=
      (q.mate ⟨x, hx⟩).2
    have hfirst : combinePairingsVal q r x = (q.mate ⟨x, hx⟩).1 := by
      simp [combinePairingsVal, hx]
    have hsecond :
        combinePairingsVal q r (q.mate ⟨x, hx⟩).1 =
          (q.mate (q.mate ⟨x, hx⟩)).1 := by
      simp [combinePairingsVal, hmx]
    rw [hfirst, hsecond]
    exact congrArg Subtype.val (q.involutive ⟨x, hx⟩)
  · have hmx : (r.val ⟨x, hx⟩).1 ∉ q.support :=
      (r.val ⟨x, hx⟩).2
    have hfirst : combinePairingsVal q r x = (r.val ⟨x, hx⟩).1 := by
      simp [combinePairingsVal, hx]
    have hsecond :
        combinePairingsVal q r (r.val ⟨x, hx⟩).1 =
          (r.val (r.val ⟨x, hx⟩)).1 := by
      have harg :
          (⟨(r.val ⟨x, hx⟩).1, hmx⟩ : PartialPairing.complement q) =
            r.val ⟨x, hx⟩ := by
        apply Subtype.ext
        rfl
      simp only [combinePairingsVal, dite_eq_right hmx]
      exact congrArg Subtype.val (congrArg r.val harg)
    rw [hfirst, hsecond]
    exact congrArg Subtype.val (r.property.1 ⟨x, hx⟩)

lemma combinePairingsVal_fixedFree {α : Type*} [Fintype α]
    (q : PartialPairing α) (r : FinitePairingOn (PartialPairing.complement q)) :
    ∀ x, combinePairingsVal q r x ≠ x := by
  intro x h
  by_cases hx : x ∈ q.support
  · have hval : (q.mate ⟨x, hx⟩).1 = x := by
      have hfirst : combinePairingsVal q r x = (q.mate ⟨x, hx⟩).1 := by
        simp [combinePairingsVal, hx]
      rw [hfirst] at h
      exact h
    apply q.fixedFree ⟨x, hx⟩
    apply Subtype.ext
    exact hval
  · have hval : (r.val ⟨x, hx⟩).1 = x := by
      have hfirst : combinePairingsVal q r x = (r.val ⟨x, hx⟩).1 := by
        simp [combinePairingsVal, hx]
      rw [hfirst] at h
      exact h
    apply r.property.2 ⟨x, hx⟩
    apply Subtype.ext
    exact hval

/-- The pairing of `α` obtained by combining the partial pairing `q` with a pairing `r` of its
complement. -/
def combinePairings {α : Type*} [Fintype α] (q : PartialPairing α)
    (r : FinitePairingOn (PartialPairing.complement q)) : FinitePairingOn α :=
  ⟨combinePairingsVal q r, combinePairingsVal_involutive q r,
    combinePairingsVal_fixedFree q r⟩

lemma combinePairings_extends {α : Type*} [Fintype α]
    (q : PartialPairing α) (r : FinitePairingOn (PartialPairing.complement q)) :
    pairingExtends q (combinePairings q r) := by
  intro x
  change combinePairingsVal q r x.1 = (q.mate x).1
  simp [combinePairingsVal, x.2]

lemma restrictPairingExtension_combine {α : Type*} [Fintype α]
    (q : PartialPairing α) (r : FinitePairingOn (PartialPairing.complement q)) :
    restrictPairingExtension q
        ⟨combinePairings q r, combinePairings_extends q r⟩ = r := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change combinePairingsVal q r x.1 = (r.val x).1
  have hfirst : combinePairingsVal q r x.1 =
      (r.val ⟨x.1, x.2⟩).1 := by
    simp [combinePairingsVal, x.2]
  rw [hfirst]
  congr 1

lemma combinePairings_restrictPairingExtension {α : Type*} [Fintype α]
    (q : PartialPairing α) (p : pairingExtensions q) :
    (⟨combinePairings q (restrictPairingExtension q p),
      combinePairings_extends q (restrictPairingExtension q p)⟩ : pairingExtensions q) = p := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change combinePairingsVal q (restrictPairingExtension q p) x = p.1.val x
  by_cases hx : x ∈ q.support
  · have h := p.2 ⟨x, hx⟩
    simpa [combinePairingsVal, hx] using h.symm
  · have hres :
        ((restrictPairingExtension q p).val ⟨x, hx⟩).1 = p.1.val x := by
      rfl
    simp [combinePairingsVal, hx, hres]

/-- Completion bijection: pairings extending `q` correspond to pairings of the complement of
`q`'s support. -/
def pairingExtensionsEquiv {α : Type*} [Fintype α] (q : PartialPairing α) :
    pairingExtensions q ≃ FinitePairingOn (PartialPairing.complement q) where
  toFun := restrictPairingExtension q
  invFun r := ⟨combinePairings q r, combinePairings_extends q r⟩
  left_inv p := combinePairings_restrictPairingExtension q p
  right_inv r := restrictPairingExtension_combine q r

theorem pairingExtensions_card_eq_complement_card {α : Type*} [Fintype α]
    (q : PartialPairing α) :
    Fintype.card (pairingExtensions q) =
      Fintype.card (FinitePairingOn (PartialPairing.complement q)) := by
  exact Fintype.card_congr (pairingExtensionsEquiv q)

/-- If `|α| = 2M` and `q` has `t` pairs, exactly `(2(M-t)-1)!!` pairings of `α` extend `q`. -/
theorem pairingExtensions_card_eq_doubleFactorial
    {α : Type*} [Fintype α] (q : PartialPairing α) (M t : ℕ)
    (hα : Fintype.card α = 2 * M)
    (hsupport : q.support.card = 2 * t) :
    Fintype.card (pairingExtensions q) = (2 * (M - t) - 1).doubleFactorial := by
  have hcomp :
      Fintype.card (PartialPairing.complement q) =
        Fintype.card α - q.support.card := by
    change Fintype.card {x : α // x ∉ q.support} =
      Fintype.card α - q.support.card
    rw [Fintype.card_subtype_compl]
    simp
  have ht : t ≤ M := by
    have hle : q.support.card ≤ Fintype.card α := by
      simpa using q.support.card_le_univ
    omega
  have hcomp' :
      Fintype.card (PartialPairing.complement q) = 2 * (M - t) := by
    rw [hcomp, hα, hsupport]
    omega
  let e : Fin (2 * (M - t)) ≃ PartialPairing.complement q := by
    apply Fintype.equivOfCardEq
    simpa using hcomp'.symm
  rw [pairingExtensions_card_eq_complement_card q]
  rw [finitePairingOn_card_eq_doubleFactorial (M - t) e]

/-- The probability that a uniform random pairing of `Fin (2 * M)` extends `q`. -/
def pairingExtensionProbability (M : ℕ)
    (q : PartialPairing (Fin (2 * M))) : ℝ :=
  (Fintype.card (pairingExtensions q) : ℝ) /
    (Fintype.card (FinitePairingOn (Fin (2 * M))) : ℝ)

/-- McKay--Wormald Lemma 3.1 in probability form: a uniform random pairing of `2M` points
contains a prescribed partial pairing with `t` pairs with probability `(2(M-t)-1)!! / (2M-1)!!`. -/
theorem pairingExtensionProbability_eq_doubleFactorial_ratio
    {M t : ℕ} (q : PartialPairing (Fin (2 * M)))
    (hsupport : q.support.card = 2 * t) :
    pairingExtensionProbability M q =
      (Nat.doubleFactorial (2 * (M - t) - 1) : ℝ) /
        (Nat.doubleFactorial (2 * M - 1) : ℝ) := by
  unfold pairingExtensionProbability
  rw [pairingExtensions_card_eq_doubleFactorial q M t (by simp) hsupport]
  rw [finitePairingOn_card_eq_doubleFactorial M (Equiv.refl _)]

/-- The elementary bound `(2(M-t)-1)!! / (2M-1)!! ≤ (1 / (2(M-t)))^t` on the prescribed-pair
probability, used in the switching argument. -/
theorem oddDoubleFactorial_ratio_le_pow_inv
    {M t : ℕ} (ht : t ≤ M) (hpos : 0 < M - t) :
    ((Nat.doubleFactorial (2 * (M - t) - 1) : ℝ) /
        (Nat.doubleFactorial (2 * M - 1) : ℝ)) ≤
      (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
  induction t generalizing M with
  | zero =>
      have hden : 0 < ((Nat.doubleFactorial (2 * M - 1) : ℕ) : ℝ) := by
        positivity
      apply (div_le_iff₀ hden).2
      simp
  | succ t ih =>
      have htM : t ≤ M - 1 := by omega
      have hposM : 0 < (M - 1) - t := by omega
      have hind := ih (M := M - 1) htM hposM
      have hres : M - (t + 1) = (M - 1) - t := by omega
      have hnum :
          Nat.doubleFactorial (2 * (M - (t + 1)) - 1) =
            Nat.doubleFactorial (2 * ((M - 1) - t) - 1) := by
        rw [hres]
      have hden :
          Nat.doubleFactorial (2 * M - 1) =
            (2 * M - 1) * Nat.doubleFactorial (2 * (M - 1) - 1) := by
        rw [show 2 * M - 1 = (2 * (M - 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two]
      have hden_nat : 0 < 2 * M - 1 := by omega
      have hden_pos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := by
        exact_mod_cast hden_nat
      have hbase_nat : 2 * (M - (t + 1)) ≤ 2 * M - 1 := by omega
      have hbase : ((2 * (M - (t + 1)) : ℕ) : ℝ) ≤
          ((2 * M - 1 : ℕ) : ℝ) := by
        exact_mod_cast hbase_nat
      have hbase_nat_pos : 0 < 2 * (M - (t + 1)) := by omega
      have hbase_pos : (0 : ℝ) < ((2 * (M - (t + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hbase_nat_pos
      have hind' :
          ((Nat.doubleFactorial (2 * (M - (t + 1)) - 1) : ℝ) /
              (Nat.doubleFactorial (2 * (M - 1) - 1) : ℝ)) ≤
            (1 / ((2 * (M - (t + 1)) : ℕ) : ℝ)) ^ t := by
        simpa [hres] using hind
      rw [hnum]
      have hden_cast :
          ((Nat.doubleFactorial (2 * M - 1) : ℕ) : ℝ) =
            ((2 * M - 1 : ℕ) : ℝ) *
              ((Nat.doubleFactorial (2 * (M - 1) - 1) : ℕ) : ℝ) := by
        rw [hden]
        norm_num
      rw [hden_cast]
      calc
        (Nat.doubleFactorial (2 * ((M - 1) - t) - 1) : ℝ) /
              (((2 * M - 1 : ℕ) : ℝ) *
                (Nat.doubleFactorial (2 * (M - 1) - 1) : ℝ)) =
            ((Nat.doubleFactorial (2 * (M - (t + 1)) - 1) : ℝ) /
              (Nat.doubleFactorial (2 * (M - 1) - 1) : ℝ)) /
                ((2 * M - 1 : ℕ) : ℝ) := by
          rw [hres]
          field_simp
        _ ≤
            ((1 / ((2 * (M - (t + 1)) : ℕ) : ℝ)) ^ t) /
                ((2 * M - 1 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right hind' (le_of_lt hden_pos)
        _ ≤
            ((1 / ((2 * (M - (t + 1)) : ℕ) : ℝ)) ^ t) /
                ((2 * (M - (t + 1)) : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_left (by positivity) hbase_pos hbase
        _ = (1 / ((2 * (M - (t + 1)) : ℕ) : ℝ)) ^ (t + 1) := by
          rw [pow_succ]
          field_simp

/-- A uniform random pairing of `2M` points extends a given `t`-pair partial pairing with
probability at most `(1 / (2(M-t)))^t`. -/
theorem pairingExtensionProbability_le_pow_inv
    {M t : ℕ} (q : PartialPairing (Fin (2 * M)))
    (hsupport : q.support.card = 2 * t) (hpos : 0 < M - t) :
    pairingExtensionProbability M q ≤
      (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
  have ht : t ≤ M := by
    have hle : q.support.card ≤ Fintype.card (Fin (2 * M)) := by
      simpa using q.support.card_le_univ
    rw [hsupport] at hle
    simpa using hle
  rw [pairingExtensionProbability_eq_doubleFactorial_ratio q hsupport]
  exact oddDoubleFactorial_ratio_le_pow_inv ht hpos

/-- The probability that a uniform random pairing of `α` extends `q`. -/
def pairingExtensionProbabilityOn {α : Type*} [Fintype α]
    (q : PartialPairing α) : ℝ :=
  (Fintype.card (pairingExtensions q) : ℝ) /
    (Fintype.card (FinitePairingOn α) : ℝ)

theorem pairingExtensionProbabilityOn_le_pow_inv
    {α : Type*} [Fintype α] (q : PartialPairing α)
    {M t : ℕ} (hα : Fintype.card α = 2 * M)
    (hsupport : q.support.card = 2 * t) (hpos : 0 < M - t) :
    pairingExtensionProbabilityOn q ≤
      (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
  have hle : q.support.card ≤ Fintype.card α := by
    simpa using q.support.card_le_univ
  rw [hsupport, hα] at hle
  have ht : t ≤ M := by omega
  let e : Fin (2 * M) ≃ α := by
    apply Fintype.equivOfCardEq
    simpa using hα.symm
  unfold pairingExtensionProbabilityOn
  rw [pairingExtensions_card_eq_doubleFactorial q M t hα hsupport]
  rw [finitePairingOn_card_eq_doubleFactorial M e]
  exact oddDoubleFactorial_ratio_le_pow_inv ht hpos

/-- The pairings of `α` that extend at least one partial pairing in `Q`: the finite union of
prescribed-pair events used in the truncation step of Lemma 3.2. -/
def pairingExtensionUnion {α : Type*} [Fintype α]
    (Q : Finset (PartialPairing α)) :=
  {p : FinitePairingOn α // ∃ q : Q, pairingExtends q.1 p}

noncomputable instance pairingExtensionUnionFintype
    {α : Type*} [Fintype α] (Q : Finset (PartialPairing α)) :
    Fintype (pairingExtensionUnion Q) := by
  unfold pairingExtensionUnion
  infer_instance

theorem pairingExtensionUnion_card_le_sum
    {α : Type*} [Fintype α] (Q : Finset (PartialPairing α)) :
    Fintype.card (pairingExtensionUnion Q) ≤
      ∑ q ∈ Q, Fintype.card (pairingExtensions q) := by
  classical
  let f : pairingExtensionUnion Q → Sigma (fun q : Q => pairingExtensions q.1) :=
    fun p =>
      let q : Q := Classical.choose p.2
      ⟨q, ⟨p.1, Classical.choose_spec p.2⟩⟩
  have hf : Function.Injective f := by
    intro p₁ p₂ h
    apply Subtype.ext
    have hval : (f p₁).2.1 = (f p₂).2.1 := by
      exact congrArg (fun z : Sigma (fun q : Q => pairingExtensions q.1) =>
        z.2.1) h
    exact hval
  have hcard :
      Fintype.card (pairingExtensionUnion Q) ≤
        Fintype.card (Sigma (fun q : Q => pairingExtensions q.1)) :=
    Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hcard
  calc
    Fintype.card (pairingExtensionUnion Q) ≤
        ∑ q : Q, Fintype.card (pairingExtensions q.1) := hcard
    _ = ∑ q ∈ Q, Fintype.card (pairingExtensions q) :=
      Finset.sum_coe_sort Q (fun q => Fintype.card (pairingExtensions q))

/-- The probability that a uniform random pairing of `α` extends some partial pairing in `Q`. -/
def pairingExtensionUnionProbability {α : Type*} [Fintype α]
    (Q : Finset (PartialPairing α)) : ℝ :=
  (Fintype.card (pairingExtensionUnion Q) : ℝ) /
    (Fintype.card (FinitePairingOn α) : ℝ)

theorem pairingExtensionUnionProbability_le_sum
    {α : Type*} [Fintype α] (Q : Finset (PartialPairing α))
    (hden : 0 < Fintype.card (FinitePairingOn α)) :
    pairingExtensionUnionProbability Q ≤
      ∑ q ∈ Q,
        (Fintype.card (pairingExtensions q) : ℝ) /
          (Fintype.card (FinitePairingOn α) : ℝ) := by
  have hcard := pairingExtensionUnion_card_le_sum Q
  have hcardR :
      (Fintype.card (pairingExtensionUnion Q) : ℝ) ≤
        ∑ q ∈ Q, (Fintype.card (pairingExtensions q) : ℝ) := by
    exact_mod_cast hcard
  have hdenR : (0 : ℝ) < Fintype.card (FinitePairingOn α) := by
    exact_mod_cast hden
  unfold pairingExtensionUnionProbability
  calc
    (Fintype.card (pairingExtensionUnion Q) : ℝ) /
          (Fintype.card (FinitePairingOn α) : ℝ) ≤
        (∑ q ∈ Q, (Fintype.card (pairingExtensions q) : ℝ)) /
          (Fintype.card (FinitePairingOn α) : ℝ) :=
      div_le_div_of_nonneg_right hcardR (le_of_lt hdenR)
    _ = ∑ q ∈ Q,
        (Fintype.card (pairingExtensions q) : ℝ) /
          (Fintype.card (FinitePairingOn α) : ℝ) := by
      rw [Finset.sum_div]

theorem pairingExtensionUnionProbability_le_sum_pow_inv
    {M t : ℕ} (Q : Finset (PartialPairing (Fin (2 * M))))
    (hsupport : ∀ q ∈ Q, q.support.card = 2 * t)
    (hpos : 0 < M - t) :
    pairingExtensionUnionProbability Q ≤
      ∑ _ ∈ Q, (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
  have hden : 0 < Fintype.card (FinitePairingOn (Fin (2 * M))) := by
    rw [finitePairingOn_card_eq_doubleFactorial M (Equiv.refl _)]
    positivity
  calc
    pairingExtensionUnionProbability Q ≤
        ∑ q ∈ Q,
          (Fintype.card (pairingExtensions q) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin (2 * M))) : ℝ) :=
      pairingExtensionUnionProbability_le_sum Q hden
    _ ≤ ∑ _ ∈ Q, (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
      apply Finset.sum_le_sum
      intro q hq
      have hqbound := pairingExtensionProbability_le_pow_inv
        q (hsupport q hq) hpos
      simpa [pairingExtensionProbability] using hqbound

theorem pairingExtensionUnionProbability_le_card_mul_pow_inv
    {M t : ℕ} (Q : Finset (PartialPairing (Fin (2 * M))))
    (hsupport : ∀ q ∈ Q, q.support.card = 2 * t)
    (hpos : 0 < M - t) :
    pairingExtensionUnionProbability Q ≤
      (Q.card : ℝ) * (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
  have hsum := pairingExtensionUnionProbability_le_sum_pow_inv Q hsupport hpos
  calc
    pairingExtensionUnionProbability Q ≤
        ∑ _ ∈ Q, (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := hsum
    _ = (Q.card : ℝ) * (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
      simp

/-- Union bound: if `|α| = 2M` and every partial pairing in `Q` has `t` pairs, a uniform random
pairing of `α` extends some member of `Q` with probability at most `|Q| (1 / (2(M-t)))^t`. -/
theorem pairingExtensionUnionProbability_le_card_mul_pow_inv_of_card_eq
    {α : Type*} [Fintype α] (Q : Finset (PartialPairing α))
    {M t : ℕ} (hα : Fintype.card α = 2 * M)
    (hsupport : ∀ q ∈ Q, q.support.card = 2 * t)
    (hpos : 0 < M - t) :
    pairingExtensionUnionProbability Q ≤
      (Q.card : ℝ) * (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
  have hden : 0 < Fintype.card (FinitePairingOn α) := by
    let e : Fin (2 * M) ≃ α := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hsum := pairingExtensionUnionProbability_le_sum Q hden
  calc
    pairingExtensionUnionProbability Q ≤
        ∑ q ∈ Q,
          (Fintype.card (pairingExtensions q) : ℝ) /
            (Fintype.card (FinitePairingOn α) : ℝ) := hsum
    _ ≤ ∑ _ ∈ Q, (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
      apply Finset.sum_le_sum
      intro q hq
      have hqbound := pairingExtensionProbabilityOn_le_pow_inv
        q hα (hsupport q hq) hpos
      simpa [pairingExtensionProbabilityOn] using hqbound
    _ = (Q.card : ℝ) * (1 / ((2 * (M - t) : ℕ) : ℝ)) ^ t := by
      simp

end
end
end Games.FeigeKilian
