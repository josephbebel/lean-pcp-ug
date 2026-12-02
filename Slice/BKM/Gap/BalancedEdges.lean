import Slice.BKM.Gap.SpectralGap

/-!
# Two-coordinate contraction for balanced three-colour populations

The discrete joint-weight calculation gives a norm bound for the exactly
balanced population and a concrete near-balanced example.
-/

namespace Slice.BKM.Gap
open scoped BigOperators

def validationBalancedPopQ (q : ℕ) : PopMap := fun a b => if a = b then 0 else q

lemma validationBalancedSigma_card (q : ℕ) (a : Fin 3) :
    Fintype.card (Σ b : Fin 3, Fin (validationBalancedPopQ q a b)) = 2 * q := by
  have h0 : Fintype.card (Σ b : Fin 3,
      Fin (validationBalancedPopQ q (0 : Fin 3) b)) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [validationBalancedPopQ]
    omega
  have h1 : Fintype.card (Σ b : Fin 3,
      Fin (validationBalancedPopQ q (1 : Fin 3) b)) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [validationBalancedPopQ]
    omega
  have h2 : Fintype.card (Σ b : Fin 3,
      Fin (validationBalancedPopQ q (2 : Fin 3) b)) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [validationBalancedPopQ]
    omega
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

def validationTokenFiberEquiv (q : ℕ) (a : Fin 3) :
    (Σ b : Fin 3, Fin ((validationBalancedPopQ q) a b)) ≃
      {t : Token (validationBalancedPopQ q) // xColor t = a} :=
  { toFun := fun z => ⟨⟨a, z⟩, rfl⟩
    invFun := fun t =>
      match t with
      | ⟨⟨a', z⟩, ha⟩ =>
        have ha' : a' = a := by exact ha
        ha' ▸ z
    left_inv := by
      intro z
      rfl
    right_inv := by
      rintro ⟨⟨a', ⟨b, i⟩⟩, ha⟩
      have ha' : a' = a := by exact ha
      subst a'
      rfl }

lemma validationTokenFiber_card (q : ℕ) (a : Fin 3) :
    (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
      xColor t = a)).card = 2 * q := by
  have hcard : Fintype.card {t : Token (validationBalancedPopQ q) // xColor t = a} =
      Fintype.card (Σ b : Fin 3, Fin ((validationBalancedPopQ q) a b)) :=
    Fintype.card_congr (validationTokenFiberEquiv q a).symm
  have hfilter : Fintype.card {t : Token (validationBalancedPopQ q) // xColor t = a} =
      (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) => xColor t = a)).card := by
    rw [Fintype.card_subtype]
  rw [← hfilter, hcard]
  exact validationBalancedSigma_card q a

lemma validationToken_offdiag (q : ℕ) (t : Token (validationBalancedPopQ q)) :
    xColor t ≠ yColor t := by
  intro h
  cases t with
  | mk a z =>
    cases z with
    | mk b i =>
      change a = b at h
      simp [h, validationBalancedPopQ] at i
      exact Fin.elim0 i

lemma validation_card_filter_pair_ne {α : Type} [DecidableEq α] (s : Finset α) :
    ((s.product s).filter (fun p => p.1 ≠ p.2)).card =
      s.card * (s.card - 1) := by
  let P : Finset (α × α) := s ×ˢ s
  let D : Finset (α × α) := P.filter (fun p => p.1 = p.2)
  have hdiag : D.card = s.card := by
    dsimp [D, P]
    symm
    apply Finset.card_bij (i := fun a _ => (a, a))
    · intro a ha
      simp [ha]
    · intro a₁ ha₁ a₂ ha₂ h
      exact congrArg Prod.fst h
    · intro b hb
      rcases b with ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hb
      rcases hb with ⟨⟨hx, hy⟩, hxy⟩
      refine ⟨x, hx, ?_⟩
      subst y
      rfl
  have hsub : D ⊆ P := by
    intro p hp
    exact (Finset.mem_filter.1 hp).1
  have hfilter : P.filter (fun p => p.1 ≠ p.2) = P \ D := by
    ext p
    by_cases hp : p ∈ P <;> simp [P, D, hp]
  change (P.filter (fun p => p.1 ≠ p.2)).card = _
  rw [hfilter, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hdiag,
    Finset.card_product]
  rw [Nat.mul_sub_left_distrib]
  simp

def validationTokenCellEquiv (M : PopMap) (a b : Fin 3) :
    Fin (M a b) ≃ {t : Token M // xColor t = a ∧ yColor t = b} :=
  { toFun := fun i => ⟨⟨a, ⟨b, i⟩⟩, rfl, rfl⟩
    invFun := fun t =>
      match t with
      | ⟨⟨a', ⟨b', i⟩⟩, h⟩ =>
        have ha' : a' = a := by exact h.1
        have hb' : b' = b := by exact h.2
        ha' ▸ hb' ▸ i
    left_inv := by
      intro i
      rfl
    right_inv := by
      rintro ⟨⟨a', ⟨b', i⟩⟩, h⟩
      have ha' : a' = a := by exact h.1
      have hb' : b' = b := by exact h.2
      subst a'
      subst b'
      rfl }

lemma validationTokenCell_card (M : PopMap) (a b : Fin 3) :
    (Finset.univ.filter (fun t : Token M =>
      xColor t = a ∧ yColor t = b)).card = M a b := by
  have hcard : Fintype.card {t : Token M // xColor t = a ∧ yColor t = b} =
      Fintype.card (Fin (M a b)) :=
    Fintype.card_congr (validationTokenCellEquiv M a b).symm
  have hfilter : Fintype.card {t : Token M // xColor t = a ∧ yColor t = b} =
      (Finset.univ.filter (fun t : Token M =>
        xColor t = a ∧ yColor t = b)).card := by
    rw [Fintype.card_subtype]
  rw [← hfilter, hcard, Fintype.card_fin]

lemma validationJointCarrier (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    (tokenPairs M).filter
        (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2 ∧
          yColor p.1 = b1 ∧ yColor p.2 = b2) =
      ((Finset.univ.filter (fun t : Token M =>
        xColor t = a1 ∧ yColor t = b1)).product
        (Finset.univ.filter (fun t : Token M =>
          xColor t = a2 ∧ yColor t = b2))).filter
        (fun p => p.1 ≠ p.2) := by
  ext p
  rcases p with ⟨t1, t2⟩
  simp [tokenPairs]
  constructor
  · rintro ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2, hy1, hy2⟩
    exact ⟨⟨⟨hx1, hy1⟩, hx2, hy2⟩, hneq⟩
  · rintro ⟨⟨⟨hx1, hy1⟩, hx2, hy2⟩, hneq⟩
    have hoff1 : xColor t1 ≠ yColor t1 := by
      intro h
      apply h1
      calc
        a1 = xColor t1 := hx1.symm
        _ = yColor t1 := h
        _ = b1 := hy1
    have hoff2 : xColor t2 ≠ yColor t2 := by
      intro h
      apply h2
      calc
        a2 = xColor t2 := hx2.symm
        _ = yColor t2 := h
        _ = b2 := hy2
    exact ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2, hy1, hy2⟩

lemma validationJointWeight_formula (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    jointWeight M a1 a2 b1 b2 =
      if a1 = a2 ∧ b1 = b2 then
        M a1 b1 * (M a1 b1 - 1)
      else M a1 b1 * M a2 b2 := by
  rw [jointWeight, validationJointCarrier M a1 a2 b1 b2 h1 h2]
  by_cases htype : a1 = a2 ∧ b1 = b2
  · rcases htype with ⟨ha, hb⟩
    subst a2
    subst b2
    simp only [eq_self, true_and, ite_true]
    rw [validation_card_filter_pair_ne, validationTokenCell_card]
  · simp only [ite_eq_right htype]
    have hfilter :
        ((Finset.univ.filter (fun t : Token M =>
          xColor t = a1 ∧ yColor t = b1)).product
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a2 ∧ yColor t = b2))).filter (fun p => p.1 ≠ p.2) =
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a1 ∧ yColor t = b1)).product
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a2 ∧ yColor t = b2)) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp
      intro hx1 hy1 hx2 hy2 heq
      apply htype
      constructor
      · calc
          a1 = xColor t1 := hx1.symm
          _ = xColor t2 := congrArg xColor heq
          _ = a2 := hx2
      · calc
          b1 = yColor t1 := hy1.symm
          _ = yColor t2 := congrArg yColor heq
          _ = b2 := hy2
    rw [hfilter]
    calc
      ((Finset.univ.filter (fun t : Token M =>
          xColor t = a1 ∧ yColor t = b1)).product
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a2 ∧ yColor t = b2))).card =
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a1 ∧ yColor t = b1)).card *
            (Finset.univ.filter (fun t : Token M =>
              xColor t = a2 ∧ yColor t = b2)).card := Finset.card_product _ _
      _ = M a1 b1 * M a2 b2 := by
        rw [validationTokenCell_card, validationTokenCell_card]

lemma validationJointWeight_zero_of_first_diag (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h : a1 = b1) : jointWeight M a1 a2 b1 b2 = 0 := by
  unfold jointWeight
  apply Finset.card_eq_zero.mpr
  ext p
  rcases p with ⟨t1, t2⟩
  simp [tokenPairs]
  intro hneq hoff1 hoff2 hx1 hx2 hy1 hy2
  apply hoff1
  calc
    xColor t1 = a1 := hx1
    _ = b1 := h
    _ = yColor t1 := hy1.symm

lemma validationJointWeight_zero_of_second_diag (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h : a2 = b2) : jointWeight M a1 a2 b1 b2 = 0 := by
  unfold jointWeight
  apply Finset.card_eq_zero.mpr
  ext p
  rcases p with ⟨t1, t2⟩
  simp [tokenPairs]
  intro hneq hoff1 hoff2 hx1 hx2 hy1 hy2
  apply hoff2
  calc
    xColor t2 = a2 := hx2
    _ = b2 := h
    _ = yColor t2 := hy2.symm

lemma validationBalanced_jointWeight (q : ℕ) (a1 a2 b1 b2 : Fin 3) :
    jointWeight (validationBalancedPopQ q) a1 a2 b1 b2 =
      if a1 ≠ b1 ∧ a2 ≠ b2 then
        if a1 = a2 ∧ b1 = b2 then q * (q - 1) else q * q
      else 0 := by
  by_cases h1 : a1 = b1
  · rw [validationJointWeight_zero_of_first_diag (validationBalancedPopQ q) a1 a2 b1 b2 h1]
    simp [h1]
  · by_cases h2 : a2 = b2
    · rw [validationJointWeight_zero_of_second_diag (validationBalancedPopQ q) a1 a2 b1 b2 h2]
      simp [h2]
    · rw [validationJointWeight_formula (validationBalancedPopQ q) a1 a2 b1 b2 h1 h2]
      simp [validationBalancedPopQ, h1, h2]

lemma validation_pairWeightX_same (q : ℕ) :
    pairWeightX (validationBalancedPopQ q) (0 : Fin 3) 0 =
      2 * q * (2 * q - 1) := by
  rw [pairWeightX_eq_card_filter_x]
  have hpair :
      (tokenPairs (validationBalancedPopQ q)).filter
          (fun p => xColor p.1 = (0 : Fin 3) ∧ xColor p.2 = (0 : Fin 3)) =
        ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).product
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = (0 : Fin 3)))).filter (fun p => p.1 ≠ p.2) := by
    ext p
    rcases p with ⟨t1, t2⟩
    simp [tokenPairs, validationToken_offdiag q t1, validationToken_offdiag q t2]
    constructor
    · rintro ⟨hneq, hx1, hx2⟩
      exact ⟨⟨hx1, hx2⟩, hneq⟩
    · rintro ⟨⟨hx1, hx2⟩, hneq⟩
      exact ⟨hneq, hx1, hx2⟩
  calc
    ((tokenPairs (validationBalancedPopQ q)).filter
        (fun p => xColor p.1 = (0 : Fin 3) ∧ xColor p.2 = (0 : Fin 3))).card =
        (((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).product
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = (0 : Fin 3)))).filter (fun p => p.1 ≠ p.2)).card :=
      congrArg Finset.card hpair
    _ = (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).card *
        ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).card - 1) := by
      exact validation_card_filter_pair_ne _
    _ = 2 * q * (2 * q - 1) := by
      rw [validationTokenFiber_card]

lemma validation_pairWeightX (q : ℕ) (a1 a2 : Fin 3) :
    pairWeightX (validationBalancedPopQ q) a1 a2 =
      if a1 = a2 then 2 * q * (2 * q - 1) else 4 * q ^ 2 := by
  rw [pairWeightX_eq_card_filter_x]
  by_cases hsame : a1 = a2
  · subst a2
    simp only [eq_self, ite_true]
    have hpair :
        (tokenPairs (validationBalancedPopQ q)).filter
            (fun p => xColor p.1 = a1 ∧ xColor p.2 = a1) =
          ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              xColor t = a1))).filter (fun p => p.1 ≠ p.2) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, validationToken_offdiag q t1, validationToken_offdiag q t2]
      constructor
      · rintro ⟨hneq, hx1, hx2⟩
        exact ⟨⟨hx1, hx2⟩, hneq⟩
      · rintro ⟨⟨hx1, hx2⟩, hneq⟩
        exact ⟨hneq, hx1, hx2⟩
    calc
      ((tokenPairs (validationBalancedPopQ q)).filter
          (fun p => xColor p.1 = a1 ∧ xColor p.2 = a1)).card =
          (((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              xColor t = a1))).filter (fun p => p.1 ≠ p.2)).card :=
        congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).card *
          ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).card - 1) := by
        exact validation_card_filter_pair_ne _
      _ = 2 * q * (2 * q - 1) := by
        rw [validationTokenFiber_card]
  · simp only [ite_eq_right hsame]
    have hpair :
        (tokenPairs (validationBalancedPopQ q)).filter
            (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2) =
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              xColor t = a2)) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs]
      intro hx1 hx2
      refine ⟨?_, validationToken_offdiag q t1, validationToken_offdiag q t2⟩
      intro heq
      apply hsame
      calc
        a1 = xColor t1 := hx1.symm
        _ = xColor t2 := congrArg xColor heq
        _ = a2 := hx2
    calc
      ((tokenPairs (validationBalancedPopQ q)).filter
          (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2)).card =
          ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              xColor t = a2))).card := congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a1)).card *
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = a2)).card := Finset.card_product _ _
      _ = 4 * q ^ 2 := by
        rw [validationTokenFiber_card, validationTokenFiber_card]
        ring

lemma validationBalancedYSigma_card (q : ℕ) (b : Fin 3) :
    Fintype.card (Σ a : Fin 3, Fin ((validationBalancedPopQ q) a b)) = 2 * q := by
  have h0 : Fintype.card (Σ a : Fin 3,
      Fin ((validationBalancedPopQ q) a (0 : Fin 3))) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [validationBalancedPopQ]
    omega
  have h1 : Fintype.card (Σ a : Fin 3,
      Fin ((validationBalancedPopQ q) a (1 : Fin 3))) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [validationBalancedPopQ]
    omega
  have h2 : Fintype.card (Σ a : Fin 3,
      Fin ((validationBalancedPopQ q) a (2 : Fin 3))) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [validationBalancedPopQ]
    omega
  fin_cases b
  · exact h0
  · exact h1
  · exact h2

def validationTokenYFiberEquiv (q : ℕ) (b : Fin 3) :
    (Σ a : Fin 3, Fin ((validationBalancedPopQ q) a b)) ≃
      {t : Token (validationBalancedPopQ q) // yColor t = b} :=
  { toFun := fun z => ⟨⟨z.1, ⟨b, z.2⟩⟩, rfl⟩
    invFun := fun t =>
      match t with
      | ⟨⟨a, ⟨b', i⟩⟩, hb⟩ =>
        have hb' : b' = b := by exact hb
        hb' ▸ ⟨a, i⟩
    left_inv := by
      intro z
      rfl
    right_inv := by
      rintro ⟨⟨a, ⟨b', i⟩⟩, hb⟩
      have hb' : b' = b := by exact hb
      subst b'
      rfl }

lemma validationTokenYFiber_card (q : ℕ) (b : Fin 3) :
    (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
      yColor t = b)).card = 2 * q := by
  have hcard : Fintype.card {t : Token (validationBalancedPopQ q) // yColor t = b} =
      Fintype.card (Σ a : Fin 3, Fin ((validationBalancedPopQ q) a b)) :=
    Fintype.card_congr (validationTokenYFiberEquiv q b).symm
  have hfilter : Fintype.card {t : Token (validationBalancedPopQ q) // yColor t = b} =
      (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
        yColor t = b)).card := by
    rw [Fintype.card_subtype]
  rw [← hfilter, hcard]
  exact validationBalancedYSigma_card q b

lemma validation_pairWeightY (q : ℕ) (b1 b2 : Fin 3) :
    pairWeightY (validationBalancedPopQ q) b1 b2 =
      if b1 = b2 then 2 * q * (2 * q - 1) else 4 * q ^ 2 := by
  rw [pairWeightY_eq_card_filter_y]
  by_cases hsame : b1 = b2
  · subst b2
    simp only [eq_self, ite_true]
    have hpair :
        (tokenPairs (validationBalancedPopQ q)).filter
            (fun p => yColor p.1 = b1 ∧ yColor p.2 = b1) =
          ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              yColor t = b1))).filter (fun p => p.1 ≠ p.2) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, validationToken_offdiag q t1, validationToken_offdiag q t2]
      constructor
      · rintro ⟨hneq, hy1, hy2⟩
        exact ⟨⟨hy1, hy2⟩, hneq⟩
      · rintro ⟨⟨hy1, hy2⟩, hneq⟩
        exact ⟨hneq, hy1, hy2⟩
    calc
      ((tokenPairs (validationBalancedPopQ q)).filter
          (fun p => yColor p.1 = b1 ∧ yColor p.2 = b1)).card =
          (((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              yColor t = b1))).filter (fun p => p.1 ≠ p.2)).card :=
        congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).card *
          ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).card - 1) := by
        exact validation_card_filter_pair_ne _
      _ = 2 * q * (2 * q - 1) := by
        rw [validationTokenYFiber_card]
  · simp only [ite_eq_right hsame]
    have hpair :
        (tokenPairs (validationBalancedPopQ q)).filter
            (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2) =
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              yColor t = b2)) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs]
      intro hy1 hy2
      refine ⟨?_, validationToken_offdiag q t1, validationToken_offdiag q t2⟩
      intro heq
      apply hsame
      calc
        b1 = yColor t1 := hy1.symm
        _ = yColor t2 := congrArg yColor heq
        _ = b2 := hy2
    calc
      ((tokenPairs (validationBalancedPopQ q)).filter
          (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2)).card =
          ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
              yColor t = b2))).card := congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b1)).card *
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            yColor t = b2)).card := Finset.card_product _ _
      _ = 4 * q ^ 2 := by
        rw [validationTokenYFiber_card, validationTokenYFiber_card]
        ring

set_option maxHeartbeats 1000000 in
theorem validation_balanced_two_coord (q : ℕ) (hq : 2 ≤ q)
    (G : Fin 3 × Fin 3 → ℝ)
    (hG : isDegenerateY (validationBalancedPopQ q) G) :
    weightedNormSq (pairWeightX (validationBalancedPopQ q))
        (twoCoordContraction (validationBalancedPopQ q) G) ≤
      (1 / 3 : ℝ) ^ 2 *
        weightedNormSq (pairWeightY (validationBalancedPopQ q)) G := by
  let a : ℝ := G (0, 1)
  let b : ℝ := G (0, 2)
  let c : ℝ := G (1, 0)
  let d : ℝ := G (1, 2)
  let t : ℝ := 2 * (q : ℝ) / (2 * (q : ℝ) - 1)
  let A : ℝ := 7 / 48 * t + 7 / 144 * t ^ 2 + 1 / 8 * t ^ 3 - 1 / 8 * t ^ 4
  let B : ℝ := -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4
  let C : ℝ := -2 / 9 * t - 1 / 16 * t ^ 2 + 1 / 4 * t ^ 3 - 1 / 16 * t ^ 4
  let D : ℝ := -43 / 144 * t - 1 / 8 * t ^ 2 + 1 / 2 * t ^ 3 - 1 / 8 * t ^ 4
  let E : ℝ := -11 / 72 * t - 1 / 36 * t ^ 2 + 3 / 4 * t ^ 3 - 3 / 8 * t ^ 4
  let Fcoef : ℝ := -3 / 8 * t - 5 / 36 * t ^ 2 + 7 / 8 * t ^ 3 - 5 / 16 * t ^ 4
  let hodd : ℝ := 2 / 9 * t + 1 / 9 * t ^ 2 - 1 / 8 * t ^ 3 - 1 / 16 * t ^ 4
  let Q : ℝ :=
    A * (a ^ 2 + c ^ 2) + E * (b ^ 2 + d ^ 2) +
      2 * B * (a * b + c * d) + 2 * C * a * c +
      2 * D * (a * d + b * c) + 2 * Fcoef * b * d
  let Fdiff : ℝ :=
    (1 / 3 : ℝ) ^ 2 *
        weightedNormSq (pairWeightY (validationBalancedPopQ q)) G -
      weightedNormSq (pairWeightX (validationBalancedPopQ q))
        (twoCoordContraction (validationBalancedPopQ q) G)
  have ha : G (0, 1) = a := rfl
  have hb : G (0, 2) = b := rfl
  have hc : G (1, 0) = c := rfl
  have hd : G (1, 2) = d := rfl
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hq0 : q ≠ 0 := by omega
  have hdenpos : 0 < (2 : ℝ) * (q : ℝ) - 1 := by linarith
  have hden : (2 : ℝ) * (q : ℝ) - 1 ≠ 0 := ne_of_gt hdenpos
  have hden' : -1 + (q : ℝ) * 2 ≠ 0 := by
    intro h
    apply hden
    nlinarith
  have hq1 : 1 ≤ 2 * q := by omega
  have hq1' : 1 ≤ q := by omega
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have htle : 3 * t ≤ 4 := by
    have hcross : 6 * (q : ℝ) ≤ 4 * (2 * (q : ℝ) - 1) := by
      nlinarith only [hqR]
    calc
      3 * t = (6 * (q : ℝ)) / (2 * (q : ℝ) - 1) := by
        dsimp [t]
        ring
      _ ≤ 4 := (div_le_iff₀ hdenpos).2 hcross
  rcases hG with ⟨hrow, hcol⟩
  have h00 := hrow (0 : Fin 3)
  have h01 := hrow (1 : Fin 3)
  have h02 := hrow (2 : Fin 3)
  have hc0 := hcol (0 : Fin 3)
  have hc1 := hcol (1 : Fin 3)
  have hc2 := hcol (2 : Fin 3)
  simp_rw [validation_pairWeightY] at h00 h01 h02 hc0 hc1 hc2
  rw [Fin.sum_univ_three] at h00 h01 h02 hc0 hc1 hc2
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  have h20ne : (2 : Fin 3) ≠ 0 := by decide
  have h21ne : (2 : Fin 3) ≠ 1 := by decide
  simp [h02ne, h12ne, h20ne, h21ne] at h00 h01 h02 hc0 hc1 hc2
  rw [Nat.cast_sub hq1] at h00 h01 h02 hc0 hc1 hc2
  norm_num at h00 h01 h02 hc0 hc1 hc2
  have h00mul :
      (q : ℝ) * (G (0, 0) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (0, 1) + G (0, 2))) = 0 := by
    nlinarith only [h00]
  have h01mul :
      (q : ℝ) * (G (1, 1) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (1, 0) + G (1, 2))) = 0 := by
    nlinarith only [h01]
  have h02mul :
      (q : ℝ) * (G (2, 2) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (2, 0) + G (2, 1))) = 0 := by
    nlinarith only [h02]
  have hc0mul :
      (q : ℝ) * (G (0, 0) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (1, 0) + G (2, 0))) = 0 := by
    nlinarith only [hc0]
  have hc1mul :
      (q : ℝ) * (G (1, 1) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (0, 1) + G (2, 1))) = 0 := by
    nlinarith only [hc1]
  have hc2mul :
      (q : ℝ) * (G (2, 2) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (0, 2) + G (1, 2))) = 0 := by
    nlinarith only [hc2]
  have h00lin := (mul_eq_zero.mp h00mul).resolve_left (ne_of_gt hqpos)
  have h01lin := (mul_eq_zero.mp h01mul).resolve_left (ne_of_gt hqpos)
  have h02lin := (mul_eq_zero.mp h02mul).resolve_left (ne_of_gt hqpos)
  have hc0lin := (mul_eq_zero.mp hc0mul).resolve_left (ne_of_gt hqpos)
  have hc1lin := (mul_eq_zero.mp hc1mul).resolve_left (ne_of_gt hqpos)
  have hc2lin := (mul_eq_zero.mp hc2mul).resolve_left (ne_of_gt hqpos)
  have hG00 : G (0, 0) = -t * (a + b) := by
    dsimp [a, b, t]
    field_simp [hden, hden']
    nlinarith [h00lin]
  have hG11 : G (1, 1) = -t * (c + d) := by
    dsimp [c, d, t]
    field_simp [hden, hden']
    nlinarith [h01lin]
  have hG20mul : (q : ℝ) * (G (2, 0) - (a + b - c)) = 0 := by
    nlinarith only [h00lin, hc0lin]
  have hG21mul : (q : ℝ) * (G (2, 1) - (c + d - a)) = 0 := by
    nlinarith only [h01lin, hc1lin]
  have hG20 : G (2, 0) = a + b - c := by
    have h := (mul_eq_zero.mp hG20mul).resolve_left (ne_of_gt hqpos)
    linarith
  have hG21 : G (2, 1) = c + d - a := by
    have h := (mul_eq_zero.mp hG21mul).resolve_left (ne_of_gt hqpos)
    linarith
  have hG22 : G (2, 2) = -t * (b + d) := by
    rw [hG20, hG21] at h02lin
    dsimp [b, d, t]
    field_simp [hden, hden']
    nlinarith [h02lin]
  have hAC_t : A + C =
      -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4 := by
    dsimp [A, C]
    ring
  have hdet_t :
      (A + C) * (E + Fcoef) - (B + D) ^ 2 =
        -65 / 648 * t ^ 2 - 109 / 1296 * t ^ 3 + 3289 / 10368 * t ^ 4 +
          173 / 2304 * t ^ 5 - 233 / 1152 * t ^ 6 - 1 / 64 * t ^ 7 +
          1 / 32 * t ^ 8 := by
    dsimp [A, B, C, D, E, Fcoef]
    ring
  have hACnum :
      (A + C) * (2 * (q : ℝ) - 1) ^ 4 =
        11 / 72 * (q : ℝ) - 35 / 36 * (q : ℝ) ^ 2 -
          17 / 18 * (q : ℝ) ^ 3 + 14 / 9 * (q : ℝ) ^ 4 := by
    rw [hAC_t]
    dsimp [t]
    field_simp [hden, hden']
    ring
  let r : ℝ := (q : ℝ) - 2
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith
  have hACshift :
      11 / 72 * (q : ℝ) - 35 / 36 * (q : ℝ) ^ 2 -
          17 / 18 * (q : ℝ) ^ 3 + 14 / 9 * (q : ℝ) ^ 4 =
        55 / 4 + 833 / 24 * r + 1105 / 36 * r ^ 2 +
          23 / 2 * r ^ 3 + 14 / 9 * r ^ 4 := by
    dsimp [r]
    ring
  have hACpoly : 0 <
      11 / 72 * (q : ℝ) - 35 / 36 * (q : ℝ) ^ 2 -
          17 / 18 * (q : ℝ) ^ 3 + 14 / 9 * (q : ℝ) ^ 4 := by
    rw [hACshift]
    positivity
  have hACpos : 0 < A + C := by
    have hscaled : 0 < (A + C) * (2 * (q : ℝ) - 1) ^ 4 := by
      rw [hACnum]
      exact hACpoly
    exact (mul_pos_iff_of_pos_right (pow_pos hdenpos 4)).mp hscaled
  have hdetnum :
      ((A + C) * (E + Fcoef) - (B + D) ^ 2) * (2 * (q : ℝ) - 1) ^ 8 =
        550 * r + 38455 / 18 * r ^ 2 + 188147 / 54 * r ^ 3 +
          2003479 / 648 * r ^ 4 + 1043179 / 648 * r ^ 5 +
          158885 / 324 * r ^ 6 + 161 / 2 * r ^ 7 + 49 / 9 * r ^ 8 := by
    rw [hdet_t]
    dsimp [t]
    field_simp [hden, hden']
    ring
  have hdetpoly : 0 ≤
        550 * r + 38455 / 18 * r ^ 2 + 188147 / 54 * r ^ 3 +
          2003479 / 648 * r ^ 4 + 1043179 / 648 * r ^ 5 +
          158885 / 324 * r ^ 6 + 161 / 2 * r ^ 7 + 49 / 9 * r ^ 8 := by
    positivity
  have hdet : 0 ≤ (A + C) * (E + Fcoef) - (B + D) ^ 2 := by
    have hscaled : 0 ≤ ((A + C) * (E + Fcoef) - (B + D) ^ 2) *
          (2 * (q : ℝ) - 1) ^ 8 := by
      rw [hdetnum]
      exact hdetpoly
    exact nonneg_of_mul_nonneg_left hscaled (by positivity)
  have hodd_factor :
      hodd = t * (4 - 3 * t) * (3 * t ^ 2 + 10 * t + 8) / 144 := by
    dsimp [hodd]
    ring
  have hodd_nonneg : 0 ≤ hodd := by
    rw [hodd_factor]
    have hfour : 0 ≤ 4 - 3 * t := by linarith
    have hquad : 0 ≤ 3 * t ^ 2 + 10 * t + 8 := by positivity
    positivity
  have hdecomp :
      Q =
        (A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2 +
          hodd / 2 * (a - c + (b - d)) ^ 2 +
            7 / 96 * t * (a - c) ^ 2 := by
    dsimp [Q, A, B, C, D, E, Fcoef, hodd]
    ring
  have heven_id :
      2 * (A + C) *
          ((A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2) =
        ((A + C) * (a + c) + (B + D) * (b + d)) ^ 2 +
          ((A + C) * (E + Fcoef) - (B + D) ^ 2) * (b + d) ^ 2 := by
    ring
  have heven_nonneg :
      0 ≤ (A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2 := by
    have hmul : 0 ≤ 2 * (A + C) *
          ((A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2) := by
      rw [heven_id]
      positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp hmul
  have hQ : 0 ≤ Q := by
    rw [hdecomp]
    positivity
  have hF : Fdiff = (2 * (q : ℝ) * (2 * (q : ℝ) - 1)) * Q := by
    dsimp [Fdiff, Q, A, B, C, D, E, Fcoef]
    simp [weightedNormSq, twoCoordContraction, validation_pairWeightX,
      validation_pairWeightY, validationBalanced_jointWeight, Fin.sum_univ_three,
      hG00, hG11, hG20, hG21, hG22, ha, hb, hc, hd, hq0, hq1, hq1', hden,
      hden']
    norm_num
    dsimp [t]
    field_simp [hden, hden', hq0]
    ring
  have hFnonneg : 0 ≤ Fdiff := by
    rw [hF]
    positivity
  dsimp [Fdiff] at hFnonneg
  linarith

example (q : ℕ) :
    pairWeightX (validationBalancedPopQ q) (0 : Fin 3) 1 = 4 * q ^ 2 := by
  rw [pairWeightX_eq_card_filter_x]
  have hpair :
      (tokenPairs (validationBalancedPopQ q)).filter
          (fun p => xColor p.1 = (0 : Fin 3) ∧ xColor p.2 = (1 : Fin 3)) =
        ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).product
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = (1 : Fin 3)))) := by
    ext p
    rcases p with ⟨t1, t2⟩
    simp [tokenPairs]
    intro hx1 hx2
    refine ⟨?_, validationToken_offdiag q t1, validationToken_offdiag q t2⟩
    intro heq
    have hcolors : xColor t1 = xColor t2 := congrArg xColor heq
    rw [hx1, hx2] at hcolors
    exact Fin.zero_ne_one hcolors
  calc
    ((tokenPairs (validationBalancedPopQ q)).filter
        (fun p => xColor p.1 = (0 : Fin 3) ∧ xColor p.2 = (1 : Fin 3))).card =
        ((Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).product
          (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
            xColor t = (1 : Fin 3)))).card := congrArg Finset.card hpair
    _ = (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (0 : Fin 3))).card *
        (Finset.univ.filter (fun t : Token (validationBalancedPopQ q) =>
          xColor t = (1 : Fin 3))).card := Finset.card_product _ _
    _ = 4 * q ^ 2 := by
      rw [validationTokenFiber_card, validationTokenFiber_card]
      ring

example
    (M : PopMap) (ε : ℝ) (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε)
    (G : Fin 3 × Fin 3 → ℝ) (hG : isDegenerateY M G) :
    G (2, 0) =
        G (0, 2) + (columnMass M 1 : ℝ) / (columnMass M 2 : ℝ) *
          (G (0, 1) - G (1, 0)) := by
  have hc0 : 2 ≤ columnMass M (0 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 0
  have hc1 : 2 ≤ columnMass M (1 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 1
  have hc2 : 2 ≤ columnMass M (2 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 2
  rcases hG with ⟨hrow, hcol⟩
  have hr0 := hrow (0 : Fin 3)
  have hc0' := hcol (0 : Fin 3)
  simp_rw [pairWeightY_formula] at hr0 hc0'
  rw [Fin.sum_univ_three] at hr0 hc0'
  have h01ne : (0 : Fin 3) ≠ 1 := by decide
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  simp [h01ne, h02ne] at hr0 hc0'
  rw [Nat.cast_sub (by omega : 1 ≤ columnMass M 0)] at hr0 hc0'
  have hprod :
      (columnMass M 0 : ℝ) *
          ((columnMass M 2 : ℝ) * (G (2, 0) - G (0, 2)) -
            (columnMass M 1 : ℝ) * (G (0, 1) - G (1, 0))) = 0 := by
    linear_combination (1 : ℝ) * hc0' - (1 : ℝ) * hr0
  have hzero := (mul_eq_zero.mp hprod).resolve_left (by positivity)
  have hlin :
      (columnMass M 2 : ℝ) * (G (2, 0) - G (0, 2)) =
        (columnMass M 1 : ℝ) * (G (0, 1) - G (1, 0)) := by
    linarith only [hzero]
  field_simp [show (columnMass M 2 : ℝ) ≠ 0 by positivity]
  nlinarith only [hlin]

example
    (M : PopMap) (ε : ℝ) (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε)
    (G : Fin 3 × Fin 3 → ℝ) (hG : isDegenerateY M G) :
    G (2, 0) =
        G (0, 2) + (columnMass M 1 : ℝ) / (columnMass M 2 : ℝ) *
          (G (0, 1) - G (1, 0)) ∧
      G (2, 1) =
        G (1, 2) + (columnMass M 0 : ℝ) / (columnMass M 2 : ℝ) *
          (G (1, 0) - G (0, 1)) ∧
      G (0, 0) =
        -((columnMass M 1 : ℝ) * G (0, 1) +
            (columnMass M 2 : ℝ) * G (0, 2)) /
          ((columnMass M 0 : ℝ) - 1) ∧
      G (1, 1) =
        -((columnMass M 0 : ℝ) * G (1, 0) +
            (columnMass M 2 : ℝ) * G (1, 2)) /
          ((columnMass M 1 : ℝ) - 1) ∧
      G (2, 2) =
        -((columnMass M 0 : ℝ) * G (2, 0) +
            (columnMass M 1 : ℝ) * G (2, 1)) /
          ((columnMass M 2 : ℝ) - 1) := by
  have hc0 : 2 ≤ columnMass M (0 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 0
  have hc1 : 2 ≤ columnMass M (1 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 1
  have hc2 : 2 ≤ columnMass M (2 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 2
  have hden0 : (columnMass M (0 : Fin 3) : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (columnMass M (0 : Fin 3) : ℝ) := by
      exact_mod_cast hc0
    linarith
  have hden1 : (columnMass M (1 : Fin 3) : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (columnMass M (1 : Fin 3) : ℝ) := by
      exact_mod_cast hc1
    linarith
  have hden2 : (columnMass M (2 : Fin 3) : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (columnMass M (2 : Fin 3) : ℝ) := by
      exact_mod_cast hc2
    linarith
  rcases hG with ⟨hrow, hcol⟩
  have hr0 := hrow (0 : Fin 3)
  have hr1 := hrow (1 : Fin 3)
  have hr2 := hrow (2 : Fin 3)
  have hc0' := hcol (0 : Fin 3)
  have hc1' := hcol (1 : Fin 3)
  have hc2' := hcol (2 : Fin 3)
  simp_rw [pairWeightY_formula] at hr0 hr1 hr2 hc0' hc1' hc2'
  rw [Fin.sum_univ_three] at hr0 hr1 hr2 hc0' hc1' hc2'
  have h01ne : (0 : Fin 3) ≠ 1 := by decide
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h10ne : (1 : Fin 3) ≠ 0 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  have h20ne : (2 : Fin 3) ≠ 0 := by decide
  have h21ne : (2 : Fin 3) ≠ 1 := by decide
  simp [h01ne, h02ne, h10ne, h12ne, h20ne, h21ne] at hr0 hr1 hr2 hc0' hc1' hc2'
  simp_rw [Nat.cast_sub (by omega : 1 ≤ columnMass M 0),
    Nat.cast_sub (by omega : 1 ≤ columnMass M 1),
    Nat.cast_sub (by omega : 1 ≤ columnMass M 2)] at hr0 hr1 hr2 hc0' hc1' hc2'
  have hG00 : G (0, 0) =
      -((columnMass M 1 : ℝ) * G (0, 1) +
          (columnMass M 2 : ℝ) * G (0, 2)) /
        ((columnMass M 0 : ℝ) - 1) := by
    have hrow0prod :
        (columnMass M 0 : ℝ) *
            (((columnMass M 0 : ℝ) - 1) * G (0, 0) +
              (columnMass M 1 : ℝ) * G (0, 1) +
              (columnMass M 2 : ℝ) * G (0, 2)) = 0 := by
      linear_combination hr0
    have hrow0lin := (mul_eq_zero.mp hrow0prod).resolve_left (by positivity)
    field_simp [hden0]
    nlinarith only [hrow0lin]
  have hG11 : G (1, 1) =
      -((columnMass M 0 : ℝ) * G (1, 0) +
          (columnMass M 2 : ℝ) * G (1, 2)) /
        ((columnMass M 1 : ℝ) - 1) := by
    have hrow1prod :
        (columnMass M 1 : ℝ) *
            ((columnMass M 0 : ℝ) * G (1, 0) +
              ((columnMass M 1 : ℝ) - 1) * G (1, 1) +
              (columnMass M 2 : ℝ) * G (1, 2)) = 0 := by
      linear_combination hr1
    have hrow1lin := (mul_eq_zero.mp hrow1prod).resolve_left (by positivity)
    field_simp [hden1]
    nlinarith only [hrow1lin]
  have hprod20 :
      (columnMass M 0 : ℝ) *
          ((columnMass M 2 : ℝ) * (G (2, 0) - G (0, 2)) -
            (columnMass M 1 : ℝ) * (G (0, 1) - G (1, 0))) = 0 := by
    linear_combination (1 : ℝ) * hc0' - (1 : ℝ) * hr0
  have hzero20 := (mul_eq_zero.mp hprod20).resolve_left (by positivity)
  have hlin20 :
      (columnMass M 2 : ℝ) * (G (2, 0) - G (0, 2)) =
        (columnMass M 1 : ℝ) * (G (0, 1) - G (1, 0)) := by
    linarith only [hzero20]
  have hG20 : G (2, 0) =
      G (0, 2) + (columnMass M 1 : ℝ) / (columnMass M 2 : ℝ) *
        (G (0, 1) - G (1, 0)) := by
    field_simp [show (columnMass M 2 : ℝ) ≠ 0 by positivity]
    nlinarith only [hlin20]
  have hprod21 :
      (columnMass M 1 : ℝ) *
          ((columnMass M 2 : ℝ) * (G (2, 1) - G (1, 2)) -
            (columnMass M 0 : ℝ) * (G (1, 0) - G (0, 1))) = 0 := by
    linear_combination (1 : ℝ) * hc1' - (1 : ℝ) * hr1
  have hzero21 := (mul_eq_zero.mp hprod21).resolve_left (by positivity)
  have hlin21 :
      (columnMass M 2 : ℝ) * (G (2, 1) - G (1, 2)) =
        (columnMass M 0 : ℝ) * (G (1, 0) - G (0, 1)) := by
    linarith only [hzero21]
  have hG21 : G (2, 1) =
      G (1, 2) + (columnMass M 0 : ℝ) / (columnMass M 2 : ℝ) *
        (G (1, 0) - G (0, 1)) := by
    field_simp [show (columnMass M 2 : ℝ) ≠ 0 by positivity]
    nlinarith only [hlin21]
  have hG22 : G (2, 2) =
      -((columnMass M 0 : ℝ) * G (2, 0) +
          (columnMass M 1 : ℝ) * G (2, 1)) /
        ((columnMass M 2 : ℝ) - 1) := by
    have hrow2prod :
        (columnMass M 2 : ℝ) *
            ((columnMass M 0 : ℝ) * G (2, 0) +
              (columnMass M 1 : ℝ) * G (2, 1) +
              ((columnMass M 2 : ℝ) - 1) * G (2, 2)) = 0 := by
      linear_combination hr2
    have hrow2lin := (mul_eq_zero.mp hrow2prod).resolve_left (by positivity)
    field_simp [hden2]
    nlinarith only [hrow2lin]
  exact ⟨hG20, hG21, hG00, hG11, hG22⟩

def validationNearPop : PopMap := fun a b =>
  if a = 0 ∧ b = 1 then 3
  else if a = 0 ∧ b = 2 then 2
  else if a = 1 ∧ b = 0 then 2
  else if a = 1 ∧ b = 2 then 2
  else if a = 2 ∧ b = 0 then 2
  else if a = 2 ∧ b = 1 then 2
  else 0

example : totalMass validationNearPop = 13 := by
  decide

example (a b : Fin 3) :
    pairWeightX validationNearPop a b =
      if a = b then rowMass validationNearPop a * (rowMass validationNearPop a - 1)
      else rowMass validationNearPop a * rowMass validationNearPop b := by
  exact pairWeightX_formula validationNearPop a b

set_option maxHeartbeats 1000000 in
theorem nearBalancedPop_twoCoordContraction_le (G : Fin 3 × Fin 3 → ℝ)
    (hG : isDegenerateY validationNearPop G) :
    weightedNormSq (pairWeightX validationNearPop)
        (twoCoordContraction validationNearPop G) ≤
      (2 / 5 : ℝ) ^ 2 * weightedNormSq (pairWeightY validationNearPop) G := by
  let a : ℝ := G (0, 1)
  let b : ℝ := G (0, 2)
  let c : ℝ := G (1, 0)
  let d : ℝ := G (1, 2)
  have ha : G (0, 1) = a := rfl
  have hb : G (0, 2) = b := rfl
  have hc : G (1, 0) = c := rfl
  have hd : G (1, 2) = d := rfl
  have hmass : totalMass validationNearPop = 13 := by decide
  have h01 : validationNearPop (0 : Fin 3) 1 = 3 := by decide
  have h02 : validationNearPop (0 : Fin 3) 2 = 2 := by decide
  have h10 : validationNearPop (1 : Fin 3) 0 = 2 := by decide
  have h12 : validationNearPop (1 : Fin 3) 2 = 2 := by decide
  have h20 : validationNearPop (2 : Fin 3) 0 = 2 := by decide
  have h21 : validationNearPop (2 : Fin 3) 1 = 2 := by decide
  have hbal : isBalancedPop validationNearPop (1 / 10 : ℝ) := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact (hxy rfl).elim
    · change |(3 : ℝ) / 13 - 1 / 6| ≤ 1 / 10
      norm_num
    · change |(2 : ℝ) / 13 - 1 / 6| ≤ 1 / 10
      norm_num
    · change |(2 : ℝ) / 13 - 1 / 6| ≤ 1 / 10
      norm_num
    · exact (hxy rfl).elim
    · change |(2 : ℝ) / 13 - 1 / 6| ≤ 1 / 10
      norm_num
    · change |(2 : ℝ) / 13 - 1 / 6| ≤ 1 / 10
      norm_num
    · change |(2 : ℝ) / 13 - 1 / 6| ≤ 1 / 10
      norm_num
    · exact (hxy rfl).elim
  have hparam := degenerateY_parameterization validationNearPop (1 / 10 : ℝ)
    (by norm_num) (by omega) hbal G hG
  rcases hparam with ⟨hG20, hG21, hG00, hG11, hG22⟩
  have h01ne : (0 : Fin 3) ≠ 1 := by decide
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h10ne : (1 : Fin 3) ≠ 0 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  have h20ne : (2 : Fin 3) ≠ 0 := by decide
  have h21ne : (2 : Fin 3) ≠ 1 := by decide
  simp [h01ne, h02ne, h10ne, h12ne, h20ne, h21ne] at hG20 hG21 hG00 hG11 hG22
  have hcM0 : columnMass validationNearPop (0 : Fin 3) = 4 := by decide
  have hcM1 : columnMass validationNearPop (1 : Fin 3) = 5 := by decide
  have hcM2 : columnMass validationNearPop (2 : Fin 3) = 4 := by decide
  simp only [hcM0, hcM1, hcM2] at hG20 hG21 hG00 hG11 hG22
  simp only [ha, hb, hc, hd] at hG20 hG21 hG00 hG11 hG22
  norm_num at hG20 hG21 hG00 hG11 hG22
  rw [hG20, hG21] at hG22
  have hrM0 : rowMass validationNearPop (0 : Fin 3) = 5 := by decide
  have hrM1 : rowMass validationNearPop (1 : Fin 3) = 4 := by decide
  have hrM2 : rowMass validationNearPop (2 : Fin 3) = 4 := by decide
  have h00M : validationNearPop (0 : Fin 3) 0 = 0 := by decide
  have h11M : validationNearPop (1 : Fin 3) 1 = 0 := by decide
  have h22M : validationNearPop (2 : Fin 3) 2 = 0 := by decide
  norm_num at hG22
  simp [weightedNormSq, twoCoordContraction, pairWeightX_formula,
    pairWeightY_formula, jointWeight_offdiag_formula, Fin.sum_univ_three,
    validationNearPop, hrM0, hrM1, hrM2, hcM0, hcM1, hcM2,
    h00M, h01, h02, h10, h11M, h12, h20, h21, h22M,
    hG20, hG21, hG00, hG11, hG22, ha, hb, hc, hd]
  ring_nf
  have hcert :
      d * c * (743 / 90 : ℝ) + d * a * (607 / 270 : ℝ) +
          d * b * (340 / 27 : ℝ) + d ^ 2 * (1468 / 135 : ℝ) +
        c * a * (-829 / 120 : ℝ) + c * b * (17 / 18 : ℝ) +
      c ^ 2 * (1541 / 240 : ℝ) + a * b * (281 / 30 : ℝ) +
    a ^ 2 * (16445 / 2160 : ℝ) + b ^ 2 * (5674 / 675 : ℝ) =
      (3289 / 432 : ℝ) *
          (a + (10116 / 16445 : ℝ) * b - (7461 / 16445 : ℝ) * c +
            (2428 / 16445 : ℝ) * d) ^ 2 +
        (2453189 / 444015 : ℝ) *
          (b + (5765586 / 12265945 : ℝ) * c +
            (12443147 / 12265945 : ℝ) * d) ^ 2 +
      (1114045878 / 306648625 : ℝ) *
          (c + (18614707 / 33758966 : ℝ) * d) ^ 2 +
    (132258555 / 33758966 : ℝ) * d ^ 2 := by
    ring
  have hnon :
      0 ≤
        (3289 / 432 : ℝ) *
            (a + (10116 / 16445 : ℝ) * b - (7461 / 16445 : ℝ) * c +
              (2428 / 16445 : ℝ) * d) ^ 2 +
          (2453189 / 444015 : ℝ) *
            (b + (5765586 / 12265945 : ℝ) * c +
              (12443147 / 12265945 : ℝ) * d) ^ 2 +
        (1114045878 / 306648625 : ℝ) *
            (c + (18614707 / 33758966 : ℝ) * d) ^ 2 +
      (132258555 / 33758966 : ℝ) * d ^ 2 := by
    positivity
  nlinarith [hcert, hnon]

end Slice.BKM.Gap
