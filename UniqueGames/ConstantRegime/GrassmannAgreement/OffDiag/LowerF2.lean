import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.PredicatesF2

/-!
# Lower off-diagonal pair sampler for binary Grassmann agreement

This file identifies the sampler of a `k`-patch and two distinct `(k-1)` faces beneath it with
the sampler of a `(k-2)` face and two distinct `(k-1)` patches above it. The resulting comparison
bounds off-diagonal face consistency by ordinary pair agreement for the descended `(k-1)`-family.

The geometric correspondence uses the fact that two distinct `(k-1)` patches over a common
`(k-2)` face span a `k`-space, and an adjacent hyperplane pair has `(k-2)`-dimensional
intersection.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section FiniteAverageComparison

/--
If a finite pair predicate is true on the diagonal, then its independent all-pairs mass
dominates its mass on ordered distinct pairs.  This is the elementary normalization bridge
between ordinary pair agreement and off-diagonal pair agreement.
-/
theorem allPairsIndicatorAvg_ge_orderedDistinctPairIndicatorAvg
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (hcard : 1 < Fintype.card α)
    (C : α → α → Prop) [∀ a b, Decidable (C a b)]
    (hdiag : ∀ a, C a a) :
    Probability.avg (fun a : α =>
      Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0)) ≥
        Probability.avg (fun p : OrderedDistinctPair α =>
          if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
  classical
  have : Nonempty (OrderedDistinctPair α) := by
    rcases Fintype.exists_pair_of_one_lt_card hcard with ⟨a, b, hab⟩
    exact ⟨⟨(a, b), hab⟩⟩
  let m : ℝ := Probability.avg (fun p : OrderedDistinctPair α =>
    if C p.1.1 p.1.2 then (1 : ℝ) else 0)
  have hm_le : m ≤ 1 := by
    dsimp [m]
    exact finiteAvg_indicator_le_one (fun p : OrderedDistinctPair α => C p.1.1 p.1.2)
  have hall_decomp :
      Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0)) =
          Probability.avg (fun a : α =>
            Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) +
            Probability.avg (fun a : α =>
              Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) := by
    calc
      Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0))
          =
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α =>
            (if a = b then (1 : ℝ) else 0) +
              (if a ≠ b ∧ C a b then (1 : ℝ) else 0))) := by
          apply Probability.avg_eq_of_const
          intro a
          apply Probability.avg_eq_of_const
          intro b
          by_cases hab : a = b
          · subst b
            simp [hdiag]
          · by_cases hC : C a b <;> simp [hab, hC]
      _ =
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0) +
            Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) := by
          apply Probability.avg_eq_of_const
          intro a
          rw [finiteAvg_add]
      _ =
        Probability.avg (fun a : α =>
          Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) +
          Probability.avg (fun a : α =>
            Probability.avg (fun b : α => if a ≠ b ∧ C a b then (1 : ℝ) else 0)) := by
          rw [finiteAvg_add]
  have hdiag_avg :
      Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if a = b then (1 : ℝ) else 0)) =
          1 / (Fintype.card α : ℝ) :=
    avg_diagonal_indicator_eq_inv_card α
  have hoff := offDiagonalRawMass_eq_orderedDistinctPair_cardRatio_mul (α := α) hcard C
  have hratio :
      ((Fintype.card (OrderedDistinctPair α) : ℝ) / (Fintype.card α : ℝ) ^ 2) =
        1 - 1 / (Fintype.card α : ℝ) := by
    rw [orderedDistinctPair_card_eq]
    have hn_pos_nat : 0 < Fintype.card α := Fintype.card_pos
    have hle : Fintype.card α ≤ Fintype.card α * Fintype.card α := by
      nlinarith
    rw [Nat.cast_sub hle, Nat.cast_mul]
    have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
      positivity
    field_simp [hn_ne]
  have hall :
      Probability.avg (fun a : α =>
        Probability.avg (fun b : α => if C a b then (1 : ℝ) else 0)) =
          1 / (Fintype.card α : ℝ) + (1 - 1 / (Fintype.card α : ℝ)) * m := by
    rw [hall_decomp, hdiag_avg, hoff, hratio]
  rw [hall]
  change 1 / (Fintype.card α : ℝ) +
    (1 - 1 / (Fintype.card α : ℝ)) * m ≥ m
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    positivity
  have hnonneg : 0 ≤ (1 - m) / (Fintype.card α : ℝ) := by
    exact div_nonneg (by linarith) (le_of_lt hn_pos)
  have hdiff :
      1 / (Fintype.card α : ℝ) +
          (1 - 1 / (Fintype.card α : ℝ)) * m - m =
        (1 - m) / (Fintype.card α : ℝ) := by
    field_simp [ne_of_gt hn_pos]
    ring
  linarith

end FiniteAverageComparison

section LowerOffDiagSampler

variable {V : Type*} [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_lowerOffDiag : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_lowerOffDiag : NeZero 2 :=
  ⟨by decide⟩

/-- Ordered distinct `(k-1)` patches containing a fixed `(k-2)` face. -/
structure OffDiagPatchesOver (k : ℕ) (S : GrassmannSubspace F2 V (k - 2)) where
  left : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S
  right : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S
  distinct : left ≠ right

namespace OffDiagPatchesOver

@[ext]
theorem ext {k : ℕ} {S : GrassmannSubspace F2 V (k - 2)}
    {p q : OffDiagPatchesOver (V := V) k S}
    (hleft : p.left = q.left) (hright : p.right = q.right) : p = q := by
  cases p
  cases q
  simp at hleft hright
  subst hleft
  subst hright
  rfl

end OffDiagPatchesOver

/-- Ordered distinct patches over a fixed lower face are exactly ordered distinct pairs. -/
noncomputable def offDiagPatchesOverEquivOrderedDistinctPair {k : ℕ}
    (S : GrassmannSubspace F2 V (k - 2)) :
    OffDiagPatchesOver (V := V) k S ≃
      OrderedDistinctPair (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) where
  toFun p := ⟨(p.left, p.right), p.distinct⟩
  invFun p :=
    { left := p.1.1
      right := p.1.2
      distinct := p.2 }
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p
    rfl

noncomputable instance instFintypeOffDiagPatchesOver {k : ℕ}
    (S : GrassmannSubspace F2 V (k - 2))
    [Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)] :
    Fintype (OffDiagPatchesOver (V := V) k S) := by
  classical
  exact Fintype.ofEquiv _
    (offDiagPatchesOverEquivOrderedDistinctPair (V := V) (k := k) S).symm

/--
The lower off-diagonal sampler native to pair agreement for a `(k-1)`-family: choose a
`(k-2)` face and an ordered distinct pair of `(k-1)` patches above it.

The structure is deliberately flat: `left` and `right` do not depend on `base` in their type.
This avoids dependent casts when the same sample is reconstructed from the intersection of
`left` and `right`.  The dependent sigma-over-base view is still available through `equivSigma`.
-/
structure GrassmannLowerOffDiagSampler (k : ℕ) where
  base : GrassmannSubspace F2 V (k - 2)
  left : GrassmannSubspace F2 V (k - 1)
  right : GrassmannSubspace F2 V (k - 1)
  base_le_left : GrassmannContains F2 V base left
  base_le_right : GrassmannContains F2 V base right
  distinct : left ≠ right

namespace GrassmannLowerOffDiagSampler

@[ext]
theorem ext {k : ℕ} {s t : GrassmannLowerOffDiagSampler (V := V) k}
    (hbase : s.base = t.base) (hleft : s.left = t.left) (hright : s.right = t.right) :
    s = t := by
  cases s
  cases t
  cases hbase
  cases hleft
  cases hright
  rfl

/-- The lower off-diagonal sampler is definitionally a sigma type over base faces. -/
def equivSigma (k : ℕ) :
    GrassmannLowerOffDiagSampler (V := V) k ≃
      Sigma (fun S : GrassmannSubspace F2 V (k - 2) =>
        OffDiagPatchesOver (V := V) k S) where
  toFun s :=
    ⟨s.base,
      { left := ⟨s.left, s.base_le_left⟩
        right := ⟨s.right, s.base_le_right⟩
        distinct := by
          intro h
          exact s.distinct (Subtype.ext_iff.mp h) }⟩
  invFun s :=
    { base := s.1
      left := s.2.left.1
      right := s.2.right.1
      base_le_left := s.2.left.2
      base_le_right := s.2.right.2
      distinct := by
        intro h
        exact s.2.distinct (Subtype.ext h) }
  left_inv s := by
    apply ext
    · rfl
    · rfl
    · rfl
  right_inv s := by
    cases s with
    | mk S patches =>
        cases patches with
        | mk A B hAB =>
            apply Sigma.ext rfl
            apply heq_of_eq
            apply OffDiagPatchesOver.ext
            · rfl
            · rfl

end GrassmannLowerOffDiagSampler

noncomputable instance instFintypeGrassmannLowerOffDiagSampler {k : ℕ}
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)] :
    Fintype (GrassmannLowerOffDiagSampler (V := V) k) := by
  classical
  exact Fintype.ofEquiv _ (GrassmannLowerOffDiagSampler.equivSigma (V := V) k).symm

namespace OffDiagPatchesOver

/-- Repackage fixed-base ordered distinct patches as a flat lower off-diagonal sample. -/
def toLowerOffDiagSampler {k : ℕ} {S : GrassmannSubspace F2 V (k - 2)}
    (p : OffDiagPatchesOver (V := V) k S) :
    GrassmannLowerOffDiagSampler (V := V) k where
  base := S
  left := p.left.1
  right := p.right.1
  base_le_left := p.left.2
  base_le_right := p.right.2
  distinct := by
    intro h
    exact p.distinct (Subtype.ext h)

@[simp]
theorem toLowerOffDiagSampler_base {k : ℕ} {S : GrassmannSubspace F2 V (k - 2)}
    (p : OffDiagPatchesOver (V := V) k S) :
    p.toLowerOffDiagSampler.base = S :=
  rfl

@[simp]
theorem toLowerOffDiagSampler_left {k : ℕ} {S : GrassmannSubspace F2 V (k - 2)}
    (p : OffDiagPatchesOver (V := V) k S) :
    p.toLowerOffDiagSampler.left = p.left.1 :=
  rfl

@[simp]
theorem toLowerOffDiagSampler_right {k : ℕ} {S : GrassmannSubspace F2 V (k - 2)}
    (p : OffDiagPatchesOver (V := V) k S) :
    p.toLowerOffDiagSampler.right = p.right.1 :=
  rfl

end OffDiagPatchesOver

/--
For a fixed lower face, off-diagonal equality of restrictions is dominated by ordinary
independent pair agreement over all patches above that face.
-/
theorem lowerOffDiagRestrictionEqBaseAvg_le_pairAgreementBaseAvg {k : ℕ}
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (S : GrassmannSubspace F2 V (k - 2))
    [Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [DecidableEq (GrassmannFunctional F2 V S)]
    (hcard : 1 < Fintype.card
      (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
      if grassmannPatchRestriction F2 V g S p.left =
          grassmannPatchRestriction F2 V g S p.right then (1 : ℝ) else 0) ≤
      Probability.avg (fun A : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
        Probability.avg (fun B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
          if grassmannPatchRestriction F2 V g S A =
              grassmannPatchRestriction F2 V g S B then (1 : ℝ) else 0)) := by
  classical
  have : Nonempty (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) := by
    rcases Fintype.exists_pair_of_one_lt_card hcard with ⟨A, _B, _hAB⟩
    exact ⟨A⟩
  let C : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S →
      GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S → Prop :=
    fun A B =>
      grassmannPatchRestriction F2 V g S A =
        grassmannPatchRestriction F2 V g S B
  have hgeneric :=
    allPairsIndicatorAvg_ge_orderedDistinctPairIndicatorAvg
      (α := GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)
      hcard C (by intro A; rfl)
  have hordered_eq :
      Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
        if grassmannPatchRestriction F2 V g S p.left =
            grassmannPatchRestriction F2 V g S p.right then (1 : ℝ) else 0) =
        Probability.avg (fun p : OrderedDistinctPair
            (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) =>
          if C p.1.1 p.1.2 then (1 : ℝ) else 0) := by
    rw [← avg_comp_equiv
      (offDiagPatchesOverEquivOrderedDistinctPair (V := V) (k := k) S)
      (fun p : OrderedDistinctPair
          (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) =>
        if C p.1.1 p.1.2 then (1 : ℝ) else 0)]
    rfl
  rw [hordered_eq]
  exact hgeneric

section

@[ext]
theorem _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.ext {k : ℕ} {a b : GrassmannAdjacentPair F2 V (k - 1) k}
    (hleft : a.left = b.left) (hright : a.right = b.right)
    (hspan : a.span = b.span) : a = b := by
  cases a
  cases b
  simp at hleft hright hspan
  subst hleft
  subst hright
  subst hspan
  rfl

end

variable [FiniteDimensional F2 V]

/-- The lower off-diagonal fiber cardinality is independent of the lower face. -/
theorem offDiagPatchesOver_card_constant_of_finiteDimensional {k : ℕ}
    (hrk : k - 2 ≤ k - 1)
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    (S₀ : GrassmannSubspace F2 V (k - 2)) :
    ∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype.card (OffDiagPatchesOver (V := V) k S) =
        Fintype.card (OffDiagPatchesOver (V := V) k S₀) := by
  classical
  have hpatch :=
    grassmannPatchOver_card_constant_of_finiteDimensional
      (𝔽 := F2) (V := V) (r := k - 2) (k := k - 1) hrk S₀
  intro S
  calc
    Fintype.card (OffDiagPatchesOver (V := V) k S)
        =
      Fintype.card
        (OrderedDistinctPair
          (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) := by
        exact Fintype.card_congr
          (offDiagPatchesOverEquivOrderedDistinctPair (V := V) (k := k) S)
    _ =
      Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) *
          Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) -
        Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) := by
        exact orderedDistinctPair_card_eq _
    _ =
      Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S₀) *
          Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S₀) -
        Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S₀) := by
        rw [hpatch S]
    _ =
      Fintype.card
        (OrderedDistinctPair
          (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S₀)) := by
        rw [orderedDistinctPair_card_eq]
    _ = Fintype.card (OffDiagPatchesOver (V := V) k S₀) := by
        exact (Fintype.card_congr
          (offDiagPatchesOverEquivOrderedDistinctPair (V := V) (k := k) S₀)).symm

/--
Two distinct `(k-1)` patches above a fixed `(k-2)` face span a `k`-dimensional subspace.
-/
theorem grassmannPatchOver_sup_finrank_eq_of_ne {k : ℕ} (hk : 2 ≤ k)
    (S : GrassmannSubspace F2 V (k - 2))
    (A B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)
    (hAB : A ≠ B) :
    Module.finrank F2
      (((A.1 : Submodule F2 V) ⊔ (B.1 : Submodule F2 V) : Submodule F2 V)) = k := by
  classical
  let U : Submodule F2 V := (A.1 : Submodule F2 V)
  let T : Submodule F2 V := (B.1 : Submodule F2 V)
  let I : Submodule F2 V := U ⊓ T
  let P : Submodule F2 V := U ⊔ T
  have hdim :
      Module.finrank F2 P + Module.finrank F2 I =
        Module.finrank F2 U + Module.finrank F2 T := by
    dsimp [P, I]
    exact Submodule.finrank_sup_add_finrank_inf_eq U T
  have hUdim : Module.finrank F2 U = k - 1 := by
    dsimp [U]
    exact A.1.finrank_eq
  have hTdim : Module.finrank F2 T = k - 1 := by
    dsimp [T]
    exact B.1.finrank_eq
  have hS_le_inf : (S : Submodule F2 V) ≤ I := by
    dsimp [I, U, T]
    exact le_inf A.2 B.2
  have hinf_ge : k - 2 ≤ Module.finrank F2 I := by
    exact S.finrank_eq.symm.trans_le (Submodule.finrank_mono hS_le_inf)
  have hU_le_sup : U ≤ P := by
    dsimp [P]
    exact le_sup_left
  have hU_ne_sup : U ≠ P := by
    intro hUeq
    have hT_le_U : T ≤ U := by
      rw [hUeq]
      dsimp [P]
      exact le_sup_right
    have hT_eq_U : T = U := by
      exact Submodule.eq_of_le_of_finrank_eq hT_le_U (by rw [hTdim, hUdim])
    have hpatch : B = A := by
      apply Subtype.ext
      exact GrassmannSubspace.ext hT_eq_U
    exact hAB hpatch.symm
  have hU_lt_sup : U < P := lt_of_le_of_ne hU_le_sup hU_ne_sup
  have hsup_gt : k - 1 < Module.finrank F2 P := by
    have h := Submodule.finrank_lt_finrank_of_lt hU_lt_sup
    rwa [hUdim] at h
  have hsum :
      Module.finrank F2 P + Module.finrank F2 I = (k - 1) + (k - 1) := by
    simpa [hUdim, hTdim] using hdim
  change Module.finrank F2 P = k
  omega

/-- The `k`-span of two distinct `(k-1)` patches over a common `(k-2)` face. -/
def grassmannSpanOfDistinctPatchesOver {k : ℕ} (hk : 2 ≤ k)
    (S : GrassmannSubspace F2 V (k - 2))
    (A B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)
    (hAB : A ≠ B) : GrassmannSubspace F2 V k where
  carrier := (A.1 : Submodule F2 V) ⊔ (B.1 : Submodule F2 V)
  finrank_eq := grassmannPatchOver_sup_finrank_eq_of_ne hk S A B hAB

@[simp]
theorem grassmannSpanOfDistinctPatchesOver_carrier {k : ℕ} (hk : 2 ≤ k)
    (S : GrassmannSubspace F2 V (k - 2))
    (A B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)
    (hAB : A ≠ B) :
    (grassmannSpanOfDistinctPatchesOver hk S A B hAB : Submodule F2 V) =
      (A.1 : Submodule F2 V) ⊔ (B.1 : Submodule F2 V) :=
  rfl

/-- A lower off-diagonal sample canonically determines an adjacent hyperplane pair. -/
def GrassmannLowerOffDiagSampler.toAdjacentPair {k : ℕ} (hk : 2 ≤ k)
    (s : GrassmannLowerOffDiagSampler (V := V) k) :
    GrassmannAdjacentPair F2 V (k - 1) k where
  left := s.left
  right := s.right
  span :=
    grassmannSpanOfDistinctPatchesOver hk s.base
      ⟨s.left, s.base_le_left⟩
      ⟨s.right, s.base_le_right⟩
      (by
        intro h
        exact s.distinct (Subtype.ext_iff.mp h))
  left_le_span := by
    dsimp [grassmannSpanOfDistinctPatchesOver]
    exact le_sup_left
  right_le_span := by
    dsimp [grassmannSpanOfDistinctPatchesOver]
    exact le_sup_right
  span_eq_sup := rfl

@[simp]
theorem GrassmannLowerOffDiagSampler.toAdjacentPair_left {k : ℕ} (hk : 2 ≤ k)
    (s : GrassmannLowerOffDiagSampler (V := V) k) :
    (s.toAdjacentPair hk).left = s.left :=
  rfl

@[simp]
theorem GrassmannLowerOffDiagSampler.toAdjacentPair_right {k : ℕ} (hk : 2 ≤ k)
    (s : GrassmannLowerOffDiagSampler (V := V) k) :
    (s.toAdjacentPair hk).right = s.right :=
  rfl

@[simp]
theorem GrassmannLowerOffDiagSampler.toAdjacentPair_span {k : ℕ} (hk : 2 ≤ k)
    (s : GrassmannLowerOffDiagSampler (V := V) k) :
    (s.toAdjacentPair hk).span =
      grassmannSpanOfDistinctPatchesOver hk s.base
        ⟨s.left, s.base_le_left⟩
        ⟨s.right, s.base_le_right⟩
        (by
          intro h
          exact s.distinct (Subtype.ext_iff.mp h)) :=
  rfl

/-- Adjacent hyperplanes in a `k`-space have `(k-2)`-dimensional intersection. -/
theorem grassmannAdjacentPair_inf_finrank_eq {k : ℕ}
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    Module.finrank F2
      (((a.left : Submodule F2 V) ⊓ (a.right : Submodule F2 V) : Submodule F2 V)) =
        k - 2 := by
  have hdim :=
    Submodule.finrank_sup_add_finrank_inf_eq
      (a.left : Submodule F2 V) (a.right : Submodule F2 V)
  rw [a.span_eq_sup] at hdim
  rw [a.span.finrank_eq, a.left.finrank_eq, a.right.finrank_eq] at hdim
  omega

/-- The common `(k-2)` face of an adjacent hyperplane pair. -/
def _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.infBase {k : ℕ}
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    GrassmannSubspace F2 V (k - 2) where
  carrier := (a.left : Submodule F2 V) ⊓ (a.right : Submodule F2 V)
  finrank_eq := grassmannAdjacentPair_inf_finrank_eq a

@[simp]
theorem _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.infBase_carrier {k : ℕ}
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    (a.infBase : Submodule F2 V) =
      (a.left : Submodule F2 V) ⊓ (a.right : Submodule F2 V) :=
  rfl

/-- An adjacent hyperplane pair canonically determines a lower off-diagonal sample. -/
def _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.toLowerOffDiagSampler {k : ℕ} (hk : 2 ≤ k)
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    GrassmannLowerOffDiagSampler (V := V) k where
  base := a.infBase
  left := a.left
  right := a.right
  base_le_left := by
    dsimp [GrassmannAdjacentPair.infBase]
    exact inf_le_left
  base_le_right := by
    dsimp [GrassmannAdjacentPair.infBase]
    exact inf_le_right
  distinct :=
    grassmannAdjacentPair_left_ne_right_of_hyperplane
      (𝔽 := F2) (V := V) (le_trans (by norm_num : 1 ≤ 2) hk) a

@[simp]
theorem _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.toLowerOffDiagSampler_base {k : ℕ} (hk : 2 ≤ k)
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    (a.toLowerOffDiagSampler hk).base = a.infBase :=
  rfl

@[simp]
theorem _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.toLowerOffDiagSampler_left {k : ℕ} (hk : 2 ≤ k)
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    (a.toLowerOffDiagSampler hk).left = a.left :=
  rfl

@[simp]
theorem _root_.UniqueGames.GrassmannAgreement.GrassmannAdjacentPair.toLowerOffDiagSampler_right {k : ℕ} (hk : 2 ≤ k)
    (a : GrassmannAdjacentPair F2 V (k - 1) k) :
    (a.toLowerOffDiagSampler hk).right = a.right :=
  rfl

/-- The common intersection of two distinct `(k-1)` patches over `S` is exactly `S`. -/
theorem grassmannPatchOver_inf_eq_base_of_ne {k : ℕ} (hk : 2 ≤ k)
    (S : GrassmannSubspace F2 V (k - 2))
    (A B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)
    (hAB : A ≠ B) :
    ((A.1 : Submodule F2 V) ⊓ (B.1 : Submodule F2 V) : Submodule F2 V) =
      (S : Submodule F2 V) := by
  have hS_le_inf :
      (S : Submodule F2 V) ≤
        ((A.1 : Submodule F2 V) ⊓ (B.1 : Submodule F2 V) : Submodule F2 V) :=
    le_inf A.2 B.2
  have hinf_dim :
      Module.finrank F2
        (((A.1 : Submodule F2 V) ⊓ (B.1 : Submodule F2 V) : Submodule F2 V)) =
          k - 2 := by
    let a : GrassmannAdjacentPair F2 V (k - 1) k :=
      { left := A.1
        right := B.1
        span := grassmannSpanOfDistinctPatchesOver hk S A B hAB
        left_le_span := by
          dsimp [grassmannSpanOfDistinctPatchesOver]
          exact le_sup_left
        right_le_span := by
          dsimp [grassmannSpanOfDistinctPatchesOver]
          exact le_sup_right
        span_eq_sup := rfl }
    simpa using grassmannAdjacentPair_inf_finrank_eq (V := V) a
  have hEq :
      (S : Submodule F2 V) =
        ((A.1 : Submodule F2 V) ⊓ (B.1 : Submodule F2 V) : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_eq hS_le_inf (by rw [S.finrank_eq, hinf_dim])
  exact hEq.symm

/--
Lower off-diagonal samples are equivalent to adjacent hyperplane pairs.  This is the geometric
core of the distributional bridge between the off-diagonal descent sampler and the off-diagonal
part of lower pair agreement.
-/
noncomputable def grassmannLowerOffDiagSamplerEquivAdjacentPair {k : ℕ} (hk : 2 ≤ k) :
    GrassmannLowerOffDiagSampler (V := V) k ≃ GrassmannAdjacentPair F2 V (k - 1) k where
  toFun s := s.toAdjacentPair hk
  invFun a := a.toLowerOffDiagSampler hk
  left_inv s := by
    apply GrassmannLowerOffDiagSampler.ext
    · apply GrassmannSubspace.ext
      simp [GrassmannAdjacentPair.infBase,
        GrassmannLowerOffDiagSampler.toAdjacentPair,
        grassmannPatchOver_inf_eq_base_of_ne hk s.base
          ⟨s.left, s.base_le_left⟩
          ⟨s.right, s.base_le_right⟩
          (by
            intro h
            exact s.distinct (Subtype.ext_iff.mp h))]
    · rfl
    · rfl
  right_inv a := by
    apply GrassmannAdjacentPair.ext
    · rfl
    · rfl
    · apply GrassmannSubspace.ext
      simpa [GrassmannLowerOffDiagSampler.toAdjacentPair,
        grassmannSpanOfDistinctPatchesOver] using a.span_eq_sup

/-- Lower off-diagonal samples are the same data as the existing upper off-diagonal sampler. -/
noncomputable def grassmannLowerOffDiagSamplerEquivOffDiagSampler {k : ℕ} (hk : 2 ≤ k) :
    GrassmannLowerOffDiagSampler (V := V) k ≃
      GrassmannOffDiagSampler (𝔽 := F2) (V := V) k :=
  (grassmannLowerOffDiagSamplerEquivAdjacentPair (V := V) hk).trans
    (grassmannAdjacentPairEquivOffDiagSampler
      (𝔽 := F2) (V := V) (le_trans (by norm_num : 1 ≤ 2) hk))

/-- Reindexing by the lower/upper off-diagonal equivalence preserves uniform averages. -/
theorem avg_lowerOffDiagSampler_eq_offDiagSampler {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannLowerOffDiagSampler (V := V) k)]
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    (F : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k → ℝ) :
    Probability.avg (fun s : GrassmannLowerOffDiagSampler (V := V) k =>
      F ((grassmannLowerOffDiagSamplerEquivOffDiagSampler (V := V) hk) s)) =
        Probability.avg F :=
  avg_comp_equiv (grassmannLowerOffDiagSamplerEquivOffDiagSampler (V := V) hk) F

/-- Face consistency for the lower off-diagonal sampler. -/
def grassmannLowerOffDiagFaceConsistent {k : ℕ}
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (s : GrassmannLowerOffDiagSampler (V := V) k) : Prop :=
  GrassmannFunctional.AgreeOnInf (g s.left) (g s.right)

/--
For two distinct `(k-1)` patches over a common `(k-2)` face, lower off-diagonal face
consistency is exactly equality of the two restrictions to that common face.
-/
theorem grassmannLowerOffDiagFaceConsistent_iff_patchRestriction_eq {k : ℕ} (hk : 2 ≤ k)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    {S : GrassmannSubspace F2 V (k - 2)}
    (p : OffDiagPatchesOver (V := V) k S) :
    grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler ↔
      grassmannPatchRestriction F2 V g S p.left =
        grassmannPatchRestriction F2 V g S p.right := by
  constructor
  · intro h
    ext x
    exact h x.1 (p.left.2 x.2) (p.right.2 x.2)
  · intro h x hxA hxB
    have hinf_eq := grassmannPatchOver_inf_eq_base_of_ne (V := V) hk S p.left p.right
      p.distinct
    have hxInf :
        x ∈ ((p.left.1 : Submodule F2 V) ⊓ (p.right.1 : Submodule F2 V) :
          Submodule F2 V) :=
      ⟨hxA, hxB⟩
    have hxS : x ∈ (S : Submodule F2 V) := by
      rw [← hinf_eq]
      exact hxInf
    have hval := LinearMap.congr_fun h ⟨x, hxS⟩
    exact hval

/--
For each fixed lower face, lower off-diagonal face-consistency mass is bounded by the
ordinary all-pairs agreement mass above that face.
-/
theorem lowerOffDiagFaceConsistentBaseAvg_le_pairAgreementBaseAvg {k : ℕ} (hk : 2 ≤ k)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (S : GrassmannSubspace F2 V (k - 2))
    [Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [DecidableEq (GrassmannFunctional F2 V S)]
    [DecidablePred (fun p : OffDiagPatchesOver (V := V) k S =>
      grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler)]
    (hcard : 1 < Fintype.card
      (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
      if grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler then
        (1 : ℝ) else 0) ≤
      Probability.avg (fun A : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
        Probability.avg (fun B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
          if grassmannPatchRestriction F2 V g S A =
              grassmannPatchRestriction F2 V g S B then (1 : ℝ) else 0)) := by
  classical
  calc
    Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
        if grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler then
          (1 : ℝ) else 0)
        =
      Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
        if grassmannPatchRestriction F2 V g S p.left =
            grassmannPatchRestriction F2 V g S p.right then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro p
        by_cases hp :
            grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler
        · have hp' :
              grassmannPatchRestriction F2 V g S p.left =
                grassmannPatchRestriction F2 V g S p.right :=
            (grassmannLowerOffDiagFaceConsistent_iff_patchRestriction_eq
              (V := V) hk g p).1 hp
          simp [hp, hp']
        · have hp' :
              grassmannPatchRestriction F2 V g S p.left ≠
                grassmannPatchRestriction F2 V g S p.right := by
            intro hEq
            exact hp ((grassmannLowerOffDiagFaceConsistent_iff_patchRestriction_eq
              (V := V) hk g p).2 hEq)
          simp [hp, hp']
    _ ≤
      Probability.avg (fun A : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
        Probability.avg (fun B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
          if grassmannPatchRestriction F2 V g S A =
              grassmannPatchRestriction F2 V g S B then (1 : ℝ) else 0)) := by
        exact lowerOffDiagRestrictionEqBaseAvg_le_pairAgreementBaseAvg
          (V := V) g S hcard

/--
Globally, lower off-diagonal face-consistency mass is bounded by ordinary pair agreement for
the descended `(k-1)` family.
-/
theorem grassmannLowerOffDiagFaceConsistent_avg_le_pairAgreement {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [Nonempty (GrassmannSubspace F2 V (k - 2))]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g)]
    (S₀ : GrassmannSubspace F2 V (k - 2))
    (hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    Probability.avg (fun s : GrassmannLowerOffDiagSampler (V := V) k =>
      if grassmannLowerOffDiagFaceConsistent (V := V) g s then (1 : ℝ) else 0) ≤
      grassmannPairAgreement F2 V (r := k - 2) (k := k - 1) g := by
  classical
  have : ∀ S : GrassmannSubspace F2 V (k - 2),
      Nonempty (OffDiagPatchesOver (V := V) k S) := by
    intro S
    rcases Fintype.exists_pair_of_one_lt_card (hcard_gt S) with ⟨A, B, hAB⟩
    exact ⟨{ left := A, right := B, distinct := hAB }⟩
  let n : ℕ := Fintype.card (OffDiagPatchesOver (V := V) k S₀)
  have hfiber_card : ∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype.card (OffDiagPatchesOver (V := V) k S) = n := by
    intro S
    exact offDiagPatchesOver_card_constant_of_finiteDimensional
      (V := V) (k := k) (by omega) S₀ S
  let F : GrassmannLowerOffDiagSampler (V := V) k → ℝ :=
    fun s => if grassmannLowerOffDiagFaceConsistent (V := V) g s then (1 : ℝ) else 0
  have hsample :
      Probability.avg F =
        Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
          Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
            if grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler then
              (1 : ℝ) else 0)) := by
    rw [← avg_comp_equiv (GrassmannLowerOffDiagSampler.equivSigma (V := V) k).symm F]
    rw [avg_sigma_of_fiber_card_const n hfiber_card]
    rfl
  change Probability.avg F ≤ grassmannPairAgreement F2 V (r := k - 2) (k := k - 1) g
  rw [hsample]
  unfold grassmannPairAgreement dependentPairAgreement
  apply finiteAvg_le_of_forall_le
  intro S
  exact lowerOffDiagFaceConsistentBaseAvg_le_pairAgreementBaseAvg
    (V := V) hk g S (hcard_gt S)

/--
The lower face-consistency predicate is exactly the existing upper off-diagonal face-consistency
predicate after the sampler equivalence.
-/
theorem grassmannLowerOffDiagFaceConsistent_iff_offDiagFaceConsistent {k : ℕ} (hk : 2 ≤ k)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (s : GrassmannLowerOffDiagSampler (V := V) k) :
    grassmannLowerOffDiagFaceConsistent (V := V) g s ↔
      grassmannOffDiagFaceConsistent (V := V) (k := k) g
        ((grassmannLowerOffDiagSamplerEquivOffDiagSampler (V := V) hk) s) := by
  rfl

/--
Uniform lower off-diagonal face-consistency mass equals the already-proved upper off-diagonal
face-consistency mass.
-/
theorem grassmannLowerOffDiagFaceConsistent_avg_eq_offDiagFaceConsistent {k : ℕ}
    (hk : 2 ≤ k)
    [Fintype (GrassmannLowerOffDiagSampler (V := V) k)]
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g)]
    [DecidablePred (grassmannOffDiagFaceConsistent (V := V) (k := k) g)] :
    Probability.avg (fun s : GrassmannLowerOffDiagSampler (V := V) k =>
      if grassmannLowerOffDiagFaceConsistent (V := V) g s then (1 : ℝ) else 0) =
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannOffDiagFaceConsistent (V := V) (k := k) g s then (1 : ℝ) else 0) := by
  rw [← avg_lowerOffDiagSampler_eq_offDiagSampler (V := V) hk
    (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if grassmannOffDiagFaceConsistent (V := V) (k := k) g s then (1 : ℝ) else 0)]
  apply Probability.avg_eq_of_const
  intro s
  by_cases h :
      grassmannLowerOffDiagFaceConsistent (V := V) g s
  · have h' :
        grassmannOffDiagFaceConsistent (V := V) (k := k) g
          ((grassmannLowerOffDiagSamplerEquivOffDiagSampler (V := V) hk) s) :=
      (grassmannLowerOffDiagFaceConsistent_iff_offDiagFaceConsistent
        (V := V) hk g s).1 h
    simp [h, h']
  · have h' :
        ¬ grassmannOffDiagFaceConsistent (V := V) (k := k) g
        ((grassmannLowerOffDiagSamplerEquivOffDiagSampler (V := V) hk) s) := by
      intro hs
      exact h
        ((grassmannLowerOffDiagFaceConsistent_iff_offDiagFaceConsistent
          (V := V) hk g s).2 hs)
    simp [h, h']

/--
The existing upper off-diagonal face-consistency sampler is bounded by ordinary lower pair
agreement for the descended family.  This is the sampler bridge needed to feed the next descent
step after an off-diagonal consistency estimate.
-/
theorem grassmannOffDiagFaceConsistent_avg_le_pairAgreement {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [Nonempty (GrassmannSubspace F2 V (k - 2))]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g)]
    [DecidablePred (grassmannOffDiagFaceConsistent (V := V) (k := k) g)]
    (S₀ : GrassmannSubspace F2 V (k - 2))
    (hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if grassmannOffDiagFaceConsistent (V := V) (k := k) g s then (1 : ℝ) else 0) ≤
      grassmannPairAgreement F2 V (r := k - 2) (k := k - 1) g := by
  rw [← grassmannLowerOffDiagFaceConsistent_avg_eq_offDiagFaceConsistent
    (V := V) hk g]
  exact grassmannLowerOffDiagFaceConsistent_avg_le_pairAgreement
    (V := V) hk g S₀ hcard_gt

end LowerOffDiagSampler

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
