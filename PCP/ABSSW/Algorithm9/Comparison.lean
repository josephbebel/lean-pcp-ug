import PCP.ABSSW.Algorithm9.Global

/-!
# Appendix E: comparing Algorithm 9's shared `SC` checks with HadTest

Algorithm 9 of TR26-134 folds the Hadamard checks of HadTest (Algorithm 3) into Lines 12–13,
which share one sample `(R, P_0, P_1, P_2, P_3, s, L)` across all checks, while Algorithm 8 runs
HadTest on its own sample. This file compares the two rejection probabilities for a fixed
degree-three word `g`. The main result,
`appendixEAlgorithm9HadTestReject_eventProb_le_twelve_mul_shared`, is
`Pr[HadTest rejects g] ≤ 12 · Pr[shared SC rejects g]`. It is obtained by splitting HadTest
into its five checks and bounding each by a slice of one shared check. The comparison is between
probabilities only; no pointwise implication between the two rejection events is claimed. This
direction does not by itself transfer soundness from Algorithm 8 to Algorithm 9 (`ERRATA.md`
E140).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

-- All sample spaces here are finite. `degreeHadamardQueryFintype` is made a local instance so
-- that it is available when theorem *statements* are elaborated, not only their proofs;
-- a proof-local `letI` is too late for `Probability.eventProb` in a declaration type.
attribute [local instance] degreeHadamardQueryFintype

/-- The finite type of homogeneous degree-one Hadamard queries. -/
@[local instance] noncomputable def appendixEAlgorithm9HomogeneousFintype (t : ℕ) :
    Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _

/-- Each degree-query space is nonempty (it contains `0`). -/
@[local instance] noncomputable def appendixEAlgorithm9DegreeQueryNonempty
    (t r : ℕ) : Nonempty (DegreeHadamardQuery t r) := ⟨0⟩

/-- The homogeneous query space is nonempty (it contains `0`). -/
@[local instance] noncomputable def appendixEAlgorithm9HomogeneousNonempty
    (t : ℕ) : Nonempty (HomogeneousHadamardQuery t) := ⟨0⟩

/-- The pair `(P_1, P_2)` of HadTest's multiplication queries ranges over a finite type. -/
@[local instance] noncomputable def appendixEAlgorithm9RestFintype (t : ℕ) :
    Fintype ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)) := by
  letI : ∀ j : Fin 2, Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  exact Fintype.ofFinite _

/-- The pair `(P_1, P_2)` of HadTest's multiplication queries ranges over a nonempty type. -/
@[local instance] noncomputable def appendixEAlgorithm9RestNonempty (t : ℕ) :
    Nonempty ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)) :=
  ⟨fun _ => 0⟩

/-! ### Slices of uniform products -/

/-- A fixed right-coordinate slice of a uniform product has probability at
most the cardinality of that coordinate times the product probability. -/
theorem eventProb_fixed_right_le_card_mul
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (E : A × B → Prop) (b₀ : B) :
    Probability.eventProb (fun a : A => E (a, b₀)) ≤
      (Fintype.card B : ℝ) * Probability.eventProb E := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.card_prod, Nat.cast_mul]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : ∀ a : A,
      (if E (a, b₀) then (1 : ℝ) else 0) ≤
        ∑ b : B, if E (a, b) then (1 : ℝ) else 0 := by
    intro a
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset B))
      (f := fun b : B => if E (a, b) then (1 : ℝ) else 0)
      (fun b _hb => by positivity) (Finset.mem_univ b₀)
  have hsum' :
      ∑ a : A, (if E (a, b₀) then (1 : ℝ) else 0) ≤
        ∑ a : A, ∑ b : B, if E (a, b) then (1 : ℝ) else 0 :=
    Finset.sum_le_sum (fun a _ha => hsum a)
  have hprod :
      (∑ p : A × B, if E p then (1 : ℝ) else 0) =
        ∑ a : A, ∑ b : B, if E (a, b) then (1 : ℝ) else 0 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  calc
    (∑ a : A, if E (a, b₀) then (1 : ℝ) else 0) /
        (Fintype.card A : ℝ) ≤
      (∑ a : A, ∑ b : B, if E (a, b) then (1 : ℝ) else 0) /
        (Fintype.card A : ℝ) := by
          exact div_le_div_of_nonneg_right hsum' (by positivity)
    _ = (Fintype.card B : ℝ) *
        ((∑ p : A × B, if E p then (1 : ℝ) else 0) /
          ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) := by
      rw [hprod]
      field_simp

/-- If every fiber `b ↦ E (a, b)` has probability at most `f a`, then `E` has probability at
most the average of `f`. -/
theorem eventProb_prod_le_of_right_fiber_bounds
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (E : A × B → Prop) (f : A → ℝ)
    (h : ∀ a, Probability.eventProb (fun b : B => E (a, b)) ≤ f a) :
    Probability.eventProb E ≤ Probability.avg f := by
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum (fun a _ha => h a)
  · positivity

/-! ### The sample space of Algorithm 9's Lines 12–13 -/

/-- The shared sample `(R, P_0, P_1, P_2, P_3, s, L)` of Algorithm 9's Lines 12–13, written as
a product of its independent factors. The slice estimates below reindex along it. -/
noncomputable def appendixEAlgorithm9HadamardSampleEquiv (t : ℕ) :
    AppendixEAlgorithm9HadamardSample t ≃
      DegreeHadamardQuery t 3 ×
        (DegreeHadamardQuery t 0 ×
          (DegreeHadamardQuery t 1 ×
            (DegreeHadamardQuery t 2 ×
              (DegreeHadamardQuery t 3 ×
                (ZMod 2 × HomogeneousHadamardQuery t))))) where
  toFun s := (s.R, s.P0, s.P1, s.P2, s.P3, s.s, s.L)
  invFun s :=
    { R := s.1
      P0 := s.2.1
      P1 := s.2.2.1
      P2 := s.2.2.2.1
      P3 := s.2.2.2.2.1
      s := s.2.2.2.2.2.1
      L := s.2.2.2.2.2.2 }
  left_inv := by intro s; cases s; rfl
  right_inv := by
    intro s
    rcases s with ⟨R, P0, P1, P2, P3, s, L⟩
    rfl

/-- The shared Algorithm 9 sample space is finite. -/
@[instance] noncomputable def appendixEAlgorithm9HadamardSampleFintype (t : ℕ) :
    Fintype (AppendixEAlgorithm9HadamardSample t) := by
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype
      (DegreeHadamardQuery t 3 ×
        (DegreeHadamardQuery t 0 ×
          (DegreeHadamardQuery t 1 ×
            (DegreeHadamardQuery t 2 ×
              (DegreeHadamardQuery t 3 ×
                (ZMod 2 × HomogeneousHadamardQuery t)))))) := Fintype.ofFinite _
  let e := appendixEAlgorithm9HadamardSampleEquiv t
  exact Fintype.ofEquiv _ e.symm

/-- Algorithm 3's degree-three sample regrouped as the additive pair `(R, R')` and the remaining
queries `(L, P_1, P_2)`. -/
abbrev appendixEAlgorithm9HadSamplePairCarrier (t : ℕ) :=
  (DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) ×
    (DegreeHadamardQuery t 1 ×
      ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)))

/-- The shared Algorithm 9 sample grouped as `((R, P_3), s)` and the remaining coordinates
`(P_0, P_1, P_2, L)`. -/
abbrev appendixEAlgorithm9SharedP3Carrier (t : ℕ) :=
  ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) × ZMod 2) ×
    (DegreeHadamardQuery t 0 ×
      (DegreeHadamardQuery t 1 ×
        (DegreeHadamardQuery t 2 × HomogeneousHadamardQuery t)))

/-- Algorithm 3's degree-three sample regrouped as `((R, R'), (L, P_1, P_2))`. -/
noncomputable def appendixEAlgorithm9HadSamplePairEquiv (t : ℕ) :
    DegreeHadamardTestSample t 3 ≃ appendixEAlgorithm9HadSamplePairCarrier t where
  toFun s := ((s.1, s.2.1), (s.2.2.1, s.2.2.2))
  invFun s := (s.1.1, s.1.2, s.2.1, s.2.2)
  left_inv := by intro s; rfl
  right_inv := by intro s; rfl

/-- The shared Algorithm 9 sample regrouped as `((R, P_3), s)` and the coordinates not used by
the `P_3` additive check. -/
noncomputable def appendixEAlgorithm9SharedP3Equiv (t : ℕ) :
    AppendixEAlgorithm9HadamardSample t ≃ appendixEAlgorithm9SharedP3Carrier t where
  toFun s := (((s.R, s.P3), s.s), (s.P0, s.P1, s.P2, s.L))
  invFun s :=
    { R := s.1.1.1
      P0 := s.2.1
      P1 := s.2.2.1
      P2 := s.2.2.2.1
      P3 := s.1.1.2
      s := s.1.2
      L := s.2.2.2.2 }
  left_inv := by intro s; cases s; rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨⟨R, P3⟩, sb⟩, ⟨P0, P1, P2, L⟩⟩
    rfl

/-- `appendixEAlgorithm9HadSamplePairCarrier` is finite. -/
noncomputable def appendixEAlgorithm9HadSamplePairFintype (t : ℕ) :
    Fintype
      ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) ×
        (DegreeHadamardQuery t 1 ×
          ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)))) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : ∀ j : Fin 2, Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  exact Fintype.ofFinite _

/-- `appendixEAlgorithm9SharedP3Carrier` is finite. -/
noncomputable def appendixEAlgorithm9SharedP3Fintype (t : ℕ) :
    Fintype
      (((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) × ZMod 2) ×
        (DegreeHadamardQuery t 0 ×
          (DegreeHadamardQuery t 1 ×
            (DegreeHadamardQuery t 2 × HomogeneousHadamardQuery t)))) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  exact Fintype.ofFinite _

/-! ### The constant and degree-one checks -/

/-- Degree-zero queries are the constants: `ZMod 2 ≃ DegreeHadamardQuery t 0`. -/
noncomputable def appendixEAlgorithm9DegreeZeroEquiv (t : ℕ) :
    ZMod 2 ≃ DegreeHadamardQuery t 0 where
  toFun c := degreeHadamardConstantQuery t 0 c
  invFun Q := Q.1.coeff 0
  left_inv c := by simp [degreeHadamardConstantQuery]
  right_inv Q := by
    have hQle : Q.1.totalDegree ≤ 0 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact Q.2
    apply Subtype.ext
    change MvPolynomial.C (Q.1.coeff 0) = Q.1
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero hQle)).symm

theorem card_degreeHadamardQuery_zero (t : ℕ) :
    letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
    Fintype.card (DegreeHadamardQuery t 0) = 2 := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  have h := Fintype.card_congr (appendixEAlgorithm9DegreeZeroEquiv t)
  simpa using h.symm

/-- The shared Algorithm 9 sample grouped as `(R, (P_0, s))` and the remaining coordinates,
used for the constant check. -/
abbrev appendixEAlgorithm9UnitCarrier (t : ℕ) :=
  ((DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 0 × ZMod 2)) ×
    (DegreeHadamardQuery t 1 ×
      (DegreeHadamardQuery t 2 ×
        (DegreeHadamardQuery t 3 × HomogeneousHadamardQuery t))))

/-- The regrouping of the shared sample onto `appendixEAlgorithm9UnitCarrier`. -/
noncomputable def appendixEAlgorithm9UnitEquiv (t : ℕ) :
    AppendixEAlgorithm9HadamardSample t ≃ appendixEAlgorithm9UnitCarrier t where
  toFun s := ((s.R, (s.P0, s.s)), (s.P1, s.P2, s.P3, s.L))
  invFun s :=
    { R := s.1.1
      P0 := s.1.2.1
      s := s.1.2.2
      P1 := s.2.1
      P2 := s.2.2.1
      P3 := s.2.2.2.1
      L := s.2.2.2.2 }
  left_inv := by intro s; cases s; rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨R, ⟨P0, sb⟩⟩, ⟨P1, P2, P3, L⟩⟩
    rfl

/-- `appendixEAlgorithm9UnitCarrier` is finite. -/
noncomputable def appendixEAlgorithm9UnitFintype (t : ℕ) :
    Fintype (appendixEAlgorithm9UnitCarrier t) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  exact Fintype.ofFinite _

theorem appendixEAlgorithm9Unit_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9UnitCarrier t → Prop) :
    Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      E ((appendixEAlgorithm9UnitEquiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9UnitEquiv t) E

theorem appendixEAlgorithm9Unit_eventProb_fst {t : ℕ}
    (E : (DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 0 × ZMod 2)) → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9UnitCarrier t => E p.1) =
      Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_fst E

/-- The shared Algorithm 9 sample grouped as `((R, P_1), s)` and the remaining coordinates,
used for the degree-one check. -/
abbrev appendixEAlgorithm9SharedP1Carrier (t : ℕ) :=
  (((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) × ZMod 2) ×
    (DegreeHadamardQuery t 0 ×
      (DegreeHadamardQuery t 2 ×
        (DegreeHadamardQuery t 3 × HomogeneousHadamardQuery t))))

/-- The regrouping of the shared sample onto `appendixEAlgorithm9SharedP1Carrier`. -/
noncomputable def appendixEAlgorithm9SharedP1Equiv (t : ℕ) :
    AppendixEAlgorithm9HadamardSample t ≃ appendixEAlgorithm9SharedP1Carrier t where
  toFun s := (((s.R, s.P1), s.s), (s.P0, s.P2, s.P3, s.L))
  invFun s :=
    { R := s.1.1.1
      P0 := s.2.1
      P1 := s.1.1.2
      P2 := s.2.2.1
      P3 := s.2.2.2.1
      s := s.1.2
      L := s.2.2.2.2 }
  left_inv := by intro s; cases s; rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨⟨R, P1⟩, sb⟩, ⟨P0, P2, P3, L⟩⟩
    rfl

/-- `appendixEAlgorithm9SharedP1Carrier` is finite. -/
noncomputable def appendixEAlgorithm9SharedP1Fintype (t : ℕ) :
    Fintype (appendixEAlgorithm9SharedP1Carrier t) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  exact Fintype.ofFinite _

theorem appendixEAlgorithm9SharedP1_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9SharedP1Carrier t → Prop) :
    Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      E ((appendixEAlgorithm9SharedP1Equiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9SharedP1Equiv t) E

theorem appendixEAlgorithm9SharedP1_eventProb_fst {t : ℕ}
    (E : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) × ZMod 2) → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9SharedP1Carrier t => E p.1) =
      Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_fst E

theorem appendixEAlgorithm9HadSamplePair_eventProb_first {t : ℕ}
    (E : DegreeHadamardQuery t 3 → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1.1) =
      Probability.eventProb E := by
  letI : Fintype ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)) :=
    appendixEAlgorithm9RestFintype t
  calc
    Probability.eventProb (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1.1) =
        Probability.eventProb (fun p : DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3 => E p.1) := by
      exact PCP.DFKRS.DHK.eventProb_fst
        (fun p : DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3 => E p.1)
    _ = Probability.eventProb E := by
      exact PCP.DFKRS.DHK.eventProb_fst E

theorem appendixEAlgorithm9HadamardSample_lOne_decompose {t : ℕ}
    (s : AppendixEAlgorithm9HadamardSample t) :
    (degreeOneHadamardQueryEquiv t).symm s.lOne = (s.s, s.L) := by
  have hq : s.lOne = degreeOneHadamardQueryEquiv t (s.s, s.L) := by
    apply Subtype.ext
    rfl
  rw [hq]
  exact (degreeOneHadamardQueryEquiv t).left_inv (s.s, s.L)

/-- Algorithm 3's degree-three sample grouped as `(R, L)` and the remaining queries
`(R', P_1, P_2)`, used for the degree-one check. -/
abbrev appendixEAlgorithm9HadDegreeCarrier (t : ℕ) :=
  ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
    (DegreeHadamardQuery t 3 ×
      ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1))))

/-- The regrouping of Algorithm 3's sample onto `appendixEAlgorithm9HadDegreeCarrier`. -/
noncomputable def appendixEAlgorithm9HadDegreeEquiv (t : ℕ) :
    DegreeHadamardTestSample t 3 ≃ appendixEAlgorithm9HadDegreeCarrier t where
  toFun s := ((s.1, s.2.2.1), (s.2.1, s.2.2.2))
  invFun s := (s.1.1, s.2.1, s.1.2, s.2.2)
  left_inv := by intro s; rfl
  right_inv := by intro s; rfl

/-- `appendixEAlgorithm9HadDegreeCarrier` is finite. -/
noncomputable def appendixEAlgorithm9HadDegreeFintype (t : ℕ) :
    Fintype (appendixEAlgorithm9HadDegreeCarrier t) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : ∀ j : Fin 2, Fintype (DegreeHadamardQuery t (j.1 + 1)) :=
    fun j => degreeHadamardQueryFintype t (j.1 + 1)
  exact Fintype.ofFinite _

theorem appendixEAlgorithm9HadDegree_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9HadDegreeCarrier t → Prop) :
    Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
      E ((appendixEAlgorithm9HadDegreeEquiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9HadDegreeEquiv t) E

theorem appendixEAlgorithm9HadDegree_eventProb_fst {t : ℕ}
    (E : (DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9HadDegreeCarrier t => E p.1) =
      Probability.eventProb E := by
  letI : Fintype ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)) :=
    appendixEAlgorithm9RestFintype t
  exact PCP.DFKRS.DHK.eventProb_fst E

/-- The shared Algorithm 9 sample grouped as `((R, P_1), (s, L))` and the remaining coordinates,
used for the multiplication check `L · P_1`. -/
abbrev appendixEAlgorithm9Mul1Carrier (t : ℕ) :=
  (((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) ×
    (DegreeHadamardQuery t 0 ×
      (DegreeHadamardQuery t 2 × DegreeHadamardQuery t 3)))

/-- The regrouping of the shared sample onto `appendixEAlgorithm9Mul1Carrier`. -/
noncomputable def appendixEAlgorithm9Mul1Equiv (t : ℕ) :
    AppendixEAlgorithm9HadamardSample t ≃ appendixEAlgorithm9Mul1Carrier t where
  toFun s := (((s.R, s.P1), (s.s, s.L)), (s.P0, (s.P2, s.P3)))
  invFun s :=
    { R := s.1.1.1
      P0 := s.2.1
      P1 := s.1.1.2
      P2 := s.2.2.1
      P3 := s.2.2.2
      s := s.1.2.1
      L := s.1.2.2 }
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨⟨R, P1⟩, ⟨sb, L⟩⟩, ⟨P0, P2, P3⟩⟩
    rfl

/-- `appendixEAlgorithm9Mul1Carrier` is finite. -/
noncomputable def appendixEAlgorithm9Mul1Fintype (t : ℕ) :
    Fintype (appendixEAlgorithm9Mul1Carrier t) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  letI : Fintype (ZMod 2 × HomogeneousHadamardQuery t) := Fintype.ofFinite _
  letI : Fintype ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) := Fintype.ofFinite _
  exact Fintype.ofFinite _

theorem appendixEAlgorithm9Mul1_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9Mul1Carrier t → Prop) :
    Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      E ((appendixEAlgorithm9Mul1Equiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9Mul1Equiv t) E

theorem appendixEAlgorithm9Mul1_eventProb_fst {t : ℕ}
    (E : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9Mul1Carrier t => E p.1) =
      Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_fst E

/-- The shared Algorithm 9 sample grouped as `((R, P_2), (s, L))` and the remaining coordinates,
used for the multiplication check `L · P_2`. -/
abbrev appendixEAlgorithm9Mul2Carrier (t : ℕ) :=
  (((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) ×
    (DegreeHadamardQuery t 0 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 3)))

/-- The regrouping of the shared sample onto `appendixEAlgorithm9Mul2Carrier`. -/
noncomputable def appendixEAlgorithm9Mul2Equiv (t : ℕ) :
    AppendixEAlgorithm9HadamardSample t ≃ appendixEAlgorithm9Mul2Carrier t where
  toFun s := (((s.R, s.P2), (s.s, s.L)), (s.P0, (s.P1, s.P3)))
  invFun s :=
    { R := s.1.1.1
      P0 := s.2.1
      P1 := s.2.2.1
      P2 := s.1.1.2
      P3 := s.2.2.2
      s := s.1.2.1
      L := s.1.2.2 }
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨⟨R, P2⟩, ⟨sb, L⟩⟩, ⟨P0, P1, P3⟩⟩
    rfl

/-- `appendixEAlgorithm9Mul2Carrier` is finite. -/
noncomputable def appendixEAlgorithm9Mul2Fintype (t : ℕ) :
    Fintype (appendixEAlgorithm9Mul2Carrier t) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  letI : Fintype (ZMod 2 × HomogeneousHadamardQuery t) := Fintype.ofFinite _
  letI : Fintype ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) := Fintype.ofFinite _
  exact Fintype.ofFinite _

theorem appendixEAlgorithm9Mul2_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9Mul2Carrier t → Prop) :
    Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      E ((appendixEAlgorithm9Mul2Equiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9Mul2Equiv t) E

theorem appendixEAlgorithm9Mul2_eventProb_fst {t : ℕ}
    (E : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9Mul2Carrier t => E p.1) =
      Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_fst E

/-- Replace `(s, L)` by the degree-one query `s + L` in `((R, P_1), (s, L))`, giving
`(R, (s + L, P_1))`. -/
noncomputable def appendixEAlgorithm9Mul1LiveEquiv (t : ℕ) :
    ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) ≃
    DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 1) where
  toFun p := (p.1.1, ((degreeOneHadamardQueryEquiv t) p.2, p.1.2))
  invFun p := ((p.1, p.2.2), (degreeOneHadamardQueryEquiv t).symm p.2.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- Replace `(s, L)` by the degree-one query `s + L` in `((R, P_2), (s, L))`, giving
`(R, (s + L, P_2))`. -/
noncomputable def appendixEAlgorithm9Mul2LiveEquiv (t : ℕ) :
    ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) ≃
    DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 2) where
  toFun p := (p.1.1, ((degreeOneHadamardQueryEquiv t) p.2, p.1.2))
  invFun p := ((p.1, p.2.2), (degreeOneHadamardQueryEquiv t).symm p.2.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- The regrouping `((R, P_1), L) ≃ (R, (L, P_1))` of degree-one multiplication samples. -/
noncomputable def appendixEAlgorithm9Mul1RebracketEquiv (t : ℕ) :
    ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 1) ≃
    DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 1) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

/-- The regrouping `((R, P_2), L) ≃ (R, (L, P_2))` of multiplication samples. -/
noncomputable def appendixEAlgorithm9Mul2RebracketEquiv (t : ℕ) :
    ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      DegreeHadamardQuery t 1) ≃
    DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 2) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

theorem appendixEAlgorithm9Mul1Rebracket_eventProb_comp {t : ℕ}
    (E : DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 1) → Prop) :
    Probability.eventProb (fun p : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 1) =>
      E ((appendixEAlgorithm9Mul1RebracketEquiv t) p)) = Probability.eventProb E := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9Mul1RebracketEquiv t) E

theorem appendixEAlgorithm9Mul2Rebracket_eventProb_comp {t : ℕ}
    (E : DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 2) → Prop) :
    Probability.eventProb (fun p : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      DegreeHadamardQuery t 1) =>
      E ((appendixEAlgorithm9Mul2RebracketEquiv t) p)) = Probability.eventProb E := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9Mul2RebracketEquiv t) E

/-- Failure of HadTest's constant check `g(1 + R) - g(R) = 1`. -/
def appendixEAlgorithm9HadUnitReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : DegreeHadamardTestSample t 3) : Prop :=
  g (degreeHadamardOneQuery t 3 + s.1) - g s.1 ≠ 1

/-- Rejection by the shared `SC` checks of Algorithm 9's Lines 12–13 (the additive checks at
`P_0, …, P_3` and the multiplication checks `L · P_1`, `L · P_2`) on the word `g`. -/
def appendixEAlgorithm9SharedSCReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : AppendixEAlgorithm9HadamardSample t) : Prop :=
  s.reject g

/-- Reindexing Algorithm 3's sample along `appendixEAlgorithm9HadSamplePairEquiv` preserves
probabilities. -/
theorem appendixEAlgorithm9HadSamplePair_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9HadSamplePairCarrier t → Prop) :
    Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
      E ((appendixEAlgorithm9HadSamplePairEquiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9HadSamplePairEquiv t) E

/-- Reindexing the shared sample along `appendixEAlgorithm9SharedP3Equiv` preserves
probabilities. -/
theorem appendixEAlgorithm9SharedP3_eventProb_comp {t : ℕ}
    (E : appendixEAlgorithm9SharedP3Carrier t → Prop) :
    Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      E ((appendixEAlgorithm9SharedP3Equiv t) s)) = Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv
    (appendixEAlgorithm9SharedP3Equiv t) E

theorem appendixEAlgorithm9HadSamplePair_eventProb_fst {t : ℕ}
    (E : DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3 → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1) =
      Probability.eventProb E := by
  letI : Fintype ((j : Fin 2) → DegreeHadamardQuery t (j.1 + 1)) :=
    appendixEAlgorithm9RestFintype t
  exact PCP.DFKRS.DHK.eventProb_fst E

theorem appendixEAlgorithm9SharedP3_eventProb_fst {t : ℕ}
    (E : (DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) × ZMod 2 → Prop) :
    Probability.eventProb (fun p : appendixEAlgorithm9SharedP3Carrier t => E p.1) =
      Probability.eventProb E := by
  exact PCP.DFKRS.DHK.eventProb_fst E

/-! ### The checks of HadTest -/

/-- Rejection by Algorithm 3 (HadTest) of a degree-three word `g` on the sample `s`. -/
def appendixEAlgorithm9HadTestReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : DegreeHadamardTestSample t 3) : Prop :=
  ¬ degreeHadamardTestAccept (by omega) g s

/-- Failure of HadTest's additivity check `g(R + R') = g(R) + g(R')`. -/
def appendixEAlgorithm9HadAddReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : DegreeHadamardTestSample t 3) : Prop :=
  g (s.1 + s.2.1) ≠ g s.1 + g s.2.1

/-- Failure of HadTest's degree-one check `g(L + R) - g(R) = g(L)`. -/
def appendixEAlgorithm9HadDegreeOneReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : DegreeHadamardTestSample t 3) : Prop :=
  g (degreeHadamardTestSampleL (by omega) s + s.1) - g s.1 ≠
    g (degreeHadamardTestSampleL (by omega) s)

/-- Failure of HadTest's `j`-th multiplication check, for the query `L · P_(j+1)`. -/
def appendixEAlgorithm9HadMulReject {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : DegreeHadamardTestSample t 3) (j : Fin 2) : Prop :=
  degreeHadamardTestMulReject (by omega) g s j

/-- HadTest rejects exactly when one of its five checks fails. -/
theorem appendixEAlgorithm9HadTestReject_cases {t : ℕ}
    (g : DegreeHadamardQuery t 3 → ZMod 2)
    (s : DegreeHadamardTestSample t 3) :
    appendixEAlgorithm9HadTestReject g s ↔
      appendixEAlgorithm9HadAddReject g s ∨
        appendixEAlgorithm9HadUnitReject g s ∨
        appendixEAlgorithm9HadDegreeOneReject g s ∨
        appendixEAlgorithm9HadMulReject g s ⟨0, by omega⟩ ∨
        appendixEAlgorithm9HadMulReject g s ⟨1, by omega⟩ := by
  constructor
  · intro hreject
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hadd, hunit, hdegree, hmul0, hmul1⟩
    apply hreject
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact not_not.mp hadd
    · exact not_not.mp hunit
    · exact not_not.mp hdegree
    · intro j
      fin_cases j
      · exact not_not.mp hmul0
      · exact not_not.mp hmul1
  · intro hreject
    rcases hreject with hadd | hunit | hdegree | hmul0 | hmul1
    · intro haccept
      exact hadd haccept.1
    · intro haccept
      exact hunit haccept.2.1
    · intro haccept
      exact hdegree haccept.2.2.1
    · exact degreeHadamardTestMulReject_implies_not_accept
        (by omega) g s ⟨0, by omega⟩ hmul0
    · exact degreeHadamardTestMulReject_implies_not_accept
        (by omega) g s ⟨1, by omega⟩ hmul1

/-- HadTest's degree-one check is the `s = 0` slice of the shared additive check at `P_1`, so it
rejects with probability at most twice the shared rejection probability. -/
theorem appendixEAlgorithm9HadDegreeOneReject_eventProb_le_two_mul_shared
    {t : ℕ} (g : DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (appendixEAlgorithm9HadDegreeOneReject g) ≤
      2 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  let E : (DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) → Prop :=
    fun p => degreeHadamardTestDegreeOneRejectAt (by omega) g p.1 p.2
  let U : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) × ZMod 2) → Prop :=
    fun p => appendixEAlgorithm9ScAddReject g p.1.1
      (degreeHadamardQueryLift (by omega) p.1.2) p.2
  have hHad : Probability.eventProb (appendixEAlgorithm9HadDegreeOneReject g) =
      Probability.eventProb E := by
    calc
      Probability.eventProb (appendixEAlgorithm9HadDegreeOneReject g) =
          Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
            E ((appendixEAlgorithm9HadDegreeEquiv t) s).1) := by rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9HadDegreeCarrier t => E p.1) := by
        exact appendixEAlgorithm9HadDegree_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9HadDegreeCarrier t => E p.1)
      _ = Probability.eventProb E := appendixEAlgorithm9HadDegree_eventProb_fst E
  have hSc : Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      appendixEAlgorithm9ScAddReject g s.R s.p1 s.s) = Probability.eventProb U := by
    calc
      Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScAddReject g s.R s.p1 s.s) =
          Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
            U ((appendixEAlgorithm9SharedP1Equiv t) s).1) := by rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9SharedP1Carrier t => U p.1) := by
        exact appendixEAlgorithm9SharedP1_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9SharedP1Carrier t => U p.1)
      _ = Probability.eventProb U := appendixEAlgorithm9SharedP1_eventProb_fst U
  have hslice := eventProb_fixed_right_le_card_mul U (0 : ZMod 2)
  have hz3 : degreeHadamardConstantQuery t 3 0 =
      (0 : DegreeHadamardQuery t 3) := by
    apply Subtype.ext
    simp [degreeHadamardConstantQuery]
  have hslice' : Probability.eventProb E ≤ 2 * Probability.eventProb U := by
    calc
      Probability.eventProb E = Probability.eventProb (fun p => U (p, 0)) := by
        congr 1
        funext p
        dsimp [E, U, appendixEAlgorithm9ScAddReject,
          appendixEAlgorithm9Sc]
        rw [hz3]
        simp only [add_zero]
        rfl
      _ ≤ 2 * Probability.eventProb U := by simpa using hslice
  calc
    Probability.eventProb (appendixEAlgorithm9HadDegreeOneReject g) = Probability.eventProb E := hHad
    _ ≤ 2 * Probability.eventProb U := hslice'
    _ = 2 * Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
        appendixEAlgorithm9ScAddReject g s.R s.p1 s.s) := by rw [hSc]
    _ ≤ 2 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
      gcongr
      exact Probability.eventProb_mono (fun s hs => Or.inr (Or.inl hs))

/-- HadTest's multiplication check for `L · P_1` rejects with probability at most the shared
rejection probability. -/
theorem appendixEAlgorithm9HadMul0Reject_eventProb_le_shared
    {t : ℕ} (g : DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (appendixEAlgorithm9HadMulReject g · ⟨0, by omega⟩) ≤
      Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let E : DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 1) → Prop := fun p =>
    degreeHadamardTestMulRejectAt g ⟨0, by omega⟩ p.1 p.2.1 p.2.2
  let U : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) → Prop := fun p =>
    appendixEAlgorithm9ScMulReject g p.1.1
      (degreeHadamardQueryLift (by omega)
        (degreeOneHadamardQueryEquiv t p.2))
      (degreeHadamardQueryLift (by omega) p.1.2) (by
        change (degreeOneHadamardQueryEquiv t p.2).1.totalDegree +
          p.1.2.1.totalDegree ≤ 3
        have hL : (degreeOneHadamardQueryEquiv t p.2).1.totalDegree ≤ 1 := by
          rw [← MvPolynomial.mem_restrictTotalDegree]
          exact (degreeOneHadamardQueryEquiv t p.2).2
        have hP : p.1.2.1.totalDegree ≤ 1 := by
          rw [← MvPolynomial.mem_restrictTotalDegree]
          exact p.1.2.2
        omega)
  have hHad : Probability.eventProb (appendixEAlgorithm9HadMulReject g · ⟨0, by omega⟩) =
      Probability.eventProb E := by
    change Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
      degreeHadamardTestMulReject (by omega) g s ⟨0, by omega⟩) =
      Probability.eventProb (fun p : DegreeHadamardQuery t 3 ×
        (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 1) =>
        degreeHadamardTestMulRejectAt g ⟨0, by omega⟩ p.1 p.2.1 p.2.2)
    simpa using
      (degreeHadamardTestMulReject_eventProb_eq_at (by omega) g ⟨0, by omega⟩)
  have hSc : Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      appendixEAlgorithm9ScMulReject g s.R s.l s.p1 s.l_p1_degree) = Probability.eventProb U := by
    calc
      Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScMulReject g s.R s.l s.p1 s.l_p1_degree) =
          Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
            U ((appendixEAlgorithm9Mul1Equiv t) s).1) := by rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9Mul1Carrier t => U p.1) := by
        exact appendixEAlgorithm9Mul1_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9Mul1Carrier t => U p.1)
      _ = Probability.eventProb U := appendixEAlgorithm9Mul1_eventProb_fst U
  have hRe : Probability.eventProb U = Probability.eventProb E := by
    let e := appendixEAlgorithm9Mul1LiveEquiv t
    calc
      Probability.eventProb U = Probability.eventProb (fun p :
          ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 1) ×
            (ZMod 2 × HomogeneousHadamardQuery t)) => E (e p)) := by
        rfl
      _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_comp_equiv e E
  calc
    Probability.eventProb (appendixEAlgorithm9HadMulReject g · ⟨0, by omega⟩) =
        Probability.eventProb E := hHad
    _ = Probability.eventProb U := hRe.symm
    _ = Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
        appendixEAlgorithm9ScMulReject g s.R s.l s.p1 s.l_p1_degree) := hSc.symm
    _ ≤ Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
      exact Probability.eventProb_mono (fun s hs =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))

/-- HadTest's multiplication check for `L · P_2` rejects with probability at most the shared
rejection probability. -/
theorem appendixEAlgorithm9HadMul1Reject_eventProb_le_shared
    {t : ℕ} (g : DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (appendixEAlgorithm9HadMulReject g · ⟨1, by omega⟩) ≤
      Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let E : DegreeHadamardQuery t 3 ×
      (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 2) → Prop := fun p =>
    degreeHadamardTestMulRejectAt g ⟨1, by omega⟩ p.1 p.2.1 p.2.2
  let U : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
      (ZMod 2 × HomogeneousHadamardQuery t)) → Prop := fun p =>
    appendixEAlgorithm9ScMulReject g p.1.1
      (degreeHadamardQueryLift (by omega)
        (degreeOneHadamardQueryEquiv t p.2))
      (degreeHadamardQueryLift (by omega) p.1.2) (by
        change (degreeOneHadamardQueryEquiv t p.2).1.totalDegree +
          p.1.2.1.totalDegree ≤ 3
        have hL : (degreeOneHadamardQueryEquiv t p.2).1.totalDegree ≤ 1 := by
          rw [← MvPolynomial.mem_restrictTotalDegree]
          exact (degreeOneHadamardQueryEquiv t p.2).2
        have hP : p.1.2.1.totalDegree ≤ 2 := by
          rw [← MvPolynomial.mem_restrictTotalDegree]
          exact p.1.2.2
        omega)
  have hHad : Probability.eventProb (appendixEAlgorithm9HadMulReject g · ⟨1, by omega⟩) =
      Probability.eventProb E := by
    change Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
      degreeHadamardTestMulReject (by omega) g s ⟨1, by omega⟩) =
      Probability.eventProb (fun p : DegreeHadamardQuery t 3 ×
        (DegreeHadamardQuery t 1 × DegreeHadamardQuery t 2) =>
        degreeHadamardTestMulRejectAt g ⟨1, by omega⟩ p.1 p.2.1 p.2.2)
    simpa using
      (degreeHadamardTestMulReject_eventProb_eq_at (by omega) g ⟨1, by omega⟩)
  have hSc : Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      appendixEAlgorithm9ScMulReject g s.R s.l s.p2 s.l_p2_degree) = Probability.eventProb U := by
    calc
      Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScMulReject g s.R s.l s.p2 s.l_p2_degree) =
          Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
            U ((appendixEAlgorithm9Mul2Equiv t) s).1) := by rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9Mul2Carrier t => U p.1) := by
        exact appendixEAlgorithm9Mul2_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9Mul2Carrier t => U p.1)
      _ = Probability.eventProb U := appendixEAlgorithm9Mul2_eventProb_fst U
  have hRe : Probability.eventProb U = Probability.eventProb E := by
    let e := appendixEAlgorithm9Mul2LiveEquiv t
    calc
      Probability.eventProb U = Probability.eventProb (fun p :
          ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 2) ×
            (ZMod 2 × HomogeneousHadamardQuery t)) => E (e p)) := by
        rfl
      _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_comp_equiv e E
  calc
    Probability.eventProb (appendixEAlgorithm9HadMulReject g · ⟨1, by omega⟩) =
        Probability.eventProb E := hHad
    _ = Probability.eventProb U := hRe.symm
    _ = Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
        appendixEAlgorithm9ScMulReject g s.R s.l s.p2 s.l_p2_degree) := hSc.symm
    _ ≤ Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
      exact Probability.eventProb_mono (fun s hs =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))

/-- HadTest's constant check fails only where the shared additive check at `P_0 = 0` fails for
one fixed `s` (which `s` depends on `g(0)`). Since `(P_0, s)` takes four values, the constant
check rejects with probability at most four times the shared rejection probability. -/
theorem appendixEAlgorithm9HadUnitReject_eventProb_le_four_mul_shared
    {t : ℕ} (g : DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (appendixEAlgorithm9HadUnitReject g) ≤
      4 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
  letI : Fintype (DegreeHadamardQuery t 0) := degreeHadamardQueryFintype t 0
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (HomogeneousHadamardQuery t) := Fintype.ofFinite _
  let E : DegreeHadamardQuery t 3 → Prop := fun R =>
    g (degreeHadamardOneQuery t 3 + R) - g R ≠ 1
  let U : (DegreeHadamardQuery t 3 × (DegreeHadamardQuery t 0 × ZMod 2)) → Prop :=
    fun p => appendixEAlgorithm9ScAddReject g p.1
      (degreeHadamardQueryLift (by omega) p.2.1) p.2.2
  have hSc : Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      appendixEAlgorithm9ScAddReject g s.R s.p0 s.s) = Probability.eventProb U := by
    calc
      Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScAddReject g s.R s.p0 s.s) =
          Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
            U ((appendixEAlgorithm9UnitEquiv t) s).1) := by rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9UnitCarrier t => U p.1) := by
        exact appendixEAlgorithm9Unit_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9UnitCarrier t => U p.1)
      _ = Probability.eventProb U := appendixEAlgorithm9Unit_eventProb_fst U
  have hHad : Probability.eventProb (appendixEAlgorithm9HadUnitReject g) =
      Probability.eventProb E := by
    calc
      Probability.eventProb (appendixEAlgorithm9HadUnitReject g) =
          Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
            E ((appendixEAlgorithm9HadSamplePairEquiv t) s).1.1) := by rfl
      _ = Probability.eventProb
          (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1.1) := by
        exact appendixEAlgorithm9HadSamplePair_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1.1)
      _ = Probability.eventProb E := appendixEAlgorithm9HadSamplePair_eventProb_first E
  have hslice0 := eventProb_fixed_right_le_card_mul U
    (degreeHadamardConstantQuery t 0 0, 0)
  have hslice1 := eventProb_fixed_right_le_card_mul U
    (degreeHadamardConstantQuery t 0 0, 1)
  have hcard : (Fintype.card (DegreeHadamardQuery t 0 × ZMod 2) : ℝ) = 4 := by
    rw [Fintype.card_prod]
    have h0 := card_degreeHadamardQuery_zero t
    rw [h0, ZMod.card]
    norm_num
  have hcard0 : Fintype.card (DegreeHadamardQuery t 0) = 2 := by
    have h0 := card_degreeHadamardQuery_zero t
    exact h0
  have hz : degreeHadamardQueryLift (by omega)
      (degreeHadamardConstantQuery t 0 0) =
      (0 : DegreeHadamardQuery t 3) := by
    apply Subtype.ext
    simp [degreeHadamardQueryLift, degreeHadamardConstantQuery]
  have hz3 : degreeHadamardConstantQuery t 3 0 =
      (0 : DegreeHadamardQuery t 3) := by
    apply Subtype.ext
    simp [degreeHadamardConstantQuery]
  have hone : degreeHadamardConstantQuery t 3 1 = degreeHadamardOneQuery t 3 := by
    apply Subtype.ext
    simp [degreeHadamardConstantQuery, degreeHadamardOneQuery]
  have hslice_zero : (¬ g (0 : DegreeHadamardQuery t 3) = 0) →
      Probability.eventProb E ≤
      Probability.eventProb (fun R : DegreeHadamardQuery t 3 =>
        U (R, (degreeHadamardConstantQuery t 0 0, 0))) := by
    intro hg0
    apply Probability.eventProb_mono
    intro R hR
    dsimp [U, appendixEAlgorithm9ScAddReject, appendixEAlgorithm9Sc]
    rw [hz, hz3]
    simp only [add_zero, zero_add, sub_self]
    simpa [eq_comm] using hg0
  have hslice_one : (g (0 : DegreeHadamardQuery t 3) = 0) →
      Probability.eventProb E =
      Probability.eventProb (fun R : DegreeHadamardQuery t 3 =>
        U (R, (degreeHadamardConstantQuery t 0 0, 1))) := by
    intro hg0
    congr 1
    funext R
    dsimp [E, U, appendixEAlgorithm9ScAddReject, appendixEAlgorithm9Sc]
    rw [hz, hone, hg0]
    simp only [zero_add, add_zero]
  by_cases hg0 : g (0 : DegreeHadamardQuery t 3) = 0
  · calc
      Probability.eventProb (appendixEAlgorithm9HadUnitReject g) = Probability.eventProb E := hHad
      _ = Probability.eventProb (fun R : DegreeHadamardQuery t 3 =>
          U (R, (degreeHadamardConstantQuery t 0 0, 1))) := hslice_one hg0
      _ ≤ 4 * Probability.eventProb U := by
        simpa [Fintype.card_prod, hcard0] using hslice1
      _ = 4 * Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScAddReject g s.R s.p0 s.s) := by rw [hSc]
      _ ≤ 4 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
        gcongr
        exact Probability.eventProb_mono (fun s hs => Or.inl hs)
  · calc
      Probability.eventProb (appendixEAlgorithm9HadUnitReject g) = Probability.eventProb E := hHad
      _ ≤ Probability.eventProb (fun R : DegreeHadamardQuery t 3 =>
          U (R, (degreeHadamardConstantQuery t 0 0, 0))) := hslice_zero hg0
      _ ≤ 4 * Probability.eventProb U := by
        simpa [Fintype.card_prod, hcard0] using hslice0
      _ = 4 * Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScAddReject g s.R s.p0 s.s) := by rw [hSc]
      _ ≤ 4 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
        gcongr
        exact Probability.eventProb_mono (fun s hs => Or.inl hs)

/-! ### The additivity check -/

/-- HadTest's additivity check is the `s = 0` slice of Algorithm 9's shared additive check at
`P_3`, so its rejection probability is at most `2 = |ZMod 2|` times the shared rejection
probability. -/
theorem appendixEAlgorithm9HadAddReject_eventProb_le_two_mul_shared
    {t : ℕ} (g : DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (appendixEAlgorithm9HadAddReject g) ≤
      2 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
  let E : (DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) → Prop :=
    fun p => g (p.1 + p.2) ≠ g p.1 + g p.2
  let S : ((DegreeHadamardQuery t 3 × DegreeHadamardQuery t 3) × ZMod 2) → Prop :=
    fun p => appendixEAlgorithm9ScAddReject g p.1.1 p.1.2 p.2
  have hHad : Probability.eventProb (appendixEAlgorithm9HadAddReject g) =
      Probability.eventProb E := by
    calc
      Probability.eventProb (appendixEAlgorithm9HadAddReject g) =
          Probability.eventProb (fun s : DegreeHadamardTestSample t 3 =>
            E ((appendixEAlgorithm9HadSamplePairEquiv t) s).1) := by
              rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1) := by
        exact appendixEAlgorithm9HadSamplePair_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9HadSamplePairCarrier t => E p.1)
      _ = Probability.eventProb E := appendixEAlgorithm9HadSamplePair_eventProb_fst E
  have hSc : Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
      appendixEAlgorithm9ScAddReject g s.R s.P3 s.s) = Probability.eventProb S := by
    calc
      Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScAddReject g s.R s.P3 s.s) =
          Probability.eventProb (fun s : AppendixEAlgorithm9HadamardSample t =>
            S ((appendixEAlgorithm9SharedP3Equiv t) s).1) := by
              rfl
      _ = Probability.eventProb (fun p : appendixEAlgorithm9SharedP3Carrier t => S p.1) := by
        exact appendixEAlgorithm9SharedP3_eventProb_comp
          (t := t) (fun p : appendixEAlgorithm9SharedP3Carrier t => S p.1)
      _ = Probability.eventProb S := appendixEAlgorithm9SharedP3_eventProb_fst S
  have hslice := eventProb_fixed_right_le_card_mul S (0 : ZMod 2)
  have hslice' : Probability.eventProb E ≤ 2 * Probability.eventProb S := by
    have hz : degreeHadamardConstantQuery t 3 0 =
        (0 : DegreeHadamardQuery t 3) := by
      apply Subtype.ext
      simp [degreeHadamardConstantQuery]
    have hneg (x : ZMod 2) : -x = x := by
      fin_cases x <;> rfl
    have hself (x : ZMod 2) : x + x = 0 := by
      calc
        x + x = x + -x := by rw [hneg]
        _ = 0 := by
          rw [← sub_eq_add_neg]
          exact sub_self x
    have hiff (a b c : ZMod 2) : a = b + c ↔ b + a = c := by
      constructor
      · intro h
        rw [h, ← add_assoc, hself]
        simp
      · intro h
        calc
          a = 0 + a := by simp
          _ = (b + b) + a := by rw [hself]
          _ = b + (b + a) := by rw [add_assoc]
          _ = b + c := by rw [h]
    calc
      Probability.eventProb E = Probability.eventProb (fun p : DegreeHadamardQuery t 3 ×
          DegreeHadamardQuery t 3 => S (p, 0)) := by
        congr 1
        funext p
        dsimp [E, S, appendixEAlgorithm9ScAddReject, appendixEAlgorithm9Sc]
        rw [hz]
        simp only [add_zero]
        simp only [sub_eq_add_neg]
        rw [hneg]
        rw [add_comm p.2 p.1]
        exact propext (by
          simpa [add_comm] using
            (not_congr (hiff (g (p.1 + p.2)) (g p.1) (g p.2))))
      _ ≤ 2 * Probability.eventProb S := by
        simpa using hslice
  calc
    Probability.eventProb (appendixEAlgorithm9HadAddReject g) = Probability.eventProb E := hHad
    _ ≤ 2 * Probability.eventProb S := hslice'
    _ = 2 * Probability.eventProb
        (fun s : AppendixEAlgorithm9HadamardSample t =>
          appendixEAlgorithm9ScAddReject g s.R s.P3 s.s) := by rw [hSc]
    _ ≤ 2 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
      gcongr
      exact Probability.eventProb_mono (fun s hs =>
        Or.inr (Or.inr (Or.inr (Or.inl hs))))

/-! ### The comparison for a fixed word -/

/-- For a fixed degree-three word `g`, HadTest rejects with probability at most twelve times the
probability that Algorithm 9's shared `SC` check rejects. The five check estimates in this file
sum to `10`; the stated constant `12` is weaker. -/
theorem appendixEAlgorithm9HadTestReject_eventProb_le_twelve_mul_shared
    {t : ℕ} (g : DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (appendixEAlgorithm9HadTestReject g) ≤
      12 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
  let A : DegreeHadamardTestSample t 3 → Prop :=
    appendixEAlgorithm9HadAddReject g
  let B : DegreeHadamardTestSample t 3 → Prop :=
    appendixEAlgorithm9HadUnitReject g
  let C : DegreeHadamardTestSample t 3 → Prop :=
    appendixEAlgorithm9HadDegreeOneReject g
  let D : DegreeHadamardTestSample t 3 → Prop :=
    fun s => appendixEAlgorithm9HadMulReject g s ⟨0, by omega⟩
  let E : DegreeHadamardTestSample t 3 → Prop :=
    fun s => appendixEAlgorithm9HadMulReject g s ⟨1, by omega⟩
  have hcases : Probability.eventProb (appendixEAlgorithm9HadTestReject g) ≤
      Probability.eventProb (fun s => A s ∨ B s ∨ C s ∨ D s ∨ E s) := by
    exact Probability.eventProb_mono (fun s hs => by
      exact (appendixEAlgorithm9HadTestReject_cases g s).mp hs)
  have hunion : Probability.eventProb (fun s => A s ∨ B s ∨ C s ∨ D s ∨ E s) ≤
      Probability.eventProb A + Probability.eventProb B + Probability.eventProb C +
        Probability.eventProb D + Probability.eventProb E := by
    calc
      Probability.eventProb (fun s => A s ∨ B s ∨ C s ∨ D s ∨ E s) ≤
          Probability.eventProb A + Probability.eventProb (fun s => B s ∨ C s ∨ D s ∨ E s) :=
        Probability.eventProb_or_le A (fun s => B s ∨ C s ∨ D s ∨ E s)
      _ ≤ Probability.eventProb A +
          (Probability.eventProb B + Probability.eventProb (fun s => C s ∨ D s ∨ E s)) := by
        gcongr
        exact Probability.eventProb_or_le B (fun s => C s ∨ D s ∨ E s)
      _ ≤ Probability.eventProb A +
          (Probability.eventProb B + (Probability.eventProb C + Probability.eventProb (fun s => D s ∨ E s))) := by
        gcongr
        exact Probability.eventProb_or_le C (fun s => D s ∨ E s)
      _ ≤ Probability.eventProb A +
          (Probability.eventProb B + (Probability.eventProb C +
            (Probability.eventProb D + Probability.eventProb E))) := by
        gcongr
        exact Probability.eventProb_or_le D E
      _ = Probability.eventProb A + Probability.eventProb B + Probability.eventProb C +
          Probability.eventProb D + Probability.eventProb E := by ring
  have hA := appendixEAlgorithm9HadAddReject_eventProb_le_two_mul_shared g
  have hB := appendixEAlgorithm9HadUnitReject_eventProb_le_four_mul_shared g
  have hC := appendixEAlgorithm9HadDegreeOneReject_eventProb_le_two_mul_shared g
  have hD := appendixEAlgorithm9HadMul0Reject_eventProb_le_shared g
  have hE := appendixEAlgorithm9HadMul1Reject_eventProb_le_shared g
  have hA' : Probability.eventProb A ≤
      2 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
    simpa [A] using hA
  have hB' : Probability.eventProb B ≤
      4 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
    simpa [B] using hB
  have hC' : Probability.eventProb C ≤
      2 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
    simpa [C] using hC
  have hD' : Probability.eventProb D ≤
      Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
    simpa [D] using hD
  have hE' : Probability.eventProb E ≤
      Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
    simpa [E] using hE
  have htotal : Probability.eventProb (fun s => A s ∨ B s ∨ C s ∨ D s ∨ E s) ≤
      12 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
    calc
      Probability.eventProb (fun s => A s ∨ B s ∨ C s ∨ D s ∨ E s) ≤
          Probability.eventProb A + Probability.eventProb B + Probability.eventProb C +
            Probability.eventProb D + Probability.eventProb E := hunion
      _ ≤ 10 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
        linarith [hA', hB', hC', hD', hE']
      _ ≤ 12 * Probability.eventProb (appendixEAlgorithm9SharedSCReject g) := by
        nlinarith [Probability.eventProb_nonneg (appendixEAlgorithm9SharedSCReject g)]
  exact hcases.trans htotal

/-- The comparison of `appendixEAlgorithm9HadTestReject_eventProb_le_twelve_mul_shared` for a
family of words `g a` indexed by a finite type `A`, with `a` uniform and independent of the
Hadamard samples. This is the form needed when the word depends on another sampled coordinate,
such as the point at which a table is read. -/
theorem appendixEAlgorithm9HadTestReject_family_eventProb_le_twelve_mul_shared
    {A : Type*} [Fintype A] [Nonempty A]
    {t : ℕ} (g : A → DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (fun p : A × DegreeHadamardTestSample t 3 =>
      appendixEAlgorithm9HadTestReject (g p.1) p.2) ≤
      12 * Probability.eventProb (fun p : A × AppendixEAlgorithm9HadamardSample t =>
        appendixEAlgorithm9SharedSCReject (g p.1) p.2) := by
  calc
    Probability.eventProb (fun p : A × DegreeHadamardTestSample t 3 =>
        appendixEAlgorithm9HadTestReject (g p.1) p.2) =
        Probability.avg (fun a : A => Probability.eventProb
          (appendixEAlgorithm9HadTestReject (g a))) :=
      Probability.eventProb_prod_eq_avg_right _
    _ ≤ Probability.avg (fun a : A => 12 * Probability.eventProb
        (appendixEAlgorithm9SharedSCReject (g a))) := by
      apply Probability.avg_le_avg
      intro a
      exact appendixEAlgorithm9HadTestReject_eventProb_le_twelve_mul_shared (g a)
    _ = 12 * Probability.avg (fun a : A => Probability.eventProb
        (appendixEAlgorithm9SharedSCReject (g a))) := by
      rw [Probability.avg_mul_left]
    _ = 12 * Probability.eventProb (fun p : A × AppendixEAlgorithm9HadamardSample t =>
        appendixEAlgorithm9SharedSCReject (g p.1) p.2) := by
      rw [Probability.eventProb_prod_eq_avg_right]

end

end
end PCP.ABSSW
