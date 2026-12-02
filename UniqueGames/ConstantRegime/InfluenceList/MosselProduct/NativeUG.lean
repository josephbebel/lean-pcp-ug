import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.Source
import UniqueGames.LongCode.Quotient.CanonicalSlice
import Games.Unique.ConstraintList

/-!
# Native folded-query Unique Game for the influence-list verifier

This file implements the native `q`-ary Unique Game implicit in the folded
long-code verifier used by the Mossel/product route.  Vertices are outer
vertices paired with quotient long-code queries; an edge samples an outer edge,
a raw source query, and its noisy target query.  The folded equality test is
rewritten as a literal additive unique constraint on `ZMod q`.

The main theorem is `nativeFoldedPermutationUG_value_eq_foldedInnerValue`: the
weighted value of this native Unique Game is exactly the existing folded verifier
value `PermutationOuter.foldedInnerValue`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem longCodeTwoFunctionEqIndicator_eq_sum_fibers
    {q R : ℕ} [NeZero q] (F₀ F₁ : LongCodeFunc q R)
    (x y : LongCodePoint q R) :
    (if F₀ x = F₁ y then (1 : ℝ) else 0)
      =
    ∑ a : LongCodeValue q,
      longCodeFiber F₀ a x * longCodeFiber F₁ a y := by
  classical
  by_cases hxy : F₀ x = F₁ y
  · rw [ite_eq_left hxy]
    rw [Finset.sum_eq_single (F₀ x)]
    · simp [longCodeFiber, hxy]
    · intro a _ha ha
      have hleft : F₀ x ≠ a := by
        simpa [eq_comm] using ha
      simp [longCodeFiber, hleft]
    · intro hnot
      simp at hnot
  · rw [ite_eq_right hxy]
    rw [Finset.sum_eq_zero]
    intro a _ha
    by_cases hleft : F₀ x = a
    · have hright : F₁ y ≠ a := by
        intro hright
        exact hxy (by rw [hleft, hright])
      simp [longCodeFiber, hleft, hright]
    · simp [longCodeFiber, hleft]

/--
For two actual long-code tables, transported fiber-partition cross acceptance is
the kernel average of their transported equality indicator.
-/
theorem longCodeTransportedPartitionCrossAcceptance_fiberPartition_eq_avg_eq
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (ρ : ℝ)
    (F₀ F₁ : LongCodeFunc q R) :
    longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ
        (longCodeFiberPartition (q := q) (R := R) F₀)
        (longCodeFiberPartition (q := q) (R := R) F₁)
      =
    Probability.avg fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          if F₀ x = F₁ (longCodePermutePoint (q := q) (R := R) π y)
          then (1 : ℝ) else 0 := by
  classical
  unfold longCodeTransportedPartitionCrossAcceptance longCodePartitionCrossAcceptance
  unfold longCodeInner longCodeNoise longCodeTransportPartition
  unfold longCodeFiberPartition longCodePermuteRealFunc
  calc
    ∑ a : LongCodeValue q,
        Probability.avg
          (fun x : LongCodePoint q R =>
            longCodeFiber F₀ a x *
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y *
                  longCodeFiber F₁ a
                    (longCodePermutePoint (q := q) (R := R) π y))
      =
        Probability.avg
          (fun x : LongCodePoint q R =>
            ∑ a : LongCodeValue q,
              longCodeFiber F₀ a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    longCodeFiber F₁ a
                      (longCodePermutePoint (q := q) (R := R) π y)) := by
          exact sum_avg_eq_avg_sum
            (f := fun a (x : LongCodePoint q R) =>
              longCodeFiber F₀ a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    longCodeFiber F₁ a
                      (longCodePermutePoint (q := q) (R := R) π y))
    _ =
        Probability.avg
          (fun x : LongCodePoint q R =>
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                ∑ a : LongCodeValue q,
                  longCodeFiber F₀ a x *
                    longCodeFiber F₁ a
                      (longCodePermutePoint (q := q) (R := R) π y)) := by
          apply avg_congr
          intro x
          calc
            ∑ a : LongCodeValue q,
                longCodeFiber F₀ a x *
                  ∑ y : LongCodePoint q R,
                    longCodeKernel (q := q) (R := R) ρ x y *
                      longCodeFiber F₁ a
                        (longCodePermutePoint (q := q) (R := R) π y)
              =
                ∑ a : LongCodeValue q,
                  ∑ y : LongCodePoint q R,
                    longCodeKernel (q := q) (R := R) ρ x y *
                      (longCodeFiber F₀ a x *
                        longCodeFiber F₁ a
                          (longCodePermutePoint (q := q) (R := R) π y)) := by
                  apply Finset.sum_congr rfl
                  intro a _ha
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro y _hy
                  ring
            _ =
                ∑ y : LongCodePoint q R,
                  ∑ a : LongCodeValue q,
                    longCodeKernel (q := q) (R := R) ρ x y *
                      (longCodeFiber F₀ a x *
                        longCodeFiber F₁ a
                          (longCodePermutePoint (q := q) (R := R) π y)) := by
                  exact Finset.sum_comm
            _ =
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    ∑ a : LongCodeValue q,
                      longCodeFiber F₀ a x *
                        longCodeFiber F₁ a
                          (longCodePermutePoint (q := q) (R := R) π y) := by
                  apply Finset.sum_congr rfl
                  intro y _hy
                  rw [← Finset.mul_sum]
    _ =
        Probability.avg
          (fun x : LongCodePoint q R =>
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                if F₀ x = F₁ (longCodePermutePoint (q := q) (R := R) π y)
                then (1 : ℝ) else 0) := by
          apply avg_congr
          intro x
          apply Finset.sum_congr rfl
          intro y _hy
          rw [← longCodeTwoFunctionEqIndicator_eq_sum_fibers
            (q := q) (R := R) F₀ F₁ x
            (longCodePermutePoint (q := q) (R := R) π y)]

section
open UniqueGames.PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

@[simp]
theorem _root_.UniqueGames.PermutationOuter.longCodeShiftQuotientToCanonicalSlice_mk
    {q : ℕ} [NeZero q] (x : LongCodePoint q R) :
    longCodeShiftQuotientToCanonicalSlice
        (Quotient.mk (longCodeConstShiftSetoid q R) x)
      =
    longCodeNormalizePoint (q := q) (R := R) x := by
  rfl

/-- Native folded-query vertices: an outer vertex and a shift-quotient long-code query. -/
abbrev _root_.UniqueGames.PermutationOuter.NativeFoldedVertex (q : ℕ) [NeZero q] :=
  G.V × LongCodeShiftQuotient q R

section

instance _root_.UniqueGames.PermutationOuter.NativeFoldedVertex.instFintype {q : ℕ} [NeZero q] :
    Fintype (G.NativeFoldedVertex q) :=
  Fintype.ofEquiv (G.V × LongCodeCanonicalSlice q R)
    ((Equiv.prodCongr (Equiv.refl G.V)
      (longCodeShiftQuotientEquivCanonicalSlice (q := q) (R := R))).symm)

end

/-- Native folded-query samples: an outer edge, source query, and noisy target query. -/
abbrev _root_.UniqueGames.PermutationOuter.NativeFoldedEdge (q : ℕ) [NeZero q] :=
  G.E × LongCodePoint q R × LongCodePoint q R

/-- Source endpoint of a native folded-query sample. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedEdgeSrc
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    G.NativeFoldedVertex q :=
  (G.source s.1, Quotient.mk (longCodeConstShiftSetoid q R) s.2.1)

/-- Target endpoint of a native folded-query sample. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedEdgeTgt
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    G.NativeFoldedVertex q :=
  (G.target s.1,
    Quotient.mk (longCodeConstShiftSetoid q R)
      (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2))

/-- Additive offset of the unique constraint induced by the sampled equality test. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedEdgeOffset
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    LongCodeValue q :=
  longCodeLiteralConstraintOffset (q := q) (R := R) s.2.1
    (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)

/-- The additive permutation `a ↦ a - c` on `ZMod q`. -/
def _root_.UniqueGames.PermutationOuter.subValueEquiv {q : ℕ} [NeZero q] (c : LongCodeValue q) :
    Equiv.Perm (LongCodeValue q) where
  toFun z := z - c
  invFun z := z + c
  left_inv z := by
    simp [sub_eq_add_neg, add_comm]
  right_inv z := by
    simp [sub_eq_add_neg, add_comm]

@[simp]
theorem _root_.UniqueGames.PermutationOuter.subValueEquiv_apply {q : ℕ} [NeZero q]
    (c z : LongCodeValue q) :
    subValueEquiv (q := q) c z = z - c :=
  rfl

/-- Weight of one native folded-query sample. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedEdgeWeight
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeFoldedEdge q) : NNReal :=
  ⟨longCodeKernel (q := q) (R := R) ρ s.2.1 s.2.2 *
      (Fintype.card G.E : ℝ)⁻¹ *
      (Fintype.card (LongCodePoint q R) : ℝ)⁻¹,
    by
      exact mul_nonneg
        (mul_nonneg (longCodeKernel_nonneg_of_unitInterval hρ s.2.1 s.2.2)
          (inv_nonneg.mpr (by positivity)))
        (inv_nonneg.mpr (by positivity))⟩

@[simp]
theorem _root_.UniqueGames.PermutationOuter.nativeFoldedEdgeWeight_coe
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeFoldedEdge q) :
    (nativeFoldedEdgeWeight (G := G) hρ s : ℝ) =
      longCodeKernel (q := q) (R := R) ρ s.2.1 s.2.2 *
        (Fintype.card G.E : ℝ)⁻¹ *
        (Fintype.card (LongCodePoint q R) : ℝ)⁻¹ :=
  rfl

/-- The native folded-query edge weights are a probability distribution. -/
theorem _root_.UniqueGames.PermutationOuter.nativeFoldedEdgeWeight_sum_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ s : G.NativeFoldedEdge q,
      (nativeFoldedEdgeWeight (G := G) hρ s : ℝ)) = 1 := by
  classical
  let cE : ℝ := (Fintype.card G.E : ℝ)⁻¹
  let cX : ℝ := (Fintype.card (LongCodePoint q R) : ℝ)⁻¹
  have hcardE : (Fintype.card G.E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G.E ≠ 0)
  have hcardX : (Fintype.card (LongCodePoint q R) : ℝ) ≠ 0 := by
    exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (LongCodePoint q R) ≠ 0)
  calc
    ∑ s : G.NativeFoldedEdge q,
        (nativeFoldedEdgeWeight (G := G) hρ s : ℝ)
      =
        ∑ e : G.E,
          ∑ x : LongCodePoint q R,
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y * cE * cX := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro e _he
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro x _hx
          apply Finset.sum_congr rfl
          intro y _hy
          rw [nativeFoldedEdgeWeight_coe]
    _ =
        ∑ e : G.E, ∑ x : LongCodePoint q R, cE * cX := by
          apply Finset.sum_congr rfl
          intro e _he
          apply Finset.sum_congr rfl
          intro x _hx
          calc
            ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y * cE * cX
              =
                (∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y) * cE * cX := by
                  rw [← Finset.sum_mul]
                  congr 1
                  rw [← Finset.sum_mul]
            _ = cE * cX := by
                  rw [sum_longCodeKernel_eq_one (q := q) (R := R) ρ x]
                  ring_nf
    _ = ∑ e : G.E, cE := by
          apply Finset.sum_congr rfl
          intro e _he
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          dsimp [cX]
          field_simp [hcardX]
    _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          dsimp [cE]
          field_simp [hcardE]

/-- The native folded-query Unique Game sampled by one influence-list edge test. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedPermutationUG
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG (G.NativeFoldedVertex q) (LongCodeValue q) (G.NativeFoldedEdge q) where
  src := G.nativeFoldedEdgeSrc
  tgt := G.nativeFoldedEdgeTgt
  π s := subValueEquiv (q := q) (G.nativeFoldedEdgeOffset s)
  w := nativeFoldedEdgeWeight (G := G) hρ

theorem _root_.UniqueGames.PermutationOuter.nativeFoldedPermutationUG_tot_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((G.nativeFoldedPermutationUG (q := q) hρ).tot : ℝ) = 1 := by
  dsimp [nativeFoldedPermutationUG, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  exact G.nativeFoldedEdgeWeight_sum_eq_one hρ

/-- Folded proof family induced by a native folded-query UG labeling. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedUGLabelingToProofFamily
    {q : ℕ} [NeZero q]
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    G.FoldedProofFamily q where
  table v :=
    longCodeQuotientLabelToFolded (q := q) (R := R)
      (fun z : LongCodeShiftQuotient q R => ℓ (v, z))
  folded v :=
    longCodeQuotientLabelToFolded_folded (q := q) (R := R)
      (fun z : LongCodeShiftQuotient q R => ℓ (v, z))

/-- A folded proof family restricted to quotient-query variables. -/
def _root_.UniqueGames.PermutationOuter.foldedProofFamilyToNativeFoldedUGLabeling
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.NativeFoldedVertex q → LongCodeValue q :=
  fun vz =>
    longCodeFoldedToQuotientLabel (q := q) (R := R)
      (F.table vz.1) (F.folded vz.1) vz.2

/-- The native labeling extracted from a folded proof reconstructs the same folded tables. -/
theorem _root_.UniqueGames.PermutationOuter.nativeFoldedUGLabelingToProofFamily_leftInverse
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    (G.nativeFoldedUGLabelingToProofFamily
        (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)).table
      =
    F.table := by
  funext v
  exact longCodeQuotientLabel_leftInverse (q := q) (R := R)
    (F.table v) (F.folded v)

/--
For each sampled equality test, native UG satisfaction is exactly equality of
the two induced folded-table evaluations.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeFoldedEdge_accept_iff_folded_eq
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    (G.nativeFoldedPermutationUG (q := q) hρ).sat ℓ s
      ↔
    (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).table (G.source s.1) s.2.1
      =
    (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).table (G.target s.1)
      (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2) := by
  constructor
  · intro hsat
    have hquot :
        ℓ (G.source s.1, Quotient.mk (longCodeConstShiftSetoid q R) s.2.1)
          =
        ℓ (G.target s.1,
              Quotient.mk (longCodeConstShiftSetoid q R)
                (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2))
          + G.nativeFoldedEdgeOffset s := by
      dsimp [Games.Unique.UG.sat, nativeFoldedPermutationUG, nativeFoldedEdgeSrc,
        nativeFoldedEdgeTgt, nativeFoldedEdgeOffset] at hsat
      dsimp [nativeFoldedEdgeOffset]
      rw [hsat]
      abel
    exact
      (longCodeQuotientLabelToFolded_eq_iff (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.source s.1, z))
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.target s.1, z))
        s.2.1
        (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)).2 hquot
  · intro heq
    have hquot :=
      (longCodeQuotientLabelToFolded_eq_iff (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.source s.1, z))
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.target s.1, z))
        s.2.1
        (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)).1 heq
    dsimp [Games.Unique.UG.sat, nativeFoldedPermutationUG, nativeFoldedEdgeSrc,
      nativeFoldedEdgeTgt, nativeFoldedEdgeOffset]
    rw [hquot]
    abel

/-- Satisfaction indicator for the native folded-query UG. -/
def _root_.UniqueGames.PermutationOuter.nativeFoldedUGSatIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) : ℝ := by
  classical
  exact if (G.nativeFoldedPermutationUG (q := q) hρ).sat ℓ s then 1 else 0

theorem _root_.UniqueGames.PermutationOuter.nativeFoldedUGSatIndicator_eq_eqIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    G.nativeFoldedUGSatIndicator (q := q) hρ ℓ s
      =
    if (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).table (G.source s.1) s.2.1
        =
        (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).table (G.target s.1)
          (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)
      then (1 : ℝ) else 0 := by
  classical
  by_cases hsat : (G.nativeFoldedPermutationUG (q := q) hρ).sat ℓ s
  · have heq := (G.nativeFoldedEdge_accept_iff_folded_eq (q := q) hρ ℓ s).mp hsat
    simp [nativeFoldedUGSatIndicator, hsat, heq]
  · have hne :
        (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).table (G.source s.1) s.2.1
          ≠
        (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ).table (G.target s.1)
          (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2) := by
      intro heq
      exact hsat ((G.nativeFoldedEdge_accept_iff_folded_eq (q := q) hρ ℓ s).mpr heq)
    simp [nativeFoldedUGSatIndicator, hsat, hne]

theorem _root_.UniqueGames.PermutationOuter.nativeFoldedPermutationUG_satWeight_coe_eq_sum_weight_mul_indicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    ((G.nativeFoldedPermutationUG (q := q) hρ).satWeight ℓ : ℝ)
      =
    ∑ s : G.NativeFoldedEdge q,
      ((G.nativeFoldedPermutationUG (q := q) hρ).w s : ℝ) *
        G.nativeFoldedUGSatIndicator (q := q) hρ ℓ s := by
  classical
  unfold Games.Unique.UG.satWeight nativeFoldedUGSatIndicator
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  by_cases hsat : (G.nativeFoldedPermutationUG (q := q) hρ).sat ℓ s
  · simp [hsat]
  · simp [hsat]

/--
The native folded-query Unique Game has exactly the same value as the existing
folded verifier average.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeFoldedPermutationUG_value_eq_foldedInnerValue
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    (G.nativeFoldedPermutationUG (q := q) hρ).val ℓ
      =
    G.foldedInnerValue (q := q) ρ
      (G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ) := by
  classical
  let H := G.nativeFoldedPermutationUG (q := q) hρ
  let F := G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
  have htot : (H.tot : ℝ) = 1 := by
    exact G.nativeFoldedPermutationUG_tot_eq_one (q := q) hρ
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  calc
    H.val ℓ
        = ((H.satWeight ℓ : ℝ) / (H.tot : ℝ)) := by
          exact Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos
    _ = (H.satWeight ℓ : ℝ) := by
          rw [htot, div_one]
    _ =
        ∑ s : G.NativeFoldedEdge q,
          (H.w s : ℝ) * G.nativeFoldedUGSatIndicator (q := q) hρ ℓ s := by
          exact G.nativeFoldedPermutationUG_satWeight_coe_eq_sum_weight_mul_indicator
            (q := q) hρ ℓ
    _ =
        ∑ s : G.NativeFoldedEdge q,
          longCodeKernel (q := q) (R := R) ρ s.2.1 s.2.2 *
              (Fintype.card G.E : ℝ)⁻¹ *
              (Fintype.card (LongCodePoint q R) : ℝ)⁻¹ *
            (if F.table (G.source s.1) s.2.1 =
                F.table (G.target s.1)
                  (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)
              then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro s _hs
          dsimp [H, nativeFoldedPermutationUG]
          rw [nativeFoldedUGSatIndicator_eq_eqIndicator (G := G) (q := q) hρ ℓ s]
    _ =
        Probability.avg fun e : G.E =>
          Probability.avg fun x : LongCodePoint q R =>
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                if F.table (G.source e) x =
                    F.table (G.target e)
                      (longCodePermutePoint (q := q) (R := R) (G.perm e) y)
                then (1 : ℝ) else 0 := by
          unfold Probability.avg
          simp [Fintype.sum_prod_type, div_eq_mul_inv, Finset.mul_sum,
            mul_assoc, mul_left_comm, mul_comm]
    _ =
        G.foldedInnerValue (q := q) ρ F := by
          unfold foldedInnerValue innerValue
          symm
          apply avg_congr
          intro e
          exact longCodeTransportedPartitionCrossAcceptance_fiberPartition_eq_avg_eq
            (q := q) (R := R) (G.perm e) ρ
            (F.table (G.source e)) (F.table (G.target e))

/-- Folded verifier value only depends on the folded tables, not on proof fields. -/
theorem _root_.UniqueGames.PermutationOuter.foldedInnerValue_congr_table
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (F₀ F₁ : G.FoldedProofFamily q)
    (h : F₀.table = F₁.table) :
    G.foldedInnerValue (q := q) ρ F₀ =
      G.foldedInnerValue (q := q) ρ F₁ := by
  cases F₀ with
  | mk table₀ folded₀ =>
      cases F₁ with
      | mk table₁ folded₁ =>
          dsimp at h
          subst table₁
          rfl

/--
If a folded proof family is restricted to native quotient-query labels and then
evaluated as a native Unique Game labeling, its value is exactly the original
folded verifier value.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeFoldedPermutationUG_value_of_foldedProofFamily
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : G.FoldedProofFamily q) :
    (G.nativeFoldedPermutationUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)
      =
    G.foldedInnerValue (q := q) ρ F := by
  calc
    (G.nativeFoldedPermutationUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)
        =
      G.foldedInnerValue (q := q) ρ
        (G.nativeFoldedUGLabelingToProofFamily
          (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)) := by
          exact G.nativeFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F)
    _ = G.foldedInnerValue (q := q) ρ F := by
          exact G.foldedInnerValue_congr_table
            (q := q) (ρ := ρ)
            (G.nativeFoldedUGLabelingToProofFamily
              (q := q) (G.foldedProofFamilyToNativeFoldedUGLabeling (q := q) F))
            F
            (G.nativeFoldedUGLabelingToProofFamily_leftInverse (q := q) F)

/-- Native folded-query vertices using the concrete canonical slice `x 0 = 0`. -/
abbrev _root_.UniqueGames.PermutationOuter.NativeCanonicalFoldedVertex (q : ℕ) [NeZero q] :=
  G.V × LongCodeCanonicalSlice q R

/-- Source endpoint of a native canonical folded-query sample. -/
def _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedEdgeSrc
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    G.NativeCanonicalFoldedVertex q :=
  (G.source s.1, longCodeNormalizePoint (q := q) (R := R) s.2.1)

/-- Target endpoint of a native canonical folded-query sample. -/
def _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedEdgeTgt
    {q : ℕ} [NeZero q] (s : G.NativeFoldedEdge q) :
    G.NativeCanonicalFoldedVertex q :=
  (G.target s.1,
    longCodeNormalizePoint (q := q) (R := R)
      (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2))

/-- The canonical-slice native folded-query Unique Game. -/
def _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedPermutationUG
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG (G.NativeCanonicalFoldedVertex q) (LongCodeValue q) (G.NativeFoldedEdge q) where
  src := G.nativeCanonicalFoldedEdgeSrc
  tgt := G.nativeCanonicalFoldedEdgeTgt
  π s := subValueEquiv (q := q) (G.nativeFoldedEdgeOffset s)
  w := nativeFoldedEdgeWeight (G := G) hρ

theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedPermutationUG_tot_eq_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((G.nativeCanonicalFoldedPermutationUG (q := q) hρ).tot : ℝ) = 1 := by
  dsimp [nativeCanonicalFoldedPermutationUG, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  exact G.nativeFoldedEdgeWeight_sum_eq_one hρ

/-- Folded proof family induced by a canonical-slice native UG labeling. -/
def _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedUGLabelingToProofFamily
    {q : ℕ} [NeZero q]
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q) :
    G.FoldedProofFamily q where
  table v :=
    longCodeQuotientLabelToFolded (q := q) (R := R)
      (fun z : LongCodeShiftQuotient q R =>
        ℓ (v, longCodeShiftQuotientToCanonicalSlice z))
  folded v :=
    longCodeQuotientLabelToFolded_folded (q := q) (R := R)
      (fun z : LongCodeShiftQuotient q R =>
        ℓ (v, longCodeShiftQuotientToCanonicalSlice z))

/-- A folded proof family restricted to canonical-query variables. -/
def _root_.UniqueGames.PermutationOuter.foldedProofFamilyToNativeCanonicalFoldedUGLabeling
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.NativeCanonicalFoldedVertex q → LongCodeValue q :=
  fun vz =>
    longCodeFoldedToQuotientLabel (q := q) (R := R)
      (F.table vz.1) (F.folded vz.1)
      (longCodeCanonicalSliceToShiftQuotient vz.2)

/-- The canonical labeling extracted from a folded proof reconstructs the same folded tables. -/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedUGLabelingToProofFamily_leftInverse
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    (G.nativeCanonicalFoldedUGLabelingToProofFamily
        (q := q) (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F)).table
      =
    F.table := by
  funext v x
  change
    longCodeQuotientLabelToFolded (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          longCodeFoldedToQuotientLabel (q := q) (R := R)
            (F.table v) (F.folded v)
            (longCodeCanonicalSliceToShiftQuotient
              (longCodeShiftQuotientToCanonicalSlice z))) x
      =
    F.table v x
  have hlabels :
      (fun z : LongCodeShiftQuotient q R =>
          longCodeFoldedToQuotientLabel (q := q) (R := R)
            (F.table v) (F.folded v)
            (longCodeCanonicalSliceToShiftQuotient
              (longCodeShiftQuotientToCanonicalSlice z)))
        =
      longCodeFoldedToQuotientLabel (q := q) (R := R)
        (F.table v) (F.folded v) := by
    funext z
    rw [longCodeCanonicalSliceToShiftQuotient_toCanonicalSlice]
  rw [hlabels]
  exact congrFun
    (longCodeQuotientLabel_leftInverse (q := q) (R := R)
      (F.table v) (F.folded v)) x

/-- Two folded proof families are equal once their tables are equal. -/
theorem _root_.UniqueGames.PermutationOuter.foldedProofFamily_ext_table
    {q : ℕ} [NeZero q] {F F' : G.FoldedProofFamily q}
    (h : F.table = F'.table) :
    F = F' := by
  cases F with
  | mk table folded =>
    cases F' with
    | mk table' folded' =>
      cases h
      congr

/-- Reconstructing a canonical labeling from its induced folded proof gives the same labeling. -/
theorem _root_.UniqueGames.PermutationOuter.foldedProofFamilyToNativeCanonicalFoldedUGLabeling_rightInverse
    {q : ℕ} [NeZero q]
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q) :
    G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling
        (q := q) (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ)
      =
    ℓ := by
  funext vz
  rcases vz with ⟨v, z⟩
  have hright :=
    congrFun
      (longCodeQuotientLabel_rightInverse (q := q) (R := R)
        (fun zq : LongCodeShiftQuotient q R =>
          ℓ (v, longCodeShiftQuotientToCanonicalSlice zq)))
      (longCodeCanonicalSliceToShiftQuotient z)
  calc
    G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling
        (q := q) (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ) (v, z)
        =
      (fun zq : LongCodeShiftQuotient q R =>
          ℓ (v, longCodeShiftQuotientToCanonicalSlice zq))
        (longCodeCanonicalSliceToShiftQuotient z) := by
        simpa [foldedProofFamilyToNativeCanonicalFoldedUGLabeling,
          nativeCanonicalFoldedUGLabelingToProofFamily] using hright
    _ = ℓ (v, z) := by
        simp [longCodeShiftQuotientToCanonicalSlice_toShiftQuotient]

/--
Folded proof families are exactly assignments to the canonical folded-query
variables.  This is the family-level version of the canonical-slice equivalence
for one folded long-code table.
-/
def _root_.UniqueGames.PermutationOuter.foldedProofFamilyEquivNativeCanonicalFoldedUGLabeling
    {q : ℕ} [NeZero q] :
    G.FoldedProofFamily q ≃ (G.NativeCanonicalFoldedVertex q → LongCodeValue q) where
  toFun := G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q)
  invFun := G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q)
  left_inv F := by
    exact G.foldedProofFamily_ext_table
      (G.nativeCanonicalFoldedUGLabelingToProofFamily_leftInverse (q := q) F)
  right_inv := G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling_rightInverse (q := q)

/--
Each canonical folded-query edge uses a bijective alphabet map.  This records
the "unique" part of the native Unique Game construction, since the map is the
additive permutation `a ↦ a - offset`.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedPermutationUG_edgeMap_bijective
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : G.NativeFoldedEdge q) :
    Function.Bijective ((G.nativeCanonicalFoldedPermutationUG (q := q) hρ).π s) := by
  dsimp [nativeCanonicalFoldedPermutationUG]
  exact (subValueEquiv (q := q) (G.nativeFoldedEdgeOffset s)).bijective

/--
The canonical native edge is the literal q-ary unique constraint determined by
the sampled folded equality test: the target canonical-query label is the
source canonical-query label minus the sampled shift offset.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedEdge_sat_iff_label_eq_sub_offset
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).sat ℓ s
      ↔
    ℓ (G.nativeCanonicalFoldedEdgeTgt s)
      =
    ℓ (G.nativeCanonicalFoldedEdgeSrc s) - G.nativeFoldedEdgeOffset s := by
  simp [Games.Unique.UG.sat, nativeCanonicalFoldedPermutationUG]

/--
Expanded base-coordinate form of the canonical native edge constraint.  If the
sample compares `x` to `y`, transported to the target coordinates, then the
canonical target label is the canonical source label plus `x 0 - y 0`.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedEdge_sat_iff_label_eq_baseCoordDiff
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).sat ℓ s
      ↔
    ℓ (G.target s.1,
        longCodeNormalizePoint (q := q) (R := R)
          (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2))
      =
    ℓ (G.source s.1, longCodeNormalizePoint (q := q) (R := R) s.2.1)
      + s.2.1 0
      - (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2) 0 := by
  rw [G.nativeCanonicalFoldedEdge_sat_iff_label_eq_sub_offset (q := q) hρ ℓ s]
  dsimp [nativeCanonicalFoldedEdgeSrc, nativeCanonicalFoldedEdgeTgt,
    nativeFoldedEdgeOffset, longCodeLiteralConstraintOffset]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    rw [h]
    abel

/--
For each sampled equality test, canonical native UG satisfaction is exactly
equality of the two induced folded-table evaluations.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedEdge_accept_iff_folded_eq
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).sat ℓ s
      ↔
    (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ).table
        (G.source s.1) s.2.1
      =
    (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ).table
        (G.target s.1)
        (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2) := by
  constructor
  · intro hsat
    have hquot :
        ℓ (G.source s.1, longCodeNormalizePoint (q := q) (R := R) s.2.1)
          =
        ℓ (G.target s.1,
            longCodeNormalizePoint (q := q) (R := R)
              (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2))
          + G.nativeFoldedEdgeOffset s := by
      dsimp [Games.Unique.UG.sat, nativeCanonicalFoldedPermutationUG,
        nativeCanonicalFoldedEdgeSrc, nativeCanonicalFoldedEdgeTgt,
        nativeFoldedEdgeOffset] at hsat
      dsimp [nativeFoldedEdgeOffset]
      rw [hsat]
      abel
    exact
      (longCodeQuotientLabelToFolded_eq_iff (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.source s.1, longCodeShiftQuotientToCanonicalSlice z))
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.target s.1, longCodeShiftQuotientToCanonicalSlice z))
        s.2.1
        (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)).2
        (by simpa [nativeFoldedEdgeOffset] using hquot)
  · intro heq
    have hquot :=
      (longCodeQuotientLabelToFolded_eq_iff (q := q) (R := R)
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.source s.1, longCodeShiftQuotientToCanonicalSlice z))
        (fun z : LongCodeShiftQuotient q R =>
          ℓ (G.target s.1, longCodeShiftQuotientToCanonicalSlice z))
        s.2.1
        (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)).1 heq
    dsimp [Games.Unique.UG.sat, nativeCanonicalFoldedPermutationUG,
      nativeCanonicalFoldedEdgeSrc, nativeCanonicalFoldedEdgeTgt,
      nativeFoldedEdgeOffset]
    have hquot' :
        ℓ (G.source s.1, longCodeNormalizePoint (q := q) (R := R) s.2.1)
          =
        ℓ (G.target s.1,
            longCodeNormalizePoint (q := q) (R := R)
              (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2))
          +
            longCodeLiteralConstraintOffset (q := q) (R := R) s.2.1
              (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2) := by
      simpa using hquot
    rw [hquot']
    abel

/-- Satisfaction indicator for the canonical native folded-query UG. -/
def _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedUGSatIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) : ℝ := by
  classical
  exact if (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).sat ℓ s then 1 else 0

theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedUGSatIndicator_eq_eqIndicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q)
    (s : G.NativeFoldedEdge q) :
    G.nativeCanonicalFoldedUGSatIndicator (q := q) hρ ℓ s
      =
    if (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ).table
        (G.source s.1) s.2.1
        =
        (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ).table
          (G.target s.1)
          (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)
      then (1 : ℝ) else 0 := by
  classical
  by_cases hsat : (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).sat ℓ s
  · have heq := (G.nativeCanonicalFoldedEdge_accept_iff_folded_eq
      (q := q) hρ ℓ s).mp hsat
    simp [nativeCanonicalFoldedUGSatIndicator, hsat, heq]
  · have hne :
        (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ).table
          (G.source s.1) s.2.1
          ≠
        (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ).table
          (G.target s.1)
          (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2) := by
      intro heq
      exact hsat
        ((G.nativeCanonicalFoldedEdge_accept_iff_folded_eq (q := q) hρ ℓ s).mpr heq)
    simp [nativeCanonicalFoldedUGSatIndicator, hsat, hne]

theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedPermutationUG_satWeight_coe_eq_sum_weight_mul_indicator
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q) :
    ((G.nativeCanonicalFoldedPermutationUG (q := q) hρ).satWeight ℓ : ℝ)
      =
    ∑ s : G.NativeFoldedEdge q,
      ((G.nativeCanonicalFoldedPermutationUG (q := q) hρ).w s : ℝ) *
        G.nativeCanonicalFoldedUGSatIndicator (q := q) hρ ℓ s := by
  classical
  unfold Games.Unique.UG.satWeight nativeCanonicalFoldedUGSatIndicator
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  by_cases hsat : (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).sat ℓ s
  · simp [hsat]
  · simp [hsat]

/--
The canonical-slice native Unique Game has exactly the same value as the folded
verifier average.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ : G.NativeCanonicalFoldedVertex q → LongCodeValue q) :
    (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val ℓ
      =
    G.foldedInnerValue (q := q) ρ
      (G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ) := by
  classical
  let H := G.nativeCanonicalFoldedPermutationUG (q := q) hρ
  let F := G.nativeCanonicalFoldedUGLabelingToProofFamily (q := q) ℓ
  have htot : (H.tot : ℝ) = 1 := by
    exact G.nativeCanonicalFoldedPermutationUG_tot_eq_one (q := q) hρ
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  calc
    H.val ℓ
        = ((H.satWeight ℓ : ℝ) / (H.tot : ℝ)) := by
          exact Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos
    _ = (H.satWeight ℓ : ℝ) := by
          rw [htot, div_one]
    _ =
        ∑ s : G.NativeFoldedEdge q,
          (H.w s : ℝ) * G.nativeCanonicalFoldedUGSatIndicator (q := q) hρ ℓ s := by
          exact G.nativeCanonicalFoldedPermutationUG_satWeight_coe_eq_sum_weight_mul_indicator
            (q := q) hρ ℓ
    _ =
        ∑ s : G.NativeFoldedEdge q,
          longCodeKernel (q := q) (R := R) ρ s.2.1 s.2.2 *
              (Fintype.card G.E : ℝ)⁻¹ *
              (Fintype.card (LongCodePoint q R) : ℝ)⁻¹ *
            (if F.table (G.source s.1) s.2.1 =
                F.table (G.target s.1)
                  (longCodePermutePoint (q := q) (R := R) (G.perm s.1) s.2.2)
              then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro s _hs
          dsimp [H, nativeCanonicalFoldedPermutationUG]
          rw [nativeCanonicalFoldedUGSatIndicator_eq_eqIndicator
            (G := G) (q := q) hρ ℓ s]
    _ =
        Probability.avg fun e : G.E =>
          Probability.avg fun x : LongCodePoint q R =>
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                if F.table (G.source e) x =
                    F.table (G.target e)
                      (longCodePermutePoint (q := q) (R := R) (G.perm e) y)
                then (1 : ℝ) else 0 := by
          unfold Probability.avg
          simp [Fintype.sum_prod_type, div_eq_mul_inv, Finset.mul_sum,
            mul_assoc, mul_left_comm, mul_comm]
    _ =
        G.foldedInnerValue (q := q) ρ F := by
          unfold foldedInnerValue innerValue
          symm
          apply avg_congr
          intro e
          exact longCodeTransportedPartitionCrossAcceptance_fiberPartition_eq_avg_eq
            (q := q) (R := R) (G.perm e) ρ
            (F.table (G.source e)) (F.table (G.target e))

/--
Restricting a folded proof to canonical-query labels and evaluating the
canonical native Unique Game recovers the original folded verifier value.
-/
theorem _root_.UniqueGames.PermutationOuter.nativeCanonicalFoldedPermutationUG_value_of_foldedProofFamily
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : G.FoldedProofFamily q) :
    (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F)
      =
    G.foldedInnerValue (q := q) ρ F := by
  calc
    (G.nativeCanonicalFoldedPermutationUG (q := q) hρ).val
        (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F)
        =
      G.foldedInnerValue (q := q) ρ
        (G.nativeCanonicalFoldedUGLabelingToProofFamily
          (q := q) (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F)) := by
          exact G.nativeCanonicalFoldedPermutationUG_value_eq_foldedInnerValue
            (q := q) hρ (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F)
    _ = G.foldedInnerValue (q := q) ρ F := by
          exact G.foldedInnerValue_congr_table
            (q := q) (ρ := ρ)
            (G.nativeCanonicalFoldedUGLabelingToProofFamily
              (q := q) (G.foldedProofFamilyToNativeCanonicalFoldedUGLabeling (q := q) F))
            F
            (G.nativeCanonicalFoldedUGLabelingToProofFamily_leftInverse (q := q) F)

end

end

end UniqueGames.ConstantRegime
