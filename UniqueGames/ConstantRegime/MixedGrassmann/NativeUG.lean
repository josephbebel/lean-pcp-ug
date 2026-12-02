import UniqueGames.ConstantRegime.MixedGrassmann.FinalRoute.SingletonF2

/-!
# Native mixed-Grassmann Unique Games packaging

This file packages the abstract three-component `MixedGrassmannUG` value surface as an actual
finite `Games.Unique.UG`.  The native game keeps left consistency, right consistency, and projection edges
as a disjoint sum; the inter/fiber split remains external bookkeeping supplied by later proofs.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace LeftConsistencyEdge

variable (E : Type*)

/-- A left-consistency wrapper is definitionally just its underlying edge. -/
def equiv : LeftConsistencyEdge E ≃ E where
  toFun e := e.edge
  invFun e := ⟨e⟩
  left_inv e := by
    cases e
    rfl
  right_inv e := by
    rfl

instance instFintype [Fintype E] : Fintype (LeftConsistencyEdge E) :=
  Fintype.ofEquiv E (equiv E).symm

end LeftConsistencyEdge

namespace RightConsistencyEdge

variable (E : Type*)

/-- A right-consistency wrapper is definitionally just its underlying edge. -/
def equiv : RightConsistencyEdge E ≃ E where
  toFun e := e.edge
  invFun e := ⟨e⟩
  left_inv e := by
    cases e
    rfl
  right_inv e := by
    rfl

instance instFintype [Fintype E] : Fintype (RightConsistencyEdge E) :=
  Fintype.ofEquiv E (equiv E).symm

end RightConsistencyEdge

namespace ProjectionEdge

variable (E : Type*)

/-- A projection wrapper is definitionally just its underlying edge. -/
def equiv : ProjectionEdge E ≃ E where
  toFun e := e.edge
  invFun e := ⟨e⟩
  left_inv e := by
    cases e
    rfl
  right_inv e := by
    rfl

instance instFintype [Fintype E] : Fintype (ProjectionEdge E) :=
  Fintype.ofEquiv E (equiv E).symm

end ProjectionEdge

/--
The public native mixed-Grassmann game obtained by scaling and disjoint-summing the three
component Unique Games.  The component games share a vertex and label alphabet, but use separate
edge families for left consistency, right consistency, and projection checks.
-/
def nativeMixedGrassmannUG
    {V Label Left Right Projection : Type*}
    (wL wR wP : NNReal)
    (leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left))
    (rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right))
    (projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)) :
    Games.Unique.UG V Label (MixedGrassmannEdge Left Right Projection) where
  src
    | Sum.inl e => leftGame.src e
    | Sum.inr (Sum.inl e) => rightGame.src e
    | Sum.inr (Sum.inr e) => projectionGame.src e
  tgt
    | Sum.inl e => leftGame.tgt e
    | Sum.inr (Sum.inl e) => rightGame.tgt e
    | Sum.inr (Sum.inr e) => projectionGame.tgt e
  π
    | Sum.inl e => leftGame.π e
    | Sum.inr (Sum.inl e) => rightGame.π e
    | Sum.inr (Sum.inr e) => projectionGame.π e
  w
    | Sum.inl e => wL * leftGame.w e
    | Sum.inr (Sum.inl e) => wR * rightGame.w e
    | Sum.inr (Sum.inr e) => wP * projectionGame.w e

theorem nativeMixedGrassmannUG_tot_coe
    {V Label Left Right Projection : Type*}
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    (wL wR wP : NNReal)
    (leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left))
    (rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right))
    (projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)) :
    ((nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).tot : ℝ) =
      (wL : ℝ) * (leftGame.tot : ℝ) +
        (wR : ℝ) * (rightGame.tot : ℝ) +
          (wP : ℝ) * (projectionGame.tot : ℝ) := by
  classical
  simp [nativeMixedGrassmannUG, Games.Unique.UG.tot, MixedGrassmannEdge,
    Finset.mul_sum]
  ring

theorem nativeMixedGrassmannUG_tot_eq_one
    {V Label Left Right Projection : Type*}
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    {wL wR wP : NNReal}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (hweights : (wL : ℝ) + (wR : ℝ) + (wP : ℝ) = 1) :
    ((nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).tot : ℝ) = 1 := by
  rw [nativeMixedGrassmannUG_tot_coe]
  nlinarith

theorem nativeMixedGrassmannUG_satWeight_coe
    {V Label Left Right Projection : Type*}
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    (wL wR wP : NNReal)
    (leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left))
    (rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right))
    (projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection))
    (ℓ : V → Label) :
    ((nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).satWeight ℓ : ℝ) =
      (wL : ℝ) * (leftGame.satWeight ℓ : ℝ) +
        (wR : ℝ) * (rightGame.satWeight ℓ : ℝ) +
          (wP : ℝ) * (projectionGame.satWeight ℓ : ℝ) := by
  classical
  have hsatLeft (x : LeftConsistencyEdge Left) :
      (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).sat
          ℓ (Sum.inl x) =
        leftGame.sat ℓ x := by
    rfl
  have hsatRight (x : RightConsistencyEdge Right) :
      (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).sat
          ℓ (Sum.inr (Sum.inl x)) =
        rightGame.sat ℓ x := by
    rfl
  have hsatProjection (x : ProjectionEdge Projection) :
      (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).sat
          ℓ (Sum.inr (Sum.inr x)) =
        projectionGame.sat ℓ x := by
    rfl
  have hleft :
      (∑ x : LeftConsistencyEdge Left,
          ↑(if leftGame.sat ℓ x
            then wL * leftGame.w x else 0 : NNReal)) =
        ∑ x : LeftConsistencyEdge Left,
          (wL : ℝ) *
            ↑(if leftGame.sat ℓ x
              then leftGame.w x else 0 : NNReal) := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    by_cases h : leftGame.sat ℓ x
    · simp [h]
    · simp [h]
  have hright :
      (∑ x : RightConsistencyEdge Right,
          ↑(if rightGame.sat ℓ x
            then wR * rightGame.w x else 0 : NNReal)) =
        ∑ x : RightConsistencyEdge Right,
          (wR : ℝ) *
            ↑(if rightGame.sat ℓ x
              then rightGame.w x else 0 : NNReal) := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    by_cases h : rightGame.sat ℓ x
    · simp [h]
    · simp [h]
  have hprojection :
      (∑ x : ProjectionEdge Projection,
          ↑(if projectionGame.sat ℓ x
            then wP * projectionGame.w x else 0 : NNReal)) =
        ∑ x : ProjectionEdge Projection,
          (wP : ℝ) *
            ↑(if projectionGame.sat ℓ x
              then projectionGame.w x else 0 : NNReal) := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    by_cases h : projectionGame.sat ℓ x
    · simp [h]
    · simp [h]
  simp [Games.Unique.UG.satWeight, MixedGrassmannEdge, hsatLeft, hsatRight,
    hsatProjection]
  simp only [nativeMixedGrassmannUG]
  rw [hleft, hright, hprojection]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  ring_nf

/--
Native mixed-game value equality for arbitrary normalized component games and normalized component
weights.
-/
theorem nativeMixedGrassmannUG_value_eq_mixed
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {wL wR wP : NNReal}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (hweights : (wL : ℝ) + (wR : ℝ) + (wP : ℝ) = 1)
    (ℓ : V → Label) :
    (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).val ℓ =
      ((wL : ℝ) * leftGame.val ℓ +
        (wR : ℝ) * rightGame.val ℓ +
          (wP : ℝ) * projectionGame.val ℓ) := by
  let H := nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame
  have htot : (H.tot : ℝ) = 1 :=
    nativeMixedGrassmannUG_tot_eq_one
      (wL := wL) (wR := wR) (wP := wP)
      (leftGame := leftGame) (rightGame := rightGame) (projectionGame := projectionGame)
      hleftTot hrightTot hprojectionTot hweights
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hleftSat : (leftGame.satWeight ℓ : ℝ) = leftGame.val ℓ := by
    have h := leftGame.tot_mul_val_eq_sat ℓ
    rw [hleftTot, one_mul] at h
    exact h.symm
  have hrightSat : (rightGame.satWeight ℓ : ℝ) = rightGame.val ℓ := by
    have h := rightGame.tot_mul_val_eq_sat ℓ
    rw [hrightTot, one_mul] at h
    exact h.symm
  have hprojectionSat : (projectionGame.satWeight ℓ : ℝ) = projectionGame.val ℓ := by
    have h := projectionGame.tot_mul_val_eq_sat ℓ
    rw [hprojectionTot, one_mul] at h
    exact h.symm
  calc
    H.val ℓ = ((H.satWeight ℓ : ℝ) / (H.tot : ℝ)) := by
      exact Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos
    _ = (H.satWeight ℓ : ℝ) := by
      rw [htot, div_one]
    _ = (wL : ℝ) * (leftGame.satWeight ℓ : ℝ) +
        (wR : ℝ) * (rightGame.satWeight ℓ : ℝ) +
          (wP : ℝ) * (projectionGame.satWeight ℓ : ℝ) := by
      exact nativeMixedGrassmannUG_satWeight_coe
        (wL := wL) (wR := wR) (wP := wP)
        leftGame rightGame projectionGame ℓ
    _ = (wL : ℝ) * leftGame.val ℓ +
        (wR : ℝ) * rightGame.val ℓ +
          (wP : ℝ) * projectionGame.val ℓ := by
      rw [hleftSat, hrightSat, hprojectionSat]

/-- Chosen projection weight as an `NNReal`, for the native `Games.Unique.UG` edge weights. -/
def mixedGrassmannChosenProjectionWeightNNReal (K : ℝ) (hK0 : 0 ≤ K) : NNReal :=
  ⟨mixedGrassmannChosenProjectionWeight K,
    le_of_lt (mixedGrassmannChosenProjectionWeight_pos (K := K) hK0)⟩

@[simp]
theorem mixedGrassmannChosenProjectionWeightNNReal_coe
    (K : ℝ) (hK0 : 0 ≤ K) :
    (mixedGrassmannChosenProjectionWeightNNReal K hK0 : ℝ) =
      mixedGrassmannChosenProjectionWeight K :=
  rfl

/-- Chosen side-consistency weight as an `NNReal`, for the native `Games.Unique.UG` edge weights. -/
def mixedGrassmannChosenSideWeightNNReal (K : ℝ) (hK0 : 0 ≤ K) : NNReal :=
  ⟨mixedGrassmannChosenSideWeight K,
    (mixedGrassmannChosenWeights_absorb (K := K) (τ := 0)
      hK0 (by norm_num) (by norm_num)).2.2.1⟩

@[simp]
theorem mixedGrassmannChosenSideWeightNNReal_coe
    (K : ℝ) (hK0 : 0 ≤ K) :
    (mixedGrassmannChosenSideWeightNNReal K hK0 : ℝ) =
      mixedGrassmannChosenSideWeight K :=
  rfl

/-- The native mixed-Grassmann `Games.Unique.UG` with the chosen balanced sampler weights. -/
def nativeMixedGrassmannChosenUG
    {V Label Left Right Projection : Type*}
    (K : ℝ) (hK0 : 0 ≤ K)
    (leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left))
    (rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right))
    (projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)) :
    Games.Unique.UG V Label (MixedGrassmannEdge Left Right Projection) :=
  nativeMixedGrassmannUG
    (mixedGrassmannChosenSideWeightNNReal K hK0)
    (mixedGrassmannChosenSideWeightNNReal K hK0)
    (mixedGrassmannChosenProjectionWeightNNReal K hK0)
    leftGame rightGame projectionGame

/--
Chosen-weight specialization of `nativeMixedGrassmannUG_value_eq_mixed`.  This is the `hvalue`
bridge consumed by the split-hit final route once the concrete component games are instantiated.
-/
theorem nativeMixedGrassmannUG_value_eq_chosenWeights
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {K : ℝ}
    {wL wR wP : NNReal}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hK0 : 0 ≤ K)
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (hwL : (wL : ℝ) = mixedGrassmannChosenSideWeight K)
    (hwR : (wR : ℝ) = mixedGrassmannChosenSideWeight K)
    (hwP : (wP : ℝ) = mixedGrassmannChosenProjectionWeight K)
    (ℓ : V → Label) :
    (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).val ℓ =
      (mixedGrassmannUGChosenWeights K
        leftGame.val rightGame.val projectionGame.val).value ℓ := by
  have hchosen :=
    mixedGrassmannChosenWeights_absorb (K := K) (τ := 0)
      hK0 (by norm_num) (by norm_num)
  have hweights : (wL : ℝ) + (wR : ℝ) + (wP : ℝ) = 1 := by
    rw [hwL, hwR, hwP]
    exact hchosen.1
  rw [nativeMixedGrassmannUG_value_eq_mixed
    (hleftTot := hleftTot) (hrightTot := hrightTot)
    (hprojectionTot := hprojectionTot) (hweights := hweights)]
  rw [hwL, hwR, hwP]
  rfl

/-- Value equality for the chosen native mixed game. -/
theorem nativeMixedGrassmannChosenUG_value_eq_chosenWeights
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {K : ℝ}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hK0 : 0 ≤ K)
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (ℓ : V → Label) :
    (nativeMixedGrassmannChosenUG K hK0 leftGame rightGame projectionGame).val ℓ =
      (mixedGrassmannUGChosenWeights K
        leftGame.val rightGame.val projectionGame.val).value ℓ := by
  exact nativeMixedGrassmannUG_value_eq_chosenWeights
    (hK0 := hK0) (hleftTot := hleftTot) (hrightTot := hrightTot)
    (hprojectionTot := hprojectionTot)
    (hwL := mixedGrassmannChosenSideWeightNNReal_coe K hK0)
    (hwR := mixedGrassmannChosenSideWeightNNReal_coe K hK0)
    (hwP := mixedGrassmannChosenProjectionWeightNNReal_coe K hK0)
    ℓ

/--
Completeness bridge for the native mixed game.  Once an honest labeling is complete for the two
consistency components up to `εloc` and for the projection component up to `εout + εloc`, the
chosen weighted native game has the same strict completeness guarantee as the abstract
`MixedGrassmannUG` surface.
-/
theorem nativeMixedGrassmannUG_completeness
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {K ε εout εloc : ℝ}
    {wL wR wP : NNReal}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (hwL : (wL : ℝ) = mixedGrassmannChosenSideWeight K)
    (hwR : (wR : ℝ) = mixedGrassmannChosenSideWeight K)
    (hwP : (wP : ℝ) = mixedGrassmannChosenProjectionWeight K)
    (ℓ : V → Label)
    (hleft : 1 - εloc ≤ leftGame.val ℓ)
    (hright : 1 - εloc ≤ rightGame.val ℓ)
    (hprojection : 1 - (εout + εloc) ≤ projectionGame.val ℓ) :
    1 - ε <
      (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).val ℓ := by
  rw [nativeMixedGrassmannUG_value_eq_chosenWeights
    (hK0 := hK0) (hleftTot := hleftTot) (hrightTot := hrightTot)
    (hprojectionTot := hprojectionTot) (hwL := hwL) (hwR := hwR) (hwP := hwP)]
  exact mixedGrassmannUGChosenWeights_value_completeness_strict_of_outerLocalLoss
    (K := K) (εout := εout) (εloc := εloc)
    hK0 hεout0 hbudget
    leftGame.val rightGame.val projectionGame.val ℓ
    hleft hright hprojection

/-- Existential form of `nativeMixedGrassmannUG_completeness`, matching the final output API. -/
theorem exists_nativeMixedGrassmannUG_completeness
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {K ε εout εloc : ℝ}
    {wL wR wP : NNReal}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (hwL : (wL : ℝ) = mixedGrassmannChosenSideWeight K)
    (hwR : (wR : ℝ) = mixedGrassmannChosenSideWeight K)
    (hwP : (wP : ℝ) = mixedGrassmannChosenProjectionWeight K)
    (hhonest :
      ∃ ℓ : V → Label,
        1 - εloc ≤ leftGame.val ℓ ∧
          1 - εloc ≤ rightGame.val ℓ ∧
            1 - (εout + εloc) ≤ projectionGame.val ℓ) :
    ∃ ℓ : V → Label,
      1 - ε <
        (nativeMixedGrassmannUG wL wR wP leftGame rightGame projectionGame).val ℓ := by
  rcases hhonest with ⟨ℓ, hleft, hright, hprojection⟩
  exact ⟨ℓ, nativeMixedGrassmannUG_completeness
    (hK0 := hK0) (hεout0 := hεout0) (hbudget := hbudget)
    (hleftTot := hleftTot) (hrightTot := hrightTot)
    (hprojectionTot := hprojectionTot)
    (hwL := hwL) (hwR := hwR) (hwP := hwP)
    ℓ hleft hright hprojection⟩

/-- Completeness bridge for the chosen native mixed game. -/
theorem nativeMixedGrassmannChosenUG_completeness
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {K ε εout εloc : ℝ}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (ℓ : V → Label)
    (hleft : 1 - εloc ≤ leftGame.val ℓ)
    (hright : 1 - εloc ≤ rightGame.val ℓ)
    (hprojection : 1 - (εout + εloc) ≤ projectionGame.val ℓ) :
    1 - ε <
      (nativeMixedGrassmannChosenUG K hK0 leftGame rightGame projectionGame).val ℓ := by
  exact nativeMixedGrassmannUG_completeness
    (hK0 := hK0) (hεout0 := hεout0) (hbudget := hbudget)
    (hleftTot := hleftTot) (hrightTot := hrightTot)
    (hprojectionTot := hprojectionTot)
    (hwL := mixedGrassmannChosenSideWeightNNReal_coe K hK0)
    (hwR := mixedGrassmannChosenSideWeightNNReal_coe K hK0)
    (hwP := mixedGrassmannChosenProjectionWeightNNReal_coe K hK0)
    ℓ hleft hright hprojection

/-- Existential completeness bridge for the chosen native mixed game. -/
theorem exists_nativeMixedGrassmannChosenUG_completeness
    {V Label Left Right Projection : Type*}
    [Fintype V]
    [Fintype (LeftConsistencyEdge Left)]
    [Fintype (RightConsistencyEdge Right)]
    [Fintype (ProjectionEdge Projection)]
    [DecidableEq Label]
    {K ε εout εloc : ℝ}
    {leftGame : Games.Unique.UG V Label (LeftConsistencyEdge Left)}
    {rightGame : Games.Unique.UG V Label (RightConsistencyEdge Right)}
    {projectionGame : Games.Unique.UG V Label (ProjectionEdge Projection)}
    (hK0 : 0 ≤ K)
    (hεout0 : 0 ≤ εout)
    (hbudget : εout + εloc < ε)
    (hleftTot : (leftGame.tot : ℝ) = 1)
    (hrightTot : (rightGame.tot : ℝ) = 1)
    (hprojectionTot : (projectionGame.tot : ℝ) = 1)
    (hhonest :
      ∃ ℓ : V → Label,
        1 - εloc ≤ leftGame.val ℓ ∧
          1 - εloc ≤ rightGame.val ℓ ∧
            1 - (εout + εloc) ≤ projectionGame.val ℓ) :
    ∃ ℓ : V → Label,
      1 - ε <
        (nativeMixedGrassmannChosenUG K hK0 leftGame rightGame projectionGame).val ℓ := by
  rcases hhonest with ⟨ℓ, hleft, hright, hprojection⟩
  exact ⟨ℓ, nativeMixedGrassmannChosenUG_completeness
    (hK0 := hK0) (hεout0 := hεout0) (hbudget := hbudget)
    (hleftTot := hleftTot) (hrightTot := hrightTot)
    (hprojectionTot := hprojectionTot)
    ℓ hleft hright hprojection⟩

end

end UniqueGames.ConstantRegime
