import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Frontier

/-!
# UniqueGames.ConstantRegime.CompressedQary.Payload.Bundle

Generic payload-bundle interface for the corrected compressed Route B target.

The corrected compressed gadget has local-table labels and a distinguished payload edge in an
expanded finite UG.  Local consistency coordinates are intentionally not modeled here; this file
records only the data needed by the generic soundness transfer.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- A local table label with `K` coordinates. -/
def TableLabel (Label : Type*) (K : ℕ) :=
  Fin K → Label

instance instFintypeTableLabel
    {Label : Type*} [Fintype Label] {K : ℕ} :
    Fintype (TableLabel Label K) := by
  unfold TableLabel
  infer_instance

instance instDecidableEqTableLabel
    {Label : Type*} [DecidableEq Label] {K : ℕ} :
    DecidableEq (TableLabel Label K) := by
  unfold TableLabel
  infer_instance

@[simp]
theorem fintype_card_tableLabel
    {Label : Type*} [Fintype Label] (K : ℕ) :
    Fintype.card (TableLabel Label K) = Fintype.card Label ^ K := by
  change Fintype.card (Fin K → Label) = Fintype.card Label ^ K
  rw [Fintype.card_fun, Fintype.card_fin]

/--
Product permutation on local tables.

If source coordinate `i` is sent to target coordinate `σ i`, then the target table at coordinate
`σ i` is `π i` applied to the source value at `i`.
-/
def tablePerm
    {Label : Type*} {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (π : Fin K → Equiv.Perm Label) :
    Equiv.Perm (TableLabel Label K) where
  toFun f t := π (σ.symm t) (f (σ.symm t))
  invFun g t := (π t).symm (g (σ t))
  left_inv f := by
    funext t
    simp
  right_inv g := by
    funext t
    simp

@[simp]
lemma tablePerm_apply
    {Label : Type*} {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (π : Fin K → Equiv.Perm Label)
    (f : TableLabel Label K) (t : Fin K) :
    tablePerm σ π f t = π (σ.symm t) (f (σ.symm t)) := rfl

@[simp]
lemma tablePerm_apply_sigma
    {Label : Type*} {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (π : Fin K → Equiv.Perm Label)
    (f : TableLabel Label K) (t : Fin K) :
    tablePerm σ π f (σ t) = π t (f t) := by
  change π (σ.symm (σ t)) (f (σ.symm (σ t))) = π t (f t)
  rw [σ.symm_apply_apply]

/-- Weighted average over the edges of a finite `Games.Unique.UG`, normalized by total edge mass. -/
def ugEdgeWeightedAvg
    {V Label E : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) (f : E → ℝ) : ℝ :=
  (∑ e : E, (G.w e : ℝ) * f e) / (G.tot : ℝ)

/-- Real-valued satisfaction indicator for one UG edge. -/
def ugEdgeSatIndicator
    {V Label E : Type*} [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label) (e : E) : ℝ :=
  if G.sat ℓ e then 1 else 0

lemma ugEdgeSatIndicator_nonneg
    {V Label E : Type*} [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label) (e : E) :
    0 ≤ ugEdgeSatIndicator G ℓ e := by
  unfold ugEdgeSatIndicator
  split <;> norm_num

lemma ugEdgeSatWeight_coe_eq_sum_weight_mul_satIndicator
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label) :
    (G.satWeight ℓ : ℝ) =
      ∑ e : E, (G.w e : ℝ) * ugEdgeSatIndicator G ℓ e := by
  classical
  unfold Games.Unique.UG.satWeight ugEdgeSatIndicator
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hsat : G.sat ℓ e
  · simp [hsat]
  · simp [hsat]

lemma ugEdgeWeightedAvg_satIndicator_eq_val
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (G : Games.Unique.UG V Label E) (ℓ : V → Label)
    (hpos : 0 < (G.tot : ℝ)) :
    ugEdgeWeightedAvg G (ugEdgeSatIndicator G ℓ) = G.val ℓ := by
  rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := G) (ℓ := ℓ) hpos]
  rw [ugEdgeWeightedAvg, ugEdgeSatWeight_coe_eq_sum_weight_mul_satIndicator]

lemma ugEdgeWeightedAvg_mono
    {V Label E : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) {f g : E → ℝ}
    (hpos : 0 < (G.tot : ℝ))
    (hle : ∀ e, f e ≤ g e) :
    ugEdgeWeightedAvg G f ≤ ugEdgeWeightedAvg G g := by
  unfold ugEdgeWeightedAvg
  have hsum :
      ∑ e : E, (G.w e : ℝ) * f e ≤ ∑ e : E, (G.w e : ℝ) * g e := by
    refine Finset.sum_le_sum ?_
    intro e _
    exact mul_le_mul_of_nonneg_left (hle e) (NNReal.coe_nonneg (G.w e))
  exact div_le_div_of_nonneg_right hsum (le_of_lt hpos)

lemma ugEdgeWeightedAvg_add
    {V Label E : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) (f g : E → ℝ) :
    ugEdgeWeightedAvg G (fun e => f e + g e) =
      ugEdgeWeightedAvg G f + ugEdgeWeightedAvg G g := by
  unfold ugEdgeWeightedAvg
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  ring

lemma ugEdgeWeightedAvg_finsetSum
    {V Label E ι : Type*} [Fintype E]
    (G : Games.Unique.UG V Label E) (s : Finset ι) (f : ι → E → ℝ) :
    ugEdgeWeightedAvg G (fun e => s.sum (fun i => f i e)) =
      s.sum (fun i => ugEdgeWeightedAvg G (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [ugEdgeWeightedAvg]
  | insert i s his ih =>
      rw [Finset.sum_insert his]
      rw [← ih]
      rw [← ugEdgeWeightedAvg_add]
      refine congrArg (ugEdgeWeightedAvg G) ?_
      funext e
      simp [Finset.sum_insert his]

/--
Generic payload-bundle UG over a base finite UG `H`.

The compressed game has local-table labels `Fin K → Label`.  Each compressed edge carries one
distinguished base payload edge.  `samplerDomination` says that payload acceptance under the
compressed edge distribution does not exceed base-game value by more than
`payloadDominationError`.
-/
structure PayloadBundleUG
    {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
    (H : Games.Unique.UG V Label E) (K : ℕ) where
  View : Type*
  EdgeC : Type*
  fintypeView : Fintype View
  fintypeEdgeC : Fintype EdgeC
  game : Games.Unique.UG View (TableLabel Label K) EdgeC
  gameTotPos : 0 < (letI : Fintype EdgeC := fintypeEdgeC; (game.tot : ℝ))
  payload : EdgeC → E
  payloadDominationError : ℝ
  samplerDomination :
    ∀ F : V → Label,
      (letI : Fintype EdgeC := fintypeEdgeC
       ugEdgeWeightedAvg game
          (fun c => if H.sat F (payload c) then 1 else 0)
        ≤ H.val F + payloadDominationError)

namespace PayloadBundleUG

variable {V Label E : Type*} [Fintype V] [Fintype E] [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}

def payloadSat
    (S : PayloadBundleUG H K) (F : V → Label) (c : S.EdgeC) : Prop :=
  H.sat F (S.payload c)

/-- `payloadSat` is a `def`-wrapper around `Games.Unique.UG.sat`, which is a plain equality in
`Label`; instance resolution cannot see through the wrapper, so register the unfolded
instance explicitly.  Without it `payloadSatIndicator` silently uses
`Classical.propDecidable`. -/
instance payloadSatDecidable
    (S : PayloadBundleUG H K) (F : V → Label) (c : S.EdgeC) :
    Decidable (S.payloadSat F c) :=
  inferInstanceAs (Decidable (H.sat F (S.payload c)))

def payloadSatIndicator
    (S : PayloadBundleUG H K) (F : V → Label) (c : S.EdgeC) : ℝ :=
  if S.payloadSat F c then 1 else 0

lemma payloadSatIndicator_nonneg
    (S : PayloadBundleUG H K) (F : V → Label) (c : S.EdgeC) :
    0 ≤ S.payloadSatIndicator F c := by
  unfold payloadSatIndicator
  split <;> norm_num

def sampledPayloadAcceptance
    (S : PayloadBundleUG H K) (F : V → Label) : ℝ :=
  let : Fintype S.EdgeC := S.fintypeEdgeC
  ugEdgeWeightedAvg S.game (S.payloadSatIndicator F)

lemma samplerDomination_sampledPayloadAcceptance_le
    (S : PayloadBundleUG H K) (F : V → Label) :
    S.sampledPayloadAcceptance F ≤ H.val F + S.payloadDominationError := by
  let : Fintype S.EdgeC := S.fintypeEdgeC
  have heq :
      S.sampledPayloadAcceptance F =
        ugEdgeWeightedAvg S.game
          (fun c => if H.sat F (S.payload c) then 1 else 0) := by
    unfold sampledPayloadAcceptance
    congr
  rw [heq]
  exact S.samplerDomination F

end PayloadBundleUG

end

end UniqueGames.ConstantRegime
