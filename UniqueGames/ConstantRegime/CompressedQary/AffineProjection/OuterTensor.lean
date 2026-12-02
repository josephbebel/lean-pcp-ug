import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterEdgeRepetition
import Games.Projection.Completeness
import Games.Rao.Soundness.Theorem4Sharp
import Probability.FDist.UniformProduct

/-!
# Tensor repetition of affine projection outers

This file constructs the honest parallel repetition of an affine projection outer as another
affine projection outer.  The construction keeps the hidden incidence vector hidden: a repeated
left vertex is a vector of original left vertices, a repeated right vertex is a vector of original
right vertices, and a repeated incidence index is a vector of original incidence indices.
-/


namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)

lemma one_sub_natCast_mul_le_pow_of_le_of_le_one {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hle : 1 - η ≤ p) (n : ℕ) :
    1 - (n : ℝ) * η ≤ p ^ n := by
  have hη0 : 0 ≤ η := by linarith
  by_cases hη1 : η ≤ 1
  · have hbase_nonneg : 0 ≤ 1 - η := by linarith
    have hbern :=
      one_add_mul_le_pow (a := -η) (n := n) (by linarith : -2 ≤ -η)
    have hbern' : 1 - (n : ℝ) * η ≤ (1 - η) ^ n := by
      simpa [sub_eq_add_neg, mul_neg, add_comm, add_left_comm, add_assoc] using hbern
    exact le_trans hbern' (pow_le_pow_left₀ hbase_nonneg hle n)
  · cases n with
    | zero =>
        simp
    | succ n =>
        have hηgt : 1 < η := lt_of_not_ge hη1
        have hn1 : 1 ≤ ((Nat.succ n : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos n
        have hleft : 1 - ((Nat.succ n : ℕ) : ℝ) * η ≤ 0 := by
          nlinarith
        exact le_trans hleft (pow_nonneg hp0 _)

/-- Dimension of a flat vector encoding an `n`-tuple of `m`-dimensional affine labels. -/
def tensorLabelDim (n m : ℕ) : ℕ :=
  Fintype.card (Fin n × Fin m)

/-- Number of hidden incidence-index vectors in an `n`-fold repetition. -/
def tensorEdgeDim (D n : ℕ) : ℕ :=
  Fintype.card (Fin n → Fin D)

/-- The canonical index equivalence used to flatten repeated affine labels. -/
def tensorLabelIndexEquiv (n m : ℕ) :
    Fin n × Fin m ≃ Fin (tensorLabelDim n m) :=
  Fintype.equivFin (Fin n × Fin m)

/-- Pack an `n`-tuple of `m`-dimensional labels into one flat affine label. -/
def tensorLabelPack {n m : ℕ}
    (x : Fin n → AffineLabelSpace q m) :
    AffineLabelSpace q (tensorLabelDim n m) :=
  fun idx =>
    x ((tensorLabelIndexEquiv n m).symm idx).1
      ((tensorLabelIndexEquiv n m).symm idx).2

/-- Unpack one coordinate of a flat repeated affine label. -/
def tensorLabelUnpack {n m : ℕ}
    (x : AffineLabelSpace q (tensorLabelDim n m)) (i : Fin n) :
    AffineLabelSpace q m :=
  fun j => x (tensorLabelIndexEquiv n m (i, j))

@[simp]
theorem tensorLabelUnpack_pack {n m : ℕ}
    (x : Fin n → AffineLabelSpace q m) (i : Fin n) :
    tensorLabelUnpack (q := q) (tensorLabelPack (q := q) x) i = x i := by
  ext j
  unfold tensorLabelUnpack tensorLabelPack
  have hp :=
    (tensorLabelIndexEquiv n m).symm_apply_apply (i, j)
  rw [hp]

theorem tensorLabel_ext {n m : ℕ}
    {x y : AffineLabelSpace q (tensorLabelDim n m)}
    (h : ∀ i : Fin n, tensorLabelUnpack (q := q) x i =
      tensorLabelUnpack (q := q) y i) :
    x = y := by
  ext idx
  let p : Fin n × Fin m := (tensorLabelIndexEquiv n m).symm idx
  have hidx : tensorLabelIndexEquiv n m p = idx := by
    exact (tensorLabelIndexEquiv n m).apply_symm_apply idx
  rw [← hidx]
  exact congrFun (h p.1) p.2

/-- The canonical index equivalence used to flatten repeated incidence-index vectors. -/
def tensorEdgeIndexEquiv (D n : ℕ) :
    (Fin n → Fin D) ≃ Fin (tensorEdgeDim D n) :=
  Fintype.equivFin (Fin n → Fin D)

/-- Unpack one flat repeated incidence index to its vector of original incidence indices. -/
def tensorEdgeUnpack {D n : ℕ} (idx : Fin (tensorEdgeDim D n)) : Fin n → Fin D :=
  (tensorEdgeIndexEquiv D n).symm idx

instance tensorEdgeDim_neZero {D n : ℕ} [NeZero D] : NeZero (tensorEdgeDim D n) := by
  exact ⟨by
    dsimp [tensorEdgeDim]
    exact Fintype.card_ne_zero⟩

/-- Edge-vector equivalence between the affine tensor sample space and the edge-game sample space. -/
def tensorEdgeSampleEquiv {n : ℕ} :
    ((Fin n → G.U) × Fin (tensorEdgeDim D n)) ≃ (Fin n → G.U × Fin D) where
  toFun z := fun i => (z.1 i, tensorEdgeUnpack z.2 i)
  invFun es := (fun i => (es i).1, tensorEdgeIndexEquiv D n (fun i => (es i).2))
  left_inv z := by
    cases z with
    | mk us idx =>
        ext i
        · rfl
        · exact congrArg Fin.val ((tensorEdgeIndexEquiv D n).apply_symm_apply idx)
  right_inv es := by
    funext i
    unfold tensorEdgeUnpack
    have hs :=
      (tensorEdgeIndexEquiv D n).symm_apply_apply (fun i => (es i).2)
    change ((es i).1,
      ((tensorEdgeIndexEquiv D n).symm
        (tensorEdgeIndexEquiv D n (fun i => (es i).2))) i) = es i
    rw [hs]

/-- The coordinatewise affine map carried by one repeated hidden incidence. -/
def tensorProjMapData {n : ℕ}
    (us : Fin n → G.U) (ks : Fin n → Fin D) :
    AffineMapData q (tensorLabelDim n G.a) (tensorLabelDim n G.b) where
  lin outIdx inIdx :=
    let outp : Fin n × Fin G.b := (tensorLabelIndexEquiv n G.b).symm outIdx
    let inp : Fin n × Fin G.a := (tensorLabelIndexEquiv n G.a).symm inIdx
    if inp.1 = outp.1 then (G.proj (us outp.1) (ks outp.1)).toMap.lin outp.2 inp.2
    else 0
  shift outIdx :=
    let outp : Fin n × Fin G.b := (tensorLabelIndexEquiv n G.b).symm outIdx
    (G.proj (us outp.1) (ks outp.1)).toMap.shift outp.2

theorem tensorProjMapData_eval_unpacked {n : ℕ}
    (us : Fin n → G.U) (ks : Fin n → Fin D)
    (x : AffineLabelSpace q (tensorLabelDim n G.a)) (i : Fin n) :
    tensorLabelUnpack (q := q) ((tensorProjMapData G us ks).eval x) i =
      (G.proj (us i) (ks i)).eval (tensorLabelUnpack (q := q) x i) := by
  ext j
  let eA := tensorLabelIndexEquiv n G.a
  let eB := tensorLabelIndexEquiv n G.b
  let M := (G.proj (us i) (ks i)).toMap
  have hsum :
      (∑ idx : Fin (tensorLabelDim n G.a),
          (if ((eA.symm idx).1 = i) then M.lin j ((eA.symm idx).2) else 0) * x idx) =
        ∑ a : Fin G.a, M.lin j a * x (eA (i, a)) := by
    calc
      (∑ idx : Fin (tensorLabelDim n G.a),
          (if ((eA.symm idx).1 = i) then M.lin j ((eA.symm idx).2) else 0) * x idx)
          =
        ∑ p : Fin n × Fin G.a,
          (if p.1 = i then M.lin j p.2 else 0) * x (eA p) := by
            rw [← Equiv.sum_comp eA
              (g := fun idx : Fin (tensorLabelDim n G.a) =>
                (if ((eA.symm idx).1 = i) then M.lin j ((eA.symm idx).2) else 0) * x idx)]
            simp [eA]
      _ =
        ∑ i' : Fin n, ∑ a : Fin G.a,
          (if i' = i then M.lin j a else 0) * x (eA (i', a)) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ a : Fin G.a, M.lin j a * x (eA (i, a)) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _hi' hne
              simp [hne]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
  unfold tensorLabelUnpack AffineMapData.eval tensorProjMapData
  simp only [Equiv.symm_apply_apply]
  change
    (∑ idx : Fin (tensorLabelDim n G.a),
        (if ((eA.symm idx).1 = i) then M.lin j ((eA.symm idx).2) else 0) * x idx) +
        M.shift j =
      (∑ a : Fin G.a, M.lin j a * x (eA (i, a))) + M.shift j
  rw [hsum]

/-- The coordinatewise affine projection as a surjective affine map. -/
def tensorProjSurjMap {n : ℕ}
    (us : Fin n → G.U) (ks : Fin n → Fin D) :
    AffineSurjMap q (tensorLabelDim n G.a) (tensorLabelDim n G.b) where
  toMap := tensorProjMapData G us ks
  surjective := by
    intro y
    classical
    choose x hx using fun i : Fin n =>
      (G.proj (us i) (ks i)).surjective (tensorLabelUnpack (q := q) y i)
    refine ⟨tensorLabelPack (q := q) x, ?_⟩
    apply tensorLabel_ext (q := q)
    intro i
    rw [tensorProjMapData_eval_unpacked]
    rw [tensorLabelUnpack_pack]
    exact hx i

/-- Honest `n`-fold tensor repetition of an affine projection outer. -/
@[reducible] def tensorRepeat (n : ℕ) : AffineProjectionOuter q (tensorEdgeDim D n) where
  U := Fin n → G.U
  V := Fin n → G.V
  uFintype := inferInstance
  vFintype := inferInstance
  a := tensorLabelDim n G.a
  b := tensorLabelDim n G.b
  edgeVertex us idx := fun i => G.edgeVertex (us i) (tensorEdgeUnpack idx i)
  proj us idx := tensorProjSurjMap G us (tensorEdgeUnpack idx)

@[simp]
theorem tensorRepeat_edgeVertex {n : ℕ}
    (us : Fin n → G.U) (idx : Fin (tensorEdgeDim D n)) :
    (G.tensorRepeat n).edgeVertex us idx =
      fun i => G.edgeVertex (us i) (tensorEdgeUnpack idx i) := rfl

theorem tensorRepeat_proj_eval_unpacked {n : ℕ}
    (us : Fin n → G.U) (idx : Fin (tensorEdgeDim D n))
    (x : AffineLabelSpace q (G.tensorRepeat n).a) (i : Fin n) :
    tensorLabelUnpack (q := q) (((G.tensorRepeat n).proj us idx).eval x) i =
      (G.proj (us i) (tensorEdgeUnpack idx i)).eval
        (tensorLabelUnpack (q := q) x i) := by
  exact tensorProjMapData_eval_unpacked G us (tensorEdgeUnpack idx) x i

/-- Strategy on the edge-repeated game induced by flat repeated affine labels. -/
def tensorRepeatEdgeStrategy {n : ℕ}
    (labU : (G.tensorRepeat n).LeftLabeling)
    (labV : (G.tensorRepeat n).RightLabeling) :
    Games.Strategy
      (Fin n → G.V) (Fin n → G.U)
      (Fin n → AffineLabelSpace q G.b)
      (Fin n → AffineLabelSpace q G.a) :=
  (fun vs i => tensorLabelUnpack (q := q) (labV vs) i,
    fun us i => tensorLabelUnpack (q := q) (labU us) i)

/-- Coordinatewise packing of an original left labeling into the tensor-repeated outer. -/
def tensorRepeatLeftLabelingOf {n : ℕ} (labU : G.LeftLabeling) :
    (G.tensorRepeat n).LeftLabeling :=
  fun us => tensorLabelPack (q := q) fun i => labU (us i)

/-- Coordinatewise packing of an original right labeling into the tensor-repeated outer. -/
def tensorRepeatRightLabelingOf {n : ℕ} (labV : G.RightLabeling) :
    (G.tensorRepeat n).RightLabeling :=
  fun vs => tensorLabelPack (q := q) fun i => labV (vs i)

theorem tensorRepeatEdgeStrategy_labelingOf {n : ℕ}
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    tensorRepeatEdgeStrategy G
        (tensorRepeatLeftLabelingOf G (n := n) labU)
        (tensorRepeatRightLabelingOf G (n := n) labV) =
      Games.EdgeProjectionGame.coordinatewiseStrategy (labV, labU) n := by
  ext xs i <;> simp [tensorRepeatEdgeStrategy, tensorRepeatLeftLabelingOf,
    tensorRepeatRightLabelingOf, Games.EdgeProjectionGame.coordinatewiseStrategy]

/-- Packed repeated projection equality is equivalent to coordinatewise repeated edge wins. -/
theorem tensorRepeat_projection_eq_iff_forall {n : ℕ}
    (labU : (G.tensorRepeat n).LeftLabeling)
    (labV : (G.tensorRepeat n).RightLabeling)
    (us : (G.tensorRepeat n).U) (idx : Fin (tensorEdgeDim D n)) :
    ((G.tensorRepeat n).proj us idx).eval (labU us) =
        labV ((G.tensorRepeat n).edgeVertex us idx) ↔
      ∀ i : Fin n,
        tensorLabelUnpack (q := q) (labV ((G.tensorRepeat n).edgeVertex us idx)) i =
          (G.proj (us i) (tensorEdgeUnpack idx i)).eval
            (tensorLabelUnpack (q := q) (labU us) i) := by
  constructor
  · intro h i
    rw [← h]
    exact tensorRepeat_proj_eval_unpacked G us idx (labU us) i
  · intro h
    apply tensorLabel_ext (q := q)
    intro i
    rw [tensorRepeat_proj_eval_unpacked]
    exact (h i).symm

/-- Affine tensor value equals the corresponding edge-repeated win probability. -/
theorem tensorRepeat_value_eq_edgeRepeat_winProb [Nonempty G.U] [NeZero D] {n : ℕ}
    (labU : (G.tensorRepeat n).LeftLabeling)
    (labV : (G.tensorRepeat n).RightLabeling) :
    (G.tensorRepeat n).value labU labV =
      ((G.toEdgeProjectionGame).parallelRepeat n).winProb
        (tensorRepeatEdgeStrategy G labU labV) := by
  classical
  unfold Games.EdgeProjectionGame.winProb
  change (G.tensorRepeat n).value labU labV =
    (Probability.FDist.iid (Probability.FDist.uniform (G.U × Fin D)) n).prob
      (fun e =>
        ((G.toEdgeProjectionGame).parallelRepeat n).wins e
          ((tensorRepeatEdgeStrategy G labU labV).1
            (((G.toEdgeProjectionGame).parallelRepeat n).left e))
          ((tensorRepeatEdgeStrategy G labU labV).2
            (((G.toEdgeProjectionGame).parallelRepeat n).right e)))
  rw [Probability.FDist.iid_uniform_eq_uniform]
  rw [← Probability.FDist.uniform_map_equiv (tensorEdgeSampleEquiv G (n := n))]
  rw [Probability.FDist.prob_map_preimage]
  rw [Probability.FDist.uniform_prob_eq_average_indicator]
  unfold value Probability.avg
  congr 1
  refine Finset.sum_congr rfl ?_
  intro uk _huk
  cases uk with
  | mk us idx =>
      unfold edgeSatisfied
      by_cases h :
          ((G.tensorRepeat n).proj us idx).eval (labU us) =
            labV ((G.tensorRepeat n).edgeVertex us idx)
      · have hwin :
            ((G.toEdgeProjectionGame).parallelRepeat n).wins
              (tensorEdgeSampleEquiv G (us, idx))
              ((tensorRepeatEdgeStrategy G labU labV).1
                (fun i => G.toEdgeProjectionGame.left ((tensorEdgeSampleEquiv G (us, idx)) i)))
              ((tensorRepeatEdgeStrategy G labU labV).2
                (fun i => G.toEdgeProjectionGame.right ((tensorEdgeSampleEquiv G (us, idx)) i))) := by
          unfold Games.EdgeProjectionGame.wins
          funext i
          have hi := (tensorRepeat_projection_eq_iff_forall G labU labV us idx).mp h i
          change
            tensorLabelUnpack (q := q) (labV ((G.tensorRepeat n).edgeVertex us idx)) i =
              (G.proj (us i) (tensorEdgeUnpack idx i)).eval
                (tensorLabelUnpack (q := q) (labU us) i)
          exact hi
        have hwin' :
            (G.toEdgeProjectionGame.parallelRepeat n).wins (G.tensorEdgeSampleEquiv (us, idx))
              ((G.tensorRepeatEdgeStrategy labU labV).1
                ((G.toEdgeProjectionGame.parallelRepeat n).left (G.tensorEdgeSampleEquiv (us, idx))))
              ((G.tensorRepeatEdgeStrategy labU labV).2
                ((G.toEdgeProjectionGame.parallelRepeat n).right
                  (G.tensorEdgeSampleEquiv (us, idx)))) := by
          simpa [Games.EdgeProjectionGame.parallelRepeat] using hwin
        rw [ite_eq_left h]
        exact (ite_eq_left hwin').symm
      · have hwin :
            ¬ ((G.toEdgeProjectionGame).parallelRepeat n).wins
              (tensorEdgeSampleEquiv G (us, idx))
              ((tensorRepeatEdgeStrategy G labU labV).1
                (fun i => G.toEdgeProjectionGame.left ((tensorEdgeSampleEquiv G (us, idx)) i)))
              ((tensorRepeatEdgeStrategy G labU labV).2
                (fun i => G.toEdgeProjectionGame.right ((tensorEdgeSampleEquiv G (us, idx)) i))) := by
          intro hw
          apply h
          apply (tensorRepeat_projection_eq_iff_forall G labU labV us idx).mpr
          intro i
          unfold Games.EdgeProjectionGame.wins at hw
          have hi := congrFun hw i
          change
            tensorLabelUnpack (q := q) (labV ((G.tensorRepeat n).edgeVertex us idx)) i =
              (G.proj (us i) (tensorEdgeUnpack idx i)).eval
                (tensorLabelUnpack (q := q) (labU us) i) at hi
          exact hi
        have hwin' :
            ¬ (G.toEdgeProjectionGame.parallelRepeat n).wins (G.tensorEdgeSampleEquiv (us, idx))
              ((G.tensorRepeatEdgeStrategy labU labV).1
                ((G.toEdgeProjectionGame.parallelRepeat n).left (G.tensorEdgeSampleEquiv (us, idx))))
              ((G.tensorRepeatEdgeStrategy labU labV).2
                ((G.toEdgeProjectionGame.parallelRepeat n).right
                  (G.tensorEdgeSampleEquiv (us, idx)))) := by
          simpa [Games.EdgeProjectionGame.parallelRepeat] using hwin
        rw [ite_eq_right h]
        exact (ite_eq_right hwin').symm

/-- Coordinatewise repeated affine labelings have value equal to the base value raised to `n`. -/
theorem tensorRepeat_value_labelingOf_eq_pow [Nonempty G.U] [NeZero D] {n : ℕ}
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    (G.tensorRepeat n).value
        (tensorRepeatLeftLabelingOf G (n := n) labU)
        (tensorRepeatRightLabelingOf G (n := n) labV) =
      (G.value labU labV) ^ n := by
  rw [tensorRepeat_value_eq_edgeRepeat_winProb]
  rw [tensorRepeatEdgeStrategy_labelingOf]
  rw [Games.EdgeProjectionGame.parallelRepeat_winProb_coordinatewiseStrategy]
  rw [G.toEdgeProjectionGame_winProb_eq_value labU labV]

/-- Tensor repetition preserves near-perfect completeness linearly in the repetition count. -/
theorem tensorRepeat_preservesCompletenessOneMinus [Nonempty G.U] [NeZero D] {n : ℕ} {η : ℝ}
    (hbase :
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - η ≤ G.value labU labV) :
    ∃ labU : (G.tensorRepeat n).LeftLabeling,
    ∃ labV : (G.tensorRepeat n).RightLabeling,
      1 - (n : ℝ) * η ≤ (G.tensorRepeat n).value labU labV := by
  rcases hbase with ⟨labU, labV, hval⟩
  refine ⟨tensorRepeatLeftLabelingOf G (n := n) labU,
    tensorRepeatRightLabelingOf G (n := n) labV, ?_⟩
  have hp0 : 0 ≤ G.value labU labV := by
    rw [← G.toEdgeProjectionGame_winProb_eq_value labU labV]
    exact (G.toEdgeProjectionGame).winProb_nonneg (labV, labU)
  have hp1 : G.value labU labV ≤ 1 := by
    rw [← G.toEdgeProjectionGame_winProb_eq_value labU labV]
    exact (G.toEdgeProjectionGame).winProb_le_one (labV, labU)
  calc
    1 - (n : ℝ) * η ≤ (G.value labU labV) ^ n :=
      one_sub_natCast_mul_le_pow_of_le_of_le_one hp0 hp1 hval n
    _ = (G.tensorRepeat n).value
        (tensorRepeatLeftLabelingOf G (n := n) labU)
        (tensorRepeatRightLabelingOf G (n := n) labV) := by
          rw [tensorRepeat_value_labelingOf_eq_pow]

/-- Soundness for the edge-repeated game transfers to the affine tensor repetition. -/
theorem tensorRepeat_soundness_of_edgeRepeat [Nonempty G.U] [NeZero D] {n : ℕ} {target : ℝ}
    (hEdge :
      ((G.toEdgeProjectionGame).parallelRepeat n).value ≤ target) :
    ∀ labU : (G.tensorRepeat n).LeftLabeling,
    ∀ labV : (G.tensorRepeat n).RightLabeling,
      (G.tensorRepeat n).value labU labV ≤ target := by
  intro labU labV
  rw [tensorRepeat_value_eq_edgeRepeat_winProb]
  exact le_trans
    (((G.toEdgeProjectionGame).parallelRepeat n).strategyValue_le_value
      (tensorRepeatEdgeStrategy G labU labV))
    hEdge

/-- Rao soundness for the edge game gives soundness of the affine tensor repetition. -/
theorem tensorRepeat_soundness_large_of_ordinarySound [Nonempty G.U] [NeZero D]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ 1 - ε)
    (hn : Games.Rao.largeEnoughForRao ε n) :
    ∀ labU : (G.tensorRepeat n).LeftLabeling,
    ∀ labV : (G.tensorRepeat n).RightLabeling,
      (G.tensorRepeat n).value labU labV ≤
        (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  exact tensorRepeat_soundness_of_edgeRepeat G
    (G.toEdgeProjectionGame_parallel_repetition_large_of_ordinarySound hε0 hε1 hSound hn)

/--
The sharp all-`n` Rao theorem gives affine tensor-repetition soundness without the older
`largeEnoughForRao` threshold.
-/
theorem tensorRepeat_soundness_theorem4_sharp_real_exp_of_ordinarySound
    [Nonempty G.U] [NeZero D]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ 1 - ε) :
    ∀ labU : (G.tensorRepeat n).LeftLabeling,
    ∀ labV : (G.tensorRepeat n).RightLabeling,
      (G.tensorRepeat n).value labU labV ≤
        (1 - ε / 2) ^
          (Games.Rao.raoTheorem4SharpRealAlpha * ε * (n : ℝ)) := by
  exact tensorRepeat_soundness_of_edgeRepeat G
    (G.toEdgeProjectionGame_parallel_repetition_theorem4_sharp_real_exp_of_ordinarySound
      hε0 hSound)

/--
For any positive target, a fixed tensor repetition count makes every repeated affine labeling
small whenever the base affine projection outer has soundness at most `1 - ε`.
-/
theorem exists_tensorRepeat_soundness_of_ordinarySound [Nonempty G.U] [NeZero D]
    {ε target : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (htarget : 0 < target)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ 1 - ε) :
    ∃ n : ℕ,
      ∀ labU : (G.tensorRepeat n).LeftLabeling,
      ∀ labV : (G.tensorRepeat n).RightLabeling,
        (G.tensorRepeat n).value labU labV ≤ target := by
  rcases Games.Rao.exists_raoTheorem4Sharp_real_pow_le hε0 hε1 htarget with
    ⟨n, hn⟩
  refine ⟨n, ?_⟩
  intro labU labV
  exact le_trans
    (G.tensorRepeat_soundness_theorem4_sharp_real_exp_of_ordinarySound
      (n := n) hε0 hSound labU labV)
    hn

/-- Repeated right incidences inject coordinatewise into tuples of original right incidences. -/
def tensorRightIncidenceEmbedding {n : ℕ}
    (v : (G.tensorRepeat n).V) :
    {uk : (G.tensorRepeat n).U × Fin (tensorEdgeDim D n) //
      uk ∈ (G.tensorRepeat n).rightIncidences v} ↪
      ((i : Fin n) → {uk : G.U × Fin D // uk ∈ G.rightIncidences (v i)}) where
  toFun uk i :=
    ⟨(uk.1.1 i, tensorEdgeUnpack uk.1.2 i), by
      rw [G.mem_rightIncidences_iff]
      have h := (G.tensorRepeat n).mem_rightIncidences_iff v uk.1 |>.mp uk.2
      exact congrFun h i⟩
  inj' := by
    intro uk uk' h
    cases uk with
    | mk uk huk =>
        cases uk' with
        | mk uk' huk' =>
            cases uk with
            | mk us idx =>
                cases uk' with
                | mk us' idx' =>
                    simp only at h
                    have hus : us = us' := by
                      funext i
                      have hp :
                          (us i, tensorEdgeUnpack idx i) =
                            (us' i, tensorEdgeUnpack idx' i) :=
                        congrArg Subtype.val (congrFun h i)
                      exact congrArg Prod.fst hp
                    have hks : tensorEdgeUnpack idx = tensorEdgeUnpack idx' := by
                      funext i
                      have hp :
                          (us i, tensorEdgeUnpack idx i) =
                            (us' i, tensorEdgeUnpack idx' i) :=
                        congrArg Subtype.val (congrFun h i)
                      exact congrArg Prod.snd hp
                    have hidx : idx = idx' := by
                      unfold tensorEdgeUnpack at hks
                      exact (tensorEdgeIndexEquiv D n).symm.injective hks
                    simp [hus, hidx]

/-- Right-degree bounds tensorize under affine outer repetition. -/
theorem tensorRepeat_rightDegreeBound {n B : ℕ}
    (hright : G.RightDegreeBound B) :
    (G.tensorRepeat n).RightDegreeBound (B ^ n) := by
  intro v
  classical
  have hsub :
      Fintype.card
          {uk : (G.tensorRepeat n).U × Fin (tensorEdgeDim D n) //
            uk ∈ (G.tensorRepeat n).rightIncidences v}
        ≤
      Fintype.card ((i : Fin n) → {uk : G.U × Fin D // uk ∈ G.rightIncidences (v i)}) :=
    Fintype.card_le_of_embedding (tensorRightIncidenceEmbedding G v)
  have htarget :
      Fintype.card ((i : Fin n) → {uk : G.U × Fin D // uk ∈ G.rightIncidences (v i)}) ≤
        B ^ n := by
    rw [Fintype.card_pi]
    calc
      ∏ i : Fin n, Fintype.card {uk : G.U × Fin D // uk ∈ G.rightIncidences (v i)}
          ≤ ∏ _i : Fin n, B := by
            apply Finset.prod_le_prod
            intro i _hi
            rw [Fintype.card_coe]
            exact hright (v i)
      _ = B ^ n := by
            rw [Finset.prod_const]
            simp
  rw [← Fintype.card_coe]
  exact le_trans hsub htarget

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
