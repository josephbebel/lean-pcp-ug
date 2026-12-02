import UniqueGames.DKKMS.MainResult.Section53
import UniqueGames.DKKMS.Completeness.TupleDegree
import UniqueGames.KMS.Outer.Points

/-!
# Completeness of the outer points game

Completeness for the outer PCP game of Khot–Minzer–Safra (KMS) in its points model
(`pointsValue`).  When both provers answer with one global assignment `x`, independently of the
advice points, the verifier accepts a legitimate tuple exactly when `x` satisfies all its
equations, so the value is the fraction of satisfied legitimate tuples
(`pointsValue_const_eq_satTuples_density`).  Consequences:

* `pointsValue_ge_one_sub_degree_loss`: if every equation lies in at most `D` legitimate tuples,
  the value is at least `1 - |unsat| · D / |legit|`;
* `pointsValue_ge_one_sub_regular_tuple_loss`: for a regular instance satisfied to a `1 - ε`
  fraction by `x`, the value is at least `1 - 227 k ε`;
* `pointsValue_eq_one_of_forall_satisfies`: if `x` satisfies every equation of every legitimate
  tuple, the value is `1`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Module.Finite F2 (Space ι)] in
/-- With both provers answering the global assignment `x`, the points-game value is the fraction
`|satTuples x k| / |legitTuples k|` of legitimate `k`-tuples all of whose equations `x`
satisfies. -/
theorem pointsValue_const_eq_satTuples_density
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : Space ι) :
    pointsValue inst β q k
        (fun _ _ => x) (fun _ _ => x) =
      ((satTuples inst x k).card : ℝ) /
        ((legitTuples inst k).card : ℝ) := by
  classical
  unfold pointsValue
  change pointsExp inst β q k
      (fun U V _ =>
        if pointsAccepts inst U V x x then (1 : ℝ) else 0) =
      ((satTuples inst x k).card : ℝ) /
        ((legitTuples inst k).card : ℝ)
  unfold pointsExp
  have houter :
      Probability.avgOn (legitTuples inst k) (fun U =>
        wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
          let V := pointVariables inst U p
          adviceAvg q V (fun _ =>
            if pointsAccepts inst U V x x then (1 : ℝ) else 0))) =
        Probability.avgOn (legitTuples inst k) (fun U =>
          if U ∈ satTuples inst x k then (1 : ℝ) else 0) := by
    apply DKKMS.avgOn_congr
    intro U hU
    have hacc : ∀ V, pointsAccepts inst U V x x ↔
        U ∈ satTuples inst x k := by
      intro V
      constructor
      · intro h
        exact mem_satTuples.2 ⟨hU, h.2⟩
      · intro h
        exact ⟨(by
          intro i hi
          rfl), (mem_satTuples.1 h).2⟩
    have hinner :
        (fun p =>
          let V := pointVariables inst U p
          adviceAvg q V (fun _ =>
            if pointsAccepts inst U V x x then (1 : ℝ) else 0)) =
          (fun _ => if U ∈ satTuples inst x k then (1 : ℝ) else 0) := by
      funext p
      dsimp
      have hpoint :
          (fun _ : PointAdvice ι q (pointVariables inst U p) =>
            if pointsAccepts inst U (pointVariables inst U p) x x then
              (1 : ℝ) else 0) =
            (fun _ => if U ∈ satTuples inst x k then (1 : ℝ) else 0) := by
        funext advice
        simp [hacc (pointVariables inst U p)]
      rw [hpoint]
      exact adviceAvg_const q (pointVariables inst U p)
        (if U ∈ satTuples inst x k then (1 : ℝ) else 0)
    rw [hinner]
    exact (isProbWeight_restrictionWeight hβ0 hβ1 U).wexp_const _
  rw [houter, DKKMS.avgOn_indicator]
  have hfilter :
      (legitTuples inst k).filter (fun U => U ∈ satTuples inst x k) =
        satTuples inst x k := by
    ext U
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hU⟩
      exact hU
    · intro hU
      exact ⟨(mem_satTuples.1 hU).1, hU⟩
  rw [hfilter]

omit [Module.Finite F2 (Space ι)] in
/-- If every equation lies in at most `D` legitimate `k`-tuples, the constant strategy `x` has
points-game value at least `1 - |unsatEqs x| · D / |legitTuples k|`. -/
theorem pointsValue_ge_one_sub_degree_loss
    {inst : ThreeLin ι E} {β : ℝ} {q k D : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (x : Space ι)
    (hD : ∀ e, tupleDeg inst k e ≤ D) :
    1 - ((unsatEqs inst x).card * D : ℝ) /
          ((legitTuples inst k).card : ℝ) ≤
      pointsValue inst β q k
        (fun _ _ => x) (fun _ _ => x) := by
  rw [pointsValue_const_eq_satTuples_density hβ0 hβ1 x]
  have hNpos : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hlegit
  have hcount :
      ((legitTuples inst k).card : ℝ) ≤
        ((satTuples inst x k).card : ℝ) +
          ((∑ e ∈ unsatEqs inst x, tupleDeg inst k e : ℕ) : ℝ) := by
    exact_mod_cast
      (card_legitTuples_le_card_satTuples_add (inst := inst) x k)
  push_cast at hcount
  have hsum :
      (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ)) ≤
        ((unsatEqs inst x).card * D : ℝ) := by
    calc
      (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ)) ≤
          ∑ _ ∈ unsatEqs inst x, (D : ℝ) :=
        Finset.sum_le_sum fun e _ => by exact_mod_cast hD e
      _ = ((unsatEqs inst x).card * D : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcount' :
      ((legitTuples inst k).card : ℝ) ≤
        ((satTuples inst x k).card : ℝ) +
          ((unsatEqs inst x).card * D : ℝ) := by
    linarith [hcount, hsum]
  have hrw :
      (1 : ℝ) - ((unsatEqs inst x).card * D : ℝ) /
          ((legitTuples inst k).card : ℝ) =
        (((legitTuples inst k).card : ℝ) -
            ((unsatEqs inst x).card * D : ℝ)) /
          ((legitTuples inst k).card : ℝ) := by
    field_simp [ne_of_gt hNpos]
  rw [hrw]
  exact div_le_div_of_nonneg_right (by linarith [hcount']) hNpos.le

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Completeness for regular instances.**  For a regular bundled `3`-Lin instance (every variable
in exactly `5` equations) and an assignment `x` satisfying at least a `1 - ε` fraction of the
equations, the constant strategy `x` has points-game value at least `1 - 227 k ε`.  The bound
comes from the tuple-degree estimate `ThreeLin.tupleDeg_mul_card_le`; regularity does not make
the tuple degrees of the equations exactly equal, hence the constant `227`. -/
theorem pointsValue_ge_one_sub_regular_tuple_loss
    (I : BundledThreeLin) {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples I.inst k).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (x : Space (Fin I.n))
    (hsat : 1 - ε ≤ I.inst.satFrac x) :
    1 - ε * 227 * k ≤
      pointsValue I.inst β q k (fun _ _ => x) (fun _ _ => x) := by
  classical
  have hdegNat : ∀ i : Fin I.n, (ThreeLin.eqsOf I.inst i).card = 5 := by
    intro i
    simpa [ThreeLin.eqsOf] using I.regular.degree i
  have hdeg : ∀ e : Fin I.m,
      (tupleDeg I.inst k e : ℝ) * (Fintype.card (Fin I.m) : ℝ)
        ≤ 227 * k * ((legitTuples I.inst k).card : ℝ) := by
    intro e
    have h := ThreeLin.tupleDeg_mul_card_le (inst := I.inst) hdegNat k e
    rw [Fintype.card_fin]
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  rw [pointsValue_const_eq_satTuples_density hβ0 hβ1 x]
  have hNpos : (0 : ℝ) < ((legitTuples I.inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hlegit
  have hcount :
      ((legitTuples I.inst k).card : ℝ) ≤
        ((satTuples I.inst x k).card : ℝ) +
          ((∑ e ∈ unsatEqs I.inst x, tupleDeg I.inst k e : ℕ) : ℝ) := by
    exact_mod_cast
      (card_legitTuples_le_card_satTuples_add (inst := I.inst) x k)
  push_cast at hcount
  have hsum :
      ∑ e ∈ unsatEqs I.inst x, (tupleDeg I.inst k e : ℝ)
        ≤ ε * 227 * k * ((legitTuples I.inst k).card : ℝ) :=
    sum_tupleDeg_unsatEqs_le_of_bound (inst := I.inst) (k := k) (C := 227)
      hsat hε (by norm_num) hdeg
  have hcount' :
      ((legitTuples I.inst k).card : ℝ) ≤
        ((satTuples I.inst x k).card : ℝ) +
          ε * 227 * k * ((legitTuples I.inst k).card : ℝ) := by
    linarith [hcount, hsum]
  have hrw :
      (1 : ℝ) - ε * 227 * k =
        (((legitTuples I.inst k).card : ℝ) -
            ε * 227 * k * ((legitTuples I.inst k).card : ℝ)) /
          ((legitTuples I.inst k).card : ℝ) := by
    field_simp [ne_of_gt hNpos]
  rw [hrw]
  exact div_le_div_of_nonneg_right (by linarith [hcount']) hNpos.le

omit [Module.Finite F2 (Space ι)] in
/-- If `x` satisfies every equation of every legitimate `k`-tuple, the constant strategy `x` has
points-game value exactly `1`. -/
theorem pointsValue_eq_one_of_forall_satisfies
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (x : Space ι)
    (hsat : ∀ U ∈ legitTuples inst k, ∀ e ∈ U, inst.Satisfies x e) :
    pointsValue inst β q k
        (fun _ _ => x) (fun _ _ => x) = 1 := by
  classical
  have hsatTuples : satTuples inst x k = legitTuples inst k := by
    apply Finset.Subset.antisymm
    · exact Finset.filter_subset _ _
    · intro U hU
      exact mem_satTuples.2 ⟨hU, hsat U hU⟩
  have hcard : ((legitTuples inst k).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hlegit
  rw [pointsValue_const_eq_satTuples_density hβ0 hβ1 x, hsatTuples]
  exact div_self hcard

end OuterPoints
end UniqueGames.KMS
