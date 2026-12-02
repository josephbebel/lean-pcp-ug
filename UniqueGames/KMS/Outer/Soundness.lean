import UniqueGames.KMS.Outer.Points
import UniqueGames.DKKMS.Soundness.LemAux
import UniqueGames.DKKMS.Soundness.OuterGameSetup

/-!
# Soundness of the Khot–Minzer–Safra points game

This file proves the soundness bound for the outer points game of Khot–Minzer–Safra (KMS):
for a regular 3Lin instance in which every assignment satisfies at most an `s`-fraction of the
equations, every strategy pair wins the `k`-equation points game with probability at most
`1 - (β / 3) * 2⁻q * ((1 - s) / 2)` (`pointsValue_le_one_sub_supported_rejection`).

The argument singles out one equation `e₀` of the tuple. The variable prover's answers on the
sets `insert y V₀` define a global assignment that does not depend on which variable of `e₀` is
singled out; if it violates `e₀`, one of the three single-variable branches rejects. A first
moment over the extension equations, using regularity, shows that on average `(1 - s) / 2 * k`
equations of a legitimate tuple are violated in this way. The rejection mass `2⁻q` comes from the
event that all `q` advice points vanish at the singled-out variable (supported advice). A weaker
variant conditions instead on the all-zero advice list, whose mass is only `2^(-3*q*k)`
(`pointsValue_le_one_sub_literal_rejection`).

The statements are about `pointsValue`, the game whose advice is a list of points, not about the
subspace-advice value `DKKMS.outerValue`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)]

open Classical in
/-- The value of the points game is at most `1`. -/
theorem pointsValue_le_one
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤ 1 := by
  unfold pointsValue
  calc
    pointsExp inst β q k (fun U V x =>
        if pointsAccepts inst U V (s₁ U x) (s₂ V x) then (1 : ℝ) else 0) ≤
        pointsExp inst β q k (fun _U _V _x => (1 : ℝ)) := by
      apply pointsExp_le_pointsExp inst β q k hβ0 hβ1
      intro U V x
      by_cases hacc : pointsAccepts inst U V (s₁ U x) (s₂ V x)
      · simp [hacc]
      · simp [hacc]
    _ = 1 := pointsExp_const_one hβ0 hβ1 hlegit

open Classical in
/-- The value of the points game is nonnegative. -/
theorem pointsValue_nonneg
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    0 ≤ pointsValue inst β q k s₁ s₂ := by
  unfold pointsValue pointsExp
  apply Probability.avgOn_nonneg_of_nonneg
  intro U hU
  apply (isProbWeight_restrictionWeight hβ0 hβ1 U).wexp_nonneg
  intro p hp
  dsimp
  apply Probability.avg_nonneg
  intro x
  split <;> norm_num

open Boolean
omit [Fintype ι] [DecidableEq E] [Fintype E] in
open Classical in
/-- A list of `q` points of the coordinate space of `V` is one of `2 ^ (q * |V|)` lists. This is
the cardinality that normalizes `adviceAvg`. -/
theorem pointAdvice_card_eq_two_pow (q : ℕ) (V : Finset ι) :
    Fintype.card (PointAdvice ι q V) = 2 ^ (q * V.card) := by
  have hcoord : Fintype.card (coordSpace V) = 2 ^ V.card := by
    calc
      Fintype.card (coordSpace V) = Fintype.card (V → F2) :=
        Fintype.card_congr (coordSpaceEquiv V).toEquiv
      _ = 2 ^ V.card := by simp
  change Fintype.card (Fin q → coordSpace V) = _
  rw [Fintype.card_fun, Fintype.card_fin, hcoord, ← pow_mul]
  rw [Nat.mul_comm]

/-- Regard a point list on `V` as a point list on a superset `W`. -/
def pointAdviceEmbed {q : ℕ} {V W : Finset ι} (hVW : V ⊆ W)
    (x : PointAdvice ι q V) : PointAdvice ι q W :=
  fun i => ⟨(x i : Space ι), coordSpace_mono hVW (x i).property⟩

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] in
@[simp] theorem pointAdviceEmbed_lift {q : ℕ} {V W : Finset ι} (hVW : V ⊆ W)
    (x : PointAdvice ι q V) :
    liftAdvice (pointAdviceEmbed hVW x) = liftAdvice x := by
  rfl

omit [Fintype ι] [DecidableEq E] [Fintype E] in
open Classical in
/-- On a variable set of size at most `d`, each point list, in particular the all-zero list, has
mass at least `2 ^ (-q*d)`. -/
theorem pointAdvice_zero_mass_ge_of_card_le
    {q d : ℕ} (V : Finset ι) (hV : V.card ≤ d) :
    (1 : ℝ) / (2 : ℝ) ^ (q * d) ≤
      1 / (Fintype.card (PointAdvice ι q V) : ℝ) := by
  have hden : (Fintype.card (PointAdvice ι q V) : ℝ) ≤ (2 : ℝ) ^ (q * d) := by
    have hnat : 2 ^ (q * V.card) ≤ 2 ^ (q * d) := by
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q hV)
    rw [pointAdvice_card_eq_two_pow]
    exact_mod_cast hnat
  exact one_div_le_one_div_of_le (by positivity) hden

omit [Fintype ι] [Fintype (Space ι)] in
open Classical in
/-- For a legitimate `k`-tuple, the retained variables of the other equations together with a
singled-out variable `x` number at most `3*k`.

The other equations retain at most `3*(k-1)` variables, and inserting `x` adds at most one
more. -/
theorem point_branch_window_card_le_three_mul
    {inst : ThreeLin ι E} {k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) {e₀ : E} (he₀ : e₀ ∈ U)
    {p' : ∀ e ∈ U.erase e₀, Option ι} (x : ι) :
    (insert x (pointVariables inst (U.erase e₀) p')).card ≤ 3 * k := by
  have hcardU : U.card = k := card_of_mem_legitTuples hU
  have hcardErase : (U.erase e₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem he₀, hcardU]
  have hVle : (pointVariables inst (U.erase e₀) p').card ≤
      3 * (U.erase e₀).card := by
    exact card_restrictVars_le (inst := inst) (U.erase e₀)
      (toRestriction (U.erase e₀) p')
  calc
    (insert x (pointVariables inst (U.erase e₀) p')).card ≤
        1 + (pointVariables inst (U.erase e₀) p').card := by
          simpa [Nat.add_comm] using
            (Finset.card_insert_le x (pointVariables inst (U.erase e₀) p'))
    _ ≤ 1 + 3 * (U.erase e₀).card := Nat.add_le_add_left hVle 1
    _ = 1 + 3 * (k - 1) := by rw [hcardErase]
    _ ≤ 3 * k := by
      have hkpos : 1 ≤ k := by
        rw [← hcardU]
        exact Finset.one_le_card.mpr ⟨e₀, he₀⟩
      omega

omit [DecidableEq ι] [Fintype ι] in
open Classical in
/-- For a nonnegative integrand, the all-zero point list contributes `f 0 / N` to the point
average, where `N` is the number of point lists. -/
theorem adviceAvg_zero_mul_le
    {q : ℕ} (V : Finset ι) (f : PointAdvice ι q V → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) *
        f (zeroPointAdvice q V) ≤ adviceAvg q V f := by
  unfold adviceAvg Probability.avg
  have hcard : (0 : ℝ) < (Fintype.card (PointAdvice ι q V) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : f (zeroPointAdvice q V) ≤
      ∑ x : PointAdvice ι q V, f x := by
    exact Finset.single_le_sum (fun x _ => hf x) (Finset.mem_univ _)
  apply (le_div_iff₀ hcard).2
  calc
    ((1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) *
        f (zeroPointAdvice q V)) *
        (Fintype.card (PointAdvice ι q V) : ℝ) =
        f (zeroPointAdvice q V) := by
          field_simp
    _ ≤ ∑ x : PointAdvice ι q V, f x := hsum

open Classical in
/-- Supported advice has mass at least `2⁻q`: the point average on `insert x V₀` is at least
`2⁻q` times the average over point lists supported on `V₀`.

Embedding point lists on `V₀` into point lists on `insert x V₀` is injective, and inserting `x`
adds at most one coordinate, so the bound also holds when `x ∈ V₀`. -/
theorem adviceAvg_of_insert_supported
    {q : ℕ} {V₀ : Finset ι} {x : ι}
    (f : PointAdvice ι q (insert x V₀) → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    (1 : ℝ) / (2 : ℝ) ^ q *
        adviceAvg q V₀
          (fun z => f (pointAdviceEmbed (Finset.subset_insert x V₀) z))
      ≤ adviceAvg q (insert x V₀) f := by
  let e : PointAdvice ι q V₀ → PointAdvice ι q (insert x V₀) :=
    pointAdviceEmbed (Finset.subset_insert x V₀)
  have he : Function.Injective e := by
    intro a b hab
    funext i
    apply Subtype.ext
    exact congrArg (fun z => (z i : Space ι)) hab
  have hsum :
      (Finset.univ.image e).sum f ≤
        (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro z _ _
    exact hf z
  have hsum' :
      (Finset.univ.image e).sum f =
        (Finset.univ : Finset (PointAdvice ι q V₀)).sum (fun z => f (e z)) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact he hab
  have hsumImage :
      (Finset.univ : Finset (PointAdvice ι q V₀)).sum (fun z => f (e z)) ≤
        (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f := by
    calc
      _ = (Finset.univ.image e).sum f := hsum'.symm
      _ ≤ _ := hsum
  have hcardNat :
      Fintype.card (PointAdvice ι q (insert x V₀)) ≤
        2 ^ q * Fintype.card (PointAdvice ι q V₀) := by
    rw [pointAdvice_card_eq_two_pow, pointAdvice_card_eq_two_pow, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    calc
      q * (insert x V₀).card ≤ q * (V₀.card + 1) :=
        Nat.mul_le_mul_left q (Finset.card_insert_le x V₀)
      _ = q + q * V₀.card := by
        rw [Nat.mul_add]
        omega
  have hcardR :
      (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ) ≤
        (2 : ℝ) ^ q * (Fintype.card (PointAdvice ι q V₀) : ℝ) := by
    exact_mod_cast hcardNat
  unfold adviceAvg Probability.avg
  change (1 : ℝ) / (2 : ℝ) ^ q *
      ((Finset.univ : Finset (PointAdvice ι q V₀)).sum (fun z => f (e z)) /
        (Fintype.card (PointAdvice ι q V₀) : ℝ)) ≤
      (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f /
        (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ)
  have hsumExtended :
      0 ≤ (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f := by
    exact Finset.sum_nonneg (fun z _ => hf z)
  have hrecip :
      1 / ((2 : ℝ) ^ q * (Fintype.card (PointAdvice ι q V₀) : ℝ)) ≤
        1 / (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ) := by
    exact one_div_le_one_div_of_le (by positivity) hcardR
  calc
    (1 : ℝ) / (2 : ℝ) ^ q *
        ((Finset.univ : Finset (PointAdvice ι q V₀)).sum (fun z => f (e z)) /
          (Fintype.card (PointAdvice ι q V₀) : ℝ)) =
      (Finset.univ : Finset (PointAdvice ι q V₀)).sum (fun z => f (e z)) /
        ((2 : ℝ) ^ q * (Fintype.card (PointAdvice ι q V₀) : ℝ)) := by
      field_simp
    _ ≤ (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f /
        ((2 : ℝ) ^ q * (Fintype.card (PointAdvice ι q V₀) : ℝ)) :=
      div_le_div_of_nonneg_right hsumImage (by positivity)
    _ = (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f *
        (1 / ((2 : ℝ) ^ q * (Fintype.card (PointAdvice ι q V₀) : ℝ))) := by
      simp [div_eq_mul_inv]
    _ ≤ (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f *
        (1 / (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ)) :=
      mul_le_mul_of_nonneg_left hrecip hsumExtended
    _ = (Finset.univ : Finset (PointAdvice ι q (insert x V₀))).sum f /
        (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ) := by
      simp [div_eq_mul_inv]

/-- The global assignment read off from the variable prover with the all-zero advice list: the
value at `y` is the prover's answer at `y` on the variable set `insert y V₀`. -/
def pointSingledAssign {q : ℕ}
    (s₂ : Finset ι → Advice ι q → Space ι) (V₀ : Finset ι) : Space ι :=
  fun y => s₂ (insert y V₀) (zeroAdvice q) y

/-- The global assignment read off from the variable prover with the advice list `a`: the value at
`y` is the prover's answer at `y` on the variable set `insert y V₀`. -/
def pointSingledAssignOn {q : ℕ}
    (s₂ : Finset ι → Advice ι q → Space ι) (V₀ : Finset ι)
    (a : Advice ι q) : Space ι :=
  fun y => s₂ (insert y V₀) a y

/-- `pointSingledAssignOn` for an advice list supported on `V₀`. -/
def pointSupportedSingledAssign {q : ℕ}
    (s₂ : Finset ι → Advice ι q → Space ι) (V₀ : Finset ι)
    (z : PointAdvice ι q V₀) : Space ι :=
  pointSingledAssignOn s₂ V₀ (liftAdvice z)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- For any advice list `a`, the assignment `pointSingledAssignOn s₂ V₀ a` does not depend on the
singled-out variable. If it violates `e₀`, then one of the three branches `insert x V₀`,
`x ∈ vars e₀`, rejects. -/
theorem one_le_sum_point_reject_of_not_satisfies
    {q} {U} {e₀} (he₀ : e₀ ∈ U) {V₀}
    {a : Advice ι q}
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι)
    (hfail : ¬ inst.Satisfies (pointSingledAssignOn s₂ V₀ a) e₀) :
    (1 : ℝ) ≤ ∑ x ∈ inst.vars e₀,
      (if pointsAccepts inst U (insert x V₀)
          (s₁ U a) (s₂ (insert x V₀) a) then (0 : ℝ) else 1) := by
  have hnn : ∀ x ∈ inst.vars e₀, (0 : ℝ) ≤
      (if pointsAccepts inst U (insert x V₀)
          (s₁ U a) (s₂ (insert x V₀) a) then (0 : ℝ) else 1) := by
    intro x _
    split <;> norm_num
  obtain ⟨x, hx, hrej⟩ : ∃ x ∈ inst.vars e₀,
      ¬ pointsAccepts inst U (insert x V₀)
        (s₁ U a) (s₂ (insert x V₀) a) := by
    by_cases hsat : inst.Satisfies (s₁ U a) e₀
    · obtain ⟨x, hx, hne⟩ :=
        exists_ne_of_satisfies_of_not_satisfies hsat hfail
      exact ⟨x, hx, fun hacc =>
        hne (hacc.1 x (Finset.mem_insert_self x V₀))⟩
    · obtain ⟨x, hx⟩ := inst.vars_nonempty e₀
      exact ⟨x, hx, fun hacc => hsat (hacc.2 e₀ he₀)⟩
  have hle := Finset.single_le_sum hnn hx
  rw [ite_eq_right hrej] at hle
  linarith

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- If the zero-list assignment `pointSingledAssign s₂ V₀` violates `e₀`, then one of the three
single-variable branches rejects on the all-zero advice list. -/
theorem one_le_sum_point_zero_reject_of_not_satisfies
    {q : ℕ} {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) {V₀ : Finset ι}
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι)
    (hfail : ¬ inst.Satisfies (pointSingledAssign s₂ V₀) e₀) :
    (1 : ℝ) ≤ ∑ x ∈ inst.vars e₀,
      (if pointsAccepts inst U (insert x V₀)
          (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
        then (0 : ℝ) else 1) := by
  have hnn : ∀ x ∈ inst.vars e₀, (0 : ℝ) ≤
      (if pointsAccepts inst U (insert x V₀)
          (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
        then (0 : ℝ) else 1) := by
    intro x _
    split <;> norm_num
  obtain ⟨x, hx, hrej⟩ : ∃ x ∈ inst.vars e₀,
      ¬ pointsAccepts inst U (insert x V₀)
        (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q)) := by
    by_cases hsat : inst.Satisfies (s₁ U (zeroAdvice q)) e₀
    · by_contra hcon
      push Not at hcon
      apply hfail
      apply satisfies_iff.2
      exact (Finset.sum_congr rfl fun i hi => by
        simpa [pointSingledAssign] using
          ((hcon i hi).1 i (Finset.mem_insert_self i V₀)).symm).trans
        (satisfies_iff.1 hsat)
    · obtain ⟨x, hx⟩ := inst.vars_nonempty e₀
      exact ⟨x, hx, fun hacc => hsat (hacc.2 e₀ he₀)⟩
  have hle := Finset.single_le_sum hnn hx
  rw [ite_eq_right hrej] at hle
  linarith

omit [DecidableEq E] [Fintype E] in
open Classical in
/-- The zero-list rejection bound with the branch point averages weighted by the number of point
lists on each branch, the reciprocal of the mass of the all-zero list. -/
theorem one_le_sum_point_zero_reject_avg
    {q : ℕ} {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) {V₀ : Finset ι}
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι)
    (hfail : ¬ inst.Satisfies (pointSingledAssign s₂ V₀) e₀) :
    (1 : ℝ) ≤ ∑ x ∈ inst.vars e₀,
      (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ) *
        adviceAvg q (insert x V₀) (fun z =>
          if pointsAccepts inst U (insert x V₀)
              (s₁ U (liftAdvice z))
              (s₂ (insert x V₀) (liftAdvice z))
          then (0 : ℝ) else 1) := by
  have hbranch := one_le_sum_point_zero_reject_of_not_satisfies
    (inst := inst) he₀ s₁ s₂ hfail
  have hterm : ∀ x ∈ inst.vars e₀,
      (if pointsAccepts inst U (insert x V₀)
          (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
        then (0 : ℝ) else 1) ≤
        (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ) *
          adviceAvg q (insert x V₀) (fun z =>
            if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z))
                (s₂ (insert x V₀) (liftAdvice z))
            then (0 : ℝ) else 1) := by
    intro x hx
    let V := insert x V₀
    let f : PointAdvice ι q V → ℝ := fun z =>
      if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
      then (0 : ℝ) else 1
    have hf : ∀ z, 0 ≤ f z := by
      intro z
      dsimp [f]
      split <;> norm_num
    have hz := adviceAvg_zero_mul_le V f hf
    have hcard : (0 : ℝ) < (Fintype.card (PointAdvice ι q V) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hmul := mul_le_mul_of_nonneg_left hz hcard.le
    have hleft :
        (Fintype.card (PointAdvice ι q V) : ℝ) *
            ((1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) * f
              (zeroPointAdvice q V)) =
          (if pointsAccepts inst U V
              (s₁ U (zeroAdvice q)) (s₂ V (zeroAdvice q))
            then (0 : ℝ) else 1) := by
      dsimp [f]
      rw [liftAdvice_zero]
      field_simp
    calc
      (if pointsAccepts inst U (insert x V₀)
          (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
        then (0 : ℝ) else 1) =
          (Fintype.card (PointAdvice ι q V) : ℝ) *
            ((1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) *
              f (zeroPointAdvice q V)) := by
        rw [hleft]
      _ ≤ (Fintype.card (PointAdvice ι q V) : ℝ) * adviceAvg q V f := hmul
      _ = (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ) *
          adviceAvg q (insert x V₀) (fun z =>
            if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z))
                (s₂ (insert x V₀) (liftAdvice z))
            then (0 : ℝ) else 1) := by
        rfl
  have hsum := Finset.sum_le_sum hterm
  exact hbranch.trans hsum

omit [DecidableEq E] [Fintype E] in
open Classical in
/-- The zero-list rejection bound for any `ρ ≥ 0` that is at most the mass of the all-zero list on
every single-variable branch. -/
theorem point_zero_reject_avg_ge_of_mass
    {q : ℕ} {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) {V₀ : Finset ι}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x ∈ inst.vars e₀,
      ρ ≤ (1 : ℝ) / (Fintype.card (PointAdvice ι q (insert x V₀)) : ℝ))
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι)
    (hfail : ¬ inst.Satisfies (pointSingledAssign s₂ V₀) e₀) :
    ρ ≤ ∑ x ∈ inst.vars e₀,
      adviceAvg q (insert x V₀) (fun z =>
        if pointsAccepts inst U (insert x V₀)
            (s₁ U (liftAdvice z))
            (s₂ (insert x V₀) (liftAdvice z))
        then (0 : ℝ) else 1) := by
  have hbranch := one_le_sum_point_zero_reject_of_not_satisfies
    (inst := inst) he₀ s₁ s₂ hfail
  have hterm : ∀ x ∈ inst.vars e₀,
      ρ * (if pointsAccepts inst U (insert x V₀)
          (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
        then (0 : ℝ) else 1) ≤
        adviceAvg q (insert x V₀) (fun z =>
          if pointsAccepts inst U (insert x V₀)
              (s₁ U (liftAdvice z))
              (s₂ (insert x V₀) (liftAdvice z))
          then (0 : ℝ) else 1) := by
    intro x hx
    let V := insert x V₀
    let f : PointAdvice ι q V → ℝ := fun z =>
      if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
      then (0 : ℝ) else 1
    change ρ * (if pointsAccepts inst U V
        (s₁ U (zeroAdvice q)) (s₂ V (zeroAdvice q)) then (0 : ℝ) else 1) ≤
      adviceAvg q V f
    have hf : ∀ z, 0 ≤ f z := by
      intro z
      dsimp [f]
      split <;> norm_num
    by_cases hacc : pointsAccepts inst U V
        (s₁ U (zeroAdvice q)) (s₂ V (zeroAdvice q))
    · have havg : 0 ≤ adviceAvg q V f := by
        unfold adviceAvg
        exact Probability.avg_nonneg (fun z => hf z)
      simpa [hacc] using havg
    · have hz := adviceAvg_zero_mul_le V f hf
      have hzero : f (zeroPointAdvice q V) = 1 := by
        simp [f, hacc]
      calc
        ρ * (if pointsAccepts inst U V
            (s₁ U (zeroAdvice q)) (s₂ V (zeroAdvice q))
          then (0 : ℝ) else 1) = ρ := by simp [hacc]
        _ ≤ (1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) := hρ x hx
        _ = (1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) *
            f (zeroPointAdvice q V) := by rw [hzero, mul_one]
        _ ≤ adviceAvg q V f := by simpa using hz
  have hscaled : ρ ≤ ∑ x ∈ inst.vars e₀,
      ρ * (if pointsAccepts inst U (insert x V₀)
          (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
        then (0 : ℝ) else 1) := by
    calc
      ρ = ρ * 1 := by ring
      _ ≤ ρ * ∑ x ∈ inst.vars e₀,
          (if pointsAccepts inst U (insert x V₀)
              (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
            then (0 : ℝ) else 1) :=
        mul_le_mul_of_nonneg_left hbranch hρ0
      _ = ∑ x ∈ inst.vars e₀,
          ρ * (if pointsAccepts inst U (insert x V₀)
              (s₁ U (zeroAdvice q)) (s₂ (insert x V₀) (zeroAdvice q))
            then (0 : ℝ) else 1) := by rw [Finset.mul_sum]
  exact hscaled.trans (Finset.sum_le_sum hterm)

omit [DecidableEq E] [Fintype E] in
open Classical in
/-- The zero-list rejection bound when every branch variable set has at most `d` elements; the
factor is `2 ^ (-q*d)`. For a legitimate `k`-tuple one can take `d = 3 * k`. -/
theorem point_zero_reject_avg_ge_of_window_card
    {q d : ℕ} {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) {V₀ : Finset ι}
    (hV : ∀ x ∈ inst.vars e₀, (insert x V₀).card ≤ d)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι)
    (hfail : ¬ inst.Satisfies (pointSingledAssign s₂ V₀) e₀) :
    (1 : ℝ) / (2 : ℝ) ^ (q * d) ≤
      ∑ x ∈ inst.vars e₀,
        adviceAvg q (insert x V₀) (fun z =>
          if pointsAccepts inst U (insert x V₀)
              (s₁ U (liftAdvice z))
              (s₂ (insert x V₀) (liftAdvice z))
          then (0 : ℝ) else 1) := by
  exact point_zero_reject_avg_ge_of_mass
    (inst := inst) he₀ (ρ := (1 : ℝ) / (2 : ℝ) ^ (q * d))
    (by positivity)
    (fun x hx => pointAdvice_zero_mass_ge_of_card_le
      (q := q) (d := d) (insert x V₀) (hV x hx))
    s₁ s₂ hfail

open Classical in
/-- The restriction-weighted probability, over restrictions of `U.erase e₀`, that the zero-list
assignment `pointSingledAssign` violates `e₀`. -/
def pointSingledFailProb (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → Advice ι q → Space ι) (U : Finset E) (e₀ : E) : ℝ :=
  wexp (restrictionFinset inst (U.erase e₀))
    (restrictionWeight inst β (U.erase e₀)) (fun p' =>
      if inst.Satisfies
          (pointSingledAssign s₂ (pointVariables inst (U.erase e₀) p')) e₀
      then (0 : ℝ) else 1)

open Classical in
/-- `pointSingledFailProb` indexed by the remaining tuple `S` instead of `U` and `e₀`. This is the
form used to double count over legitimate tuples and their erasures. -/
def pointSingledFailProbOn (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → Advice ι q → Space ι) (S : Finset E) (e₀ : E) : ℝ :=
  wexp (restrictionFinset inst S) (restrictionWeight inst β S) (fun p' =>
    if inst.Satisfies (pointSingledAssign s₂ (pointVariables inst S p')) e₀
    then (0 : ℝ) else 1)

open Classical in
/-- The restriction-weighted probability, over restrictions of `S` and point lists on the retained
variables, that the assignment `pointSupportedSingledAssign` violates `e₀`. The point average is
inside the restriction average, in the order of the KMS verifier. -/
def pointSupportedSingledFailProbOn (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → Advice ι q → Space ι) (S : Finset E) (e₀ : E) : ℝ :=
  wexp (restrictionFinset inst S) (restrictionWeight inst β S) (fun p' =>
    adviceAvg q (pointVariables inst S p') (fun z =>
      if inst.Satisfies
          (pointSupportedSingledAssign s₂ (pointVariables inst S p') z) e₀
      then (0 : ℝ) else 1))

omit [Fintype E] [Fintype (Space ι)] in
open Classical in
theorem pointSingledFailProb_eq (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → Advice ι q → Space ι) (U : Finset E) (e₀ : E) :
    pointSingledFailProb inst β q s₂ U e₀ =
      pointSingledFailProbOn inst β q s₂ (U.erase e₀) e₀ := rfl

omit [Fintype (Space ι)] in
open Classical in
/-- Commute the extension-equation sum through the restriction expectation. -/
theorem sum_extSet_pointSingledFailProbOn_eq
    {inst : ThreeLin ι E} (β : ℝ) (q k : ℕ)
    (s₂ : Finset ι → Advice ι q → Space ι) (S : Finset E) :
    ∑ e ∈ inst.extSet k S,
        pointSingledFailProbOn inst β q s₂ S e =
      wexp (restrictionFinset inst S) (restrictionWeight inst β S) (fun p' =>
        ∑ e ∈ inst.extSet k S,
          if inst.Satisfies (pointSingledAssign s₂ (pointVariables inst S p')) e
          then (0 : ℝ) else 1) := by
  unfold pointSingledFailProbOn
  rw [wexp_sum]

omit [Fintype (Space ι)] in
open Classical in
/-- First moment at a fixed legitimate `(k-1)`-tuple `S` for the zero-list assignment: summed over
the extension equations, the failure probability is at least `(1 - s) / 2 * |E|`. For each
restriction the zero-list assignment is a global assignment, so `le_sum_extSet_indicator`
applies. -/
theorem le_sum_extSet_pointSingledFailProbOn
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₂ : Finset ι → Advice ι q → Space ι)
    {S : Finset E} (hS : S ∈ inst.legitTuples (k - 1)) :
    (1 - s) / 2 * Fintype.card E ≤
      ∑ e ∈ inst.extSet k S,
        pointSingledFailProbOn inst β q s₂ S e := by
  rw [sum_extSet_pointSingledFailProbOn_eq (inst := inst) β q k s₂ S]
  have hprob := isProbWeight_restrictionWeight (inst := inst) h0 h1 S
  refine le_trans (le_of_eq (hprob.wexp_const ((1 - s) / 2 * Fintype.card E)).symm) ?_
  refine wexp_le_wexp_of_weight_ne_zero hprob fun p' _ _ => ?_
  exact le_sum_extSet_indicator hs1 hk hreg
    (hsat (pointSingledAssign s₂ (pointVariables inst S p'))) hsize hS

open Classical in
/-- First moment at a fixed legitimate `(k-1)`-tuple `S` for supported advice: the same bound
`(1 - s) / 2 * |E|`. The regularity lemma `le_sum_extSet_indicator` applies to each supported
point list separately, and averaging over the point lists preserves the lower bound. -/
theorem le_sum_extSet_pointSupportedSingledFailProbOn
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₂ : Finset ι → Advice ι q → Space ι)
    {S : Finset E} (hS : S ∈ inst.legitTuples (k - 1)) :
    (1 - s) / 2 * Fintype.card E ≤
      ∑ e ∈ inst.extSet k S,
        pointSupportedSingledFailProbOn inst β q s₂ S e := by
  have hsum :
      ∑ e ∈ inst.extSet k S,
        pointSupportedSingledFailProbOn inst β q s₂ S e =
      wexp (restrictionFinset inst S) (restrictionWeight inst β S) (fun p' =>
        ∑ e ∈ inst.extSet k S,
          adviceAvg q (pointVariables inst S p') (fun z =>
            if inst.Satisfies
                (pointSupportedSingledAssign s₂ (pointVariables inst S p') z) e
            then (0 : ℝ) else 1)) := by
    unfold pointSupportedSingledFailProbOn
    rw [DKKMS.wexp_sum]
  rw [hsum]
  have hprob := isProbWeight_restrictionWeight (inst := inst) h0 h1 S
  refine le_trans (le_of_eq (hprob.wexp_const ((1 - s) / 2 * Fintype.card E)).symm) ?_
  refine wexp_le_wexp_of_weight_ne_zero hprob fun p' _ _ => ?_
  let V := pointVariables inst S p'
  have hpoint : ∀ z : PointAdvice ι q V,
      (1 - s) / 2 * Fintype.card E ≤
        ∑ e ∈ inst.extSet k S,
          if inst.Satisfies
              (pointSupportedSingledAssign s₂ V z) e
          then (0 : ℝ) else 1 := by
    intro z
    exact le_sum_extSet_indicator hs1 hk hreg
      (hsat (pointSupportedSingledAssign s₂ V z)) hsize hS
  have havg := Probability.avg_le_avg hpoint
  rw [DKKMS.avg_sum_comm] at havg
  rw [Probability.avg_const] at havg
  simpa [adviceAvg, V] using havg

omit [Fintype (Space ι)] in
open Classical in
/-- On average over legitimate `k`-tuples, at least `(1-s)k/2` equations `e₀ ∈ U` are violated by
the zero-list assignment (in restriction-weighted probability). The extension sum is double
counted through `sum_legitTuples_sum_erase`. -/
theorem le_avgOn_sum_pointSingledFailProb
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (1 - s) / 2 * k ≤ Probability.avgOn (legitTuples inst k)
      (fun U => ∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) := by
  classical
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hcard0 : 0 < (legitTuples inst k).card := Finset.card_pos.2 hne
  have hNR : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by exact_mod_cast hcard0
  have hone := sum_legitTuples_sum_erase (inst := inst) hk (fun _ _ => (1 : ℝ))
  have hL : ∑ U ∈ legitTuples inst k, ∑ _e ∈ U, (1 : ℝ)
      = (k : ℝ) * ((legitTuples inst k).card : ℝ) := by
    rw [Finset.sum_congr rfl fun U hU => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_of_mem_legitTuples hU],
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hRc : ∑ S ∈ legitTuples inst (k - 1), ∑ _e ∈ inst.extSet k S, (1 : ℝ)
      = ∑ S ∈ legitTuples inst (k - 1), ((inst.extSet k S).card : ℝ) :=
    Finset.sum_congr rfl fun S _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hextle : ∑ S ∈ legitTuples inst (k - 1), ((inst.extSet k S).card : ℝ)
      ≤ ((legitTuples inst (k - 1)).card : ℝ) * (Fintype.card E : ℝ) := by
    have h1' : ∑ S ∈ legitTuples inst (k - 1), ((inst.extSet k S).card : ℝ)
        ≤ ∑ _S ∈ legitTuples inst (k - 1), (Fintype.card E : ℝ) :=
      Finset.sum_le_sum fun S _ => by exact_mod_cast Finset.card_le_univ (inst.extSet k S)
    rwa [Finset.sum_const, nsmul_eq_mul] at h1'
  have hcount : (k : ℝ) * ((legitTuples inst k).card : ℝ)
      ≤ ((legitTuples inst (k - 1)).card : ℝ) * (Fintype.card E : ℝ) := by
    rw [← hL, hone, hRc]
    exact hextle
  have hsum :
      ∑ S ∈ legitTuples inst (k - 1), (1 - s) / 2 * Fintype.card E ≤
        ∑ S ∈ legitTuples inst (k - 1),
          ∑ e ∈ inst.extSet k S,
            pointSingledFailProbOn inst β q s₂ S e := by
    exact Finset.sum_le_sum fun S (hS : S ∈ legitTuples inst (k - 1)) =>
      le_sum_extSet_pointSingledFailProbOn
        (inst := inst) (β := β) (q := q) hs1 h0 h1 hk hreg hsat hsize s₂ hS
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hbij := sum_legitTuples_sum_erase
    (inst := inst) hk (pointSingledFailProbOn inst β q s₂)
  have hkey : (1 - s) / 2 * (k : ℝ) * ((legitTuples inst k).card : ℝ)
      ≤ ∑ U ∈ legitTuples inst k, ∑ e₀ ∈ U,
          pointSingledFailProb inst β q s₂ U e₀ := by
    simp only [pointSingledFailProb_eq]
    rw [hbij]
    nlinarith [hsum, hcount, hs]
  unfold Probability.avgOn
  simp only [dite_eq_right (Nat.ne_of_gt hcard0)]
  apply (le_div_iff₀ hNR).2
  exact hkey

open Classical in
/-- On average over legitimate `k`-tuples, at least `(1-s)k/2` equations `e₀ ∈ U` are violated by
the supported-advice assignment (in probability over restrictions and point lists). -/
theorem le_avgOn_sum_pointSupportedSingledFailProb
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (1 - s) / 2 * k ≤ Probability.avgOn (legitTuples inst k)
      (fun U => ∑ e₀ ∈ U,
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) := by
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hcard0 : 0 < (legitTuples inst k).card := Finset.card_pos.2 hne
  have hNR : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by exact_mod_cast hcard0
  have hone := sum_legitTuples_sum_erase (inst := inst) hk (fun _ _ => (1 : ℝ))
  have hL : ∑ U ∈ legitTuples inst k, ∑ _e ∈ U, (1 : ℝ)
      = (k : ℝ) * ((legitTuples inst k).card : ℝ) := by
    rw [Finset.sum_congr rfl fun U hU => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_of_mem_legitTuples hU],
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hRc : ∑ S ∈ legitTuples inst (k - 1), ∑ _e ∈ inst.extSet k S, (1 : ℝ)
      = ∑ S ∈ legitTuples inst (k - 1), ((inst.extSet k S).card : ℝ) :=
    Finset.sum_congr rfl fun S _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hextle : ∑ S ∈ legitTuples inst (k - 1), ((inst.extSet k S).card : ℝ)
      ≤ ((legitTuples inst (k - 1)).card : ℝ) * (Fintype.card E : ℝ) := by
    have h1' : ∑ S ∈ legitTuples inst (k - 1), ((inst.extSet k S).card : ℝ)
        ≤ ∑ _S ∈ legitTuples inst (k - 1), (Fintype.card E : ℝ) :=
      Finset.sum_le_sum fun S _ => by exact_mod_cast Finset.card_le_univ (inst.extSet k S)
    rwa [Finset.sum_const, nsmul_eq_mul] at h1'
  have hcount : (k : ℝ) * ((legitTuples inst k).card : ℝ)
      ≤ ((legitTuples inst (k - 1)).card : ℝ) * (Fintype.card E : ℝ) := by
    rw [← hL, hone, hRc]
    exact hextle
  have hsum :
      ∑ S ∈ legitTuples inst (k - 1), (1 - s) / 2 * Fintype.card E ≤
        ∑ S ∈ legitTuples inst (k - 1),
          ∑ e ∈ inst.extSet k S,
            pointSupportedSingledFailProbOn inst β q s₂ S e := by
    exact Finset.sum_le_sum fun S (hS : S ∈ legitTuples inst (k - 1)) =>
      le_sum_extSet_pointSupportedSingledFailProbOn
        (inst := inst) (β := β) (q := q) hs1 h0 h1 hk hreg hsat hsize s₂ hS
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hbij := sum_legitTuples_sum_erase
    (inst := inst) hk (pointSupportedSingledFailProbOn inst β q s₂)
  have hkey : (1 - s) / 2 * (k : ℝ) * ((legitTuples inst k).card : ℝ)
      ≤ ∑ U ∈ legitTuples inst k, ∑ e₀ ∈ U,
          pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀ := by
    rw [hbij]
    nlinarith [hsum, hcount, hs]
  unfold Probability.avgOn
  simp only [dite_eq_right (Nat.ne_of_gt hcard0)]
  apply (le_div_iff₀ hNR).2
  exact hkey

open Classical in
/-- The rejection probability, averaged over point lists, on the branch that singles out `x` at
`e₀`; the restriction `p'` covers the other equations `U.erase e₀`. -/
def pointBranchReject (inst : ThreeLin ι E) (q : ℕ) (U : Finset E) (e₀ : E)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) (x : ι)
    (p' : ∀ e ∈ U.erase e₀, Option ι) : ℝ :=
  adviceAvg q (insert x (pointVariables inst (U.erase e₀) p')) (fun z =>
    if pointsAccepts inst U (insert x (pointVariables inst (U.erase e₀) p'))
        (s₁ U (liftAdvice z))
        (s₂ (insert x (pointVariables inst (U.erase e₀) p')) (liftAdvice z))
    then (0 : ℝ) else 1)

omit [Fintype E] in
open Classical in
/-- Supported-advice failure at `e₀`, scaled by `2⁻q`, is at most the sum over the three
branches of the restriction-weighted branch rejection.

The failure-catching inequality is applied to each supported point list, and
`adviceAvg_of_insert_supported` transfers the average to the branch point average. -/
theorem pointSupportedSingledFailProb_mul_le_pointBranchRejectSum
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {q : ℕ} {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (1 : ℝ) / (2 : ℝ) ^ q *
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀ ≤
      ∑ x ∈ inst.vars e₀,
        wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀))
          (pointBranchReject inst q U e₀ s₁ s₂ x) := by
  have hprob := isProbWeight_restrictionWeight (inst := inst) hβ0 hβ1 (U.erase e₀)
  let c : ℝ := (1 : ℝ) / (2 : ℝ) ^ q
  have hpoint : ∀ p' ∈ restrictionFinset inst (U.erase e₀),
      c * adviceAvg q (pointVariables inst (U.erase e₀) p') (fun z =>
        if inst.Satisfies
            (pointSupportedSingledAssign s₂ (pointVariables inst (U.erase e₀) p') z) e₀
        then (0 : ℝ) else 1) ≤
      ∑ x ∈ inst.vars e₀, pointBranchReject inst q U e₀ s₁ s₂ x p' := by
    intro p' _
    let V₀ := pointVariables inst (U.erase e₀) p'
    have hcatch : ∀ z : PointAdvice ι q V₀,
        (if inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀
          then (0 : ℝ) else 1) ≤
          ∑ x ∈ inst.vars e₀,
            (if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
              then (0 : ℝ) else 1) := by
      intro z
      by_cases hfail : ¬ inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀
      · have h := one_le_sum_point_reject_of_not_satisfies
          (inst := inst) he₀ (V₀ := V₀) (a := liftAdvice z) s₁ s₂ (by
            simpa [pointSupportedSingledAssign] using hfail)
        calc
          (if inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀
              then (0 : ℝ) else 1) = 1 := by simp [hfail]
          _ ≤ _ := h
      · have hnonneg : 0 ≤ ∑ x ∈ inst.vars e₀,
            (if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
              then (0 : ℝ) else 1) := by
          apply Finset.sum_nonneg
          intro x _
          split <;> norm_num
        have hsat : inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀ := by
          exact not_not.mp hfail
        simpa [hsat] using hnonneg
    have havg := Probability.avg_le_avg hcatch
    rw [DKKMS.avg_sum_comm] at havg
    have havg' :
        adviceAvg q V₀ (fun z =>
          if inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀
            then (0 : ℝ) else 1) ≤
          ∑ x ∈ inst.vars e₀, adviceAvg q V₀ (fun z =>
            if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
              then (0 : ℝ) else 1) := by
      simpa [adviceAvg, V₀] using havg
    have hxavg : ∀ x ∈ inst.vars e₀,
        c * adviceAvg q V₀ (fun z =>
            if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
              then (0 : ℝ) else 1) ≤
          pointBranchReject inst q U e₀ s₁ s₂ x p' := by
      intro x _
      let Vx := insert x V₀
      let f : PointAdvice ι q Vx → ℝ := fun z =>
        if pointsAccepts inst U Vx (s₁ U (liftAdvice z)) (s₂ Vx (liftAdvice z))
          then (0 : ℝ) else 1
      have hf : ∀ z, 0 ≤ f z := by
        intro z
        dsimp [f]
        split <;> norm_num
      have hmass := adviceAvg_of_insert_supported (V₀ := V₀) (x := x) f hf
      simpa [c, Vx, f, pointBranchReject] using hmass
    have hscaled :
        c * adviceAvg q V₀ (fun z =>
          if inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀
            then (0 : ℝ) else 1) ≤
          c * ∑ x ∈ inst.vars e₀, adviceAvg q V₀ (fun z =>
            if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
              then (0 : ℝ) else 1) :=
      mul_le_mul_of_nonneg_left havg' (by positivity)
    calc
      c * adviceAvg q V₀ (fun z =>
          if inst.Satisfies (pointSupportedSingledAssign s₂ V₀ z) e₀
            then (0 : ℝ) else 1) ≤
          c * ∑ x ∈ inst.vars e₀, adviceAvg q V₀ (fun z =>
            if pointsAccepts inst U (insert x V₀)
                (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
              then (0 : ℝ) else 1) := hscaled
      _ = ∑ x ∈ inst.vars e₀, c * adviceAvg q V₀ (fun z =>
          if pointsAccepts inst U (insert x V₀)
              (s₁ U (liftAdvice z)) (s₂ (insert x V₀) (liftAdvice z))
            then (0 : ℝ) else 1) := by rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ inst.vars e₀, pointBranchReject inst q U e₀ s₁ s₂ x p' :=
        Finset.sum_le_sum hxavg
  calc
    (1 : ℝ) / (2 : ℝ) ^ q *
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀ =
      wexp (restrictionFinset inst (U.erase e₀))
        (restrictionWeight inst β (U.erase e₀)) (fun p' =>
          c * adviceAvg q (pointVariables inst (U.erase e₀) p') (fun z =>
            if inst.Satisfies
                (pointSupportedSingledAssign s₂ (pointVariables inst (U.erase e₀) p') z) e₀
            then (0 : ℝ) else 1)) := by
      unfold pointSupportedSingledFailProbOn wexp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p' _
      dsimp
      ring
    _ ≤ wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀)) (fun p' =>
            ∑ x ∈ inst.vars e₀, pointBranchReject inst q U e₀ s₁ s₂ x p') :=
      hprob.wexp_le_wexp hpoint
    _ = ∑ x ∈ inst.vars e₀,
        wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀))
          (pointBranchReject inst q U e₀ s₁ s₂ x) := by
      rw [DKKMS.wexp_sum]

open Classical in
/-- The rejection probability of the points verifier on a fixed tuple `U`, averaged over
restrictions and point lists. -/
def pointRejectInner (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) (U : Finset E) : ℝ :=
  wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
    let V := pointVariables inst U p
    adviceAvg q V (fun z =>
      if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
      then (0 : ℝ) else 1))

omit [Fintype E] in
open Classical in
/-- Zero-list failure at `e₀`, scaled by any `ρ` below the zero-list mass of every branch, is at
most the sum over the three branches of the restriction-weighted branch rejection. -/
theorem pointSingledFailProb_mul_le_pointBranchRejectSum
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {q : ℕ} {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ (p' : ∀ e ∈ U.erase e₀, Option ι) (x : ι), x ∈ inst.vars e₀ →
      ρ ≤ (1 : ℝ) /
        (Fintype.card (PointAdvice ι q
          (insert x (pointVariables inst (U.erase e₀) p'))) : ℝ))
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    ρ * pointSingledFailProb inst β q s₂ U e₀ ≤
      ∑ x ∈ inst.vars e₀,
        wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀))
          (pointBranchReject inst q U e₀ s₁ s₂ x) := by
  have hprob := isProbWeight_restrictionWeight (inst := inst) hβ0 hβ1 (U.erase e₀)
  have hpoint : ∀ p' ∈ restrictionFinset inst (U.erase e₀),
      ρ * (if inst.Satisfies
          (pointSingledAssign s₂ (pointVariables inst (U.erase e₀) p')) e₀
        then (0 : ℝ) else 1) ≤
        ∑ x ∈ inst.vars e₀, pointBranchReject inst q U e₀ s₁ s₂ x p' := by
    intro p' hp'
    by_cases hfail : ¬ inst.Satisfies
        (pointSingledAssign s₂ (pointVariables inst (U.erase e₀) p')) e₀
    · have hlocal := point_zero_reject_avg_ge_of_mass
        (inst := inst) he₀ hρ0
        (fun x hx => hρ p' x hx) s₁ s₂ hfail
      simpa [pointBranchReject, hfail] using hlocal
    · have hsat : inst.Satisfies
          (pointSingledAssign s₂ (pointVariables inst (U.erase e₀) p')) e₀ := by
        by_contra hnot
        exact hfail hnot
      have hnonneg : 0 ≤ ∑ x ∈ inst.vars e₀,
          pointBranchReject inst q U e₀ s₁ s₂ x p' := by
        apply Finset.sum_nonneg
        intro x hx
        unfold pointBranchReject
        unfold adviceAvg
        apply Probability.avg_nonneg
        intro z
        split <;> norm_num
      simp [hsat]
      exact hnonneg
  calc
    ρ * pointSingledFailProb inst β q s₂ U e₀ =
        wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀)) (fun p' =>
            ρ * (if inst.Satisfies
                (pointSingledAssign s₂ (pointVariables inst (U.erase e₀) p')) e₀
              then (0 : ℝ) else 1)) := by
      unfold pointSingledFailProb wexp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p' hp'
      ring
    _ ≤ wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀)) (fun p' =>
            ∑ x ∈ inst.vars e₀, pointBranchReject inst q U e₀ s₁ s₂ x p') :=
      hprob.wexp_le_wexp hpoint
    _ = ∑ x ∈ inst.vars e₀,
        wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀))
          (pointBranchReject inst q U e₀ s₁ s₂ x) := by
      rw [DKKMS.wexp_sum]

omit [Fintype E] in
open Classical in
/-- Each single-variable branch at `e₀` has restriction weight `β/3`, so `β/3` times the branch
rejection sum is at most the rejection probability `pointRejectInner` on `U`. -/
theorem pointBranchRejectSum_mul_le_pointRejectInner
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {q : ℕ} {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (β / 3) * ∑ x ∈ inst.vars e₀,
        wexp (restrictionFinset inst (U.erase e₀))
          (restrictionWeight inst β (U.erase e₀))
          (pointBranchReject inst q U e₀ s₁ s₂ x) ≤
      pointRejectInner inst β q s₁ s₂ U := by
  let R := restrictionFinset inst (U.erase e₀)
  let w := restrictionWeight inst β (U.erase e₀)
  let F : Option ι → ℝ := fun o =>
    wexp R w (fun p' =>
      let V := pointVariables inst U (consRestr U e₀ o p')
      adviceAvg q V (fun z =>
        if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
        then (0 : ℝ) else 1))
  have hprob : IsProbWeight R w := by
    exact isProbWeight_restrictionWeight hβ0 hβ1 (U.erase e₀)
  have hFnonneg : ∀ o, 0 ≤ F o := by
    intro o
    unfold F
    apply hprob.wexp_nonneg
    intro p' hp'
    dsimp
    unfold adviceAvg
    apply Probability.avg_nonneg
    intro z
    split <;> norm_num
  have hsplit : pointRejectInner inst β q s₁ s₂ U =
      ∑ o : Option ι, stepWeight inst β e₀ o * F o := by
    unfold pointRejectInner F R w
    exact wexp_restrictionWeight_split inst β he₀ (fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun z =>
        if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
        then (0 : ℝ) else 1))
  have hnonneg : ∀ o ∈ (Finset.univ : Finset (Option ι)),
      o ∉ (inst.vars e₀).image Option.some →
      0 ≤ stepWeight inst β e₀ o * F o := by
    intro o _ _
    exact mul_nonneg (stepWeight_nonneg hβ0 hβ1 e₀ o) (hFnonneg o)
  have hsum_le :
      ∑ o ∈ (inst.vars e₀).image Option.some,
          stepWeight inst β e₀ o * F o ≤
        ∑ o ∈ (Finset.univ : Finset (Option ι)),
          stepWeight inst β e₀ o * F o := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) hnonneg
  have hsum_image :
      ∑ o ∈ (inst.vars e₀).image Option.some,
          stepWeight inst β e₀ o * F o =
        ∑ x ∈ inst.vars e₀,
          stepWeight inst β e₀ (some x) * F (some x) := by
    rw [Finset.sum_image (fun a _ b _ hab => Option.some_injective ι hab)]
  have hbranch : ∀ x ∈ inst.vars e₀,
      F (some x) =
        wexp R w (pointBranchReject inst q U e₀ s₁ s₂ x) := by
    intro x hx
    apply congrArg (wexp R w)
    funext p'
    dsimp [F, pointBranchReject]
    have hV : pointVariables inst U (consRestr U e₀ (some x) p') =
        insert x (pointVariables inst (U.erase e₀) p') := by
      change restrVars inst U (consRestr U e₀ (some x) p') =
        insert x (restrVars inst (U.erase e₀) p')
      exact restrVars_consRestr he₀ p'
    rw [hV]
  calc
    (β / 3) * ∑ x ∈ inst.vars e₀,
        wexp R w (pointBranchReject inst q U e₀ s₁ s₂ x) =
      ∑ x ∈ inst.vars e₀,
        stepWeight inst β e₀ (some x) * F (some x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [stepWeight_some, ite_eq_left hx, hbranch x hx]
    _ = ∑ o ∈ (inst.vars e₀).image Option.some,
          stepWeight inst β e₀ o * F o := hsum_image.symm
    _ ≤ ∑ o ∈ (Finset.univ : Finset (Option ι)),
          stepWeight inst β e₀ o * F o := hsum_le
    _ = pointRejectInner inst β q s₁ s₂ U := hsplit.symm

omit [Fintype E] in
open Classical in
/-- Supported-advice failure at `e₀`, scaled by `(β/3) * 2⁻q`, is at most the rejection
probability on `U`. -/
theorem pointSupportedSingledFailProb_mul_le_pointRejectInner
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {q : ℕ} {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q) *
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀ ≤
      pointRejectInner inst β q s₁ s₂ U := by
  have hfirst := pointSupportedSingledFailProb_mul_le_pointBranchRejectSum
    (inst := inst) hβ0 hβ1 he₀ s₁ s₂
  have hsecond := pointBranchRejectSum_mul_le_pointRejectInner
    (inst := inst) hβ0 hβ1 he₀ s₁ s₂
  have hscale := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ β / 3)
  calc
    (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q) *
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀ =
        (β / 3) *
          (((1 : ℝ) / (2 : ℝ) ^ q) *
            pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) := by
      ring
    _ ≤ (β / 3) * ∑ x ∈ inst.vars e₀,
          wexp (restrictionFinset inst (U.erase e₀))
            (restrictionWeight inst β (U.erase e₀))
            (pointBranchReject inst q U e₀ s₁ s₂ x) := hscale
    _ ≤ pointRejectInner inst β q s₁ s₂ U := hsecond

omit [Fintype E] in
open Classical in
/-- Zero-list failure at `e₀`, scaled by `(β/3) * ρ` for any `ρ` below the zero-list mass of every
branch, is at most the rejection probability on `U`. -/
theorem pointSingledFailProb_mul_le_pointRejectInner
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {q : ℕ} {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ (p' : ∀ e ∈ U.erase e₀, Option ι) (x : ι), x ∈ inst.vars e₀ →
      ρ ≤ (1 : ℝ) /
        (Fintype.card (PointAdvice ι q
          (insert x (pointVariables inst (U.erase e₀) p'))) : ℝ))
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (β / 3) * ρ * pointSingledFailProb inst β q s₂ U e₀ ≤
      pointRejectInner inst β q s₁ s₂ U := by
  have hfirst := pointSingledFailProb_mul_le_pointBranchRejectSum
    (inst := inst) hβ0 hβ1 he₀ hρ0 hρ s₁ s₂
  have hsecond := pointBranchRejectSum_mul_le_pointRejectInner
    (inst := inst) hβ0 hβ1 he₀ s₁ s₂
  have hscale := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ β / 3)
  calc
    (β / 3) * ρ * pointSingledFailProb inst β q s₂ U e₀ =
        (β / 3) * (ρ * pointSingledFailProb inst β q s₂ U e₀) := by ring
    _ ≤ (β / 3) * ∑ x ∈ inst.vars e₀,
          wexp (restrictionFinset inst (U.erase e₀))
            (restrictionWeight inst β (U.erase e₀))
            (pointBranchReject inst q U e₀ s₁ s₂ x) := hscale
    _ ≤ pointRejectInner inst β q s₁ s₂ U := hsecond

open Classical in
/-- On a legitimate `k`-tuple, zero-list failure at `e₀`, scaled by `(β/3) * 2^(-3*q*k)`, is at
most the rejection probability on `U`. The supported-advice event gives the better factor `2⁻q`
(`pointSupportedSingledFailProb_mul_le_pointRejectInner`). -/
theorem pointSingledFailProb_mul_le_pointRejectInner_of_legit
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E} {e₀ : E}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : U ∈ legitTuples inst k) (he₀ : e₀ ∈ U)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ (q * (3 * k))) *
        pointSingledFailProb inst β q s₂ U e₀ ≤
      pointRejectInner inst β q s₁ s₂ U := by
  exact pointSingledFailProb_mul_le_pointRejectInner
    (inst := inst) hβ0 hβ1 he₀
    (ρ := (1 : ℝ) / (2 : ℝ) ^ (q * (3 * k)))
    (by positivity)
    (fun p' x _ => pointAdvice_zero_mass_ge_of_card_le
      (q := q) (d := 3 * k)
      (insert x (pointVariables inst (U.erase e₀) p'))
      (point_branch_window_card_le_three_mul hU he₀ (p' := p') x))
    s₁ s₂

open Classical in
/-- The average rejection probability over legitimate tuples is at least
`β / 3 * 2^(-3*q*k) * (1-s) / 2`, from the zero-list first moment. -/
theorem le_avgOn_pointRejectInner_of_legit
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ (q * (3 * k))) * ((1 - s) / 2) ≤
      Probability.avgOn (legitTuples inst k) (fun U => pointRejectInner inst β q s₁ s₂ U) := by
  let ρ : ℝ := 1 / (2 : ℝ) ^ (q * (3 * k))
  let c : ℝ := (β / 3) * ρ
  have hc0 : 0 ≤ c := by
    dsimp [c, ρ]
    positivity
  have hagg := le_avgOn_sum_pointSingledFailProb
    (inst := inst) (β := β) hs1 h0 h1 hk hne hreg hsat hsize s₂
  have hsumU : ∀ U ∈ legitTuples inst k,
      c * (∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) ≤
        (k : ℝ) * pointRejectInner inst β q s₁ s₂ U := by
    intro U hU
    have hsum : c * (∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) ≤
        ∑ e₀ ∈ U, pointRejectInner inst β q s₁ s₂ U := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e₀ he₀ => by
        simpa [c, ρ] using
          pointSingledFailProb_mul_le_pointRejectInner_of_legit
            (inst := inst) h0 h1 hU he₀ s₁ s₂
    calc
      c * (∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) ≤
          ∑ e₀ ∈ U, pointRejectInner inst β q s₁ s₂ U := hsum
      _ = (k : ℝ) * pointRejectInner inst β q s₁ s₂ U := by
        rw [Finset.sum_const, nsmul_eq_mul, card_of_mem_legitTuples hU]
  have havg := KMS.avgOn_le_avgOn _ hsumU
  have havg' :
      c * Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) ≤
        (k : ℝ) * Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) := by
    calc
      c * Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) =
          Probability.avgOn (legitTuples inst k)
            (fun U => c * (∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀)) := by
        symm
        exact DKKMS.avgOn_const_mul _ _ _
      _ ≤ Probability.avgOn (legitTuples inst k)
          (fun U => (k : ℝ) * pointRejectInner inst β q s₁ s₂ U) := havg
      _ = (k : ℝ) * Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) :=
        DKKMS.avgOn_const_mul _ _ _
  have hmul := mul_le_mul_of_nonneg_left hagg hc0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have htarget :
      ((β / 3) * ρ * ((1 - s) / 2)) * (k : ℝ) ≤
        Probability.avgOn (legitTuples inst k)
            (fun U => pointRejectInner inst β q s₁ s₂ U) * (k : ℝ) := by
    calc
      ((β / 3) * ρ * ((1 - s) / 2)) * (k : ℝ) =
          c * ((1 - s) / 2 * (k : ℝ)) := by
        dsimp [c]
        ring
      _ ≤ c * Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U, pointSingledFailProb inst β q s₂ U e₀) := hmul
      _ ≤ (k : ℝ) * Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) := havg'
      _ = Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) * (k : ℝ) := by ring
  exact le_of_mul_le_mul_right htarget hkR

open Classical in
/-- The average rejection probability over legitimate tuples is at least
`β / 3 * 2⁻q * (1-s) / 2`, from the supported-advice first moment. -/
theorem le_avgOn_pointRejectInner_of_supported
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q) * ((1 - s) / 2) ≤
      Probability.avgOn (legitTuples inst k) (fun U => pointRejectInner inst β q s₁ s₂ U) := by
  let c : ℝ := (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have hagg := le_avgOn_sum_pointSupportedSingledFailProb
    (inst := inst) (β := β) hs1 h0 h1 hk hne hreg hsat hsize s₂
  have hsumU : ∀ U ∈ legitTuples inst k,
      c * (∑ e₀ ∈ U,
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) ≤
        (k : ℝ) * pointRejectInner inst β q s₁ s₂ U := by
    intro U hU
    have hsum : c * (∑ e₀ ∈ U,
        pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) ≤
        ∑ e₀ ∈ U, pointRejectInner inst β q s₁ s₂ U := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e₀ he₀ => by
        simpa [c] using
          pointSupportedSingledFailProb_mul_le_pointRejectInner
            (inst := inst) h0 h1 he₀ s₁ s₂
    calc
      c * (∑ e₀ ∈ U,
          pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) ≤
          ∑ e₀ ∈ U, pointRejectInner inst β q s₁ s₂ U := hsum
      _ = (k : ℝ) * pointRejectInner inst β q s₁ s₂ U := by
        rw [Finset.sum_const, nsmul_eq_mul, card_of_mem_legitTuples hU]
  have havg := KMS.avgOn_le_avgOn _ hsumU
  have havg' :
      c * Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U,
            pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) ≤
        (k : ℝ) * Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) := by
    calc
      c * Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U,
            pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) =
          Probability.avgOn (legitTuples inst k)
            (fun U => c * (∑ e₀ ∈ U,
              pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀)) := by
        symm
        exact DKKMS.avgOn_const_mul _ _ _
      _ ≤ Probability.avgOn (legitTuples inst k)
          (fun U => (k : ℝ) * pointRejectInner inst β q s₁ s₂ U) := havg
      _ = (k : ℝ) * Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) :=
        DKKMS.avgOn_const_mul _ _ _
  have hmul := mul_le_mul_of_nonneg_left hagg hc0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have htarget :
      (c * ((1 - s) / 2)) * (k : ℝ) ≤
        Probability.avgOn (legitTuples inst k)
            (fun U => pointRejectInner inst β q s₁ s₂ U) * (k : ℝ) := by
    calc
      (c * ((1 - s) / 2)) * (k : ℝ) =
          c * ((1 - s) / 2 * (k : ℝ)) := by ring
      _ ≤ c * Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U,
            pointSupportedSingledFailProbOn inst β q s₂ (U.erase e₀) e₀) := hmul
      _ ≤ (k : ℝ) * Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) := havg'
      _ = Probability.avgOn (legitTuples inst k)
          (fun U => pointRejectInner inst β q s₁ s₂ U) * (k : ℝ) := by ring
  dsimp [c] at htarget
  exact le_of_mul_le_mul_right htarget hkR

open Classical in
/-- The value of the points game and the average rejection probability over legitimate tuples
sum to `1`. The identity holds at each restriction and point list, inside the outer average. -/
theorem pointsValue_add_avgOn_pointRejectInner_eq_one
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ +
        Probability.avgOn (legitTuples inst k) (fun U => pointRejectInner inst β q s₁ s₂ U) = 1 := by
  unfold pointsValue pointsExp pointRejectInner
  rw [← DKKMS.avgOn_add]
  apply (DKKMS.avgOn_congr _ ?_).trans (DKKMS.avgOn_const hne 1)
  intro U _
  rw [← DKKMS.wexp_add]
  calc
    _ = wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun _ => (1 : ℝ)) := by
      apply congrArg (wexp (restrictionFinset inst U) (restrictionWeight inst β U))
      funext p
      dsimp
      let V := pointVariables inst U p
      let A : PointAdvice ι q V → ℝ := fun z =>
        if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
        then (1 : ℝ) else 0
      let R : PointAdvice ι q V → ℝ := fun z =>
        if pointsAccepts inst U V (s₁ U (liftAdvice z)) (s₂ V (liftAdvice z))
        then (0 : ℝ) else 1
      change adviceAvg q V A + adviceAvg q V R = 1
      have hpoint : ∀ z : PointAdvice ι q V, A z + R z = 1 := by
        intro z
        dsimp [A, R]
        split <;> norm_num
      calc
        adviceAvg q V A + adviceAvg q V R =
            adviceAvg q V (fun z => A z + R z) := by
          unfold adviceAvg
          symm
          exact Probability.avg_add _ _
        _ = 1 := by
          rw [show (fun z : PointAdvice ι q V => A z + R z) =
              (fun _ => (1 : ℝ)) from funext hpoint]
          exact adviceAvg_const q V 1
    _ = 1 := (isProbWeight_restrictionWeight hβ0 hβ1 U).wexp_const 1

open Classical in
/-- Soundness of the points game with the weaker factor from the zero-list event: the value is at
most `1 - β / 3 * 2^(-3*q*k) * (1-s) / 2`. -/
theorem pointsValue_le_one_sub_literal_rejection
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      1 - (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ (q * (3 * k))) * ((1 - s) / 2) := by
  have hreject := le_avgOn_pointRejectInner_of_legit
    (inst := inst) (β := β) hs1 h0 h1 hk hne hreg hsat hsize s₁ s₂
  have hcomp := pointsValue_add_avgOn_pointRejectInner_eq_one
    (inst := inst) (β := β) h0 h1 hne s₁ s₂
  linarith

open Classical in
/-- Soundness of the KMS points game: for `k ≥ 1`, a regular instance with a legitimate
`k`-tuple in which every assignment satisfies at most an `s`-fraction of the equations
(`s < 1`), and `482 * k ≤ (1 - s) * |E|`, every strategy pair wins with probability at most
`1 - β / 3 * 2⁻q * (1-s) / 2`. The factor `2⁻q` is the mass of the supported-advice event. -/
theorem pointsValue_le_one_sub_supported_rejection
    {inst : ThreeLin ι E} {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hk : 1 ≤ k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      1 - (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q) * ((1 - s) / 2) := by
  have hreject := le_avgOn_pointRejectInner_of_supported
    (inst := inst) (β := β) hs1 h0 h1 hk hne hreg hsat hsize s₁ s₂
  have hcomp := pointsValue_add_avgOn_pointRejectInner_eq_one
    (inst := inst) (β := β) h0 h1 hne s₁ s₂
  linarith

end OuterPoints
end UniqueGames.KMS
