import Mathlib
import Slice.SymmetricGroup.PBiased.CubeSideKLLM
import Slice.SymmetricGroup.PBiased.CubeSideSummation
import Slice.SymmetricGroup.PBiased.MomentCore

/-!
# The analytic-global fourth-moment bound on `S_n`

The direct approach of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric
group*, §6 (Theorem 6.8, corrected as in the component's `ERRATA.md`, E225 and E226): if
`F : S_n → ℝ` has a layered normalized representation `a` of degree `d` all of whose analytic
influences are at most `E`, then `E[F⁴] ≤ 2^(40 d²) E²` (`layered_permFourthMoment_le`).

The fourth moment is expanded as a sum over compatible patterns of four coefficient tuples
(`permFourthMoment_eq_pattern_sum`). Patterns with an isolated source label vanish by the
normalizing relations, and the remaining patterns are bounded by contracting the free components
of their equality graphs with Cauchy–Schwarz (`graph_anchor_free_contraction`,
`abs_rawPatternGraphSum_le`), giving the homogeneous bound
`homogeneous_permFourthMoment_le_of_global`. The large (`32 d² ≤ n`) and small dimension ranges
are treated separately.
-/

open Finset
open scoped BigOperators
namespace Slice.SymmetricGroup.AnalyticContraction

/-- Cauchy–Schwarz for a contraction over `D` with an index `c : C` shared by both factors:
the square mass of `(a, b, c) ↦ ∑_z f a c z · g b c z` is at most the product of the square masses
of `f` and `g`. The shared index is summed in each factor separately. -/
theorem contraction_sq_sum_le {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C → D → ℝ) (g : B → C → D → ℝ) :
    (∑ c : C, ∑ a : A, ∑ b : B, (∑ z : D, f a c z * g b c z)^2) ≤
      (∑ c : C, ∑ a : A, ∑ z : D, f a c z^2) *
        (∑ c : C, ∑ b : B, ∑ z : D, g b c z^2) := by
  classical
  have hlocal (c : C) :
      (∑ a : A, ∑ b : B, (∑ z : D, f a c z * g b c z)^2) ≤
        (∑ a : A, ∑ z : D, f a c z^2) *
          (∑ b : B, ∑ z : D, g b c z^2) := by
    rw [sum_mul_sum]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    exact sum_mul_sq_le_sq_mul_sq univ (f a c) (g b c)
  calc
    _ ≤ ∑ c : C, (∑ a : A, ∑ z : D, f a c z^2) *
        (∑ b : B, ∑ z : D, g b c z^2) :=
      sum_le_sum (fun c _ => hlocal c)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro c hc
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact single_le_sum (f := fun c : C => ∑ b : B, ∑ z : D, g b c z^2)
        (fun _ _ => by positivity) (mem_univ c)

/-- Cauchy–Schwarz for a contraction of four factors `f₁, …, f₄`. The eleven index types
`U, A, …, J` are the variables shared by at least two of the factors, one type for each set of
at least two factors; the square of the full contraction is at most the product of the four
square masses. The factors are contracted in order (`f₁` with `f₂`, then with `f₃`, then with
`f₄`), each step by `contraction_sq_sum_le` or Cauchy–Schwarz. -/
theorem four_factor_sq_sum_le
    {U A B C D E F G H I J : Type*}
    [Fintype U] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Fintype F] [Fintype G] [Fintype H] [Fintype I] [Fintype J]
    (f₁ : (F × G × J) → (A × B × H) → U → ℝ)
    (f₂ : (F × G × J) → (C × D × I) → U → ℝ)
    (f₃ : (H × I × J) → E → (A × C × F) → ℝ)
    (f₄ : (H × I × J) → (B × D × G) → E → ℝ) :
    (∑ c : H × I × J, ∑ a : B × D × G, ∑ b : E,
      f₄ c a b * ∑ z : A × C × F,
        (∑ u : U,
          f₁ (z.2.2, a.2.2, c.2.2) (z.1, a.1, c.1) u *
          f₂ (z.2.2, a.2.2, c.2.2) (z.2.1, a.2.1, c.2.1) u) *
        f₃ c b z)^2 ≤
      (∑ c, ∑ a, ∑ u, f₁ c a u^2) *
      (∑ c, ∑ a, ∑ u, f₂ c a u^2) *
      (∑ c, ∑ a, ∑ u, f₃ c a u^2) *
      (∑ c, ∑ a, ∑ u, f₄ c a u^2) := by
  classical
  let f₁₂ : (H × I × J) → (B × D × G) → (A × C × F) → ℝ :=
    fun c a z => ∑ u : U,
      f₁ (z.2.2, a.2.2, c.2.2) (z.1, a.1, c.1) u *
      f₂ (z.2.2, a.2.2, c.2.2) (z.2.1, a.2.1, c.2.1) u
  let e : ((H × I × J) × (B × D × G) × (A × C × F)) ≃
      ((F × G × J) × (A × B × H) × (C × D × I)) :=
    { toFun := fun ⟨⟨h,i,j⟩,⟨b,d,g⟩,⟨a,c,f⟩⟩ => ((f,g,j),(a,b,h),(c,d,i))
      invFun := fun ⟨⟨f,g,j⟩,⟨a,b,h⟩,⟨c,d,i⟩⟩ => ((h,i,j),(b,d,g),(a,c,f))
      left_inv := by rintro ⟨⟨h,i,j⟩,⟨b,d,g⟩,⟨a,c,f⟩⟩; rfl
      right_inv := by rintro ⟨⟨f,g,j⟩,⟨a,b,h⟩,⟨c,d,i⟩⟩; rfl }
  have hnorm :
      (∑ c, ∑ a, ∑ z, f₁₂ c a z^2) =
        ∑ c, ∑ a, ∑ b, (∑ u : U, f₁ c a u * f₂ c b u)^2 := by
    have hs := e.sum_comp (fun x => (∑ u : U, f₁ x.1 x.2.1 u * f₂ x.1 x.2.2 u)^2)
    simp only [Fintype.sum_prod_type] at hs ⊢
    exact hs
  have h₁₂ : (∑ c, ∑ a, ∑ z, f₁₂ c a z^2) ≤
      (∑ c, ∑ a, ∑ u, f₁ c a u^2) * (∑ c, ∑ a, ∑ u, f₂ c a u^2) := by
    rw [hnorm]
    exact contraction_sq_sum_le (fun a c u => f₁ c a u) (fun b c u => f₂ c b u)
  have h₁₂₃ := contraction_sq_sum_le
    (fun a c z => f₁₂ c a z) (fun b c z => f₃ c b z)
  have hlast := sum_mul_sq_le_sq_mul_sq
    (univ : Finset ((H × I × J) × (B × D × G) × E))
    (fun x => f₄ x.1 x.2.1 x.2.2)
    (fun x => ∑ z : A × C × F, f₁₂ x.1 x.2.1 z * f₃ x.1 x.2.2 z)
  simp only [Fintype.sum_prod_type] at hlast
  have hbound := mul_le_mul_of_nonneg_right h₁₂
    (show 0 ≤ ∑ c, ∑ a, ∑ z, f₃ c a z^2 by positivity)
  have hbound' := mul_le_mul_of_nonneg_left (h₁₂₃.trans hbound)
    (show 0 ≤ ∑ c, ∑ a, ∑ z, f₄ c a z^2 by positivity)
  simp only [Fintype.sum_prod_type] at hbound' ⊢
  have hout := hlast.trans hbound'
  convert hout using 1; ring

open UniqueGames.RichGames
open Slice.SymmetricGroup

theorem prefix_part_trans {s e k n : ℕ} (hse : s ≤ e) (hek : e ≤ k)
    (S : OrderedTuple k n) :
    orderedTuplePrefixPart hse (orderedTuplePrefixPart hek S) =
      orderedTuplePrefixPart (hse.trans hek) S := by
  apply Subtype.ext
  funext i
  unfold orderedTuplePrefixPart
  congr 1

theorem influence_eq_prefix_sum {s k n : ℕ} (hsk : s ≤ k)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer hsk a R V =
      (Nat.factorial k : ℝ)^2 / (n : ℝ)^(k-s) *
        ∑ S, ∑ T, if orderedTuplePrefixPart hsk S = R ∧
          orderedTuplePrefixPart hsk T = V then a S T^2 else 0 := by
  classical
  unfold permAnalyticInfluenceLayer
  congr 1
  have h := (orderedTuplePairSplitEquiv (n := n) hsk).sum_comp
    (fun ST => if orderedTuplePrefixPart hsk ST.1 = R ∧
      orderedTuplePrefixPart hsk ST.2 = V then a ST.1 ST.2^2 else 0)
  have hterm (X Y : OrderedTuple s n)
      (IJ : orderedTuplePairRemainder (m := k-s) X Y) :
      (if orderedTuplePrefixPart hsk
          ((orderedTuplePairSplitEquiv (n := n) hsk) ⟨X,Y,IJ⟩).1 = R ∧
        orderedTuplePrefixPart hsk
          ((orderedTuplePairSplitEquiv (n := n) hsk) ⟨X,Y,IJ⟩).2 = V
      then a ((orderedTuplePairSplitEquiv (n := n) hsk) ⟨X,Y,IJ⟩).1
          ((orderedTuplePairSplitEquiv (n := n) hsk) ⟨X,Y,IJ⟩).2 ^ 2 else 0) =
      (if X = R ∧ Y = V then
        a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) X Y IJ).1
          (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) X Y IJ).2 ^ 2
       else 0) := by
    change (if orderedTuplePrefixPart hsk
        (orderedTupleAppendAt (Nat.add_sub_of_le hsk) X IJ.1.1 IJ.2.1) = R ∧
        orderedTuplePrefixPart hsk
        (orderedTupleAppendAt (Nat.add_sub_of_le hsk) Y IJ.1.2 IJ.2.2) = V
      then _ else 0) = _
    rw [orderedTuplePrefixPart_append hsk, orderedTuplePrefixPart_append hsk]
    rfl
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type] at h
  simp_rw [hterm] at h
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true] at h ⊢
  exact h

theorem prefix_mass_tower {s e k n : ℕ} (hse : s ≤ e) (hek : e ≤ k)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) (R V : OrderedTuple s n) :
    (∑ P : OrderedTuple e n, ∑ Q : OrderedTuple e n,
      if orderedTuplePrefixPart hse P = R ∧ orderedTuplePrefixPart hse Q = V then
        ∑ S, ∑ T, if orderedTuplePrefixPart hek S = P ∧
          orderedTuplePrefixPart hek T = Q then a S T^2 else 0
      else 0) =
    ∑ S, ∑ T, if orderedTuplePrefixPart (hse.trans hek) S = R ∧
      orderedTuplePrefixPart (hse.trans hek) T = V then a S T^2 else 0 := by
  classical
  have hdist {X : Type} [Fintype X] (p : Prop) [Decidable p] (f : X → ℝ) :
      (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := by
    by_cases hp : p <;> simp [hp]
  simp_rw [hdist]
  rw [sum_comm]
  conv_lhs => arg 2; ext Q; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  conv_lhs => arg 2; ext Q; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  have hswap (P Q : OrderedTuple e n) :
      (if orderedTuplePrefixPart hse P = R ∧ orderedTuplePrefixPart hse Q = V then
        if orderedTuplePrefixPart hek S = P ∧ orderedTuplePrefixPart hek T = Q
        then a S T^2 else 0 else 0) =
      (if orderedTuplePrefixPart hek S = P then
        if orderedTuplePrefixPart hek T = Q then
          if orderedTuplePrefixPart hse P = R ∧ orderedTuplePrefixPart hse Q = V
          then a S T^2 else 0 else 0 else 0) := by
    by_cases hP : orderedTuplePrefixPart hek S = P <;>
      by_cases hQ : orderedTuplePrefixPart hek T = Q <;> simp [hP, hQ]
  simp_rw [hswap]
  simp [prefix_part_trans]


/-- The level-`e` marginal of a degree-`k` coefficient array: its coefficient at `(P, Q)` is
`√(I^A_{P,Q}) / e!`, the square root of the degree-`k` layer of the analytic influence at the
prefix pair. Its analytic influences equal those of `a` (`influence_coefficientMarginal`). -/
noncomputable def coefficientMarginal {e k n : ℕ} (hek : e ≤ k)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (P Q : OrderedTuple e n) : ℝ :=
  Real.sqrt (permAnalyticInfluenceLayer hek a P Q) / (Nat.factorial e : ℝ)

theorem influence_coefficientMarginal {s e k n : ℕ} (hse : s ≤ e) (hek : e ≤ k)
    (hn : 0 < n) (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer hse (coefficientMarginal hek a) R V =
      permAnalyticInfluenceLayer (hse.trans hek) a R V := by
  classical
  have hb (P Q : OrderedTuple e n) :
      coefficientMarginal hek a P Q ^ 2 =
        ((Nat.factorial k : ℝ)^2 / (n : ℝ)^(k-e) / (Nat.factorial e : ℝ)^2) *
          ∑ S, ∑ T, if orderedTuplePrefixPart hek S = P ∧
            orderedTuplePrefixPart hek T = Q then a S T^2 else 0 := by
    unfold coefficientMarginal
    rw [div_pow, Real.sq_sqrt (permAnalyticInfluenceLayer_nonneg hek a P Q),
      influence_eq_prefix_sum hek]
    ring
  have hscale (p : Prop) [Decidable p] (c x : ℝ) :
      (if p then c*x else 0) = c * (if p then x else 0) := by
    by_cases hp : p <;> simp [hp]
  rw [influence_eq_prefix_sum hse]
  simp_rw [hb, hscale, ← mul_sum]
  rw [prefix_mass_tower hse hek, influence_eq_prefix_sum (hse.trans hek)]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have he0 : (Nat.factorial e : ℝ) ≠ 0 := by positivity
  have hp : (n : ℝ)^(k-s) = (n : ℝ)^(e-s) * (n : ℝ)^(k-e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp

noncomputable section

theorem coefficientMarginal_coordinateSymmetric {e k n : ℕ} (hek : e ≤ k)
    (a : CoefficientArray k n) (ha : IsCoordinateSymmetric a) :
    IsCoordinateSymmetric (coefficientMarginal hek a) := by
  classical
  intro σ R V
  let v : Fin e ⊕ Fin (k-e) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hek))
  let τ : Equiv.Perm (Fin k) :=
    v.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin (k-e)))).trans v)
  have ht (i : Fin e) :
      τ (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)) =
        Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) (σ i)) := by
    change v ((Equiv.sumCongr σ (Equiv.refl _)) (v.symm (v (Sum.inl i)))) = _
    rw [v.symm_apply_apply]
    rfl
  have hp (S : OrderedTuple k n) :
      orderedTuplePrefixPart hek (orderedTupleReindex τ S) =
        orderedTupleReindex σ (orderedTuplePrefixPart hek S) := by
    apply Subtype.ext
    funext i
    exact congrArg S.1 (ht i)
  have hi : Function.Injective (orderedTupleReindex σ (n := n)) :=
    (orderedTupleReindexEquiv σ).injective
  unfold coefficientMarginal
  congr 2
  rw [influence_eq_prefix_sum hek, influence_eq_prefix_sum hek]
  congr 1
  let w := Equiv.prodCongr (orderedTupleReindexEquiv (n := n) τ)
    (orderedTupleReindexEquiv (n := n) τ)
  have hs := w.sum_comp (fun ST =>
    if orderedTuplePrefixPart hek ST.1 = orderedTupleReindex σ R ∧
      orderedTuplePrefixPart hek ST.2 = orderedTupleReindex σ V
    then a ST.1 ST.2^2 else 0)
  have heval (S T : OrderedTuple k n) :
      (if orderedTuplePrefixPart hek (w (S,T)).1 = orderedTupleReindex σ R ∧
        orderedTuplePrefixPart hek (w (S,T)).2 = orderedTupleReindex σ V
      then a (w (S,T)).1 (w (S,T)).2^2 else 0) =
      (if orderedTuplePrefixPart hek S = R ∧ orderedTuplePrefixPart hek T = V
      then a S T^2 else 0) := by
    change (if orderedTuplePrefixPart hek (orderedTupleReindex τ S) = _ ∧
      orderedTuplePrefixPart hek (orderedTupleReindex τ T) = _
      then a (orderedTupleReindex τ S) (orderedTupleReindex τ T)^2 else 0) = _
    rw [hp, hp, ha τ S T]
    simp only [hi.eq_iff]
  simp only [Fintype.sum_prod_type] at hs
  simp_rw [heval] at hs
  exact hs.symm

/-- A configuration of four pairs of ordered tuples, the `r`-th pair of length `e r`: the index
set of the expansion of a product of four p-biased lifts of possibly different degrees. -/
abbrev MixedPairConfig (e : Fin 4 → ℕ) (n : ℕ) :=
  ∀ r, OrderedTuple (e r) n × OrderedTuple (e r) n

/-- The cube coordinate `(S i, T i)` used by position `i = rl.2` of the `rl.1`-th pair `(S, T)`
of a mixed configuration. -/
def mixedPairCoord {e : Fin 4 → ℕ} {n : ℕ} (c : MixedPairConfig e n)
    (rl : Σ r, Fin (e r)) : Fin (n*n) :=
  pairCoordinate ((c rl.1).1.1 rl.2) ((c rl.1).2.1 rl.2)

/-- The number of positions of a mixed configuration that use the cube coordinate `q`. -/
def mixedPairMult {e : Fin 4 → ℕ} {n : ℕ} (c : MixedPairConfig e n)
    (q : Fin (n*n)) : ℕ :=
  #{rl | mixedPairCoord c rl = q}

/-- The p-biased mean of a product of four lifts, expanded over mixed configurations: each
configuration is weighted by the product of the four coefficients and by the central moment
`E[(x - p)^m]` of each cube coordinate, with `m` its multiplicity. -/
theorem mixed_lift_moment_eq {e : Fin 4 → ℕ} {n : ℕ} (p : ℝ)
    (a : ∀ r, CoefficientArray (e r) n) :
    (∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) p x *
      ∏ r, symmetricGroupPBiasedLift p (a r) x) =
    ∑ c : MixedPairConfig e n, (∏ r, a r (c r).1 (c r).2) *
      ∏ q, pBiasedCentralMoment p (mixedPairMult c q) := by
  classical
  have hlift (x : Fin (n*n) → Bool) (r : Fin 4) :
      symmetricGroupPBiasedLift p (a r) x =
      ∑ u : OrderedTuple (e r) n × OrderedTuple (e r) n,
        a r u.1 u.2 * ∏ l : Fin (e r),
          cubeCentered p x (pairCoordinate (u.1.1 l) (u.2.1 l)) := by
    rw [Fintype.sum_prod_type]
    rfl
  have hterm (x : Fin (n*n) → Bool) (c : MixedPairConfig e n) :
      (∏ r, a r (c r).1 (c r).2 *
        ∏ l, cubeCentered p x (pairCoordinate ((c r).1.1 l) ((c r).2.1 l))) =
      (∏ r, a r (c r).1 (c r).2) *
        ∏ q, cubeCentered p x q ^ mixedPairMult c q := by
    rw [prod_mul_distrib]
    congr 1
    change (∏ r, ∏ l, cubeCentered p x (mixedPairCoord c ⟨r,l⟩)) = _
    rw [← Fintype.prod_sigma (fun rl : Σ r, Fin (e r) =>
      cubeCentered p x (mixedPairCoord c rl))]
    exact prod_eq_prod_pow_multiplicity (mixedPairCoord c) (cubeCentered p x)
  calc
    _ = ∑ x : Fin (n*n) → Bool, ∑ c : MixedPairConfig e n,
        (∏ r, a r (c r).1 (c r).2) *
          (Boolean.MultilinearPoly.cubeWeight (n*n) p x *
            ∏ q, cubeCentered p x q ^ mixedPairMult c q) := by
      apply sum_congr rfl
      intro x hx
      simp_rw [hlift x]
      rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
      apply sum_congr rfl
      intro c hc
      rw [hterm x c]
      ring
    _ = ∑ c : MixedPairConfig e n, (∏ r, a r (c r).1 (c r).2) *
        ∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) p x *
          ∏ q, cubeCentered p x q ^ mixedPairMult c q := by
      rw [sum_comm]
      exact sum_congr rfl (fun c _ => (mul_sum _ _ _).symm)
    _ = _ := by
      simp_rw [sum_cubeWeight_mul_prod_cubeCentered_pow]

theorem mixedPairMult_le_four {e : Fin 4 → ℕ} {n : ℕ}
    (c : MixedPairConfig e n) (q : Fin (n*n)) :
    mixedPairMult c q ≤ 4 := by
  classical
  have h := card_le_card_of_injOn
    (s := {rl | mixedPairCoord c rl = q}) (t := (univ : Finset (Fin 4)))
    (fun rl : Σ r, Fin (e r) => rl.1) (by intro x hx; exact mem_univ _)
    (by
      rintro ⟨r,i⟩ hi ⟨s,j⟩ hj hrs
      dsimp at hrs
      subst s
      have hiq := (mem_filter.mp hi).2
      have hjq := (mem_filter.mp hj).2
      have hij : i = j := pairCoordinate_tuple_injective (c r).1 (c r).2
        (hiq.trans hjq.symm)
      subst j
      rfl)
  exact h
theorem mixed_lift_moment_ge {e : Fin 4 → ℕ} {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp3 : 3*p ≤ 1)
    (a : ∀ r, CoefficientArray (e r) n) (ha : ∀ r S T, 0 ≤ a r S T) :
    (∑ c ∈ (univ : Finset (MixedPairConfig e n)).filter
        (fun c => ∀ q, mixedPairMult c q ≠ 1),
      pBiasedMomentFloor p ^ #(univ.image (mixedPairCoord c)) *
        ∏ r, a r (c r).1 (c r).2) ≤
    ∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) p x *
      ∏ r, symmetricGroupPBiasedLift p (a r) x := by
  classical
  have hp2 : 2*p ≤ 1 := by linarith
  have hcoef (c : MixedPairConfig e n) : 0 ≤ ∏ r, a r (c r).1 (c r).2 :=
    prod_nonneg (fun r _ => ha r _ _)
  have hnonneg (c : MixedPairConfig e n) :
      0 ≤ ∏ q, pBiasedCentralMoment p (mixedPairMult c q) :=
    prod_nonneg (fun q _ => pBiasedCentralMoment_nonneg hp0 hp2
      (mixedPairMult_le_four c q))
  have hfloor (c : MixedPairConfig e n) (hc : ∀ q, mixedPairMult c q ≠ 1) :
      pBiasedMomentFloor p ^ #(univ.image (mixedPairCoord c)) ≤
        ∏ q, pBiasedCentralMoment p (mixedPairMult c q) := by
    have hmem (q : Fin (n*n)) :
        q ∈ univ.image (mixedPairCoord c) ↔ mixedPairMult c q ≠ 0 := by
      simp [mixedPairMult]
    have hsplit : (∏ q ∈ univ.image (mixedPairCoord c),
        pBiasedCentralMoment p (mixedPairMult c q)) =
        ∏ q, pBiasedCentralMoment p (mixedPairMult c q) := by
      apply prod_subset (subset_univ _)
      intro q hq hnot
      have hzero : mixedPairMult c q = 0 := by
        by_contra hh
        exact hnot ((hmem q).2 hh)
      rw [hzero, pBiasedCentralMoment_zero]
    rw [← hsplit, ← prod_const]
    apply prod_le_prod₀ (fun q _ => pBiasedMomentFloor_nonneg hp0 hp3)
    intro q hq
    have hzero := (hmem q).1 hq
    have hone := hc q
    exact pBiasedMomentFloor_le hp0 hp3 (by omega) (mixedPairMult_le_four c q)
  rw [mixed_lift_moment_eq]
  calc
    _ ≤ ∑ c ∈ (univ : Finset (MixedPairConfig e n)).filter
          (fun c => ∀ q, mixedPairMult c q ≠ 1),
        (∏ r, a r (c r).1 (c r).2) *
          ∏ q, pBiasedCentralMoment p (mixedPairMult c q) := by
      apply sum_le_sum
      intro c hc
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hfloor c (mem_filter.mp hc).2) (hcoef c)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun c _ _ => mul_nonneg (hcoef c) (hnonneg c))

open Boolean
/-- The p-biased moment at `p = 1/n` of the product of the lifts of four marginals of `a`, at
levels `e r ≤ k`, is at most `(128/125)·256^k·E·(k!²/n^k)·∑ a²`, when `a` is coordinate symmetric,
`n ≥ 2`, and every layer analytic influence of `a` is at most `E`. -/
theorem mixed_marginal_moment_le {k n : ℕ} {e : Fin 4 → ℕ}
    (hn : 2 ≤ n) (he : ∀ r, e r ≤ k)
    (a : CoefficientArray k n) (ha : IsCoordinateSymmetric a)
    (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ s (hsk : s ≤ k) (R V : OrderedTuple s n),
      permAnalyticInfluenceLayer hsk a R V ≤ E) :
    cubeMeanP (n*n) (1/(n : ℝ))
      (fun x => ∏ r, symmetricGroupPBiasedLift (1/(n : ℝ))
        (coefficientMarginal (he r) a) x) ≤
    (128/125 : ℝ) * 256^k * E *
      ((Nat.factorial k : ℝ)^2/(n : ℝ)^k) *
        ∑ S, ∑ T, a S T^2 := by
  classical
  let R0 : OrderedTuple 0 n :=
    ⟨fun i => Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
  have hzero {j : ℕ} (S : OrderedTuple j n) :
      orderedTuplePrefixPart (Nat.zero_le j) S = R0 := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  have hmass (j : ℕ) (b : CoefficientArray j n) :
      permAnalyticInfluenceLayer (Nat.zero_le j) b R0 R0 =
        (Nat.factorial j : ℝ)^2 / (n : ℝ)^j * ∑ S, ∑ T, b S T^2 := by
    rw [influence_eq_prefix_sum]
    simp [hzero]
  let C : ℝ := (128/125 : ℝ) * 256^k * E *
    permAnalyticInfluenceLayer (Nat.zero_le k) a R0 R0
  let g (r : Fin 4) :=
    symmetricGroupPBiasedLift (1/(n : ℝ)) (coefficientMarginal (he r) a)
  have hfour (r : Fin 4) :
      cubeMeanP (n*n) (1/(n : ℝ)) (fun x => g r x^4) ≤ C := by
    have hbase := cubeMeanP_pow_four_symmetricGroupPBiasedLift_le_of_layer_global
      hn (coefficientMarginal (he r) a)
      (coefficientMarginal_coordinateSymmetric (he r) a ha) E hE
      (fun s hse R V => by
        rw [influence_coefficientMarginal hse (he r) (by omega)]
        exact hglobal s (hse.trans (he r)) R V)
    have hnorm := influence_coefficientMarginal (Nat.zero_le (e r)) (he r)
      (by omega : 0 < n) a R0 R0
    rw [hmass] at hnorm
    have hbound :
        (128/125 : ℝ) * 256^(e r) * E *
          permAnalyticInfluenceLayer (Nat.zero_le k) a R0 R0 ≤ C := by
      apply mul_le_mul_of_nonneg_right _ (permAnalyticInfluenceLayer_nonneg _ _ _ _)
      apply mul_le_mul_of_nonneg_right _ hE
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 256) (he r)) (by norm_num)
    apply le_trans hbase
    rw [mul_assoc ((128/125 : ℝ) * 256^(e r) * E), hnorm]
    exact hbound
  have hpoint (x : Fin (n*n) → Bool) :
      4 * ∏ r, g r x ≤ ∑ r, g r x^4 := by
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_zero,
      Fin.sum_univ_zero, mul_one, add_zero]
    nlinarith [sq_nonneg (g 0 x^2-g 1 x^2), sq_nonneg (g 2 x^2-g 3 x^2),
      sq_nonneg (g 0 x*g 1 x-g 2 x*g 3 x)]
  have hp0 : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
  have hp1 : 1/(n:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).2
    norm_num
    exact_mod_cast (show 1 ≤ n by omega)
  have hsum := sum_le_sum (fun (x : Fin (n*n) → Bool) (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (hpoint x)
      (Boolean.MultilinearPoly.cubeWeight_nonneg (n*n) hp0 hp1 x))
  have hsum' :
      4 * cubeMeanP (n*n) (1/(n:ℝ)) (fun x => ∏ r, g r x) ≤
        ∑ r, cubeMeanP (n*n) (1/(n:ℝ)) (fun x => g r x^4) := by
    unfold cubeMeanP
    have hl :
        (∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) (1/(n:ℝ)) x *
          (4 * ∏ r, g r x)) =
        4 * ∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) (1/(n:ℝ)) x *
          ∏ r, g r x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      ring
    rw [hl] at hsum
    simp_rw [mul_sum] at hsum
    rw [sum_comm] at hsum
    simp only [← mul_sum] at hsum
    simpa only [Boolean.MultilinearPoly.cubeWeight, mul_comm] using hsum
  have htotal := sum_le_sum (fun r (_ : r ∈ univ) => hfour r)
  have hout : cubeMeanP (n*n) (1/(n:ℝ)) (fun x => ∏ r, g r x) ≤ C := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at htotal
    linarith
  dsimp [C] at hout
  rw [hmass] at hout
  convert hout using 1
  ring

/-- The coefficient array `a` extended by zero to all pairs of maps `Fin k → Fin n`: the value
is `a S T` when both maps are injective and `0` otherwise. -/
def rawCoefficient {k n : ℕ} (a : CoefficientArray k n)
    (S T : Fin k → Fin n) : ℝ :=
  if hS : Function.Injective S then
    if hT : Function.Injective T then a ⟨S,hS⟩ ⟨T,hT⟩ else 0
  else 0

theorem sum_rawCoefficient_source_update {k n : ℕ} (a : CoefficientArray (k+1) n)
    (ha : IsSourceNormalized a) (r : Fin (k+1)) (S T : Fin (k+1) → Fin n) :
    (∑ i : Fin n, rawCoefficient a (Function.update S r i) T) = 0 := by
  classical
  by_cases hT : Function.Injective T
  · by_cases hex : ∃ i : Fin n, Function.Injective (Function.update S r i)
    · obtain ⟨i0, hi0⟩ := hex
      let P : OrderedTuple (k+1) n := ⟨Function.update S r i0,hi0⟩
      let R := orderedTupleRemoveAt r P
      have heq (i : Fin n) : Function.update S r i = Function.update P.1 r i := by
        simp [P]
      have hbad (i : Fin n) (hi : i ∈ univ.image R.1) :
          ¬Function.Injective (Function.update S r i) := by
        intro hinj
        obtain ⟨j,hj,hji⟩ := mem_image.mp hi
        have hcollision : Function.update S r i (r.succAbove j) =
            Function.update S r i r := by
          rw [heq]
          simp only [Function.update_of_ne (Fin.succAbove_ne r j), Function.update_self]
          exact hji
        exact Fin.succAbove_ne r j (hinj hcollision)
      have hgood (i : {i : Fin n // i ∉ univ.image R.1}) :
          rawCoefficient a (Function.update S r i.1) T =
            a (orderedTupleInsertAt r R i) ⟨T,hT⟩ := by
        let Q := orderedTupleReplaceAt r P i
        have hQ : Function.update S r i.1 = Q.1 := heq i.1
        have hremove : orderedTupleRemoveAt r Q = R := by
          apply Subtype.ext
          funext j
          simp [orderedTupleRemoveAt, Q, orderedTupleReplaceAt,
            Function.comp_apply, Fin.succAbove_ne]
          rfl
        have hins := orderedTupleInsertAt_removeAt_self r Q
        have hhead : Q.1 r = i.1 := by simp [Q, orderedTupleReplaceAt]
        have hQI : Q = orderedTupleInsertAt r R i := by
          apply Subtype.ext
          have hv := congrArg (fun U : OrderedTuple (k+1) n => U.1) hins
          have hR := congrArg (fun U : OrderedTuple k n => U.1) hremove
          simp only [orderedTupleInsertAt, orderedTupleReindex, orderedTupleCons] at hv ⊢
          rw [← hv, hhead, hR]
        rw [hQ]
        simp only [rawCoefficient, dite_eq_left Q.2, dite_eq_left hT]
        exact congrArg (fun Q => a Q ⟨T,hT⟩) hQI
      calc
        _ = ∑ i ∈ univ.filter (fun i => i ∉ univ.image R.1),
            rawCoefficient a (Function.update S r i) T := by
          symm
          apply sum_subset (filter_subset _ _)
          intro i hi hnot
          have hin : i ∈ univ.image R.1 := by simpa using hnot
          simp [rawCoefficient, hbad i hin]
        _ = ∑ i : {i : Fin n // i ∉ univ.image R.1},
            rawCoefficient a (Function.update S r i.1) T :=
          sum_subtype _ (by intro i; simp) _
        _ = ∑ i : {i : Fin n // i ∉ univ.image R.1},
            a (orderedTupleInsertAt r R i) ⟨T,hT⟩ :=
          sum_congr rfl (fun i _ => hgood i)
        _ = 0 := ha r R ⟨T,hT⟩
    · have hbad (i : Fin n) : ¬Function.Injective (Function.update S r i) :=
        fun hi => hex ⟨i,hi⟩
      simp [rawCoefficient, hbad]
  · simp [rawCoefficient, hT]

theorem sum_rawCoefficient_target_update {k n : ℕ} (a : CoefficientArray (k+1) n)
    (ha : IsTargetNormalized a) (r : Fin (k+1)) (S T : Fin (k+1) → Fin n) :
    (∑ j : Fin n, rawCoefficient a S (Function.update T r j)) = 0 := by
  classical
  have htranspose : IsSourceNormalized (fun U V => a V U) :=
    fun r U V => ha r V U
  have h := sum_rawCoefficient_source_update (fun U V => a V U) htranspose r T S
  have heq (j : Fin n) :
      rawCoefficient (fun U V => a V U) (Function.update T r j) S =
        rawCoefficient a S (Function.update T r j) := by
    by_cases hS : Function.Injective S <;>
      by_cases hT : Function.Injective (Function.update T r j) <;>
      simp [rawCoefficient, hS, hT]
  simp_rw [heq] at h
  exact h

theorem isolated_source_label_product_sum_eq_zero {k n : ℕ} {L : Type*} [DecidableEq L]
    (a : CoefficientArray (k+1) n) (ha : IsSourceNormalized a)
    (s : Fin 4 → Fin (k+1) → L) (l : L)
    (r0 : Fin 4) (j0 : Fin (k+1))
    (hs : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0)
    (x : L → Fin n) (T : Fin 4 → Fin (k+1) → Fin n) :
    (∑ i : Fin n, ∏ r : Fin 4,
      rawCoefficient a (fun j => Function.update x l i (s r j)) (T r)) = 0 := by
  classical
  have hactive (i : Fin n) :
      (fun j => Function.update x l i (s r0 j)) =
        Function.update (fun j => x (s r0 j)) j0 i := by
    funext j
    by_cases hj : j = j0
    · subst j
      simp [(hs r0 j0).2 ⟨rfl,rfl⟩]
    · have hne : s r0 j ≠ l := fun hh => hj ((hs r0 j).1 hh).2
      simp [Function.update_of_ne hne, Function.update_of_ne hj]
  have hinactive (i : Fin n) (r : Fin 4) (hr : r ≠ r0) :
      (fun j => Function.update x l i (s r j)) = fun j => x (s r j) := by
    funext j
    have hne : s r j ≠ l := fun hh => hr ((hs r j).1 hh).1
    simp [Function.update_of_ne hne]
  have hprod (i : Fin n) :
      (∏ r : Fin 4, rawCoefficient a (fun j => Function.update x l i (s r j)) (T r)) =
      (∏ r ∈ univ.erase r0, rawCoefficient a (fun j => x (s r j)) (T r)) *
        rawCoefficient a (Function.update (fun j => x (s r0 j)) j0 i) (T r0) := by
    rw [← prod_erase_mul _ _ (mem_univ r0), hactive]
    congr 1
    apply prod_congr rfl
    intro r hr
    rw [hinactive i r (mem_erase.mp hr).1]
  simp_rw [hprod]
  rw [← mul_sum, sum_rawCoefficient_source_update a ha]
  simp

/-- The pairs `(u, v)` of labels in `Fin m` with `u < v`: the edges of the complete graph on `m`
labels. -/
def labelEdges (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter (fun uv => uv.1 < uv.2)

/-- Inclusion–exclusion over edge sets: the indicator that `x` is injective equals
`∑_G (-1)^|G| ∏_{uv ∈ G} 1[x u = x v]`, the sum over all edge sets `G` of the complete graph. -/
theorem injective_indicator_eq_graph_sum {m n : ℕ} (x : Fin m → Fin n) :
    (if Function.Injective x then (1:ℝ) else 0) =
      ∑ G ∈ (labelEdges m).powerset, (-1:ℝ)^G.card *
        ∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0 := by
  classical
  have hinj : Function.Injective x ↔
      ∀ uv ∈ labelEdges m, x uv.1 ≠ x uv.2 := by
    constructor
    · intro hx uv huv
      exact hx.ne (ne_of_lt (mem_filter.mp huv).2)
    · intro hx i j hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim (hx (i,j) (by simp [labelEdges, hlt]) hij)
      · exact heq
      · exact False.elim (hx (j,i) (by simp [labelEdges, hgt]) hij.symm)
  have hpoint (uv : Fin m × Fin m) :
      (1:ℝ) - (if x uv.1 = x uv.2 then 1 else 0) =
        (if x uv.1 ≠ x uv.2 then 1 else 0) := by
    by_cases h : x uv.1 = x uv.2 <;> simp [h]
  calc
    _ = ∏ uv ∈ labelEdges m, ((1:ℝ) -
          (if x uv.1 = x uv.2 then 1 else 0)) := by
      simp_rw [hpoint]
      simp only [prod_boole, ← hinj]
    _ = _ := by
      rw [prod_sub]
      simp

theorem injective_double_sum_eq_graph_sum {m n : ℕ}
    (F : (Fin m → Fin n) → (Fin m → Fin n) → ℝ) :
    (∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
      if Function.Injective x ∧ Function.Injective y then F x y else 0) =
    ∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
      ((-1:ℝ)^G.card * (-1:ℝ)^H.card) *
        ∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
          (∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0) *
          (∏ uv ∈ H, if y uv.1 = y uv.2 then (1:ℝ) else 0) * F x y := by
  classical
  have hguard (x y : Fin m → Fin n) :
      (if Function.Injective x ∧ Function.Injective y then F x y else 0) =
      (if Function.Injective x then (1:ℝ) else 0) *
      (if Function.Injective y then (1:ℝ) else 0) * F x y := by
    by_cases hx : Function.Injective x <;>
      by_cases hy : Function.Injective y <;> simp [hx, hy]
  simp_rw [hguard, injective_indicator_eq_graph_sum, sum_mul, mul_sum]
  simp_rw [sum_mul]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro G hG
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro H hH
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  ring
theorem isolated_source_graph_term_sum_eq_zero {k m n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (k+1) n) (ha : IsSourceNormalized a)
    (s : Fin 4 → Fin (k+1) → Fin m) (l : Fin m)
    (r0 : Fin 4) (j0 : Fin (k+1))
    (hs : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0)
    (G : Finset (Fin m × Fin m)) (hG : ∀ uv ∈ G, uv.1 ≠ l ∧ uv.2 ≠ l)
    (T : Fin 4 → Fin (k+1) → Fin n) :
    (∑ x : Fin m → Fin n,
      (∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0) *
        ∏ r, rawCoefficient a (fun j => x (s r j)) (T r)) = 0 := by
  classical
  let split := Equiv.piSplitAt l (fun _ : Fin m => Fin n)
  have hsplit := split.symm.sum_comp (fun x =>
    (∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0) *
      ∏ r, rawCoefficient a (fun j => x (s r j)) (T r))
  rw [← hsplit, Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro rest hrest
  let base := split.symm (⟨0,hn⟩,rest)
  have heq (i : Fin n) : split.symm (i,rest) = Function.update base l i := by
    funext z
    by_cases hz : z = l
    · subst z
      simp [split, Equiv.piSplitAt_symm_apply]
    · simp [split, Equiv.piSplitAt_symm_apply, base, hz]
  have hguard (i : Fin n) :
      (∏ uv ∈ G, if Function.update base l i uv.1 = Function.update base l i uv.2
        then (1:ℝ) else 0) =
      ∏ uv ∈ G, if base uv.1 = base uv.2 then (1:ℝ) else 0 := by
    apply prod_congr rfl
    intro uv huv
    simp [Function.update_of_ne (hG uv huv).1, Function.update_of_ne (hG uv huv).2]
  simp_rw [heq, hguard]
  rw [← mul_sum, isolated_source_label_product_sum_eq_zero a ha s l r0 j0 hs base T]
  simp

/-- The graph term of a pattern. The pattern `s` labels each position of each of the four
factors by an element of `Fin m`, and `G`, `H` are edge sets on the labels. The term sums, over
source assignments `x` constant along `G` and target assignments `y` constant along `H`, the
product of the four raw coefficients read off through `s`. -/
def rawPatternGraphSum {k m n : ℕ} (a : CoefficientArray k n)
    (s : Fin 4 → Fin k → Fin m) (G H : Finset (Fin m × Fin m)) : ℝ :=
  ∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
    (∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0) *
    (∏ uv ∈ H, if y uv.1 = y uv.2 then (1:ℝ) else 0) *
      ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j))

theorem nonzero_graph_term_singleton_incident {k m n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (l : Fin m)
    (r0 : Fin 4) (j0 : Fin (k+1))
    (hs : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0)
    (G H : Finset (Fin m × Fin m)) (hneq : rawPatternGraphSum a s G H ≠ 0) :
    (∃ uv ∈ G, uv.1 = l ∨ uv.2 = l) ∧
      (∃ uv ∈ H, uv.1 = l ∨ uv.2 = l) := by
  classical
  have hzero (b : CoefficientArray (k+1) n) (hb : IsSourceNormalized b)
      (K J : Finset (Fin m × Fin m)) (hK : ∀ uv ∈ K, uv.1 ≠ l ∧ uv.2 ≠ l) :
      rawPatternGraphSum b s K J = 0 := by
    unfold rawPatternGraphSum
    rw [sum_comm]
    apply sum_eq_zero
    intro y hy
    have hz := isolated_source_graph_term_sum_eq_zero hn b hb s l r0 j0 hs K hK
      (fun r j => y (s r j))
    calc
      _ = (∏ uv ∈ J, if y uv.1 = y uv.2 then (1:ℝ) else 0) *
          ∑ x : Fin m → Fin n,
            (∏ uv ∈ K, if x uv.1 = x uv.2 then (1:ℝ) else 0) *
              ∏ r, rawCoefficient b (fun j => x (s r j)) (fun j => y (s r j)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        ring
      _ = 0 := by rw [hz, mul_zero]
  have hswap : rawPatternGraphSum a s G H =
      rawPatternGraphSum (fun U V => a V U) s H G := by
    unfold rawPatternGraphSum
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro x hx
    have hprod :
        (∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j))) =
        ∏ r, rawCoefficient (fun U V => a V U)
          (fun j => y (s r j)) (fun j => x (s r j)) := by
      apply prod_congr rfl
      intro r hr
      by_cases hX : Function.Injective (fun j => x (s r j)) <;>
        by_cases hY : Function.Injective (fun j => y (s r j)) <;>
        simp [rawCoefficient, hX, hY]
    rw [hprod]
    ring
  constructor
  · by_contra h
    have hG : ∀ uv ∈ G, uv.1 ≠ l ∧ uv.2 ≠ l := by
      intro uv huv
      exact ⟨fun hh => h ⟨uv,huv,Or.inl hh⟩, fun hh => h ⟨uv,huv,Or.inr hh⟩⟩
    exact hneq (hzero a ha.source G H hG)
  · by_contra h
    have hH : ∀ uv ∈ H, uv.1 ≠ l ∧ uv.2 ≠ l := by
      intro uv huv
      exact ⟨fun hh => h ⟨uv,huv,Or.inl hh⟩, fun hh => h ⟨uv,huv,Or.inr hh⟩⟩
    exact hneq (hswap.trans (hzero (fun U V => a V U)
      (fun r U V => ha.target r V U) H G hH))

theorem singleton_component_meets_another_factor {k m n : ℕ} {C : Type*}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m)
    (hcover : ∀ v : Fin m, ∃ r j, s r j = v)
    (l : Fin m) (r0 : Fin 4) (j0 : Fin (k+1))
    (hs : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0)
    (u : Fin m → C) (hu : ∀ uv ∈ G, u uv.1 = u uv.2)
    (hwithin : ∀ r, Function.Injective (fun j => u (s r j))) :
    ∃ r j, r ≠ r0 ∧ u (s r j) = u l := by
  obtain ⟨uv, huv, hl⟩ :=
    (nonzero_graph_term_singleton_incident hn a ha s l r0 j0 hs G H hne).1
  have huvlt : uv.1 < uv.2 := (mem_filter.mp (hG huv)).2
  have hex : ∃ v : Fin m, v ≠ l ∧ u v = u l := by
    rcases hl with hl | hl
    · refine ⟨uv.2, ?_, ?_⟩
      · rw [← hl]
        exact ne_of_gt huvlt
      · rw [← hl]
        exact (hu uv huv).symm
    · refine ⟨uv.1, ?_, ?_⟩
      · rw [← hl]
        exact ne_of_lt huvlt
      · rw [← hl]
        exact hu uv huv
  obtain ⟨v,hvl,huv⟩ := hex
  obtain ⟨r,j,hrj⟩ := hcover v
  refine ⟨r,j,?_,by rw [hrj]; exact huv⟩
  intro hr
  subst r
  have hj : j = j0 := hwithin r0 (by
    change u (s r0 j) = u (s r0 j0)
    rw [hrj, (hs r0 j0).2 ⟨rfl,rfl⟩]
    exact huv)
  subst j
  exact hvl (hrj.symm.trans ((hs r0 j0).2 ⟨rfl,rfl⟩))

theorem raw_assignment_sq_sum_le_marginal {e k n : ℕ} {U Vfree : Type*}
    [Fintype U] [Fintype Vfree] [DecidableEq U] [DecidableEq Vfree] (hek : e ≤ k) (hn : 0 < n)
    (a : CoefficientArray k n) (R V : OrderedTuple e n)
    (Srecipe : Fin k → U ⊕ Fin n) (Trecipe : Fin k → Vfree ⊕ Fin n)
    (hSfix : ∀ i : Fin e,
      Srecipe (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)) = Sum.inr (R.1 i))
    (hTfix : ∀ i : Fin e,
      Trecipe (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)) = Sum.inr (V.1 i))
    (hScov : ∀ u : U, ∃ j : Fin k, Srecipe j = Sum.inl u)
    (hTcov : ∀ v : Vfree, ∃ j : Fin k, Trecipe j = Sum.inl v) :
    (∑ x : U → Fin n, ∑ y : Vfree → Fin n,
      rawCoefficient a (fun j => Sum.elim x id (Srecipe j))
        (fun j => Sum.elim y id (Trecipe j)) ^ 2) ≤
      ((Nat.factorial e : ℝ)/(Nat.factorial k : ℝ))^2 * (n:ℝ)^(k-e) *
        coefficientMarginal hek a R V ^ 2 := by
  classical
  let src (x : U → Fin n) : Fin k → Fin n := fun j => Sum.elim x id (Srecipe j)
  let tgt (y : Vfree → Fin n) : Fin k → Fin n := fun j => Sum.elim y id (Trecipe j)
  let Good := {q : (U → Fin n) × (Vfree → Fin n) //
    Function.Injective (src q.1) ∧ Function.Injective (tgt q.2)}
  let f : Good → OrderedTuple k n × OrderedTuple k n :=
    fun q => (⟨src q.1.1,q.2.1⟩,⟨tgt q.1.2,q.2.2⟩)
  have hf : Function.Injective f := by
    intro q q' h
    apply Subtype.ext
    apply Prod.ext
    · funext u
      obtain ⟨j,hj⟩ := hScov u
      have hh := congrArg (fun ST : OrderedTuple k n × OrderedTuple k n => ST.1.1 j) h
      simpa [f, src, hj] using hh
    · funext v
      obtain ⟨j,hj⟩ := hTcov v
      have hh := congrArg (fun ST : OrderedTuple k n × OrderedTuple k n => ST.2.1 j) h
      simpa [f, tgt, hj] using hh
  have hpref (q : Good) :
      orderedTuplePrefixPart hek (f q).1 = R ∧ orderedTuplePrefixPart hek (f q).2 = V := by
    constructor
    · apply Subtype.ext
      funext i
      change Sum.elim q.1.1 id
        (Srecipe (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i))) = R.1 i
      rw [hSfix]
      rfl
    · apply Subtype.ext
      funext i
      change Sum.elim q.1.2 id
        (Trecipe (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i))) = V.1 i
      rw [hTfix]
      rfl
  have hsum :
      (∑ x : U → Fin n, ∑ y : Vfree → Fin n, rawCoefficient a (src x) (tgt y)^2) =
        ∑ q : Good, a (f q).1 (f q).2 ^ 2 := by
    rw [← Fintype.sum_prod_type (fun q : (U → Fin n) × (Vfree → Fin n) =>
      rawCoefficient a (src q.1) (tgt q.2)^2)]
    calc
      _ = ∑ q ∈ univ.filter (fun q : (U → Fin n) × (Vfree → Fin n) =>
          Function.Injective (src q.1) ∧ Function.Injective (tgt q.2)),
          rawCoefficient a (src q.1) (tgt q.2)^2 := by
        symm
        apply sum_subset (filter_subset _ _)
        intro q hq hbad
        by_cases hs : Function.Injective (src q.1) <;>
          by_cases ht : Function.Injective (tgt q.2) <;>
          simp [hs, ht, rawCoefficient] at hbad ⊢
      _ = ∑ q : Good, rawCoefficient a (src q.1.1) (tgt q.1.2)^2 :=
        sum_subtype _ (by intro q; simp) _
      _ = _ := by
        apply sum_congr rfl
        intro q hq
        simp only [rawCoefficient, dite_eq_left q.2.1, dite_eq_left q.2.2]
        rfl
  have hbound :
      (∑ q : Good, a (f q).1 (f q).2 ^ 2) ≤
      ∑ ST ∈ (univ : Finset (OrderedTuple k n × OrderedTuple k n)).filter
        (fun ST => orderedTuplePrefixPart hek ST.1 = R ∧ orderedTuplePrefixPart hek ST.2 = V),
          a ST.1 ST.2^2 := by
    apply sum_le_sum_of_injOn f hf.injOn
    · intro ST hST
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hST
      exact mem_filter.mpr ⟨mem_univ _, hpref q⟩
    · intro q hq
      exact le_rfl
    · intro ST hST hnot
      exact sq_nonneg _
  have hmass :
      ((Nat.factorial e : ℝ)/(Nat.factorial k : ℝ))^2 * (n:ℝ)^(k-e) *
        coefficientMarginal hek a R V ^ 2 =
      ∑ ST ∈ (univ : Finset (OrderedTuple k n × OrderedTuple k n)).filter
        (fun ST => orderedTuplePrefixPart hek ST.1 = R ∧ orderedTuplePrefixPart hek ST.2 = V),
          a ST.1 ST.2^2 := by
    unfold coefficientMarginal
    rw [div_pow, div_pow, Real.sq_sqrt (permAnalyticInfluenceLayer_nonneg hek a R V),
      influence_eq_prefix_sum hek, sum_filter, Fintype.sum_prod_type]
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have he0 : (Nat.factorial e : ℝ) ≠ 0 := by positivity
    have hk0 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hmass]
  exact hsum.trans_le hbound

/-- Reads a `k`-tuple through the labelling `u`: a position whose label lies in `A` is fixed to
`anchor` of that label, and every other position becomes a free variable indexed by its label. -/
noncomputable def componentRecipe {k n : ℕ} {C : Type*} [DecidableEq C]
    (u : Fin k → C) (A : Finset C) (anchor : C → Fin n) :
    Fin k → {c : C // c ∈ (univ.image u) \ A} ⊕ Fin n :=
  fun j => if h : u j ∈ A then Sum.inr (anchor (u j)) else
    Sum.inl ⟨u j, mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_univ j,rfl⟩,h⟩⟩

theorem component_assignment_sq_sum_le_marginal {e k n : ℕ} {C D : Type*}
    [DecidableEq C] [DecidableEq D] (hek : e ≤ k) (hn : 0 < n)
    (a : CoefficientArray k n) (u : Fin k → C) (v : Fin k → D)
    (A : Finset C) (B : Finset D) (anchorS : C → Fin n) (anchorT : D → Fin n)
    (hA : ∀ i : Fin e,
      u (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)) ∈ A)
    (hB : ∀ i : Fin e,
      v (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)) ∈ B) :
    (∑ x : {c : C // c ∈ (univ.image u) \ A} → Fin n,
      ∑ y : {d : D // d ∈ (univ.image v) \ B} → Fin n,
        rawCoefficient a
          (fun j => Sum.elim x id (componentRecipe u A anchorS j))
          (fun j => Sum.elim y id (componentRecipe v B anchorT j)) ^ 2) ≤
      ((Nat.factorial e : ℝ)/(Nat.factorial k : ℝ))^2 * (n:ℝ)^(k-e) *
        rawCoefficient (coefficientMarginal hek a)
          (fun i => anchorS (u (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i))))
          (fun i => anchorT (v (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)))) ^ 2 := by
  classical
  let idx (i : Fin e) : Fin k := Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)
  let R (i : Fin e) := anchorS (u (idx i))
  let V (i : Fin e) := anchorT (v (idx i))
  have hfixS (i : Fin e) : componentRecipe u A anchorS (idx i) = Sum.inr (R i) := by
    simp [componentRecipe, hA i, idx, R]
  have hfixT (i : Fin e) : componentRecipe v B anchorT (idx i) = Sum.inr (V i) := by
    simp [componentRecipe, hB i, idx, V]
  by_cases hR : Function.Injective R
  · by_cases hV : Function.Injective V
    · have hScov : ∀ c : {c : C // c ∈ (univ.image u) \ A},
          ∃ j : Fin k, componentRecipe u A anchorS j = Sum.inl c := by
        intro c
        obtain ⟨j,hj,hjc⟩ := mem_image.mp (mem_sdiff.mp c.2).1
        refine ⟨j,?_⟩
        have hnot : u j ∉ A := by rw [hjc]; exact (mem_sdiff.mp c.2).2
        simp only [componentRecipe, dite_eq_right hnot]
        congr 1
        exact Subtype.ext hjc
      have hTcov : ∀ d : {d : D // d ∈ (univ.image v) \ B},
          ∃ j : Fin k, componentRecipe v B anchorT j = Sum.inl d := by
        intro d
        obtain ⟨j,hj,hjd⟩ := mem_image.mp (mem_sdiff.mp d.2).1
        refine ⟨j,?_⟩
        have hnot : v j ∉ B := by rw [hjd]; exact (mem_sdiff.mp d.2).2
        simp only [componentRecipe, dite_eq_right hnot]
        congr 1
        exact Subtype.ext hjd
      have h := raw_assignment_sq_sum_le_marginal hek hn a ⟨R,hR⟩ ⟨V,hV⟩
        (componentRecipe u A anchorS) (componentRecipe v B anchorT)
        hfixS hfixT hScov hTcov
      change _ ≤ _ * rawCoefficient (coefficientMarginal hek a) R V ^ 2
      have heval : rawCoefficient (coefficientMarginal hek a) R V =
          coefficientMarginal hek a ⟨R,hR⟩ ⟨V,hV⟩ := by
        simp only [rawCoefficient, dite_eq_left hR, dite_eq_left hV]
      rw [heval]
      exact h
    · have hbad (y : {d : D // d ∈ (univ.image v) \ B} → Fin n) :
          ¬Function.Injective (fun j => Sum.elim y id (componentRecipe v B anchorT j)) := by
        intro hy
        apply hV
        intro i j hij
        have heq : idx i = idx j := hy (by
          change Sum.elim y id (componentRecipe v B anchorT (idx i)) =
            Sum.elim y id (componentRecipe v B anchorT (idx j))
          rw [hfixT, hfixT]
          exact hij)
        exact Fin.ext (congrArg (fun z : Fin k => z.val) heq)
      change _ ≤ _ * rawCoefficient (coefficientMarginal hek a) R V ^ 2
      simp [rawCoefficient, hbad, hV]
  · have hbad (x : {c : C // c ∈ (univ.image u) \ A} → Fin n) :
        ¬Function.Injective (fun j => Sum.elim x id (componentRecipe u A anchorS j)) := by
      intro hx
      apply hR
      intro i j hij
      have heq : idx i = idx j := hx (by
        change Sum.elim x id (componentRecipe u A anchorS (idx i)) =
          Sum.elim x id (componentRecipe u A anchorS (idx j))
        rw [hfixS, hfixS]
        exact hij)
      exact Fin.ext (congrArg (fun z : Fin k => z.val) heq)
    change _ ≤ _ * rawCoefficient (coefficientMarginal hek a) R V ^ 2
    simp [rawCoefficient, hbad, hR]

/-- The connected components of the graph on `Fin m` with edge set `G`. -/
abbrev GraphComponent {m : ℕ} (G : Finset (Fin m × Fin m)) :=
  Quotient (Relation.EqvGen.setoid (fun i j : Fin m => (i,j) ∈ G))

/-- Assignments `Fin m → Fin n` that are constant along every edge of `G` correspond to
assignments of the components of `G`. -/
def graphAssignmentEquiv {m n : ℕ} (G : Finset (Fin m × Fin m)) :
    {x : Fin m → Fin n // ∀ uv ∈ G, x uv.1 = x uv.2} ≃
      (GraphComponent G → Fin n) where
  toFun x := Quotient.lift x.1 (by
    intro i j hij
    change Relation.EqvGen (fun i j : Fin m => (i,j) ∈ G) i j at hij
    induction hij with
    | rel i j hij => exact x.2 (i,j) hij
    | refl i => rfl
    | symm i j hij ih => exact ih.symm
    | trans i j k hij hjk ihij ihjk => exact ihij.trans ihjk)
  invFun φ := ⟨fun i => φ (Quotient.mk _ i), by
    intro uv huv
    exact congrArg φ (Quotient.sound (Relation.EqvGen.rel _ _ huv))⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv φ := by
    funext q
    induction q using Quotient.inductionOn
    rfl

theorem graph_guard_sum_eq_component_sum {m n : ℕ}
    (G : Finset (Fin m × Fin m)) (F : (Fin m → Fin n) → ℝ) :
    (∑ x : Fin m → Fin n,
      (∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0) * F x) =
      ∑ φ : GraphComponent G → Fin n, F (fun i => φ (Quotient.mk _ i)) := by
  classical
  simp_rw [prod_boole, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  rw [sum_subtype (p := fun x : Fin m → Fin n => ∀ uv ∈ G, x uv.1 = x uv.2)
    _ (by intro x; simp)]
  have h := (graphAssignmentEquiv (n := n) G).symm.sum_comp
    (fun x => F x.1)
  exact h.symm

theorem rawPatternGraphSum_eq_component_sum {k m n : ℕ}
    (a : CoefficientArray k n) (s : Fin 4 → Fin k → Fin m)
    (G H : Finset (Fin m × Fin m)) :
    rawPatternGraphSum a s G H =
      ∑ φ : GraphComponent G → Fin n, ∑ ψ : GraphComponent H → Fin n,
        ∏ r, rawCoefficient a
          (fun j => φ (Quotient.mk _ (s r j)))
          (fun j => ψ (Quotient.mk _ (s r j))) := by
  classical
  unfold rawPatternGraphSum
  calc
    _ = ∑ x : Fin m → Fin n,
        (∏ uv ∈ G, if x uv.1 = x uv.2 then (1:ℝ) else 0) *
          ∑ y : Fin m → Fin n,
            (∏ uv ∈ H, if y uv.1 = y uv.2 then (1:ℝ) else 0) *
              ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) := by
      apply sum_congr rfl
      intro x hx
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      ring
    _ = _ := by
      rw [graph_guard_sum_eq_component_sum G]
      apply sum_congr rfl
      intro φ hφ
      exact graph_guard_sum_eq_component_sum H
        (fun y => ∏ r, rawCoefficient a
          (fun j => φ (Quotient.mk _ (s r j))) (fun j => y (s r j)))
theorem nonzero_graph_component_injective {k m n : ℕ}
    (a : CoefficientArray k n) (s : Fin 4 → Fin k → Fin m)
    (G H : Finset (Fin m × Fin m)) (hne : rawPatternGraphSum a s G H ≠ 0) :
    (∀ r : Fin 4, Function.Injective
      (fun j => (Quotient.mk _ (s r j) : GraphComponent G))) ∧
    (∀ r : Fin 4, Function.Injective
      (fun j => (Quotient.mk _ (s r j) : GraphComponent H))) := by
  classical
  rw [rawPatternGraphSum_eq_component_sum] at hne
  obtain ⟨φ,hφ,hφne⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ψ,hψ,hψne⟩ := exists_ne_zero_of_sum_ne_zero hφne
  have hr (r : Fin 4) :
      rawCoefficient a (fun j => φ (Quotient.mk _ (s r j)))
        (fun j => ψ (Quotient.mk _ (s r j))) ≠ 0 := by
    exact (prod_ne_zero_iff.mp hψne) r (mem_univ r)
  constructor
  · intro r
    have hinj : Function.Injective (fun j => φ (Quotient.mk _ (s r j))) := by
      by_contra h
      have hh := hr r
      simp [rawCoefficient, h] at hh
    intro i j hij
    exact hinj (congrArg φ hij)
  · intro r
    have hinj : Function.Injective (fun j => ψ (Quotient.mk _ (s r j))) := by
      by_contra h
      have hh := hr r
      simp [rawCoefficient, h] at hh
    intro i j hij
    exact hinj (congrArg ψ hij)

/-- The anchored components of `G`: those containing a label that does not occur at exactly one
position of the pattern `s` (when every label occurs, a label occurring at least twice). -/
def anchoredComponents {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (G : Finset (Fin m × Fin m)) : Finset (GraphComponent G) := by
  classical
  exact (univ.filter (fun l : Fin m =>
    ¬∃ r0 : Fin 4, ∃ j0 : Fin k, ∀ r j, s r j = l ↔ r = r0 ∧ j = j0)).image
      (Quotient.mk _)

theorem free_component_meets_two_factors {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0)
    (c : GraphComponent G) (hc : c ∉ anchoredComponents s G) :
    ∃ r₁ r₂ : Fin 4, ∃ j₁ j₂ : Fin (k+1), r₁ ≠ r₂ ∧
      (Quotient.mk _ (s r₁ j₁) : GraphComponent G) = c ∧
      (Quotient.mk _ (s r₂ j₂) : GraphComponent G) = c := by
  classical
  obtain ⟨l,hl⟩ := Quotient.exists_rep c
  have hsingle : ∃ r0 : Fin 4, ∃ j0 : Fin (k+1),
      ∀ r j, s r j = l ↔ r = r0 ∧ j = j0 := by
    by_contra h
    apply hc
    unfold anchoredComponents
    exact mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ l,h⟩,hl⟩
  obtain ⟨r0,j0,hs⟩ := hsingle
  have hwithin := (nonzero_graph_component_injective a s G H hne).1
  have hedge : ∀ uv ∈ G, (Quotient.mk _ uv.1 : GraphComponent G) =
      Quotient.mk _ uv.2 := by
    intro uv huv
    exact Quotient.sound (Relation.EqvGen.rel _ _ huv)
  obtain ⟨r,j,hrr,hcomp⟩ := singleton_component_meets_another_factor
    hn a ha s hcover l r0 j0 hs G H hG hne (Quotient.mk _) hedge hwithin
  refine ⟨r0,r,j0,j,hrr.symm,?_,hcomp.trans hl⟩
  rw [(hs r0 j0).2 ⟨rfl,rfl⟩]
  exact hl

/-- The assignment of `C` that agrees with `α` on `A` and with `x` off `A`. -/
def anchorFreeAssignment {C : Type*} [DecidableEq C] {n : ℕ} (A : Finset C)
    (α : A → Fin n) (x : {c : C // c ∉ A} → Fin n) : C → Fin n :=
  fun c => if h : c ∈ A then α ⟨c,h⟩ else x ⟨c,h⟩

theorem rawPatternGraphSum_eq_anchor_free_sum {k m n : ℕ}
    (a : CoefficientArray k n) (s : Fin 4 → Fin k → Fin m)
    (G H : Finset (Fin m × Fin m)) :
    let A := anchoredComponents s G
    let B := anchoredComponents s H
    rawPatternGraphSum a s G H =
      ∑ α : A → Fin n, ∑ β : B → Fin n,
        ∑ x : {c : GraphComponent G // c ∉ A} → Fin n,
          ∑ y : {d : GraphComponent H // d ∉ B} → Fin n,
            ∏ r, rawCoefficient a
              (fun j => anchorFreeAssignment A α x (Quotient.mk _ (s r j)))
              (fun j => anchorFreeAssignment B β y (Quotient.mk _ (s r j))) := by
  classical
  dsimp only
  let A := anchoredComponents s G
  let B := anchoredComponents s H
  let eG := Equiv.piEquivPiSubtypeProd (fun c : GraphComponent G => c ∈ A)
    (fun _ => Fin n)
  let eH := Equiv.piEquivPiSubtypeProd (fun c : GraphComponent H => c ∈ B)
    (fun _ => Fin n)
  have hG (α : A → Fin n) (x : {c : GraphComponent G // c ∉ A} → Fin n) :
      eG.symm (α,x) = anchorFreeAssignment A α x := by
    funext c
    exact Equiv.piEquivPiSubtypeProd_symm_apply _ _ _ c
  have hH (β : B → Fin n) (y : {c : GraphComponent H // c ∉ B} → Fin n) :
      eH.symm (β,y) = anchorFreeAssignment B β y := by
    funext c
    exact Equiv.piEquivPiSubtypeProd_symm_apply _ _ _ c
  rw [rawPatternGraphSum_eq_component_sum]
  have houter := eG.symm.sum_comp (fun φ : GraphComponent G → Fin n =>
    ∑ ψ : GraphComponent H → Fin n, ∏ r, rawCoefficient a
      (fun j => φ (Quotient.mk _ (s r j))) (fun j => ψ (Quotient.mk _ (s r j))))
  rw [← houter, Fintype.sum_prod_type]
  simp_rw [hG]
  apply sum_congr rfl
  intro α hα
  have hinner (x : {c : GraphComponent G // c ∉ A} → Fin n) :=
    eH.symm.sum_comp (fun ψ : GraphComponent H → Fin n =>
      ∏ r, rawCoefficient a
        (fun j => anchorFreeAssignment A α x (Quotient.mk _ (s r j)))
        (fun j => ψ (Quotient.mk _ (s r j))))
  simp only [Fintype.sum_prod_type] at hinner
  simp_rw [hH] at hinner
  simp_rw [← hinner]
  rw [sum_comm]

theorem free_target_component_meets_two_factors {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hH : H ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0)
    (c : GraphComponent H) (hc : c ∉ anchoredComponents s H) :
    ∃ r₁ r₂ : Fin 4, ∃ j₁ j₂ : Fin (k+1), r₁ ≠ r₂ ∧
      (Quotient.mk _ (s r₁ j₁) : GraphComponent H) = c ∧
      (Quotient.mk _ (s r₂ j₂) : GraphComponent H) = c := by
  classical
  let b : CoefficientArray (k+1) n := fun S T => a T S
  have hb : IsNormalizedRepresentation b :=
    { source := fun r S T => ha.target r T S
      target := fun r S T => ha.source r T S
      coordinateSymmetric := fun σ S T => ha.coordinateSymmetric σ T S }
  have hswap : rawPatternGraphSum a s G H = rawPatternGraphSum b s H G := by
    rw [rawPatternGraphSum_eq_component_sum, rawPatternGraphSum_eq_component_sum, sum_comm]
    apply sum_congr rfl
    intro ψ hψ
    apply sum_congr rfl
    intro φ hφ
    apply prod_congr rfl
    intro r hr
    by_cases hS : Function.Injective (fun j => φ (Quotient.mk _ (s r j))) <;>
      by_cases hT : Function.Injective (fun j => ψ (Quotient.mk _ (s r j))) <;>
      simp [rawCoefficient, hS, hT, b]
  have hbne : rawPatternGraphSum b s H G ≠ 0 := by
    intro hh
    exact hne (hswap.trans hh)
  exact free_component_meets_two_factors hn b hb s hcover H G hH hbne c hc


/-- The eleven subsets of `Fin 4` with at least two elements, listed in the order that matches
the index types of `four_factor_sq_sum_le` under `contractionElevenTupleEquiv`. -/
def contractionMasks : Fin 11 → Finset (Fin 4) :=
  ![{0,2,3}, {1,2,3}, {0,1,2,3}, {0,3}, {1,3}, {0,1,3},
    {2,3}, {0,2}, {1,2}, {0,1,2}, {0,1}]

theorem contractionMasks_injective : Function.Injective contractionMasks := by
  decide

theorem contractionMasks_cover (S : Finset (Fin 4)) (hS : 2 ≤ S.card) :
    ∃ i, contractionMasks i = S := by
  revert hS
  revert S
  decide

/-- For each factor `r`, the indices in `contractionMasks` of the seven masks containing `r`. -/
abbrev contractionLocalIndices : Fin 4 → Fin 7 → Fin 11 :=
  ![![9,5,2,7,3,0,10], ![9,5,2,8,4,1,10],
    ![0,1,2,7,8,9,6], ![0,1,2,3,4,5,6]]

theorem contractionLocalIndices_injective (r : Fin 4) :
    Function.Injective (contractionLocalIndices r) := by
  revert r
  decide

theorem contractionLocalIndices_mem (r : Fin 4) (j : Fin 7) :
    r ∈ contractionMasks (contractionLocalIndices r j) := by
  revert j r
  decide

theorem contractionLocalIndices_cover (r : Fin 4) (i : Fin 11)
    (h : r ∈ contractionMasks i) : ∃ j, contractionLocalIndices r j = i := by
  revert h i r
  decide

/-- If every element of `Z` carries a set of at least two roles, `Z` is the disjoint union of its
eleven role classes, one for each mask in `contractionMasks`. -/
def contractionCellEquiv {Z : Type*} (roles : Z → Finset (Fin 4))
    (hc : ∀ z, 2 ≤ (roles z).card) :
    (Σ i : Fin 11, {z : Z // roles z = contractionMasks i}) ≃ Z :=
  Equiv.ofBijective (fun z => z.2.val) (by
    constructor
    · rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ h
      dsimp at h
      subst w
      have hij : i = j := contractionMasks_injective (hz.symm.trans hw)
      subst j
      rfl
    · intro z
      obtain ⟨i,hi⟩ := contractionMasks_cover (roles z) (hc z)
      exact ⟨⟨i,z,hi.symm⟩,rfl⟩)

/-- The elements of `Z` with role `r` are the disjoint union of the seven role classes whose mask
contains `r`. -/
def contractionLocalCellEquiv {Z : Type*} (roles : Z → Finset (Fin 4))
    (hc : ∀ z, 2 ≤ (roles z).card) (r : Fin 4) :
    (Σ j : Fin 7, {z : Z // roles z = contractionMasks (contractionLocalIndices r j)}) ≃
      {z : Z // r ∈ roles z} :=
  Equiv.ofBijective
    (fun z => ⟨z.2.val, by rw [z.2.property]; exact contractionLocalIndices_mem r z.1⟩) (by
    constructor
    · rintro ⟨i,z,hz⟩ ⟨j,w,hw⟩ h
      have hzw : z = w := congrArg Subtype.val h
      subst w
      have hij : i = j := contractionLocalIndices_injective r
        (contractionMasks_injective (hz.symm.trans hw))
      subst j
      rfl
    · rintro ⟨z,hz⟩
      obtain ⟨i,hi⟩ := contractionMasks_cover (roles z) (hc z)
      obtain ⟨j,hj⟩ := contractionLocalIndices_cover r i (hi.symm ▸ hz)
      refine ⟨⟨j,z,?_⟩,rfl⟩
      rw [hj,hi])

/-- An assignment of `Z` splits into one assignment for each of the eleven role classes. -/
def contractionAssignmentEquiv {Z : Type*} {n : ℕ} (roles : Z → Finset (Fin 4))
    (hc : ∀ z, 2 ≤ (roles z).card) :
    (Z → Fin n) ≃ (∀ i : Fin 11, {z : Z // roles z = contractionMasks i} → Fin n) :=
  (Equiv.arrowCongr (contractionCellEquiv roles hc) (Equiv.refl (Fin n))).symm.trans
    (Equiv.piCurry (fun (i : Fin 11) (_ : {z : Z // roles z = contractionMasks i}) => Fin n))

/-- An assignment of the role-`r` elements of `Z` splits into one assignment for each of the seven
role classes containing `r`. -/
def contractionLocalAssignmentEquiv {Z : Type*} {n : ℕ} (roles : Z → Finset (Fin 4))
    (hc : ∀ z, 2 ≤ (roles z).card) (r : Fin 4) :
    ({z : Z // r ∈ roles z} → Fin n) ≃
      (∀ j : Fin 7,
        {z : Z // roles z = contractionMasks (contractionLocalIndices r j)} → Fin n) :=
  (Equiv.arrowCongr (contractionLocalCellEquiv roles hc r) (Equiv.refl (Fin n))).symm.trans
    (Equiv.piCurry (fun (j : Fin 7) (_ : {z : Z // roles z = contractionMasks (contractionLocalIndices r j)}) => Fin n))

/-- A dependent function on `Fin 11` as a nested product, grouped as the index types of
`four_factor_sq_sum_le`. -/
def contractionElevenTupleEquiv (T : Fin 11 → Type*) :
    (∀ i, T i) ≃ ((T 0 × T 1 × T 2) × (T 3 × T 4 × T 5) × T 6 × (T 7 × T 8 × T 9) × T 10) where
  toFun x := ((x 0,x 1,x 2),(x 3,x 4,x 5),x 6,(x 7,x 8,x 9),x 10)
  invFun x := Fin.cases (x.1.1) (Fin.cases (x.1.2.1) (Fin.cases (x.1.2.2) (Fin.cases (x.2.1.1) (Fin.cases (x.2.1.2.1) (Fin.cases (x.2.1.2.2) (Fin.cases (x.2.2.1) (Fin.cases (x.2.2.2.1.1) (Fin.cases (x.2.2.2.1.2.1) (Fin.cases (x.2.2.2.1.2.2) (Fin.cases (x.2.2.2.2) (fun i => Fin.elim0 i)))))))))))
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩,g,⟨h,i,j⟩,k⟩
    rfl

/-- A dependent function on `Fin 7` as the nested product
`(T 0 × T 1 × T 2) × (T 3 × T 4 × T 5) × T 6`. -/
def contractionSevenTupleEquiv (T : Fin 7 → Type*) :
    (∀ i, T i) ≃ ((T 0 × T 1 × T 2) × (T 3 × T 4 × T 5) × T 6) where
  toFun x := ((x 0,x 1,x 2),(x 3,x 4,x 5),x 6)
  invFun x := Fin.cases (x.1.1) (Fin.cases (x.1.2.1) (Fin.cases (x.1.2.2) (Fin.cases (x.2.1.1) (Fin.cases (x.2.1.2.1) (Fin.cases (x.2.1.2.2) (Fin.cases (x.2.2) (fun i => Fin.elim0 i)))))))
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩
    rfl

/-- Cauchy–Schwarz for four factors over a common variable set `Z` in which every variable is
read by at least two factors (`roles z` is the set of factors reading `z`): the square of
`∑_x ∏_r f r (x restricted to the variables of r)` is at most the product over `r` of the square
mass of `f r`. -/
theorem component_support_four_factor_sq_sum_le {Z : Type*} [Fintype Z]
    [DecidableEq Z] {n : ℕ} (roles : Z → Finset (Fin 4))
    (hc : ∀ z, 2 ≤ (roles z).card)
    (f : ∀ r : Fin 4, ({z : Z // r ∈ roles z} → Fin n) → ℝ) :
    (∑ x : Z → Fin n, ∏ r, f r (fun z => x z.val))^2 ≤
      ∏ r, ∑ x : {z : Z // r ∈ roles z} → Fin n, (f r x)^2 := by
  classical
  let T (i : Fin 11) := {z : Z // roles z = contractionMasks i} → Fin n
  let e := (contractionAssignmentEquiv (n := n) roles hc).trans
    (contractionElevenTupleEquiv T)
  let eL (r : Fin 4) := (contractionLocalAssignmentEquiv (n := n) roles hc r).trans
    (contractionSevenTupleEquiv (fun j => T (contractionLocalIndices r j)))
  let f₁ : (T 9 × T 5 × T 2) → (T 7 × T 3 × T 0) → T 10 → ℝ := fun c a u => f 0 ((eL 0).symm (c,a,u))
  let f₂ : (T 9 × T 5 × T 2) → (T 8 × T 4 × T 1) → T 10 → ℝ := fun c a u => f 1 ((eL 1).symm (c,a,u))
  let f₃ : (T 0 × T 1 × T 2) → T 6 → (T 7 × T 8 × T 9) → ℝ := fun c u a => f 2 ((eL 2).symm (c,a,u))
  let f₄ : (T 0 × T 1 × T 2) → (T 3 × T 4 × T 5) → T 6 → ℝ := fun c a u => f 3 ((eL 3).symm (c,a,u))
  have h₁ (x : Z → Fin n) : f 0 (fun z => x z.val) =
      f₁ ((e x).2.2.2.1.2.2, (e x).2.1.2.2, (e x).1.2.2)
        ((e x).2.2.2.1.1, (e x).2.1.1, (e x).1.1) (e x).2.2.2.2 := by
    change f 0 _ = f 0 ((eL 0).symm ((eL 0) (fun z => x z.val)))
    rw [Equiv.symm_apply_apply]
  have h₂ (x : Z → Fin n) : f 1 (fun z => x z.val) =
      f₂ ((e x).2.2.2.1.2.2, (e x).2.1.2.2, (e x).1.2.2)
        ((e x).2.2.2.1.2.1, (e x).2.1.2.1, (e x).1.2.1) (e x).2.2.2.2 := by
    change f 1 _ = f 1 ((eL 1).symm ((eL 1) (fun z => x z.val)))
    rw [Equiv.symm_apply_apply]
  have h₃ (x : Z → Fin n) : f 2 (fun z => x z.val) =
      f₃ (e x).1 (e x).2.2.1 (e x).2.2.2.1 := by
    change f 2 _ = f 2 ((eL 2).symm ((eL 2) (fun z => x z.val)))
    rw [Equiv.symm_apply_apply]
  have h₄ (x : Z → Fin n) : f 3 (fun z => x z.val) =
      f₄ (e x).1 (e x).2.1 (e x).2.2.1 := by
    change f 3 _ = f 3 ((eL 3).symm ((eL 3) (fun z => x z.val)))
    rw [Equiv.symm_apply_apply]
  have hnorm (r : Fin 4) :
      (∑ x, (f r x)^2) =
        ∑ c, ∑ a, ∑ u, (f r ((eL r).symm (c,a,u)))^2 := by
    have h := (eL r).symm.sum_comp (fun x => (f r x)^2)
    simp only [Fintype.sum_prod_type] at h ⊢
    exact h.symm
  have hs :
      (∑ x : Z → Fin n, ∏ r, f r (fun z => x z.val)) =
      ∑ c, ∑ a, ∑ b, f₄ c a b *
        ∑ z, (∑ u, f₁ (z.2.2,a.2.2,c.2.2) (z.1,a.1,c.1) u *
          f₂ (z.2.2,a.2.2,c.2.2) (z.2.1,a.2.1,c.2.1) u) * f₃ c b z := by
    simp_rw [Fin.prod_univ_four, h₁, h₂, h₃, h₄]
    have he := e.sum_comp (fun v =>
      f₁ (v.2.2.2.1.2.2,v.2.1.2.2,v.1.2.2)
        (v.2.2.2.1.1,v.2.1.1,v.1.1) v.2.2.2.2 *
      f₂ (v.2.2.2.1.2.2,v.2.1.2.2,v.1.2.2)
        (v.2.2.2.1.2.1,v.2.1.2.1,v.1.2.1) v.2.2.2.2 *
      f₃ v.1 v.2.2.1 v.2.2.2.1 * f₄ v.1 v.2.1 v.2.2.1)
    rw [he]
    conv_lhs =>
      rw [Fintype.sum_prod_type]
      arg 2
      ext c
      rw [Fintype.sum_prod_type]
      arg 2
      ext a
      rw [Fintype.sum_prod_type]
      arg 2
      ext b
      rw [Fintype.sum_prod_type]
    simp_rw [mul_sum, sum_mul, mul_sum]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  rw [hs, Fin.prod_univ_four, hnorm, hnorm, hnorm, hnorm]
  have h := four_factor_sq_sum_le f₁ f₂ f₃ f₄
  have hthird :
      (∑ c, ∑ u, ∑ a, f₃ c u a ^ 2) =
        ∑ c, ∑ a, ∑ u, f₃ c u a ^ 2 := by
    apply sum_congr rfl
    intro c hc
    rw [sum_comm]
  rw [hthird] at h
  exact h

open UniqueGames.RichGames

/-- The free (non-anchored) components of the source graph `G` and of the target graph `H`. -/
abbrev GraphFreeComponent {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (G H : Finset (Fin m × Fin m)) :=
  {c : GraphComponent G // c ∉ anchoredComponents s G} ⊕
    {c : GraphComponent H // c ∉ anchoredComponents s H}

/-- The factors `r` having a position whose label lies in the free component `z`. -/
def graphFreeRoles {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (G H : Finset (Fin m × Fin m)) (z : GraphFreeComponent s G H) : Finset (Fin 4) :=
  univ.filter (fun r => match z with
    | .inl c => ∃ j, (Quotient.mk _ (s r j) : GraphComponent G) = c.val
    | .inr c => ∃ j, (Quotient.mk _ (s r j) : GraphComponent H) = c.val)

/-- The `r`-th raw coefficient as a function of the free components it reads, with the anchored
source components assigned by `α` and the anchored target components by `β`. -/
def graphLocalRawCoefficient {k m n : ℕ} (a : CoefficientArray k n)
    (s : Fin 4 → Fin k → Fin m) (G H : Finset (Fin m × Fin m))
    (α : anchoredComponents s G → Fin n) (β : anchoredComponents s H → Fin n)
    (r : Fin 4)
    (x : {z : GraphFreeComponent s G H // r ∈ graphFreeRoles s G H z} → Fin n) : ℝ :=
  rawCoefficient a
    (fun j => if h : (Quotient.mk _ (s r j) : GraphComponent G) ∈ anchoredComponents s G
      then α ⟨_,h⟩
      else x ⟨.inl ⟨_,h⟩, by
        simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
        exact ⟨j,rfl⟩⟩)
    (fun j => if h : (Quotient.mk _ (s r j) : GraphComponent H) ∈ anchoredComponents s H
      then β ⟨_,h⟩
      else x ⟨.inr ⟨_,h⟩, by
        simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
        exact ⟨j,rfl⟩⟩)

/-- For a nonzero graph term and fixed assignments `α`, `β` of the anchored components, the square
of the sum over free assignments of the product of the four raw coefficients is at most the
product over the factors of their square masses over their own free components. Every free
component meets at least two factors (`free_component_meets_two_factors`), so
`component_support_four_factor_sq_sum_le` applies. -/
theorem graph_anchor_free_contraction {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0)
    (α : anchoredComponents s G → Fin n) (β : anchoredComponents s H → Fin n) :
    (∑ x : {c : GraphComponent G // c ∉ anchoredComponents s G} → Fin n,
      ∑ y : {c : GraphComponent H // c ∉ anchoredComponents s H} → Fin n,
        ∏ r, rawCoefficient a
          (fun j => anchorFreeAssignment (anchoredComponents s G) α x (Quotient.mk _ (s r j)))
          (fun j => anchorFreeAssignment (anchoredComponents s H) β y (Quotient.mk _ (s r j))))^2 ≤
    ∏ r, ∑ x : {z : GraphFreeComponent s G H // r ∈ graphFreeRoles s G H z} → Fin n,
      (graphLocalRawCoefficient a s G H α β r x)^2 := by
  classical
  have hcard (z : GraphFreeComponent s G H) : 2 ≤ (graphFreeRoles s G H z).card := by
    rcases z with c | c
    · obtain ⟨r,t,j,l,hrt,hr,ht⟩ :=
        free_component_meets_two_factors hn a ha s hcover G H hG hne c.val c.property
      exact (show ({r,t} : Finset (Fin 4)).card = 2 by simp [hrt]) ▸
        card_le_card (by
          intro u hu
          rcases mem_insert.mp hu with h | h
          · subst u
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
            exact ⟨j,hr⟩
          · have hut := mem_singleton.mp h
            subst u
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
            exact ⟨l,ht⟩)
    · obtain ⟨r,t,j,l,hrt,hr,ht⟩ :=
        free_target_component_meets_two_factors hn a ha s hcover G H hH hne c.val c.property
      exact (show ({r,t} : Finset (Fin 4)).card = 2 by simp [hrt]) ▸
        card_le_card (by
          intro u hu
          rcases mem_insert.mp hu with h | h
          · subst u
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
            exact ⟨j,hr⟩
          · have hut := mem_singleton.mp h
            subst u
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
            exact ⟨l,ht⟩)
  have h := component_support_four_factor_sq_sum_le
    (graphFreeRoles s G H) hcard (graphLocalRawCoefficient a s G H α β)
  let e := Equiv.sumArrowEquivProdArrow
    {c : GraphComponent G // c ∉ anchoredComponents s G}
    {c : GraphComponent H // c ∉ anchoredComponents s H} (Fin n)
  have he := e.symm.sum_comp (fun x : GraphFreeComponent s G H → Fin n =>
    ∏ r, graphLocalRawCoefficient a s G H α β r (fun z => x z.val))
  rw [Fintype.sum_prod_type] at he
  have hterm (x : {c : GraphComponent G // c ∉ anchoredComponents s G} → Fin n)
      (y : {c : GraphComponent H // c ∉ anchoredComponents s H} → Fin n) (r : Fin 4) :
      graphLocalRawCoefficient a s G H α β r (fun z => e.symm (x,y) z.val) =
        rawCoefficient a
          (fun j => anchorFreeAssignment (anchoredComponents s G) α x (Quotient.mk _ (s r j)))
          (fun j => anchorFreeAssignment (anchoredComponents s H) β y (Quotient.mk _ (s r j))) := by
    rfl
  simp_rw [hterm] at he
  rw [← he] at h
  exact h


/-- The free components read by factor `r`, source and target side together, are exactly the free
components with role `r`. -/
def graphLocalComponentEquiv {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (G H : Finset (Fin m × Fin m)) (r : Fin 4) :
    ({c : GraphComponent G //
      c ∈ (univ.image (fun j => (Quotient.mk _ (s r j) : GraphComponent G))) \
        anchoredComponents s G} ⊕
    {c : GraphComponent H //
      c ∈ (univ.image (fun j => (Quotient.mk _ (s r j) : GraphComponent H))) \
        anchoredComponents s H}) ≃
    {z : GraphFreeComponent s G H // r ∈ graphFreeRoles s G H z} := by
  classical
  exact
    { toFun := fun z => match z with
        | .inl c => ⟨.inl ⟨c.val,(mem_sdiff.mp c.property).2⟩, by
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
            obtain ⟨j,hj,hjc⟩ := mem_image.mp (mem_sdiff.mp c.property).1
            exact ⟨j,hjc⟩⟩
        | .inr c => ⟨.inr ⟨c.val,(mem_sdiff.mp c.property).2⟩, by
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and]
            obtain ⟨j,hj,hjc⟩ := mem_image.mp (mem_sdiff.mp c.property).1
            exact ⟨j,hjc⟩⟩
      invFun := fun z => match z with
        | ⟨.inl c,hc⟩ => .inl ⟨c.val, by
            refine mem_sdiff.mpr ⟨?_,c.property⟩
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and] at hc
            obtain ⟨j,hj⟩ := hc
            exact mem_image.mpr ⟨j,mem_univ _,hj⟩⟩
        | ⟨.inr c,hc⟩ => .inr ⟨c.val, by
            refine mem_sdiff.mpr ⟨?_,c.property⟩
            simp only [graphFreeRoles, mem_filter, mem_univ, true_and] at hc
            obtain ⟨j,hj⟩ := hc
            exact mem_image.mpr ⟨j,mem_univ _,hj⟩⟩
      left_inv := by rintro (c | c) <;> rfl
      right_inv := by rintro ⟨c | c,hc⟩ <;> rfl }

theorem graphLocalRawCoefficient_sq_sum_le_marginal {e k m n : ℕ}
    (hek : e ≤ k) (hn : 0 < n) (a : CoefficientArray k n)
    (s : Fin 4 → Fin k → Fin m) (G H : Finset (Fin m × Fin m))
    (α : anchoredComponents s G → Fin n) (β : anchoredComponents s H → Fin n)
    (r : Fin 4)
    (hA : ∀ i : Fin e,
      (Quotient.mk _ (s r (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i))) :
        GraphComponent G) ∈ anchoredComponents s G)
    (hB : ∀ i : Fin e,
      (Quotient.mk _ (s r (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i))) :
        GraphComponent H) ∈ anchoredComponents s H) :
    (∑ x : {z : GraphFreeComponent s G H // r ∈ graphFreeRoles s G H z} → Fin n,
      (graphLocalRawCoefficient a s G H α β r x)^2) ≤
      ((Nat.factorial e : ℝ)/(Nat.factorial k : ℝ))^2 * (n:ℝ)^(k-e) *
        rawCoefficient (coefficientMarginal hek a)
          (fun i => α ⟨_,hA i⟩) (fun i => β ⟨_,hB i⟩) ^ 2 := by
  classical
  let u (j : Fin k) : GraphComponent G := Quotient.mk _ (s r j)
  let v (j : Fin k) : GraphComponent H := Quotient.mk _ (s r j)
  let A := anchoredComponents s G
  let B := anchoredComponents s H
  let anchorS (c : GraphComponent G) : Fin n := if h : c ∈ A then α ⟨c,h⟩ else ⟨0,hn⟩
  let anchorT (c : GraphComponent H) : Fin n := if h : c ∈ B then β ⟨c,h⟩ else ⟨0,hn⟩
  let E := (Equiv.arrowCongr (graphLocalComponentEquiv s G H r)
    (Equiv.refl (Fin n))).symm.trans
      (Equiv.sumArrowEquivProdArrow
        {c : GraphComponent G // c ∈ (univ.image u) \ A}
        {c : GraphComponent H // c ∈ (univ.image v) \ B} (Fin n))
  have hterm (x : {c : GraphComponent G // c ∈ (univ.image u) \ A} → Fin n)
      (y : {c : GraphComponent H // c ∈ (univ.image v) \ B} → Fin n) :
      graphLocalRawCoefficient a s G H α β r (E.symm (x,y)) =
        rawCoefficient a (fun j => Sum.elim x id (componentRecipe u A anchorS j))
          (fun j => Sum.elim y id (componentRecipe v B anchorT j)) := by
    unfold graphLocalRawCoefficient
    congr 1
    · funext j
      by_cases hj : u j ∈ A
      · simp [componentRecipe, anchorS, hj, u, A]
      · simp [componentRecipe, hj, E, graphLocalComponentEquiv, u, A]
    · funext j
      by_cases hj : v j ∈ B
      · simp [componentRecipe, anchorT, hj, v, B]
      · simp [componentRecipe, hj, E, graphLocalComponentEquiv, v, B]
  have hs := E.symm.sum_comp (fun x => (graphLocalRawCoefficient a s G H α β r x)^2)
  rw [Fintype.sum_prod_type] at hs
  simp_rw [hterm] at hs
  rw [← hs]
  have h := component_assignment_sq_sum_le_marginal hek hn a u v A B anchorS anchorT hA hB
  have hR :
      (fun i : Fin e => anchorS (u (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)))) =
        (fun i => α ⟨_,hA i⟩) := by
    funext i
    exact dite_eq_left (hA i)
  have hV :
      (fun i : Fin e => anchorT (v (Fin.cast (Nat.add_sub_of_le hek) (Fin.castAdd (k-e) i)))) =
        (fun i => β ⟨_,hB i⟩) := by
    funext i
    exact dite_eq_left (hB i)
  rw [hR,hV] at h
  exact h

theorem graph_anchor_free_contraction_marginal {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0)
    (α : anchoredComponents s G → Fin n) (β : anchoredComponents s H → Fin n)
    (e : Fin 4 → ℕ) (he : ∀ r, e r ≤ k+1)
    (hA : ∀ r, ∀ i : Fin (e r),
      (Quotient.mk _ (s r (Fin.cast (Nat.add_sub_of_le (he r)) (Fin.castAdd (k+1-e r) i))) :
        GraphComponent G) ∈ anchoredComponents s G)
    (hB : ∀ r, ∀ i : Fin (e r),
      (Quotient.mk _ (s r (Fin.cast (Nat.add_sub_of_le (he r)) (Fin.castAdd (k+1-e r) i))) :
        GraphComponent H) ∈ anchoredComponents s H) :
    (∑ x : {c : GraphComponent G // c ∉ anchoredComponents s G} → Fin n,
      ∑ y : {c : GraphComponent H // c ∉ anchoredComponents s H} → Fin n,
        ∏ r, rawCoefficient a
          (fun j => anchorFreeAssignment (anchoredComponents s G) α x (Quotient.mk _ (s r j)))
          (fun j => anchorFreeAssignment (anchoredComponents s H) β y (Quotient.mk _ (s r j))))^2 ≤
    ∏ r, ((Nat.factorial (e r) : ℝ)/(Nat.factorial (k+1) : ℝ))^2 * (n:ℝ)^(k+1-e r) *
      rawCoefficient (coefficientMarginal (he r) a)
        (fun i => α ⟨_,hA r i⟩) (fun i => β ⟨_,hB r i⟩) ^ 2 := by
  classical
  apply (graph_anchor_free_contraction hn a ha s hcover G H hG hH hne α β).trans
  apply prod_le_prod₀
  · intro r hr
    positivity
  · intro r hr
    exact graphLocalRawCoefficient_sq_sum_le_marginal (he r) hn a s G H α β r (hA r) (hB r)


theorem rawCoefficient_reindex {k n : ℕ} (a : CoefficientArray k n)
    (ha : IsCoordinateSymmetric a) (σ : Equiv.Perm (Fin k))
    (S T : Fin k → Fin n) :
    rawCoefficient a (fun j => S (σ j)) (fun j => T (σ j)) = rawCoefficient a S T := by
  classical
  have hS : Function.Injective (fun j => S (σ j)) ↔ Function.Injective S := by
    constructor
    · intro h i j hij
      have hh := h (show S (σ (σ.symm i)) = S (σ (σ.symm j)) by
        simp [hij])
      exact σ.symm.injective hh
    · intro h
      exact h.comp σ.injective
  have hT : Function.Injective (fun j => T (σ j)) ↔ Function.Injective T := by
    constructor
    · intro h i j hij
      have hh := h (show T (σ (σ.symm i)) = T (σ (σ.symm j)) by
        simp [hij])
      exact σ.symm.injective hh
    · intro h
      exact h.comp σ.injective
  by_cases hSi : Function.Injective S
  · by_cases hTi : Function.Injective T
    · simp only [rawCoefficient, dite_eq_left hSi, dite_eq_left hTi,
        dite_eq_left (hS.mpr hSi), dite_eq_left (hT.mpr hTi)]
      exact ha σ ⟨S,hSi⟩ ⟨T,hTi⟩
    · simp [rawCoefficient, hSi, hTi, hS, hT]
  · simp [rawCoefficient, hSi, hS]

theorem rawPatternGraphSum_reindex {k m n : ℕ} (a : CoefficientArray k n)
    (ha : IsCoordinateSymmetric a) (s : Fin 4 → Fin k → Fin m)
    (σ : Fin 4 → Equiv.Perm (Fin k)) (G H : Finset (Fin m × Fin m)) :
    rawPatternGraphSum a (fun r j => s r (σ r j)) G H = rawPatternGraphSum a s G H := by
  classical
  rw [rawPatternGraphSum_eq_component_sum, rawPatternGraphSum_eq_component_sum]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  apply prod_congr rfl
  intro r hr
  exact rawCoefficient_reindex a ha (σ r)
    (fun j => x (Quotient.mk _ (s r j))) (fun j => y (Quotient.mk _ (s r j)))


theorem anchoredComponents_reindex {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (σ : Fin 4 → Equiv.Perm (Fin k)) (G : Finset (Fin m × Fin m)) :
    anchoredComponents (fun r j => s r (σ r j)) G = anchoredComponents s G := by
  classical
  have hs (l : Fin m) :
      (∃ r0 : Fin 4, ∃ j0 : Fin k, ∀ r j, s r (σ r j) = l ↔ r = r0 ∧ j = j0) ↔
      (∃ r0 : Fin 4, ∃ j0 : Fin k, ∀ r j, s r j = l ↔ r = r0 ∧ j = j0) := by
    constructor
    · rintro ⟨r0,j0,h⟩
      refine ⟨r0,σ r0 j0,?_⟩
      intro r j
      have hh := h r ((σ r).symm j)
      simp only [Equiv.apply_symm_apply] at hh
      constructor
      · intro hj
        obtain ⟨hr,hj'⟩ := hh.mp hj
        subst r
        exact ⟨rfl, ((σ r0).eq_symm_apply.mp hj'.symm).symm⟩
      · rintro ⟨hr,hj⟩
        subst r
        apply hh.mpr
        exact ⟨rfl, by rw [hj,Equiv.symm_apply_apply]⟩
    · rintro ⟨r0,j0,h⟩
      refine ⟨r0,(σ r0).symm j0,?_⟩
      intro r j
      rw [h r (σ r j)]
      constructor
      · rintro ⟨hr,hj⟩
        subst r
        exact ⟨rfl,(σ r0).eq_symm_apply.mpr hj⟩
      · rintro ⟨hr,hj⟩
        subst r
        exact ⟨rfl,(σ r0).eq_symm_apply.mp hj⟩
  unfold anchoredComponents
  apply congrArg (Finset.image (Quotient.mk _))
  ext l
  simp only [mem_filter, mem_univ, true_and, hs]


/-- The positions `j` of factor `r` whose label `s r j` does not occur at exactly one position of
the pattern. -/
def nonsingletonPositions {k m : ℕ} (s : Fin 4 → Fin k → Fin m) (r : Fin 4) :
    Finset (Fin k) := by
  classical
  exact univ.filter (fun j =>
    ¬∃ r0 : Fin 4, ∃ j0 : Fin k, ∀ r' j', s r' j' = s r j ↔ r' = r0 ∧ j' = j0)

theorem exists_nonsingleton_prefix_order {k m : ℕ} (s : Fin 4 → Fin k → Fin m) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin k),
      (∀ r j, σ r j ∈ nonsingletonPositions s r ↔ j.val < (nonsingletonPositions s r).card) ∧
      (∀ (G : Finset (Fin m × Fin m)) r j,
        j.val < (nonsingletonPositions s r).card →
        (Quotient.mk _ (s r (σ r j)) : GraphComponent G) ∈
          anchoredComponents (fun r j => s r (σ r j)) G) := by
  classical
  have hex (r : Fin 4) : ∃ σ : Equiv.Perm (Fin k), ∀ j,
      σ j ∈ nonsingletonPositions s r ↔ j.val < (nonsingletonPositions s r).card := by
    let P := nonsingletonPositions s r
    have hp : P.card ≤ k := by
      have h := card_le_univ P
      simp only [Fintype.card_fin] at h
      exact h
    let f : Fin P.card → Fin k := Fin.castLE hp
    let g : Fin P.card → Fin k := fun i => (P.equivFin.symm i).val
    have hf : Function.Injective f := by
      intro i j hij
      exact Fin.ext (congrArg (fun z : Fin k => z.val) hij)
    have hg : Function.Injective g := Subtype.val_injective.comp P.equivFin.symm.injective
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    refine ⟨σ,?_⟩
    intro j
    constructor
    · intro hj
      let i := P.equivFin ⟨σ j,hj⟩
      have hgij : g i = σ j := by
        exact congrArg Subtype.val (P.equivFin.symm_apply_apply ⟨σ j,hj⟩)
      have hfij : f i = j := σ.injective ((hσ i).trans hgij)
      have hv : i.val = j.val := congrArg (fun z : Fin k => z.val) hfij
      exact hv ▸ i.isLt
    · intro hj
      let i : Fin P.card := ⟨j.val,hj⟩
      have hfij : f i = j := Fin.ext rfl
      rw [← hfij,hσ]
      exact (P.equivFin.symm i).property
  choose σ hσ using hex
  refine ⟨σ,hσ,?_⟩
  intro G r j hj
  rw [anchoredComponents_reindex]
  have hmem := (hσ r j).mpr hj
  simp only [nonsingletonPositions, mem_filter, mem_univ, true_and] at hmem
  unfold anchoredComponents
  exact mem_image.mpr ⟨s r (σ r j),mem_filter.mpr ⟨mem_univ _,hmem⟩,rfl⟩

theorem exists_graph_contraction_nonsingleton_prefix {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0) :
    let e := fun r => (nonsingletonPositions s r).card
    let he : ∀ r, e r ≤ k+1 := fun r =>
      (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin (k+1))
    ∃ σ : Fin 4 → Equiv.Perm (Fin (k+1)),
      (∀ r j, σ r j ∈ nonsingletonPositions s r ↔ j.val < e r) ∧
      ∀ (α : anchoredComponents (fun r j => s r (σ r j)) G → Fin n)
        (β : anchoredComponents (fun r j => s r (σ r j)) H → Fin n),
      (∑ x : {c : GraphComponent G //
          c ∉ anchoredComponents (fun r j => s r (σ r j)) G} → Fin n,
        ∑ y : {c : GraphComponent H //
          c ∉ anchoredComponents (fun r j => s r (σ r j)) H} → Fin n,
          ∏ r, rawCoefficient a
            (fun j => anchorFreeAssignment _ α x (Quotient.mk _ (s r (σ r j))))
            (fun j => anchorFreeAssignment _ β y (Quotient.mk _ (s r (σ r j)))))^2 ≤
      ∏ r, ((Nat.factorial (e r) : ℝ)/(Nat.factorial (k+1) : ℝ))^2 *
        (n:ℝ)^(k+1-e r) *
        rawCoefficient (coefficientMarginal (he r) a)
          (fun i => anchorFreeAssignment _ α (fun _ => ⟨0,hn⟩)
            (Quotient.mk _ (s r (σ r (Fin.cast (Nat.add_sub_of_le (he r))
              (Fin.castAdd (k+1-e r) i))))))
          (fun i => anchorFreeAssignment _ β (fun _ => ⟨0,hn⟩)
            (Quotient.mk _ (s r (σ r (Fin.cast (Nat.add_sub_of_le (he r))
              (Fin.castAdd (k+1-e r) i)))))) ^ 2 := by
  classical
  dsimp only
  let e := fun r => (nonsingletonPositions s r).card
  have he : ∀ r, e r ≤ k+1 := fun r =>
    (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin (k+1))
  obtain ⟨σ,hσ,hanchor⟩ := exists_nonsingleton_prefix_order s
  refine ⟨σ,hσ,?_⟩
  intro α β
  let t := fun r j => s r (σ r j)
  have htcover : ∀ l : Fin m, ∃ r j, t r j = l := by
    intro l
    obtain ⟨r,j,hj⟩ := hcover l
    refine ⟨r,(σ r).symm j,?_⟩
    simp [t,hj]
  have htne : rawPatternGraphSum a t G H ≠ 0 := by
    rw [rawPatternGraphSum_reindex a ha.coordinateSymmetric s σ G H]
    exact hne
  have hA (r : Fin 4) (i : Fin (e r)) :
      (Quotient.mk _ (t r (Fin.cast (Nat.add_sub_of_le (he r))
        (Fin.castAdd (k+1-e r) i))) : GraphComponent G) ∈ anchoredComponents t G :=
    hanchor G r _ i.isLt
  have hB (r : Fin 4) (i : Fin (e r)) :
      (Quotient.mk _ (t r (Fin.cast (Nat.add_sub_of_le (he r))
        (Fin.castAdd (k+1-e r) i))) : GraphComponent H) ∈ anchoredComponents t H :=
    hanchor H r _ i.isLt
  have h := graph_anchor_free_contraction_marginal hn a ha t htcover G H hG hH htne α β e he hA hB
  have hR (r : Fin 4) :
      (fun i : Fin (e r) => anchorFreeAssignment _ α (fun _ => ⟨0,hn⟩)
        (Quotient.mk _ (t r (Fin.cast (Nat.add_sub_of_le (he r))
          (Fin.castAdd (k+1-e r) i))))) =
        (fun i => α ⟨_,hA r i⟩) := by
    funext i
    exact dite_eq_left (hA r i)
  have hV (r : Fin 4) :
      (fun i : Fin (e r) => anchorFreeAssignment _ β (fun _ => ⟨0,hn⟩)
        (Quotient.mk _ (t r (Fin.cast (Nat.add_sub_of_le (he r))
          (Fin.castAdd (k+1-e r) i))))) =
        (fun i => β ⟨_,hB r i⟩) := by
    funext i
    exact dite_eq_left (hB r i)
  simp_rw [← hR, ← hV] at h
  exact h


theorem anchor_assignment_prefix_injective {k m n : ℕ}
    (hn : 0 < n) (s : Fin 4 → Fin k → Fin m)
    (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (σ : Fin 4 → Equiv.Perm (Fin k))
    (hσ : ∀ r j, σ r j ∈ nonsingletonPositions s r ↔
      j.val < (nonsingletonPositions s r).card)
    (G : Finset (Fin m × Fin m)) :
    let e := fun r => (nonsingletonPositions s r).card
    let he : ∀ r, e r ≤ k := fun r =>
      (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin k)
    Function.Injective (fun (α : anchoredComponents (fun r j => s r (σ r j)) G → Fin n) =>
      fun r (i : Fin (e r)) => anchorFreeAssignment _ α (fun _ => ⟨0,hn⟩)
        (Quotient.mk _ (s r (σ r (Fin.cast (Nat.add_sub_of_le (he r))
          (Fin.castAdd (k-e r) i)))))) := by
  classical
  dsimp only
  let e := fun r => (nonsingletonPositions s r).card
  have he : ∀ r, e r ≤ k := fun r =>
    (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin k)
  intro α β h
  funext c
  have hc := c.property
  simp only [anchoredComponents_reindex] at hc
  unfold anchoredComponents at hc
  obtain ⟨l,hl,hlc⟩ := mem_image.mp hc
  have hsingle := (mem_filter.mp hl).2
  obtain ⟨r,j,hj⟩ := hcover l
  have hjP : j ∈ nonsingletonPositions s r := by
    simp only [nonsingletonPositions, mem_filter, mem_univ, true_and]
    rw [hj]
    exact hsingle
  have hjpos : ((σ r).symm j).val < e r := by
    apply (hσ r ((σ r).symm j)).mp
    rw [Equiv.apply_symm_apply]
    exact hjP
  let i : Fin (e r) := ⟨((σ r).symm j).val,hjpos⟩
  have hi : Fin.cast (Nat.add_sub_of_le (he r)) (Fin.castAdd (k-e r) i) =
      (σ r).symm j := Fin.ext rfl
  have hh := congrFun (congrFun h r) i
  change anchorFreeAssignment _ α (fun _ => ⟨0,hn⟩)
      (Quotient.mk _ (s r (σ r (Fin.cast (Nat.add_sub_of_le (he r))
        (Fin.castAdd (k-e r) i))))) =
    anchorFreeAssignment _ β (fun _ => ⟨0,hn⟩)
      (Quotient.mk _ (s r (σ r (Fin.cast (Nat.add_sub_of_le (he r))
        (Fin.castAdd (k-e r) i))))) at hh
  rw [hi,Equiv.apply_symm_apply,hj,hlc] at hh
  simp only [anchorFreeAssignment, dite_eq_left c.property] at hh
  exact hh


/-- The `i`-th non-singleton label of factor `r` after its positions are reordered by `σ r`, which
puts the non-singleton positions first. -/
def nonsingletonPrefixLabel {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (σ : Fin 4 → Equiv.Perm (Fin k)) (r : Fin 4)
    (i : Fin (nonsingletonPositions s r).card) : Fin m :=
  s r (σ r (Fin.castLE
    ((card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin k)) i))

theorem nonsingletonPrefixLabel_other {k m : ℕ} (s : Fin 4 → Fin k → Fin m)
    (σ : Fin 4 → Equiv.Perm (Fin k))
    (hσ : ∀ r j, σ r j ∈ nonsingletonPositions s r ↔
      j.val < (nonsingletonPositions s r).card)
    (z : Σ r, Fin (nonsingletonPositions s r).card) :
    ∃ w : Σ r, Fin (nonsingletonPositions s r).card, w ≠ z ∧
      nonsingletonPrefixLabel s σ w.1 w.2 = nonsingletonPrefixLabel s σ z.1 z.2 := by
  classical
  let idx (r : Fin 4) (i : Fin (nonsingletonPositions s r).card) : Fin k :=
    Fin.castLE ((card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin k)) i
  let j := σ z.1 (idx z.1 z.2)
  have hj : j ∈ nonsingletonPositions s z.1 := (hσ z.1 _).mpr z.2.isLt
  have hns : ¬∃ r0 : Fin 4, ∃ j0 : Fin k,
      ∀ r' j', s r' j' = s z.1 j ↔ r' = r0 ∧ j' = j0 := by
    exact (mem_filter.mp hj).2
  have hex : ∃ r' : Fin 4, ∃ j' : Fin k,
      s r' j' = s z.1 j ∧ (r',j') ≠ (z.1,j) := by
    by_contra h
    apply hns
    refine ⟨z.1,j,?_⟩
    intro r' j'
    constructor
    · intro heq
      have hp : (r',j') = (z.1,j) := by
        by_contra hp
        exact h ⟨r',j',heq,hp⟩
      exact Prod.mk.inj hp
    · rintro ⟨rfl,rfl⟩
      rfl
  obtain ⟨r',j',heq,hne⟩ := hex
  have hj' : j' ∈ nonsingletonPositions s r' := by
    simp only [nonsingletonPositions, mem_filter, mem_univ, true_and]
    rw [heq]
    exact hns
  have hi' : ((σ r').symm j').val < (nonsingletonPositions s r').card := by
    apply (hσ r' ((σ r').symm j')).mp
    rw [Equiv.apply_symm_apply]
    exact hj'
  let i' : Fin (nonsingletonPositions s r').card := ⟨((σ r').symm j').val,hi'⟩
  have hidx : idx r' i' = (σ r').symm j' := Fin.ext rfl
  refine ⟨⟨r',i'⟩,?_,?_⟩
  · intro hz
    have hh := congrArg (fun w : Σ r, Fin (nonsingletonPositions s r).card =>
      (w.1,σ w.1 (idx w.1 w.2))) hz
    change (r',σ r' (idx r' i')) = (z.1,j) at hh
    rw [hidx,Equiv.apply_symm_apply] at hh
    exact hne hh
  · change s r' (σ r' (idx r' i')) = s z.1 j
    rw [hidx,Equiv.apply_symm_apply]
    exact heq

/-- The mixed configuration obtained by reading the non-singleton prefix labels of each factor
through the source assignment `x` and the target assignment `y`. -/
def nonsingletonPrefixConfig {k m n : ℕ} (s : Fin 4 → Fin k → Fin m)
    (σ : Fin 4 → Equiv.Perm (Fin k)) (x y : Fin m → Fin n)
    (hx : ∀ r, Function.Injective (fun i => x (nonsingletonPrefixLabel s σ r i)))
    (hy : ∀ r, Function.Injective (fun i => y (nonsingletonPrefixLabel s σ r i))) :
    MixedPairConfig (fun r => (nonsingletonPositions s r).card) n :=
  fun r => (⟨fun i => x (nonsingletonPrefixLabel s σ r i),hx r⟩,
    ⟨fun i => y (nonsingletonPrefixLabel s σ r i),hy r⟩)

theorem nonsingletonPrefixConfig_carrier {k m n : ℕ} (s : Fin 4 → Fin k → Fin m)
    (σ : Fin 4 → Equiv.Perm (Fin k))
    (hσ : ∀ r j, σ r j ∈ nonsingletonPositions s r ↔
      j.val < (nonsingletonPositions s r).card)
    (x y : Fin m → Fin n)
    (hx : ∀ r, Function.Injective (fun i => x (nonsingletonPrefixLabel s σ r i)))
    (hy : ∀ r, Function.Injective (fun i => y (nonsingletonPrefixLabel s σ r i))) :
    let c := nonsingletonPrefixConfig s σ x y hx hy
    (∀ q, mixedPairMult c q ≠ 1) ∧
      #(univ.image (mixedPairCoord c)) ≤
        #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin k,
          ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} := by
  classical
  dsimp only
  let c := nonsingletonPrefixConfig s σ x y hx hy
  let f := fun l => pairCoordinate (x l) (y l)
  have hcoord (z : Σ r, Fin (nonsingletonPositions s r).card) :
      mixedPairCoord c z = f (nonsingletonPrefixLabel s σ z.1 z.2) := rfl
  constructor
  · intro q hq
    have hcard : #{z | mixedPairCoord c z = q} = 1 := hq
    obtain ⟨z,hz⟩ := card_eq_one.mp hcard
    have hzq : mixedPairCoord c z = q := by
      have hh : z ∈ ({z | mixedPairCoord c z = q} :
          Finset (Σ r, Fin (nonsingletonPositions s r).card)) := by rw [hz]; simp
      exact (mem_filter.mp hh).2
    obtain ⟨w,hw,hl⟩ := nonsingletonPrefixLabel_other s σ hσ z
    have hwq : mixedPairCoord c w = q := by rw [hcoord,hl,← hcoord,hzq]
    have hwm : w ∈ ({z | mixedPairCoord c z = q} :
        Finset (Σ r, Fin (nonsingletonPositions s r).card)) :=
      mem_filter.mpr ⟨mem_univ _,hwq⟩
    rw [hz,mem_singleton] at hwm
    exact hw hwm
  · let L : Finset (Fin m) := {l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin k,
      ∀ r j, s r j = l ↔ r = r0 ∧ j = j0}
    have hsub : univ.image (mixedPairCoord c) ⊆ L.image f := by
      intro q hq
      obtain ⟨z,hz,hzq⟩ := mem_image.mp hq
      refine mem_image.mpr ⟨nonsingletonPrefixLabel s σ z.1 z.2,?_,?_⟩
      · have hj := (hσ z.1
          (Fin.castLE ((card_le_univ (nonsingletonPositions s z.1)).trans_eq
            (Fintype.card_fin k)) z.2)).mpr z.2.isLt
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
      · exact (hcoord z).symm.trans hzq
    exact (card_le_card hsub).trans (card_image_le)

theorem anchor_prefix_sum_le_mixed_lift {k m n : ℕ} {p : ℝ}
    (hn : 0 < n) (hp0 : 0 ≤ p) (hp3 : 3*p ≤ 1)
    (s : Fin 4 → Fin k → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (σ : Fin 4 → Equiv.Perm (Fin k))
    (hσ : ∀ r j, σ r j ∈ nonsingletonPositions s r ↔
      j.val < (nonsingletonPositions s r).card)
    (G H : Finset (Fin m × Fin m))
    (b : ∀ r, CoefficientArray (nonsingletonPositions s r).card n)
    (hb : ∀ r S T, 0 ≤ b r S T) :
    pBiasedMomentFloor p ^ #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin k,
        ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} *
      (∑ α : anchoredComponents (fun r j => s r (σ r j)) G → Fin n,
        ∑ β : anchoredComponents (fun r j => s r (σ r j)) H → Fin n,
          ∏ r, rawCoefficient (b r)
            (fun i => anchorFreeAssignment _ α (fun _ => ⟨0,hn⟩)
              (Quotient.mk _ (nonsingletonPrefixLabel s σ r i)))
            (fun i => anchorFreeAssignment _ β (fun _ => ⟨0,hn⟩)
              (Quotient.mk _ (nonsingletonPrefixLabel s σ r i)))) ≤
    ∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) p x *
      ∏ r, symmetricGroupPBiasedLift p (b r) x := by
  classical
  let e := fun r => (nonsingletonPositions s r).card
  let t := fun r j => s r (σ r j)
  let A := anchoredComponents t G
  let B := anchoredComponents t H
  let X (α : A → Fin n) (l : Fin m) :=
    anchorFreeAssignment A α (fun _ => ⟨0,hn⟩) (Quotient.mk _ l)
  let Y (β : B → Fin n) (l : Fin m) :=
    anchorFreeAssignment B β (fun _ => ⟨0,hn⟩) (Quotient.mk _ l)
  let src (α : A → Fin n) (r : Fin 4) := fun i => X α (nonsingletonPrefixLabel s σ r i)
  let tgt (β : B → Fin n) (r : Fin 4) := fun i => Y β (nonsingletonPrefixLabel s σ r i)
  let Good := {q : (A → Fin n) × (B → Fin n) //
    ∀ r, Function.Injective (src q.1 r) ∧ Function.Injective (tgt q.2 r)}
  let f (q : Good) : MixedPairConfig e n :=
    nonsingletonPrefixConfig s σ (X q.1.1) (Y q.1.2)
      (fun r => (q.property r).1) (fun r => (q.property r).2)
  have hf : Function.Injective f := by
    intro q q' h
    apply Subtype.ext
    apply Prod.ext
    · apply anchor_assignment_prefix_injective hn s hcover σ hσ G
      funext r i
      exact congrArg (fun c : MixedPairConfig e n => (c r).1.1 i) h
    · apply anchor_assignment_prefix_injective hn s hcover σ hσ H
      funext r i
      exact congrArg (fun c : MixedPairConfig e n => (c r).2.1 i) h
  have hsum :
      (∑ α : A → Fin n, ∑ β : B → Fin n, ∏ r,
        rawCoefficient (b r) (src α r) (tgt β r)) =
      ∑ q : Good, ∏ r, b r (f q r).1 (f q r).2 := by
    rw [← Fintype.sum_prod_type (fun q : (A → Fin n) × (B → Fin n) =>
      ∏ r, rawCoefficient (b r) (src q.1 r) (tgt q.2 r))]
    calc
      _ = ∑ q ∈ univ.filter (fun q : (A → Fin n) × (B → Fin n) =>
          ∀ r, Function.Injective (src q.1 r) ∧ Function.Injective (tgt q.2 r)),
          ∏ r, rawCoefficient (b r) (src q.1 r) (tgt q.2 r) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro q hq hbad
        have hnot : ¬∀ r, Function.Injective (src q.1 r) ∧
            Function.Injective (tgt q.2 r) := by
          intro h
          exact hbad (mem_filter.mpr ⟨hq,h⟩)
        obtain ⟨r,hr⟩ := not_forall.mp hnot
        apply prod_eq_zero (mem_univ r)
        by_cases hs : Function.Injective (src q.1 r)
        · have ht : ¬Function.Injective (tgt q.2 r) := fun ht => hr ⟨hs,ht⟩
          simp [rawCoefficient,hs,ht]
        · simp [rawCoefficient,hs]
      _ = ∑ q : Good, ∏ r, rawCoefficient (b r) (src q.1.1 r) (tgt q.1.2 r) :=
        sum_subtype _ (by intro q; simp) _
      _ = _ := by
        apply sum_congr rfl
        intro q hq
        apply prod_congr rfl
        intro r hr
        simp only [rawCoefficient, dite_eq_left (q.property r).1,
          dite_eq_left (q.property r).2]
        rfl
  have hfloor0 := pBiasedMomentFloor_nonneg hp0 hp3
  have hfloor1 : pBiasedMomentFloor p ≤ 1 := by
    have hp1 : p ≤ 1 := by linarith
    have hm1 : 0 ≤ 1-p := by linarith
    have hm3 : 0 ≤ 1-3*p := by linarith
    unfold pBiasedMomentFloor
    calc
      _ ≤ 1*1*1 := mul_le_mul
        (mul_le_mul hp1 (by linarith) hm1 (by norm_num))
        (by linarith) hm3 (by norm_num)
      _ = 1 := by norm_num
  change pBiasedMomentFloor p ^ _ *
    (∑ α : A → Fin n, ∑ β : B → Fin n, ∏ r,
      rawCoefficient (b r) (src α r) (tgt β r)) ≤ _
  rw [hsum,mul_sum]
  apply le_trans _ (mixed_lift_moment_ge hp0 hp3 b hb)
  apply sum_le_sum_of_injOn f hf.injOn
  · intro c hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨mem_univ _,(nonsingletonPrefixConfig_carrier s σ hσ
      (X q.1.1) (Y q.1.2) (fun r => (q.property r).1) (fun r => (q.property r).2)).1⟩
  · intro q hq
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun r _ => hb r _ _))
    exact pow_le_pow_of_le_one hfloor0 hfloor1
      (nonsingletonPrefixConfig_carrier s σ hσ (X q.1.1) (Y q.1.2)
        (fun r => (q.property r).1) (fun r => (q.property r).2)).2
  · intro c hc hnot
    exact mul_nonneg (pow_nonneg hfloor0 _) (prod_nonneg (fun r _ => hb r _ _))

theorem anchor_marginal_sum_bound {k m n : ℕ}
    (hn : 3 ≤ n) (a : CoefficientArray k n) (ha : IsCoordinateSymmetric a)
    (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ j (hjk : j ≤ k) (R V : OrderedTuple j n),
      permAnalyticInfluenceLayer hjk a R V ≤ E)
    (s : Fin 4 → Fin k → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (σ : Fin 4 → Equiv.Perm (Fin k))
    (hσ : ∀ r j, σ r j ∈ nonsingletonPositions s r ↔
      j.val < (nonsingletonPositions s r).card)
    (G H : Finset (Fin m × Fin m)) :
    let hn0 : 0 < n := by omega
    let he : ∀ r, (nonsingletonPositions s r).card ≤ k := fun r =>
      (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin k)
    pBiasedMomentFloor (1/(n:ℝ)) ^ #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin k,
        ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} *
      (∑ α : anchoredComponents (fun r j => s r (σ r j)) G → Fin n,
        ∑ β : anchoredComponents (fun r j => s r (σ r j)) H → Fin n,
          ∏ r, rawCoefficient (coefficientMarginal (he r) a)
            (fun i => anchorFreeAssignment _ α (fun _ => ⟨0,hn0⟩)
              (Quotient.mk _ (nonsingletonPrefixLabel s σ r i)))
            (fun i => anchorFreeAssignment _ β (fun _ => ⟨0,hn0⟩)
              (Quotient.mk _ (nonsingletonPrefixLabel s σ r i)))) ≤
    (128/125 : ℝ) * 256^k * E *
      ((Nat.factorial k : ℝ)^2/(n : ℝ)^k) * ∑ S, ∑ T, a S T^2 := by
  classical
  dsimp only
  have hn0 : 0 < n := by omega
  have he : ∀ r, (nonsingletonPositions s r).card ≤ k := fun r =>
    (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin k)
  have hb (r : Fin 4) (S T : OrderedTuple (nonsingletonPositions s r).card n) :
      0 ≤ coefficientMarginal (he r) a S T := by
    unfold coefficientMarginal
    positivity
  have hsum := anchor_prefix_sum_le_mixed_lift hn0 (one_div_nat_nonneg n)
    (three_one_div_nat_le_one hn) s hcover σ hσ G H (fun r => coefficientMarginal (he r) a) hb
  have hcube := mixed_marginal_moment_le (by omega : 2 ≤ n) he a ha E hE hglobal
  have hmean :
      (∑ x : Fin (n*n) → Bool, Boolean.MultilinearPoly.cubeWeight (n*n) (1/(n:ℝ)) x *
        ∏ r, symmetricGroupPBiasedLift (1/(n:ℝ)) (coefficientMarginal (he r) a) x) =
      Boolean.cubeMeanP (n*n) (1/(n:ℝ))
        (fun x => ∏ r, symmetricGroupPBiasedLift (1/(n:ℝ)) (coefficientMarginal (he r) a) x) := by
    unfold Boolean.cubeMeanP
    apply sum_congr rfl
    intro x hx
    rw [mul_comm]
    rfl
  rw [hmean] at hsum
  exact hsum.trans hcube


theorem singleton_position_label_count {k m : ℕ} (s : Fin 4 → Fin k → Fin m) :
    (∑ r : Fin 4, (k - (nonsingletonPositions s r).card)) +
      #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin k,
        ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} = m := by
  classical
  let Single (l : Fin m) := ∃ r0 : Fin 4, ∃ j0 : Fin k,
    ∀ r j, s r j = l ↔ r = r0 ∧ j = j0
  let D := Σ r : Fin 4, {j : Fin k // j ∉ nonsingletonPositions s r}
  let f (z : D) : {l : Fin m // Single l} :=
    ⟨s z.1 z.2.val, by
      have h := z.2.property
      simp only [nonsingletonPositions, mem_filter, mem_univ, true_and, not_not] at h
      exact h⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨r,⟨i,hi⟩⟩ ⟨t,⟨j,hj⟩⟩ h
      have hv : s r i = s t j := congrArg Subtype.val h
      obtain ⟨r0,j0,hu⟩ := (f ⟨r,⟨i,hi⟩⟩).property
      obtain ⟨hr,hi'⟩ := (hu r i).mp rfl
      obtain ⟨ht,hj'⟩ := (hu t j).mp hv.symm
      subst r
      subst t
      subst i
      subst j
      rfl
    · rintro ⟨l,hl⟩
      obtain ⟨r,j,hu⟩ := hl
      have hj : s r j = l := (hu r j).mpr ⟨rfl,rfl⟩
      have hnot : j ∉ nonsingletonPositions s r := by
        simp only [nonsingletonPositions, mem_filter, mem_univ, true_and, not_not]
        rw [hj]
        exact ⟨r,j,hu⟩
      refine ⟨⟨r,⟨j,hnot⟩⟩,?_⟩
      exact Subtype.ext hj
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  change Fintype.card (Σ r : Fin 4, {j : Fin k // j ∉ nonsingletonPositions s r}) =
    Fintype.card {l : Fin m // Single l} at hc
  simp only [Fintype.card_sigma, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe] at hc
  have hcard : (∑ r : Fin 4, (k - (nonsingletonPositions s r).card)) = #{l : Fin m | Single l} := by
    rw [hc]
    exact Fintype.card_subtype Single
  rw [hcard]
  exact (card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) Single).trans
    (Fintype.card_fin m)

theorem abs_le_npow_prod_of_marginal_sq {k n : ℕ} {e : Fin 4 → ℕ}
    (hn : 1 ≤ n) (he : ∀ r, e r ≤ k) (b : Fin 4 → ℝ) (hb : ∀ r, 0 ≤ b r)
    (x : ℝ)
    (hx : x^2 ≤ ∏ r : Fin 4, ((Nat.factorial (e r) : ℝ)/(Nat.factorial k : ℝ))^2 *
      (n:ℝ)^(k-e r) * b r^2) :
    |x| ≤ (n:ℝ)^(∑ r : Fin 4, (k-e r)) * ∏ r : Fin 4, b r := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlocal (r : Fin 4) :
      ((Nat.factorial (e r) : ℝ)/(Nat.factorial k : ℝ))^2 * (n:ℝ)^(k-e r) * b r^2 ≤
        ((n:ℝ)^(k-e r) * b r)^2 := by
    have hrat0 : (0:ℝ) ≤ (Nat.factorial (e r) : ℝ)/(Nat.factorial k : ℝ) := by positivity
    have hrat1 : (Nat.factorial (e r) : ℝ)/(Nat.factorial k : ℝ) ≤ 1 := by
      apply (div_le_one (by positivity : (0:ℝ) < Nat.factorial k)).mpr
      exact_mod_cast Nat.factorial_le (he r)
    have hratsq : ((Nat.factorial (e r) : ℝ)/(Nat.factorial k : ℝ))^2 ≤ 1 := by
      nlinarith
    have hnp : (1:ℝ) ≤ (n:ℝ)^(k-e r) := one_le_pow₀ hn1
    have hnp2 : (n:ℝ)^(k-e r) ≤ ((n:ℝ)^(k-e r))^2 := by nlinarith
    calc
      _ ≤ 1 * (n:ℝ)^(k-e r) * b r^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratsq (by positivity)) (sq_nonneg _)
      _ ≤ ((n:ℝ)^(k-e r))^2 * b r^2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hnp2 (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  apply abs_le_of_sq_le_sq _ (mul_nonneg (by positivity) (prod_nonneg (fun r _ => hb r)))
  have hp := prod_le_prod₀ (fun r (_ : r ∈ (univ : Finset (Fin 4))) => by positivity)
    (fun r (_ : r ∈ (univ : Finset (Fin 4))) => hlocal r)
  have hprod : (∏ r : Fin 4, ((n:ℝ)^(k-e r) * b r)^2) =
      ((n:ℝ)^(∑ r : Fin 4, (k-e r)) * ∏ r : Fin 4, b r)^2 := by
    rw [prod_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact hx.trans (hp.trans_eq hprod)

theorem half_inv_le_pBiasedMomentFloor {n : ℕ} (hn : 8 ≤ n) :
    1/(2*(n:ℝ)) ≤ pBiasedMomentFloor (1/(n:ℝ)) := by
  have hn8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hrat : (1:ℝ)/(n:ℝ) ≤ 1/8 := (div_le_div_iff₀ hn0 (by norm_num)).mpr (by linarith)
  have hrat0 : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
  have hprod : (1/2:ℝ) ≤ (1-1/(n:ℝ))*(1-3/(n:ℝ)) := by
    have h3 : (3:ℝ)/(n:ℝ) = 3*(1/(n:ℝ)) := by ring
    rw [h3]
    nlinarith [sq_nonneg (1/(n:ℝ))]
  rw [pBiasedMomentFloor_one_div]
  have h := mul_le_mul_of_nonneg_right hprod hrat0
  unfold pBiasedFloorRatio
  calc
    _ = (1/2:ℝ)*(1/(n:ℝ)) := by field_simp
    _ ≤ _ := h

/-- Bound on one graph term: for a normalized `a` whose layer analytic influences are at most `E`
and `n ≥ 8`, `|rawPatternGraphSum a s G H|` is at most
`2^(#non-singleton labels) · n^m · (128/125)·256^(k+1)·E·((k+1)!²/n^(k+1))·∑ a²`. -/
theorem abs_rawPatternGraphSum_le {k m n : ℕ}
    (hn : 8 ≤ n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ j (hjk : j ≤ k+1) (R V : OrderedTuple j n),
      permAnalyticInfluenceLayer hjk a R V ≤ E)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m) :
    |rawPatternGraphSum a s G H| ≤
      2 ^ #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin (k+1),
        ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} * (n:ℝ)^m *
        ((128/125 : ℝ) * 256^(k+1) * E *
          ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2) := by
  classical
  by_cases hzero : rawPatternGraphSum a s G H = 0
  · rw [hzero,abs_zero]
    positivity
  have hn0 : 0 < n := by omega
  let e := fun r => (nonsingletonPositions s r).card
  have he : ∀ r, e r ≤ k+1 := fun r =>
    (card_le_univ (nonsingletonPositions s r)).trans_eq (Fintype.card_fin (k+1))
  let L := #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin (k+1),
    ∀ r j, s r j = l ↔ r = r0 ∧ j = j0}
  let T := ∑ r : Fin 4, (k+1-e r)
  let C : ℝ := (128/125 : ℝ) * 256^(k+1) * E *
    ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ V, a S V^2
  obtain ⟨σ,hσ,hcon⟩ := exists_graph_contraction_nonsingleton_prefix
    hn0 a ha s hcover G H hG hH hzero
  let t := fun r j => s r (σ r j)
  let A := anchoredComponents t G
  let B := anchoredComponents t H
  let b (α : A → Fin n) (β : B → Fin n) (r : Fin 4) :=
    rawCoefficient (coefficientMarginal (he r) a)
      (fun i => anchorFreeAssignment A α (fun _ => ⟨0,hn0⟩)
        (Quotient.mk _ (nonsingletonPrefixLabel s σ r i)))
      (fun i => anchorFreeAssignment B β (fun _ => ⟨0,hn0⟩)
        (Quotient.mk _ (nonsingletonPrefixLabel s σ r i)))
  have hb (α : A → Fin n) (β : B → Fin n) (r : Fin 4) : 0 ≤ b α β r := by
    unfold b rawCoefficient
    split_ifs
    · unfold coefficientMarginal
      positivity
    all_goals positivity
  let inner (α : A → Fin n) (β : B → Fin n) : ℝ :=
    ∑ x : {c : GraphComponent G // c ∉ A} → Fin n,
      ∑ y : {c : GraphComponent H // c ∉ B} → Fin n,
        ∏ r, rawCoefficient a
          (fun j => anchorFreeAssignment A α x (Quotient.mk _ (t r j)))
          (fun j => anchorFreeAssignment B β y (Quotient.mk _ (t r j)))
  have hinner (α : A → Fin n) (β : B → Fin n) :
      |inner α β| ≤ (n:ℝ)^T * ∏ r, b α β r :=
    abs_le_npow_prod_of_marginal_sq (by omega) he (b α β) (hb α β) (inner α β) (hcon α β)
  let S : ℝ := ∑ α : A → Fin n, ∑ β : B → Fin n, ∏ r, b α β r
  have hS : 0 ≤ S := sum_nonneg (fun α _ =>
    sum_nonneg (fun β _ => prod_nonneg (fun r _ => hb α β r)))
  have hraw : |rawPatternGraphSum a s G H| ≤ (n:ℝ)^T * S := by
    rw [← rawPatternGraphSum_reindex a ha.coordinateSymmetric s σ G H]
    rw [rawPatternGraphSum_eq_anchor_free_sum]
    change |∑ α : A → Fin n, ∑ β : B → Fin n, inner α β| ≤ _
    calc
      _ ≤ ∑ α : A → Fin n, ∑ β : B → Fin n, |inner α β| := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro α hα
        exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : A → Fin n, ∑ β : B → Fin n, (n:ℝ)^T * ∏ r, b α β r :=
        sum_le_sum (fun α _ => sum_le_sum (fun β _ => hinner α β))
      _ = _ := by simp only [S, mul_sum]
  have hsum : pBiasedMomentFloor (1/(n:ℝ))^L * S ≤ C :=
    anchor_marginal_sum_bound (by omega) a ha.coordinateSymmetric E hE hglobal
      s hcover σ hσ G H
  have hfloor : (1/(2*(n:ℝ)))^L ≤ pBiasedMomentFloor (1/(n:ℝ))^L :=
    pow_le_pow_left₀ (by positivity) (half_inv_le_pBiasedMomentFloor hn) L
  have hweighted : S ≤ (2*(n:ℝ))^L * C := by
    have hlow := (mul_le_mul_of_nonneg_right hfloor hS).trans hsum
    have hcancel : (2*(n:ℝ))^L * (1/(2*(n:ℝ)))^L = 1 := by
      rw [← mul_pow, mul_one_div_cancel (by positivity : 2*(n:ℝ) ≠ 0),one_pow]
    calc
      S = (2*(n:ℝ))^L * ((1/(2*(n:ℝ)))^L * S) := by rw [← mul_assoc,hcancel,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hcount : T+L = m := singleton_position_label_count s
  change |rawPatternGraphSum a s G H| ≤ 2^L * (n:ℝ)^m * C
  calc
    _ ≤ (n:ℝ)^T * ((2*(n:ℝ))^L * C) :=
      hraw.trans (mul_le_mul_of_nonneg_left hweighted (by positivity))
    _ = _ := by
      rw [mul_pow,← hcount,pow_add]
      ring


theorem twice_card_labelEdges (m : ℕ) : 2 * (labelEdges m).card = m * (m-1) := by
  classical
  have h := Finset.card_product_filter_lt (s := (univ : Finset (Fin m)))
  simp only [univ_product_univ, card_univ, Fintype.card_fin] at h
  change 2 * ((univ : Finset (Fin m × Fin m)).filter (fun uv => uv.1 < uv.2)).card = _
  rw [h]
  have hc := Nat.descFactorial_eq_factorial_mul_choose m 2
  simp [Nat.descFactorial_succ, Nat.factorial, mul_comm] at hc
  exact hc.symm

/-- The bound of `abs_rawPatternGraphSum_le` for the sum over injective source and target
assignments, with an extra factor `2^(m(m-1))` from inclusion–exclusion over pairs of edge sets. -/
theorem abs_injective_pattern_sum_le {k m n : ℕ}
    (hn : 8 ≤ n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ j (hjk : j ≤ k+1) (R V : OrderedTuple j n),
      permAnalyticInfluenceLayer hjk a R V ≤ E)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l) :
    |∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
      if Function.Injective x ∧ Function.Injective y then
        ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) else 0| ≤
      2 ^ (m*(m-1)) *
        (2 ^ #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin (k+1),
          ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} * (n:ℝ)^m *
          ((128/125 : ℝ) * 256^(k+1) * E *
            ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2)) := by
  classical
  let C : ℝ := 2 ^ #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin (k+1),
    ∀ r j, s r j = l ↔ r = r0 ∧ j = j0} * (n:ℝ)^m *
      ((128/125 : ℝ) * 256^(k+1) * E *
        ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2)
  rw [injective_double_sum_eq_graph_sum]
  change |∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
    ((-1:ℝ)^G.card * (-1:ℝ)^H.card) * rawPatternGraphSum a s G H| ≤
      2^(m*(m-1)) * C
  calc
    _ ≤ ∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
        |((-1:ℝ)^G.card * (-1:ℝ)^H.card) * rawPatternGraphSum a s G H| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro G hG
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset, C := by
      apply sum_le_sum
      intro G hG
      apply sum_le_sum
      intro H hH
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_rawPatternGraphSum_le hn a ha E hE hglobal s hcover G H
        (mem_powerset.mp hG) (mem_powerset.mp hH)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← pow_add, ← two_mul, twice_card_labelEdges]

open scoped Classical

/-- Maps `ι → β` whose kernel is exactly `p` correspond to injections of `Quotient p` into `β`. -/
def kernelFiberEquiv {ι β : Type*} (p : Setoid ι) :
    {f : ι → β // Setoid.ker f = p} ≃ (Quotient p ↪ β) where
  toFun f := ⟨Quotient.lift f.1 (le_of_eq f.2.symm),
    (Setoid.lift_injective_iff_ker_eq_of_le (le_of_eq f.2.symm)).2 f.2⟩
  invFun u := ⟨fun i => u (Quotient.mk p i), by
    apply Setoid.ext
    intro i j
    change u (Quotient.mk p i) = u (Quotient.mk p j) ↔ p i j
    rw [u.injective.eq_iff, Quotient.eq]⟩
  left_inv f := by rfl
  right_inv u := by
    ext q
    induction q using Quotient.inductionOn with
    | h i => rfl

theorem sum_kernel_fiber {ι β : Type*} [Fintype ι] [Fintype β]
    (p : Setoid ι) (F : (ι → β) → ℝ) :
    (∑ f : ι → β, if Setoid.ker f = p then F f else 0) =
      ∑ u : Quotient p ↪ β, F (fun i => u (Quotient.mk p i)) := by
  classical
  rw [← sum_filter]
  rw [sum_subtype _ (p := fun f : ι → β => Setoid.ker f = p) (by simp)]
  exact Fintype.sum_equiv (kernelFiberEquiv p) _ _ (fun f => rfl)

theorem card_setoid_le {ι : Type*} [Fintype ι] [Fintype (Setoid ι)] :
    Fintype.card (Setoid ι) ≤ Fintype.card ι ^ Fintype.card ι := by
  classical
  let f : Setoid ι → (ι → ι) := fun p i => (Quotient.mk p i).out
  have hf : Function.Injective f := by
    intro p q hpq
    apply Setoid.ext
    intro i j
    have hpi : f p i = f q i := congrFun hpq i
    have hpj : f p j = f q j := congrFun hpq j
    have h (r : Setoid ι) : r i j ↔ f r i = f r j := by
      change r i j ↔ (Quotient.mk r i).out = (Quotient.mk r j).out
      rw [Quotient.out_inj, Quotient.eq]
    rw [h p, h q, hpi, hpj]
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun] at hc
  exact hc

theorem sum_common_kernel_eq {ι β : Type*} [Fintype ι] [Fintype β]
    [Fintype (Setoid ι)] (F : (ι → β) → (ι → β) → ℝ) :
    (∑ x : ι → β, ∑ y : ι → β,
      if Setoid.ker x = Setoid.ker y then F x y else 0) =
    ∑ p : Setoid ι, ∑ u : Quotient p ↪ β, ∑ v : Quotient p ↪ β,
      F (fun i => u (Quotient.mk p i)) (fun i => v (Quotient.mk p i)) := by
  classical
  symm
  calc
    _ = ∑ p : Setoid ι, ∑ x : ι → β, if Setoid.ker x = p then
        (∑ y : ι → β, if Setoid.ker y = p then F x y else 0) else 0 := by
      simp_rw [sum_kernel_fiber]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      simp [eq_comm]


theorem sum_common_kernel_weighted_eq {ι β : Type*} [Fintype ι] [Fintype β]
    [Fintype (Setoid ι)] (w : ℕ → ℝ) (F : (ι → β) → (ι → β) → ℝ) :
    (∑ x : ι → β, ∑ y : ι → β,
      if Setoid.ker x = Setoid.ker y then w (Nat.card (Set.range x)) * F x y else 0) =
    ∑ p : Setoid ι, w (Fintype.card (Quotient p)) *
      ∑ u : Quotient p ↪ β, ∑ v : Quotient p ↪ β,
        F (fun i => u (Quotient.mk p i)) (fun i => v (Quotient.mk p i)) := by
  classical
  rw [sum_common_kernel_eq]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hrange : Set.range (fun i => u (Quotient.mk p i)) = Set.range u := by
    exact Quotient.mk_surjective.range_comp _
  have hcard : Nat.card (Set.range (fun i => u (Quotient.mk p i))) =
      Fintype.card (Quotient p) := by
    rw [hrange, ← Nat.card_congr (Equiv.ofInjective u u.injective), Nat.card_eq_fintype_card]
  rw [mul_sum]
  simp only [hcard]

theorem sum_pairConfig_eq_raw_slot_sum {k n : ℕ} (a : CoefficientArray k n)
    (w : ((Fin 4 × Fin k) → Fin n) → ((Fin 4 × Fin k) → Fin n) → ℝ) :
    (∑ c : PairConfig k n, (∏ r, a (c r).1 (c r).2) *
      w (pairConfigSource c) (pairConfigTarget c)) =
    ∑ x : (Fin 4 × Fin k) → Fin n, ∑ y : (Fin 4 × Fin k) → Fin n,
      (∏ r, rawCoefficient a (fun j => x (r,j)) (fun j => y (r,j))) * w x y := by
  classical
  let e : PairConfig k n →
      (((Fin 4 × Fin k) → Fin n) × ((Fin 4 × Fin k) → Fin n)) :=
    fun c => (pairConfigSource c, pairConfigTarget c)
  have he : Function.Injective e := by
    intro c d h
    funext r
    apply Prod.ext
    · apply Subtype.ext
      funext j
      exact congrFun (congrArg Prod.fst h) (r,j)
    · apply Subtype.ext
      funext j
      exact congrFun (congrArg Prod.snd h) (r,j)
  rw [← Fintype.sum_prod_type (fun xy : (((Fin 4 × Fin k) → Fin n) ×
    ((Fin 4 × Fin k) → Fin n)) =>
    (∏ r, rawCoefficient a (fun j => xy.1 (r,j)) (fun j => xy.2 (r,j))) * w xy.1 xy.2)]
  apply Fintype.sum_of_injective e he
  · intro xy hxy
    have hbad : ¬∀ r : Fin 4,
        Function.Injective (fun j : Fin k => xy.1 (r,j)) ∧
        Function.Injective (fun j : Fin k => xy.2 (r,j)) := by
      intro h
      apply hxy
      exact ⟨fun r => (⟨fun j => xy.1 (r,j),(h r).1⟩,
        ⟨fun j => xy.2 (r,j),(h r).2⟩), rfl⟩
    push Not at hbad
    obtain ⟨r,hr⟩ := hbad
    have hz : rawCoefficient a (fun j => xy.1 (r,j)) (fun j => xy.2 (r,j)) = 0 := by
      by_cases hs : Function.Injective (fun j : Fin k => xy.1 (r,j))
      · simp [rawCoefficient, hs, hr hs]
      · simp [rawCoefficient, hs]
    rw [prod_eq_zero (mem_univ r) hz, zero_mul]
  · intro c
    have hraw (r : Fin 4) :
        rawCoefficient a (fun j => (e c).1 (r,j)) (fun j => (e c).2 (r,j)) =
          a (c r).1 (c r).2 := by
      simp [e, pairConfigSource, pairConfigTarget, rawCoefficient,
        (c r).1.property, (c r).2.property]
      rfl
    simp only [hraw]
    rfl

/-- The fourth moment of the coefficient representation as a sum over pair configurations. Each
configuration is weighted by the probability that a uniform permutation sends every source to
its target: `(n - r)!/n!`, with `r` the number of distinct sources, when the sources and targets
have the same kernel, and `0` otherwise. -/
theorem permFourthMoment_eq_compatible_weight {k n : ℕ} (a : CoefficientArray k n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ∑ c : PairConfig k n, (∏ r, a (c r).1 (c r).2) *
        (if Setoid.ker (pairConfigSource c) = Setoid.ker (pairConfigTarget c) then
          ((Nat.factorial (n - Nat.card (Set.range (pairConfigSource c))) : ℝ) / Nat.factorial n) else 0) := by
  rw [sum_perm_coeffRepresentation_pow_four_eq_pairConfig, sum_div]
  apply sum_congr rfl
  intro c hc
  have hk : Setoid.ker (pairConfigSource c) = Setoid.ker (pairConfigTarget c) ↔
      pairConfigCompatible c := by
    constructor
    · intro h i j
      exact Iff.of_eq (congrArg (fun p : Setoid (Fin 4 × Fin k) => p.r i j) h)
    · intro h
      exact Setoid.ext h
  rw [mul_div_assoc]
  by_cases h : pairConfigCompatible c
  · rw [ite_eq_left (hk.mpr h), permMonomialAverage_pairConfig_of_compatible c h,
      card_pairConfigSourceRange_eq_support c h]
  · rw [ite_eq_right (fun hker => h (hk.mp hker)),
      sum_permMonomial_pairConfig_of_not_compatible c h, zero_div]

/-- The fourth moment as a sum over equality patterns `p` of the `4k` positions: a pattern with `c`
classes contributes `(n - c)!/n!` times the sum, over injective source and target labellings of
its classes, of the product of the four raw coefficients. -/
theorem permFourthMoment_eq_pattern_sum {k n : ℕ} (a : CoefficientArray k n)
    [Fintype (Setoid (Fin 4 × Fin k))] :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ∑ p : Setoid (Fin 4 × Fin k),
        ((Nat.factorial (n - Fintype.card (Quotient p)) : ℝ) / Nat.factorial n) *
        ∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
          ∏ r, rawCoefficient a
            (fun j => u (Quotient.mk p (r,j))) (fun j => v (Quotient.mk p (r,j))) := by
  classical
  let w : ℕ → ℝ := fun m => (Nat.factorial (n-m) : ℝ) / Nat.factorial n
  rw [permFourthMoment_eq_compatible_weight a, sum_pairConfig_eq_raw_slot_sum a (fun x y =>
    if Setoid.ker x = Setoid.ker y then w (Nat.card (Set.range x)) else 0)]
  have hraw :
      (∑ x : (Fin 4 × Fin k) → Fin n, ∑ y : (Fin 4 × Fin k) → Fin n,
        (∏ r, rawCoefficient a (fun j => x (r,j)) (fun j => y (r,j))) *
          (if Setoid.ker x = Setoid.ker y then w (Nat.card (Set.range x)) else 0)) =
      ∑ x : (Fin 4 × Fin k) → Fin n, ∑ y : (Fin 4 × Fin k) → Fin n,
        if Setoid.ker x = Setoid.ker y then w (Nat.card (Set.range x)) *
          (∏ r, rawCoefficient a (fun j => x (r,j)) (fun j => y (r,j))) else 0 := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    split_ifs <;> simp [mul_comm]
  rw [hraw]
  have h := sum_common_kernel_weighted_eq (ι := Fin 4 × Fin k) (β := Fin n)
    w (fun x y => ∏ r, rawCoefficient a (fun j => x (r,j)) (fun j => y (r,j)))
  dsimp only [w] at h
  convert h using 1
  simp only [w]
  congr 1
  · ext x
    simp
  · funext x
    congr 1
    · ext y
      simp

/-- Bound on the contribution of one equality pattern `p` with `c` classes:
`2^(c²) · n^c · (128/125)·256^(k+1)·E·((k+1)!²/n^(k+1))·∑ a²`. -/
theorem abs_quotient_pattern_sum_le {k n : ℕ}
    (hn : 8 ≤ n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ j (hjk : j ≤ k+1) (R V : OrderedTuple j n),
      permAnalyticInfluenceLayer hjk a R V ≤ E)
    (p : Setoid (Fin 4 × Fin (k+1))) :
    |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
      ∏ r, rawCoefficient a
        (fun j => u (Quotient.mk p (r,j))) (fun j => v (Quotient.mk p (r,j)))| ≤
      2 ^ (Fintype.card (Quotient p))^2 * (n:ℝ)^(Fintype.card (Quotient p)) *
        ((128/125 : ℝ) * 256^(k+1) * E *
          ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2) := by
  classical
  let m := Fintype.card (Quotient p)
  let q : Quotient p ≃ Fin m := Fintype.equivFin _
  let s : Fin 4 → Fin (k+1) → Fin m := fun r j => q (Quotient.mk p (r,j))
  have hs : ∀ l : Fin m, ∃ r j, s r j = l := by
    intro l
    obtain ⟨⟨r,j⟩,h⟩ := Quotient.mk_surjective (q.symm l)
    exact ⟨r,j,by dsimp [s]; rw [h]; exact q.apply_symm_apply l⟩
  let C : ℝ := (128/125 : ℝ) * 256^(k+1) * E *
    ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have heq :
      (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
        ∏ r, rawCoefficient a
          (fun j => u (Quotient.mk p (r,j))) (fun j => v (Quotient.mk p (r,j)))) =
      ∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
        if Function.Injective x ∧ Function.Injective y then
          ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) else 0 := by
    let e : ((Quotient p ↪ Fin n) × (Quotient p ↪ Fin n)) →
        ((Fin m → Fin n) × (Fin m → Fin n)) :=
      fun uv => (fun l => uv.1 (q.symm l), fun l => uv.2 (q.symm l))
    have he : Function.Injective e := by
      intro uv uv' h
      apply Prod.ext
      · apply Function.Embedding.ext
        intro z
        have hz := congrFun (congrArg Prod.fst h) (q z)
        exact (by simpa only [e, q.symm_apply_apply] using hz)
      · apply Function.Embedding.ext
        intro z
        have hz := congrFun (congrArg Prod.snd h) (q z)
        exact (by simpa only [e, q.symm_apply_apply] using hz)
    rw [← Fintype.sum_prod_type (fun uv : (Quotient p ↪ Fin n) × (Quotient p ↪ Fin n) =>
      ∏ r, rawCoefficient a (fun j => uv.1 (Quotient.mk p (r,j)))
        (fun j => uv.2 (Quotient.mk p (r,j))))]
    rw [← Fintype.sum_prod_type (fun xy : (Fin m → Fin n) × (Fin m → Fin n) =>
      if Function.Injective xy.1 ∧ Function.Injective xy.2 then
        ∏ r, rawCoefficient a (fun j => xy.1 (s r j)) (fun j => xy.2 (s r j)) else 0)]
    apply Fintype.sum_of_injective e he
    · intro xy hxy
      have hbad : ¬(Function.Injective xy.1 ∧ Function.Injective xy.2) := by
        intro h
        apply hxy
        refine ⟨(⟨fun z => xy.1 (q z), h.1.comp q.injective⟩,
          ⟨fun z => xy.2 (q z), h.2.comp q.injective⟩), ?_⟩
        dsimp [e]
        simp only [q.apply_symm_apply]
      simp [hbad]
    · intro uv
      have hx : Function.Injective (e uv).1 := uv.1.injective.comp q.symm.injective
      have hy : Function.Injective (e uv).2 := uv.2.injective.comp q.symm.injective
      simp only [hx, hy, and_self, ite_true]
      dsimp [e,s]
      simp only [q.symm_apply_apply]
  rw [heq]
  have h := abs_injective_pattern_sum_le hn a ha E hE hglobal s hs
  let L := #{l : Fin m | ¬∃ r0 : Fin 4, ∃ j0 : Fin (k+1),
    ∀ r j, s r j = l ↔ r = r0 ∧ j = j0}
  have hL : L ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
  have hexp : m*(m-1)+L ≤ m^2 := by
    have hnum : ∀ M L : ℕ, L ≤ M → M*(M-1)+L ≤ M^2 := by
      intro M L hL
      cases M with
      | zero => simp_all
      | succ M => simp only [Nat.add_sub_cancel]; nlinarith
    exact hnum m L hL
  change _ ≤ 2^(m^2) * (n:ℝ)^m * C
  calc
    _ ≤ 2^(m*(m-1)) * (2^L * (n:ℝ)^m * C) := h
    _ = 2^(m*(m-1)+L) * (n:ℝ)^m * C := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp) (by positivity)) hC

/-- `(n - m)!/n! · n^m ≤ 2` when `2m² ≤ n`. -/
theorem factorialRatio_mul_pow_le_two {m n : ℕ} (hn : 0 < n) (hm : 2*m^2 ≤ n) :
    ((Nat.factorial (n-m) : ℝ) / Nat.factorial n) * (n:ℝ)^m ≤ 2 := by
  have hmn : m ≤ n := by nlinarith [sq_nonneg (m:ℤ)]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hmR : 2*(m:ℝ)^2 ≤ n := by exact_mod_cast hm
  have hmnR : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hratio : (m:ℝ)/(n:ℝ) ≤ 1 := (div_le_one hnR).2 hmnR
  have hbern := one_add_mul_le_pow (a := -(m:ℝ)/(n:ℝ)) (by
    rw [neg_div]; linarith) m
  have hhalf : (1/2:ℝ) ≤ 1+(m:ℝ)*(-(m:ℝ)/(n:ℝ)) := by
    have hs : (m:ℝ)^2/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hnR).2 (by nlinarith)
    have heq : (m:ℝ)*(-(m:ℝ)/(n:ℝ)) = -((m:ℝ)^2/(n:ℝ)) := by ring
    rw [heq]
    linarith
  have hhalf' : (1/2:ℝ) ≤ (1+(-(m:ℝ)/(n:ℝ)))^m := hhalf.trans hbern
  have hbase : (1+(-(m:ℝ)/(n:ℝ)))*(n:ℝ) = (n:ℝ)-m := by field_simp; ring
  have hpow : (n:ℝ)^m ≤ 2*((n:ℝ)-m)^m := by
    have h := mul_le_mul_of_nonneg_right hhalf' (le_of_lt (pow_pos hnR m))
    rw [← mul_pow,hbase] at h
    linarith
  have hdesc : ((n:ℝ)-m)^m ≤ (n.descFactorial m : ℝ) := by
    have hnat : (n-m)^m ≤ n.descFactorial m :=
      (Nat.pow_le_pow_left (by omega : n-m ≤ n+1-m) m).trans (Nat.pow_sub_le_descFactorial n m)
    have hcast : ((n-m:ℕ):ℝ)^m ≤ (n.descFactorial m : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hmn] at hcast
    exact hcast
  have hfac : (Nat.factorial (n-m):ℝ)*(n.descFactorial m : ℝ) = Nat.factorial n := by
    exact_mod_cast Nat.factorial_mul_descFactorial hmn
  have htotal : (n:ℝ)^m ≤ 2*(n.descFactorial m : ℝ) := hpow.trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left htotal (show (0:ℝ) ≤ Nat.factorial (n-m) by positivity)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Nat.factorial n)).2
  rw [← hfac]
  nlinarith

/-- The fourth-moment bound for one homogeneous layer of degree `k + 1` when `32(k+1)² ≤ n`: for a
normalized `a` whose layer analytic influences are at most `E`, `E_π[f(π)⁴]` is at most
`(4(k+1))^(4(k+1)) · 2^(16(k+1)²+1) · (128/125)·256^(k+1)·E·((k+1)!²/n^(k+1))·∑ a²`. -/
theorem homogeneous_permFourthMoment_le_of_global {k n : ℕ}
    (hn : 32*(k+1)^2 ≤ n) (a : CoefficientArray (k+1) n)
    (ha : IsNormalizedRepresentation a) (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ j (hjk : j ≤ k+1) (R V : OrderedTuple j n),
      permAnalyticInfluenceLayer hjk a R V ≤ E) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
    ((4*(k+1):ℕ):ℝ)^(4*(k+1)) * 2^(16*(k+1)^2+1) *
      ((128/125 : ℝ) * 256^(k+1) * E *
        ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2) := by
  classical
  let : Finite (Setoid (Fin 4 × Fin (k+1))) :=
    Finite.of_injective (fun p : Setoid (Fin 4 × Fin (k+1)) => p.r)
      (fun p q h => Setoid.ext (fun i j => Iff.of_eq (congrFun (congrFun h i) j)))
  let : Fintype (Setoid (Fin 4 × Fin (k+1))) := Fintype.ofFinite _
  let C : ℝ := (128/125 : ℝ) * 256^(k+1) * E *
    ((Nat.factorial (k+1) : ℝ)^2/(n : ℝ)^(k+1)) * ∑ S, ∑ T, a S T^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hn8 : 8 ≤ n := by nlinarith [Nat.zero_le k]
  have hpoint (p : Setoid (Fin 4 × Fin (k+1))) :
      ((Nat.factorial (n-Fintype.card (Quotient p)) : ℝ)/Nat.factorial n) *
        (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
          ∏ r, rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))) ≤ 2^(16*(k+1)^2+1)*C := by
    let m := Fintype.card (Quotient p)
    let w : ℝ := (Nat.factorial (n-m):ℝ)/Nat.factorial n
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hm : m ≤ 4*(k+1) := by
      have h := Fintype.card_quotient_le p
      simp only [Fintype.card_prod, Fintype.card_fin] at h
      exact h
    have hm2 : 2*m^2 ≤ n := by nlinarith [Nat.pow_le_pow_left hm 2]
    have hexp : m^2 ≤ 16*(k+1)^2 := by nlinarith [Nat.pow_le_pow_left hm 2]
    have hratio : w*(n:ℝ)^m ≤ 2 := factorialRatio_mul_pow_le_two (by omega) hm2
    let X : ℝ := ∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
      ∏ r, rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
        (fun j => v (Quotient.mk p (r,j)))
    have hx : |X| ≤ 2^(m^2)*(n:ℝ)^m*C :=
      abs_quotient_pattern_sum_le hn8 a ha E hE hglobal p
    change w*X ≤ _
    calc
      _ ≤ w*|X| := mul_le_mul_of_nonneg_left (le_abs_self X) hw
      _ ≤ w*(2^(m^2)*(n:ℝ)^m*C) := mul_le_mul_of_nonneg_left hx hw
      _ = 2^(m^2)*(w*(n:ℝ)^m)*C := by ring
      _ ≤ 2^(16*(k+1)^2)*2*C := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp) hratio
          (mul_nonneg hw (by positivity)) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  rw [permFourthMoment_eq_pattern_sum]
  calc
    _ ≤ ∑ p : Setoid (Fin 4 × Fin (k+1)), 2^(16*(k+1)^2+1)*C :=
      sum_le_sum (fun p hp => hpoint p)
    _ = (Fintype.card (Setoid (Fin 4 × Fin (k+1))) : ℝ) *
        (2^(16*(k+1)^2+1)*C) := by simp
    _ ≤ _ := by
      have hcard : Fintype.card (Setoid (Fin 4 × Fin (k+1))) ≤
          (4*(k+1))^(4*(k+1)) := by
        have h := card_setoid_le (ι := Fin 4 × Fin (k+1))
        simp only [Fintype.card_prod, Fintype.card_fin] at h
        exact h
      have hcardR : (Fintype.card (Setoid (Fin 4 × Fin (k+1))) : ℝ) ≤
          ((4*(k+1):ℕ):ℝ)^(4*(k+1)) := by exact_mod_cast hcard
      have h := mul_le_mul_of_nonneg_right hcardR
        (mul_nonneg (by positivity : (0:ℝ) ≤ 2^(16*(k+1)^2+1)) hC)
      exact h.trans_eq (by ring)

theorem analytic_layer_constant_budget {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) :
    ((d+1:ℕ):ℝ)^3 * ((4*k:ℕ):ℝ)^(4*k) *
      2^(16*k^2+1) * (128/125:ℝ) * 256^k ≤ 2^(40*d^2) := by
  have hcard : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hbase : 4*k ≤ 2^(2*d) := by
    have hmul := Nat.mul_le_pow (by norm_num : 2 ≠ 1) d
    have hdexp : d+1 ≤ 2*d := by omega
    calc
      4*k ≤ 2*(2*d) := by omega
      _ ≤ 2*2^d := Nat.mul_le_mul_left 2 hmul
      _ = 2^(d+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hdexp
  have hpref : ((d+1:ℕ):ℝ)^3 ≤ (2:ℝ)^(3*d) := by
    have h := Nat.pow_le_pow_left hcard 3
    rw [← pow_mul] at h
    have he : d*3 = 3*d := by omega
    rw [he] at h
    exact_mod_cast h
  have hpat : ((4*k:ℕ):ℝ)^(4*k) ≤ (2:ℝ)^(8*d^2) := by
    have hb : ((4*k:ℕ):ℝ) ≤ (2:ℝ)^(2*d) := by exact_mod_cast hbase
    calc
      _ ≤ ((2:ℝ)^(2*d))^(4*k) := pow_le_pow_left₀ (by positivity) hb _
      _ = 2^((2*d)*(4*k)) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hg : (2:ℝ)^(16*k^2+1) ≤ 2^(16*d^2+1) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.pow_le_pow_left hk 2])
  have hc : (256:ℝ)^k ≤ 2^(8*d) := by
    calc
      _ = (2:ℝ)^(8*k) := by norm_num [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^(3*d) * 2^(8*d^2) * 2^(16*d^2+1) * 2 * 2^(8*d) := by
      gcongr
      norm_num
    _ = (2:ℝ)^(24*d^2+11*d+2) := by
      conv_lhs => arg 1; arg 2; rw [show (2:ℝ) = 2^1 by norm_num]
      simp only [← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- For an `E`-analytically global family, `∑_{k ≤ d} (k!²/n^k) ∑ a_k² ≤ E`; the left side is the
analytic influence at the empty pair. -/
theorem sum_layer_full_mass_le {n d : ℕ} (hn : 2 ≤ n)
    (a : ∀ k, CoefficientArray k n) {E : ℝ} (hglobal : IsAnalyticallyGlobal d E a) :
    (∑ k ∈ range (d+1), ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) *
      ∑ S, ∑ T, a k S T^2) ≤ E := by
  classical
  let e : OrderedTuple 0 n := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  let : Unique (OrderedTuple 0 n) := ⟨⟨e⟩, fun S => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  have hk (k : ℕ) :
      ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a k S T^2 =
        permAnalyticInfluenceLayer (Nat.zero_le k) (a k) e e := by
    have h := sum_permAnalyticInfluenceLayer_eq_pow_mul_full_mass (s := 0) (Nat.zero_le k) hn (a k)
    simp only [pow_zero, one_mul, Fintype.sum_unique] at h
    exact h.symm
  simp_rw [hk]
  have h := hglobal 0 e e
  unfold permAnalyticInfluence at h
  simp only [Nat.zero_le, dite_true] at h
  exact h

theorem sum_fourth_power_le_card_cube {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i)^4 ≤ (Fintype.card ι:ℝ)^3 * ∑ i, f i^4 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f (fun _ => (1:ℝ))
  have h2 := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => f i^2) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h h2
  have hs := pow_le_pow_left₀ (sq_nonneg (∑ i, f i)) h 2
  have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Fintype.card ι:ℝ))
  simp only [← pow_mul, Nat.reduceMul] at hm
  calc
    _ = ((∑ i, f i)^2)^2 := by ring
    _ ≤ _ := hs
    _ ≤ _ := by
      simp only [mul_pow]
      nlinarith [hm]

theorem degree_zero_permFourthMoment_eq {n : ℕ} (a : CoefficientArray 0 n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ S, ∑ T, a S T^2)^2 := by
  classical
  let e : OrderedTuple 0 n := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  let : Unique (OrderedTuple 0 n) := ⟨⟨e⟩, fun S => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  have hmon (S T : OrderedTuple 0 n) (π : Equiv.Perm (Fin n)) :
      permMonomial S T π = 1 := by
    unfold permMonomial
    simp
  simp only [coefficientRepresentation, Fintype.sum_unique, hmon, mul_one]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0)]
  ring


/-- `layered_permFourthMoment_le` in the range `32d² ≤ n`, `d ≥ 1`. -/
theorem layered_permFourthMoment_le_large {n d : ℕ} (hd : 1 ≤ d)
    (hn : 32*d^2 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, CoefficientArray k n) (hrep : IsLayeredNormalizedRepresentation d F a)
    {E : ℝ} (hglobal : IsAnalyticallyGlobal d E a) :
    (∑ π : Equiv.Perm (Fin n), F π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2^(40*d^2)*E^2 := by
  classical
  have hn2 : 2 ≤ n := by nlinarith
  let M : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a k S T^2
  have hM (k : ℕ) : 0 ≤ M k := by dsimp [M]; positivity
  have hmass : (∑ k ∈ range (d+1), M k) ≤ E := sum_layer_full_mass_le hn2 a hglobal
  have hE : 0 ≤ E := (sum_nonneg (fun k hk => hM k)).trans hmass
  have hMk {k : ℕ} (hk : k ≤ d) : M k ≤ E :=
    (single_le_sum (fun j hj => hM j) (mem_range.mpr (by omega))).trans hmass
  let B : ℝ := ((d+1:ℕ):ℝ)^3
  let C : ℝ := 2^(40*d^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (k : Fin (d+1)) :
      B * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ≤ C*E*M k := by
    rcases k with ⟨k,hk⟩
    have hkd : k ≤ d := by omega
    cases k with
    | zero =>
      have hm0 : (∑ S, ∑ T, a 0 S T^2) = M 0 := by simp [M]
      rw [degree_zero_permFourthMoment_eq,hm0]
      have hbudget := analytic_layer_constant_budget hd (Nat.zero_le d)
      norm_num at hbudget
      have hBC : B ≤ C := by
        dsimp [B,C]
        push_cast
        nlinarith [show (0:ℝ) ≤ ((d:ℝ)+1)^3 by positivity]
      have hm := mul_le_mul_of_nonneg_right (hMk (Nat.zero_le d)) (hM 0)
      change B*(M 0)^2 ≤ C*E*M 0
      calc
        _ ≤ C*(M 0)^2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
        _ ≤ C*E*M 0 := by nlinarith [mul_le_mul_of_nonneg_left hm hC]
    | succ k =>
      have hnK : 32*(k+1)^2 ≤ n := by nlinarith [Nat.pow_le_pow_left hkd 2]
      have hglob : ∀ j (hj : j ≤ k+1) (R V : OrderedTuple j n),
          permAnalyticInfluenceLayer hj (a (k+1)) R V ≤ E :=
        fun j hj R V => permAnalyticInfluenceLayer_le_of_isAnalyticallyGlobal hglobal hj hkd R V
      have hraw := homogeneous_permFourthMoment_le_of_global hnK (a (k+1)) (hrep.1 (k+1)) E hE hglob
      have hbudget := analytic_layer_constant_budget hd hkd
      have hscaled := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hE (hM (k+1)))
      have h := mul_le_mul_of_nonneg_left hraw hB
      change B * _ ≤ C*E*M (k+1)
      apply h.trans
      convert hscaled using 1 <;> dsimp [B,C,M] <;> ring
  have hF (π : Equiv.Perm (Fin n)) :
      F π = ∑ k : Fin (d+1), coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [Fin.sum_univ_eq_sum_range (fun k => coefficientRepresentation (a k) π)]
    exact h
  have hholder (π : Equiv.Perm (Fin n)) :
      F π^4 ≤ B * ∑ k : Fin (d+1), coefficientRepresentation (a k) π^4 := by
    rw [hF]
    have h := sum_fourth_power_le_card_cube (fun k : Fin (d+1) => coefficientRepresentation (a k) π)
    simp only [Fintype.card_fin] at h
    exact h
  have hmassFin : (∑ k : Fin (d+1), M k) ≤ E := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hmass
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), B *
        ∑ k : Fin (d+1), coefficientRepresentation (a k) π^4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun π hπ => hholder π)) (by positivity)
    _ = ∑ k : Fin (d+1), B *
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
      rw [← mul_sum, sum_comm]
      simp only [sum_div,mul_sum,mul_div_assoc]
    _ ≤ ∑ k : Fin (d+1), C*E*M k := sum_le_sum (fun k hk => hpoint k)
    _ = C*E*(∑ k : Fin (d+1), M k) := by rw [mul_sum]
    _ ≤ C*E*E := mul_le_mul_of_nonneg_left hmassFin (mul_nonneg hC hE)
    _ = _ := by dsimp [C]; ring

theorem coefficient_sq_le_full_influence {k n : ℕ} (a : CoefficientArray k n)
    (R V : OrderedTuple k n) :
    a R V^2 ≤ permAnalyticInfluenceLayer (le_refl k) a R V := by
  classical
  have hp (S : OrderedTuple k n) : orderedTuplePrefixPart (le_refl k) S = S := by
    apply Subtype.ext
    funext i
    rfl
  rw [influence_eq_prefix_sum]
  simp only [hp, Nat.sub_self, pow_zero, div_one, ite_and]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  have hfac : (1:ℝ) ≤ Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  nlinarith [sq_nonneg (a R V), mul_nonneg (sq_nonneg (a R V)) (show (0:ℝ) ≤ (Nat.factorial k:ℝ)^2-1 by nlinarith)]

/-- The pointwise bound used for small `n`: `f(π)⁴ ≤ n^(7k)·E·(k!²/n^k)·∑ a²` for a homogeneous
layer of degree `k` whose top-layer analytic influences are at most `E`. -/
theorem homogeneous_permFourthMoment_small_bound {k n : ℕ} (hn : 0 < n)
    (a : CoefficientArray k n) (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ R V : OrderedTuple k n, permAnalyticInfluenceLayer (le_refl k) a R V ≤ E)
    (π : Equiv.Perm (Fin n)) :
    coefficientRepresentation a π^4 ≤ (n:ℝ)^(7*k)*E*
      (((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a S T^2) := by
  classical
  let M : ℝ := ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a S T^2
  let S4 : ℝ := ∑ x : OrderedTuple k n × OrderedTuple k n, |a x.1 x.2|^4
  have hS4 : 0 ≤ S4 := by dsimp [S4]; positivity
  have hcard : Fintype.card (OrderedTuple k n) ≤ n^k := by
    have h := Fintype.card_le_of_injective
      (fun x : OrderedTuple k n => x.1) (fun x y h => Subtype.ext h)
    simp only [Fintype.card_fun,Fintype.card_fin] at h
    exact h
  have hcardR : (Fintype.card (OrderedTuple k n × OrderedTuple k n) : ℝ) ≤ (n:ℝ)^(2*k) := by
    have h := Nat.mul_self_le_mul_self hcard
    rw [← pow_add, ← two_mul] at h
    rw [Fintype.card_prod]
    exact_mod_cast h
  have hsquare : S4 ≤ E * ∑ S, ∑ T, a S T^2 := by
    dsimp [S4]
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum
    intro S hS
    rw [mul_sum]
    apply sum_le_sum
    intro T hT
    have h := (coefficient_sq_le_full_influence a S T).trans (hglobal S T)
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (a S T))
    rw [show |a S T|^4 = (a S T)^2*(a S T)^2 by rw [← sq_abs (a S T)]; ring]
    exact hh
  have hmass : (∑ S, ∑ T, a S T^2) ≤ (n:ℝ)^k*M := by
    have hfac : (1:ℝ) ≤ Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    have hfac2 : (1:ℝ) ≤ (Nat.factorial k:ℝ)^2 := by nlinarith
    have hsum0 : (0:ℝ) ≤ ∑ S, ∑ T, a S T^2 := by positivity
    have h := mul_le_mul_of_nonneg_right hfac2 hsum0
    dsimp [M]
    have heq : (n:ℝ)^k*((Nat.factorial k:ℝ)^2/(n:ℝ)^k) = (Nat.factorial k:ℝ)^2 := by
      field_simp
    rw [← mul_assoc,heq]
    simpa only [one_mul] using h
  calc
    _ ≤ (Fintype.card (OrderedTuple k n × OrderedTuple k n):ℝ)^3*S4 :=
      coefficientRepresentation_pow_four_le_finiteHolder a π
    _ ≤ ((n:ℝ)^(2*k))^3 * (E * ((n:ℝ)^k*M)) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcardR 3)
        (hsquare.trans (mul_le_mul_of_nonneg_left hmass hE)) hS4 (by positivity)
    _ = _ := by
      change _ = (n:ℝ)^(7*k)*E*M
      rw [← pow_mul]
      have hexp : 7*k = (2*k)*3+k := by omega
      rw [hexp,pow_add]
      ring

theorem small_layer_constant_budget {d k n : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    (hn : n ≤ 32*d^2) :
    ((d+1:ℕ):ℝ)^3 * (n:ℝ)^(7*k) ≤ (2:ℝ)^(40*d^2) := by
  have hcard : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hmul := Nat.mul_le_pow (by norm_num : 2 ≠ 1) d
  have hbase : n ≤ 2^(2*d+3) := by
    calc
      n ≤ 32*d^2 := hn
      _ = 8*(2*d)^2 := by ring
      _ ≤ 8*(2^d)^2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hmul 2)
      _ = _ := by rw [← pow_mul,pow_add]; ring
  have hnat : (d+1)^3*n^(7*k) ≤ 2^(40*d^2) := by
    calc
      _ ≤ (2^d)^3 * (2^(2*d+3))^(7*k) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hcard 3) (Nat.pow_le_pow_left hbase _)
      _ ≤ (2^d)^3 * (2^(2*d+3))^(7*d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = 2^(3*d+(2*d+3)*(7*d)) := by
        simp only [← pow_mul,← pow_add]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact_mod_cast hnat

/-- `layered_permFourthMoment_le` in the range `2 ≤ n ≤ 32d²`, `d ≥ 1`. -/
theorem layered_permFourthMoment_le_small {n d : ℕ} (hd : 1 ≤ d)
    (hn2 : 2 ≤ n) (hn : n ≤ 32*d^2) (F : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, CoefficientArray k n) (hrep : IsLayeredNormalizedRepresentation d F a)
    {E : ℝ} (hglobal : IsAnalyticallyGlobal d E a) :
    (∑ π : Equiv.Perm (Fin n), F π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2^(40*d^2)*E^2 := by
  classical
  let M : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a k S T^2
  have hM (k : ℕ) : 0 ≤ M k := by dsimp [M]; positivity
  have hmass : (∑ k ∈ range (d+1), M k) ≤ E := sum_layer_full_mass_le hn2 a hglobal
  have hE : 0 ≤ E := (sum_nonneg (fun k hk => hM k)).trans hmass
  let B : ℝ := ((d+1:ℕ):ℝ)^3
  let C : ℝ := 2^(40*d^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (k : Fin (d+1)) (π : Equiv.Perm (Fin n)) :
      B * coefficientRepresentation (a k) π^4 ≤ C*E*M k := by
    have hkd : (k:ℕ) ≤ d := by omega
    have hglob : ∀ R V : OrderedTuple k n,
        permAnalyticInfluenceLayer (le_refl (k:ℕ)) (a k) R V ≤ E :=
      fun R V => permAnalyticInfluenceLayer_le_of_isAnalyticallyGlobal hglobal (le_refl _) hkd R V
    have hraw := homogeneous_permFourthMoment_small_bound (by omega) (a k) E hE hglob π
    have hbudget := small_layer_constant_budget hd hkd hn
    have hscaled := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hE (hM k))
    have h := mul_le_mul_of_nonneg_left hraw hB
    apply h.trans
    convert hscaled using 1 <;> dsimp [B,C,M] <;> ring
  have hF (π : Equiv.Perm (Fin n)) :
      F π = ∑ k : Fin (d+1), coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [Fin.sum_univ_eq_sum_range (fun k => coefficientRepresentation (a k) π)]
    exact h
  have hmassFin : (∑ k : Fin (d+1), M k) ≤ E := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hmass
  have htotal (π : Equiv.Perm (Fin n)) : F π^4 ≤ C*E^2 := by
    have hholder := sum_fourth_power_le_card_cube (fun k : Fin (d+1) => coefficientRepresentation (a k) π)
    simp only [Fintype.card_fin] at hholder
    rw [hF]
    calc
      _ ≤ B * ∑ k : Fin (d+1), coefficientRepresentation (a k) π^4 := hholder
      _ = ∑ k : Fin (d+1), B * coefficientRepresentation (a k) π^4 := by rw [mul_sum]
      _ ≤ ∑ k : Fin (d+1), C*E*M k := sum_le_sum (fun k hk => hpoint k π)
      _ = C*E*(∑ k : Fin (d+1), M k) := by rw [mul_sum]
      _ ≤ C*E*E := mul_le_mul_of_nonneg_left hmassFin (mul_nonneg hC hE)
      _ = _ := by ring
  have hsum := sum_le_sum (fun π (_ : π ∈ (univ : Finset (Equiv.Perm (Fin n)))) => htotal π)
  have h := div_le_div_of_nonneg_right hsum
    (show (0:ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) by positivity)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [mul_div_cancel_left₀ _ (by positivity : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0)] at h
  exact h


/-- The analytic-global fourth-moment bound (Filmus–Kindler–Lifshitz–Minzer, Theorem 6.8, in the
corrected form recorded in `ERRATA.md`, E225 and E226): if `n ≥ 2` and `F : S_n → ℝ` has a layered
normalized representation `a` of degree `d` that is `E`-analytically global, then
`E_π[F(π)⁴] ≤ 2^(40d²)·E²`. -/
theorem layered_permFourthMoment_le {n d : ℕ} (hn : 2 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {E : ℝ} (hglobal : IsAnalyticallyGlobal d E a) :
    (∑ π : Equiv.Perm (Fin n), F π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2^(40*d^2)*E^2 := by
  classical
  by_cases hd0 : d = 0
  · subst d
    have hF : F = coefficientRepresentation (a 0) := by
      have h := hrep.2
      simpa only [sum_range_succ,sum_range_zero,zero_add] using h
    rw [hF,degree_zero_permFourthMoment_eq]
    have hm := sum_layer_full_mass_le hn a hglobal
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.factorial_zero,Nat.cast_one,
      one_pow,pow_zero,div_one,one_mul] at hm
    norm_num only [Nat.zero_pow, Nat.mul_zero, pow_zero, one_mul]
    exact pow_le_pow_left₀ (by positivity) hm 2
  have hd : 1 ≤ d := by omega
  by_cases hlarge : 32*d^2 ≤ n
  · exact layered_permFourthMoment_le_large hd hlarge F a hrep hglobal
  · exact layered_permFourthMoment_le_small hd hn (by omega) F a hrep hglobal

end
end Slice.SymmetricGroup.AnalyticContraction
