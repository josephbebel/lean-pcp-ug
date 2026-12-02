import Games.BVY.ConcatTensor

/-!
# One round of repetition against a fortified concatenated game

This file proves the classical half of Proposition 4.1 of Bavarian–Vidick–Yuen, *Parallel
repetition via fortification: analytic view and the quantum case* (arXiv:1603.05349, Section 4):

`val(K' ⊗ G') ≤ (v + ε) · val(K') + δ · |A_K| · |B_K|`

for `G'` a concatenated game weakly `(ε, δ)`-fortified relative to `v` (the paper takes
`v = val(G)`, the value of the inner game) and `K'` *any* concatenated game with inner game `K`
(`value_tensor_le`).  The additive error is `δ · |A_K|·|B_K|`, the alphabet of the **inner** game
`K`, not of `K'`; this is why Theorem 3.4 improves on Theorem 3.3.

The proof follows the paper:

1. **Induce.** A substrategy pair of `K' ⊗ G'` is expanded along the *inner* answers of `K`:
   `valSubE_tensor_expand` says the value is an average, over inner edges and inner answers of
   `K`, of the value of `G'` against the corresponding *sliced* substrategy pair.  The expansion
   combines `ConcatData.collapseW_tensor` (collapsing along a product is coordinatewise) with
   `wsum_prod` (Fubini for a product question law).  Only `|A_K| · |B_K|` terms appear.
2. **Fortify.** Each sliced pair is bounded by `(v + ε)·mass + δ`.
3. **Descend.** The resulting weighted total mass is bounded by `val(K')`
   (`massSubE_slice_sum_le`): for each hidden edge of `G'` the marginal substrategy pair of `K'` is
   a substrategy pair, and substrategies do not help (`valSubE_le_value`).

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## Regrouping a product of pairs -/

section Reindex

variable {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]

/-- Regrouping `(α₁ × α₂) × (β₁ × β₂)` as `(α₁ × β₁) × (α₂ × β₂)` inside a double sum. -/
theorem sum_prod_reindex (f : α₁ → α₂ → β₁ → β₂ → ℝ) :
    (∑ u : α₁ × α₂, ∑ v : β₁ × β₂, f u.1 u.2 v.1 v.2) =
      ∑ p : α₁ × β₁, ∑ r : α₂ × β₂, f p.1 r.1 p.2 r.2 := by
  classical
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Reindex

/-! ## Fubini for `wsum` against a product question law -/

section WSumProd

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]

/-- **Fubini for the bilinear form against a product question law.**

If the question law factors and the weight factors, the bilinear form of the product is the
first factor's bilinear form applied to the *slices* of the two weightings. -/
theorem wsum_prod (qK : FDist (X₁ × Y₁)) (qG : FDist (X₂ × Y₂))
    (q : FDist ((X₁ × X₂) × (Y₁ × Y₂)))
    (hq : ∀ (x : X₁ × X₂) (y : Y₁ × Y₂),
      ((q.p (x, y) : NNReal) : ℝ) = (qK.p (x.1, y.1) : ℝ) * (qG.p (x.2, y.2) : ℝ))
    (V₁ : X₁ → Y₁ → A₁ → B₁ → ℝ) (V₂ : X₂ → Y₂ → A₂ → B₂ → ℝ)
    (Φ : (X₁ × X₂) → (A₁ × A₂) → ℝ) (Ψ : (Y₁ × Y₂) → (B₁ × B₂) → ℝ) :
    wsum q (fun x y a b => V₁ x.1 y.1 a.1 b.1 * V₂ x.2 y.2 a.2 b.2) Φ Ψ =
      ∑ z₁ : X₁ × Y₁, (qK.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁, V₁ z₁.1 z₁.2 a₁ b₁ *
        wsum qG V₂ (fun x₂ a₂ => Φ (z₁.1, x₂) (a₁, a₂))
          (fun y₂ b₂ => Ψ (z₁.2, y₂) (b₁, b₂)) := by
  classical
  set h : (X₁ × Y₁) → (A₁ × B₁) → (X₂ × Y₂) → (A₂ × B₂) → ℝ := fun z₁ p z₂ r =>
    ((qK.p z₁ : ℝ) * (qG.p z₂ : ℝ)) *
      ((V₁ z₁.1 z₁.2 p.1 p.2 * V₂ z₂.1 z₂.2 r.1 r.2) *
        Φ (z₁.1, z₂.1) (p.1, r.1) * Ψ (z₁.2, z₂.2) (p.2, r.2)) with hhdef
  have hh : ∀ (z₁ : X₁ × Y₁) (p : A₁ × B₁) (z₂ : X₂ × Y₂) (r : A₂ × B₂), h z₁ p z₂ r =
      ((qK.p z₁ : ℝ) * (qG.p z₂ : ℝ)) *
        ((V₁ z₁.1 z₁.2 p.1 p.2 * V₂ z₂.1 z₂.2 r.1 r.2) *
          Φ (z₁.1, z₂.1) (p.1, r.1) * Ψ (z₁.2, z₂.2) (p.2, r.2)) := fun _ _ _ _ => rfl
  have hL : wsum q (fun x y a b => V₁ x.1 y.1 a.1 b.1 * V₂ x.2 y.2 a.2 b.2) Φ Ψ =
      ∑ z₁ : X₁ × Y₁, ∑ z₂ : X₂ × Y₂, ∑ p : A₁ × B₁, ∑ r : A₂ × B₂, h z₁ p z₂ r := by
    unfold wsum
    rw [Fintype.sum_prod_type]
    rw [sum_prod_reindex (fun (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) =>
      ((q.p ((x₁, x₂), (y₁, y₂)) : NNReal) : ℝ) *
        ∑ a : A₁ × A₂, ∑ b : B₁ × B₂,
          (V₁ x₁ y₁ a.1 b.1 * V₂ x₂ y₂ a.2 b.2) * Φ (x₁, x₂) a * Ψ (y₁, y₂) b)]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    rw [hq]
    rw [sum_prod_reindex (fun (a₁ : A₁) (a₂ : A₂) (b₁ : B₁) (b₂ : B₂) =>
      (V₁ z₁.1 z₁.2 a₁ b₁ * V₂ z₂.1 z₂.2 a₂ b₂) * Φ (z₁.1, z₂.1) (a₁, a₂) *
        Ψ (z₁.2, z₂.2) (b₁, b₂))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  have hR : (∑ z₁ : X₁ × Y₁, (qK.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁, V₁ z₁.1 z₁.2 a₁ b₁ *
        wsum qG V₂ (fun x₂ a₂ => Φ (z₁.1, x₂) (a₁, a₂))
          (fun y₂ b₂ => Ψ (z₁.2, y₂) (b₁, b₂))) =
      ∑ z₁ : X₁ × Y₁, ∑ p : A₁ × B₁, ∑ z₂ : X₂ × Y₂, ∑ r : A₂ × B₂, h z₁ p z₂ r := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← mul_assoc]
    unfold wsum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Fintype.sum_prod_type]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [hh z₁ (a₁, b₁) z₂ (a₂, b₂)]
    ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end WSumProd

/-! ## Pure substrategies -/

section Pure

variable {Ω W Z A B : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- The substrategy of a deterministic strategy: all weight on the answer it gives. -/
def pureSub (p : W → A) : Substrategy W A where
  w := fun w a => if p w = a then (1 : ℝ) else 0
  nonneg := by
    intro w a
    split <;> norm_num
  mass_le_one := by
    intro w
    rw [Finset.sum_ite_eq (Finset.univ : Finset A) (p w) (fun _ => (1 : ℝ))]
    simp

/-- The value of a game against a pure substrategy pair is the strategy's win probability. -/
theorem valSubE_pureSub (E : EGame Ω W Z A B) (p : W → A) (r : Z → B) :
    valSubE E (pureSub p) (pureSub r) = E.winProb (p, r) := by
  classical
  unfold valSubE wvalE EGame.winProb
  rw [FDist.prob_eq_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hinner : (∑ a : A, ∑ b : B, eaccW E ω a b * (pureSub p).w (E.left ω) a *
      (pureSub r).w (E.right ω) b) = eaccW E ω (p (E.left ω)) (r (E.right ω)) := by
    have hb : ∀ a : A, (∑ b : B, eaccW E ω a b * (pureSub p).w (E.left ω) a *
        (pureSub r).w (E.right ω) b) =
          eaccW E ω a (r (E.right ω)) * (pureSub p).w (E.left ω) a := by
      intro a
      have hstep : ∀ b : B, (eaccW E ω a b * (pureSub p).w (E.left ω) a *
          (pureSub r).w (E.right ω) b) =
            (if r (E.right ω) = b then eaccW E ω a b * (pureSub p).w (E.left ω) a else 0) := by
        intro b
        show _ * _ * (if r (E.right ω) = b then (1 : ℝ) else 0) = _
        by_cases hbb : r (E.right ω) = b <;> simp [hbb]
      rw [Finset.sum_congr rfl fun b _ => hstep b,
        Finset.sum_ite_eq (Finset.univ : Finset B) (r (E.right ω))
          (fun b => eaccW E ω a b * (pureSub p).w (E.left ω) a)]
      simp
    rw [Finset.sum_congr rfl fun a _ => hb a]
    have hstep : ∀ a : A, (eaccW E ω a (r (E.right ω)) * (pureSub p).w (E.left ω) a) =
        (if p (E.left ω) = a then eaccW E ω a (r (E.right ω)) else 0) := by
      intro a
      show _ * (if p (E.left ω) = a then (1 : ℝ) else 0) = _
      by_cases haa : p (E.left ω) = a <;> simp [haa]
    rw [Finset.sum_congr rfl fun a _ => hstep a,
      Finset.sum_ite_eq (Finset.univ : Finset A) (p (E.left ω))
        (fun a => eaccW E ω a (r (E.right ω)))]
    simp
  rw [hinner]
  unfold eaccW
  by_cases hacc : E.accept ω (p (E.left ω)) (r (E.right ω))
  · rw [ite_eq_left hacc, ite_eq_left hacc]
    ring
  · rw [ite_eq_right hacc, ite_eq_right hacc]
    ring

end Pure

/-! ## Weak fortification of a hidden-edge game -/

section Fortified

variable {Ω W Z A B : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

/-- **Weak `(ε, δ)`-fortification against classical substrategies**, for a hidden-edge game: every
substrategy pair `(f, g)` satisfies `val(E, f, g) ≤ (v + ε) · mass(f, g) + δ`.

`v` stands for the value of the *inner* game; this is Definition 3.1 of [BVY] for `EGame`. -/
def IsWeaklyFortifiedE (E : EGame Ω W Z A B) (v ε δ : ℝ) : Prop :=
  ∀ (f : Substrategy W A) (g : Substrategy Z B),
    valSubE E f g ≤ (v + ε) * massSubE E f g + δ

end Fortified

/-! ## Slices and marginals of a substrategy of a product -/

section Slices

variable {X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁ : Type*}
variable {W₂ Z₂ C₂ D₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype S₁] [Fintype T₁] [Fintype W₁] [Fintype Z₁] [Fintype C₁] [Fintype D₁]
variable [Fintype W₂] [Fintype Z₂] [Fintype C₂] [Fintype D₂]

/-- Alice's **marginal** outer weighting: sum out the second coordinate's answer. -/
def margSub (F : Substrategy (W₁ × W₂) (C₁ × C₂)) (w : W₂) : Substrategy W₁ C₁ where
  w := fun w₁ a' => ∑ a : C₂, F.w (w₁, w) (a', a)
  nonneg := fun w₁ a' => Finset.sum_nonneg fun a _ => F.nonneg _ _
  mass_le_one := by
    intro w₁
    have h : (∑ a' : C₁, ∑ a : C₂, F.w (w₁, w) (a', a)) = ∑ p : C₁ × C₂, F.w (w₁, w) p := by
      rw [Fintype.sum_prod_type]
    rw [h]
    exact F.mass_le_one (w₁, w)

/-- Bob's marginal outer weighting. -/
def margSub' (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) (z : Z₂) : Substrategy Z₁ D₁ where
  w := fun z₁ b' => ∑ b : D₂, H.w (z₁, z) (b', b)
  nonneg := fun z₁ b' => Finset.sum_nonneg fun b _ => H.nonneg _ _
  mass_le_one := by
    intro z₁
    have h : (∑ b' : D₁, ∑ b : D₂, H.w (z₁, z) (b', b)) = ∑ p : D₁ × D₂, H.w (z₁, z) p := by
      rw [Fintype.sum_prod_type]
    rw [h]
    exact H.mass_le_one (z₁, z)

variable [DecidableEq A₁] [DecidableEq B₁]
variable (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)

omit [DecidableEq B₁] in
/-- Summing a slice over the second coordinate's answers gives the collapse of the marginal. -/
theorem sum_sliceW (F : Substrategy (W₁ × W₂) (C₁ × C₂)) (x₁ : X₁) (a₁ : A₁) (w : W₂) :
    (∑ a : C₂, c₁.sliceW (W₂ := W₂) F.w x₁ a₁ w a) =
      c₁.collapseW ((margSub F w).w) x₁ a₁ := by
  classical
  rw [show c₁.collapseW ((margSub F w).w) x₁ a₁ =
      c₁.collapseW (fun w₁ a' => ∑ a : C₂, F.w (w₁, w) (a', a)) x₁ a₁ from rfl,
    c₁.collapseW_sum (fun (a : C₂) (w₁ : W₁) (a' : C₁) => F.w (w₁, w) (a', a)) x₁ a₁]
  rfl

omit [DecidableEq A₁] in
theorem sum_sliceZ (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) (y₁ : Y₁) (b₁ : B₁) (z : Z₂) :
    (∑ b : D₂, c₁.sliceZ (Z₂ := Z₂) H.w y₁ b₁ z b) =
      c₁.collapseZ ((margSub' H z).w) y₁ b₁ := by
  classical
  rw [show c₁.collapseZ ((margSub' H z).w) y₁ b₁ =
      c₁.collapseZ (fun z₁ b' => ∑ b : D₂, H.w (z₁, z) (b', b)) y₁ b₁ from rfl,
    c₁.collapseZ_sum (fun (b : D₂) (z₁ : Z₁) (b' : D₁) => H.w (z₁, z) (b', b)) y₁ b₁]
  rfl

/-- **The slice of a substrategy is a substrategy** of the second factor. -/
def sliceSub (F : Substrategy (W₁ × W₂) (C₁ × C₂)) (x₁ : X₁) (a₁ : A₁) : Substrategy W₂ C₂ where
  w := c₁.sliceW F.w x₁ a₁
  nonneg := fun w a => c₁.collapseW_nonneg (fun _ _ => F.nonneg _ _) x₁ a₁
  mass_le_one := by
    intro w
    rw [sum_sliceW c₁ F x₁ a₁ w]
    have hle : c₁.collapseW ((margSub F w).w) x₁ a₁ ≤
        ∑ a : A₁, c₁.collapseW ((margSub F w).w) x₁ a := by
      refine Finset.single_le_sum (f := fun a : A₁ => c₁.collapseW ((margSub F w).w) x₁ a)
        (fun a _ => c₁.collapseW_nonneg (fun _ _ => (margSub F w).nonneg _ _) x₁ a)
        (Finset.mem_univ a₁)
    exact hle.trans ((c₁.collapseSub (margSub F w)).mass_le_one x₁)

/-- Bob's slice. -/
def sliceSub' (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) (y₁ : Y₁) (b₁ : B₁) : Substrategy Z₂ D₂ where
  w := c₁.sliceZ H.w y₁ b₁
  nonneg := fun z b => c₁.collapseZ_nonneg (fun _ _ => H.nonneg _ _) y₁ b₁
  mass_le_one := by
    intro z
    rw [sum_sliceZ c₁ H y₁ b₁ z]
    have hle : c₁.collapseZ ((margSub' H z).w) y₁ b₁ ≤
        ∑ b : B₁, c₁.collapseZ ((margSub' H z).w) y₁ b := by
      refine Finset.single_le_sum (f := fun b : B₁ => c₁.collapseZ ((margSub' H z).w) y₁ b)
        (fun b _ => c₁.collapseZ_nonneg (fun _ _ => (margSub' H z).nonneg _ _) y₁ b)
        (Finset.mem_univ b₁)
    exact hle.trans ((c₁.collapseSub' (margSub' H z)).mass_le_one y₁)

omit [DecidableEq B₁] in
@[simp] theorem sliceSub_mass (F : Substrategy (W₁ × W₂) (C₁ × C₂)) (x₁ : X₁) (a₁ : A₁) (w : W₂) :
    (sliceSub c₁ F x₁ a₁).mass w = c₁.collapseW ((margSub F w).w) x₁ a₁ :=
  sum_sliceW c₁ F x₁ a₁ w

omit [DecidableEq A₁] in
@[simp] theorem sliceSub'_mass (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) (y₁ : Y₁) (b₁ : B₁)
    (z : Z₂) :
    (sliceSub' c₁ H y₁ b₁).mass z = c₁.collapseZ ((margSub' H z).w) y₁ b₁ :=
  sum_sliceZ c₁ H y₁ b₁ z

end Slices

/-! ## Rotating a four-fold sum -/

section Rotate

variable {ι₁ ι₂ ι₃ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ]

/-- Pulling an innermost sum out through three others. -/
theorem sum_rotate4 (T : ι₁ → ι₂ → ι₃ → κ → ℝ) :
    (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, ∑ w : κ, T i j k w) =
      ∑ w : κ, ∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, T i j k w := by
  classical
  have h1 : (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, ∑ w : κ, T i j k w) =
      ∑ p : ι₁ × ι₂ × ι₃, ∑ w : κ, T p.1 p.2.1 p.2.2 w := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_prod_type]
  have h2 : (∑ w : κ, ∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, T i j k w) =
      ∑ w : κ, ∑ p : ι₁ × ι₂ × ι₃, T p.1 p.2.1 p.2.2 w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

end Rotate

/-! ## The one-step recursion -/

section OneStep

variable {X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁ : Type*}
variable {X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype S₁] [Fintype T₁] [Fintype W₁] [Fintype Z₁] [Fintype C₁] [Fintype D₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [Fintype S₂] [Fintype T₂] [Fintype W₂] [Fintype Z₂] [Fintype C₂] [Fintype D₂]
variable [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
variable [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
variable (c₁ : ConcatData X₁ Y₁ A₁ B₁ S₁ T₁ W₁ Z₁ C₁ D₁)
variable (c₂ : ConcatData X₂ Y₂ A₂ B₂ S₂ T₂ W₂ Z₂ C₂ D₂)
variable (K : Game X₁ Y₁ A₁ B₁) (G : Game X₂ Y₂ A₂ B₂)

omit [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂] in
/-- The acceptance weight of a tensor game factors. -/
theorem accW_tensor (x : X₁ × X₂) (y : Y₁ × Y₂) (a : A₁ × A₂) (b : B₁ × B₂) :
    accW (K.tensor G) x y a b = accW K x.1 y.1 a.1 b.1 * accW G x.2 y.2 a.2 b.2 := by
  unfold accW
  by_cases h1 : K.accept x.1 y.1 a.1 b.1 <;> by_cases h2 : G.accept x.2 y.2 a.2 b.2 <;>
    simp [Game.tensor, h1, h2]

/-- **Step 1 (induce).**  The substrategy value of a product of concatenated games is an average,
over the inner edges and inner answers of the *first* game, of the substrategy value of the second
against the sliced pair.  Only `|A₁| · |B₁|` answer terms appear. -/
theorem valSubE_tensor_expand (F : Substrategy (W₁ × W₂) (C₁ × C₂))
    (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) :
    valSubE ((c₁.tensor c₂).game (K.tensor G)) F H =
      ∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
        accW K z₁.1 z₁.2 a₁ b₁ *
          valSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁) := by
  classical
  rw [valSubE, ConcatData.wvalE_game]
  rw [show (accW (K.tensor G)) =
      (fun x y a b => accW K x.1 y.1 a.1 b.1 * accW G x.2 y.2 a.2 b.2) from
    funext fun x => funext fun y => funext fun a => funext fun b => accW_tensor K G x y a b]
  rw [wsum_prod K.q G.q (K.tensor G).q (fun x y => tensor_q_apply K G x y) (accW K) (accW G)]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  congr 1
  rw [valSubE, ConcatData.wvalE_game]
  congr 1
  · funext x₂ a₂
    exact ConcatData.collapseW_tensor c₁ c₂ F.w z₁.1 x₂ a₁ a₂
  · funext y₂ b₂
    exact ConcatData.collapseZ_tensor c₁ c₂ H.w z₁.2 y₂ b₁ b₂

variable [Nonempty C₁] [Nonempty D₁] [DecidableEq W₁] [DecidableEq Z₁]
variable [DecidableEq C₁] [DecidableEq D₁]

omit [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
    [DecidableEq A₂] [DecidableEq B₂] in
/-- **Step 3 (descend).**  The weighted total mass of the sliced pairs is at most the value of the
concatenated game `K'`: for each hidden edge of the second game, the *marginal* pair is a
substrategy pair of the first, and substrategies do not help. -/
theorem massSubE_slice_sum_le (F : Substrategy (W₁ × W₂) (C₁ × C₂))
    (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) :
    (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
      accW K z₁.1 z₁.2 a₁ b₁ *
        massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) ≤
      (c₁.game K).value := by
  classical
  set T : (X₁ × Y₁) → A₁ → B₁ → ((X₂ × Y₂) × (S₂ × T₂)) → ℝ := fun z₁ a₁ b₁ ω₂ =>
    (K.q.p z₁ : ℝ) * (accW K z₁.1 z₁.2 a₁ b₁ *
      (((c₂.game G).q.p ω₂ : ℝ) *
        (c₁.collapseW ((margSub F ((c₂.game G).left ω₂)).w) z₁.1 a₁ *
          c₁.collapseZ ((margSub' H ((c₂.game G).right ω₂)).w) z₁.2 b₁))) with hT
  have hLHS : (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
      accW K z₁.1 z₁.2 a₁ b₁ *
        massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) =
      ∑ z₁ : X₁ × Y₁, ∑ a₁ : A₁, ∑ b₁ : B₁, ∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), T z₁ a₁ b₁ ω₂ := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    unfold massSubE
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [hT]
    simp only [sliceSub_mass, sliceSub'_mass]
    ring
  have hRHS : (∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), ((c₂.game G).q.p ω₂ : ℝ) *
      valSubE (c₁.game K) (margSub F ((c₂.game G).left ω₂))
        (margSub' H ((c₂.game G).right ω₂))) =
      ∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), ∑ z₁ : X₁ × Y₁, ∑ a₁ : A₁, ∑ b₁ : B₁, T z₁ a₁ b₁ ω₂ := by
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [valSubE, ConcatData.wvalE_game]
    unfold wsum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [hT]
    ring
  rw [hLHS, sum_rotate4, ← hRHS]
  calc (∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), ((c₂.game G).q.p ω₂ : ℝ) *
        valSubE (c₁.game K) (margSub F ((c₂.game G).left ω₂))
          (margSub' H ((c₂.game G).right ω₂)))
      ≤ ∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), ((c₂.game G).q.p ω₂ : ℝ) * (c₁.game K).value := by
        refine Finset.sum_le_sum fun ω₂ _ => ?_
        exact mul_le_mul_of_nonneg_left (valSubE_le_value _ _ _) (NNReal.coe_nonneg _)
    _ = (c₁.game K).value := by
        rw [← Finset.sum_mul]
        rw [show (∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), ((c₂.game G).q.p ω₂ : ℝ)) =
            ((∑ ω₂ : (X₂ × Y₂) × (S₂ × T₂), (c₂.game G).q.p ω₂ : NNReal) : ℝ) from
          (NNReal.coe_sum _ _).symm]
        rw [((c₂.game G).q).mass_one]
        norm_num

omit [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq A₁] [DecidableEq B₁] in
/-- The number of inner-answer terms is `|A₁| · |B₁|`. -/
theorem sum_accW_le (K : Game X₁ Y₁ A₁ B₁) :
    (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁) ≤
      (Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ) := by
  classical
  have hterm : ∀ z₁ : X₁ × Y₁,
      (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁) ≤
        (Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ) := by
    intro z₁
    calc (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁)
        ≤ ∑ _a₁ : A₁, ∑ _b₁ : B₁, (1 : ℝ) :=
          Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun b₁ _ => accW_le_one K _ _ _ _
      _ = (Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ) := by
          simp [Finset.card_univ]
  calc (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁)
      ≤ ∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ((Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ)) := by
        exact Finset.sum_le_sum fun z₁ _ =>
          mul_le_mul_of_nonneg_left (hterm z₁) (NNReal.coe_nonneg _)
    _ = (Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ) := by
        rw [← Finset.sum_mul]
        rw [show (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ)) =
            ((∑ z₁ : X₁ × Y₁, K.q.p z₁ : NNReal) : ℝ) from (NNReal.coe_sum _ _).symm]
        rw [K.q.mass_one]
        norm_num

/-- **Proposition 4.1 of [BVY], substrategy form.**  If `c₂.game G` is weakly `(ε, δ)`-fortified
relative to `v`, then every substrategy pair of the product concatenated game has value at most
`(v + ε) · val(c₁.game K) + δ · |A₁| · |B₁|`. -/
theorem valSubE_tensor_le {v ε δ : ℝ} (hδ : 0 ≤ δ) (hv : 0 ≤ v + ε)
    (hfort : IsWeaklyFortifiedE (c₂.game G) v ε δ)
    (F : Substrategy (W₁ × W₂) (C₁ × C₂)) (H : Substrategy (Z₁ × Z₂) (D₁ × D₂)) :
    valSubE ((c₁.tensor c₂).game (K.tensor G)) F H ≤
      (v + ε) * (c₁.game K).value +
        δ * ((Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ)) := by
  classical
  rw [valSubE_tensor_expand c₁ c₂ K G F H]
  have hstep : ∀ (z₁ : X₁ × Y₁) (a₁ : A₁) (b₁ : B₁),
      accW K z₁.1 z₁.2 a₁ b₁ *
          valSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁) ≤
        (v + ε) * (accW K z₁.1 z₁.2 a₁ b₁ *
            massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) +
          δ * accW K z₁.1 z₁.2 a₁ b₁ := by
    intro z₁ a₁ b₁
    have h := hfort (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)
    have hnn := accW_nonneg K z₁.1 z₁.2 a₁ b₁
    nlinarith [h, hnn]
  have hbound :
      (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
        accW K z₁.1 z₁.2 a₁ b₁ *
          valSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) ≤
      (v + ε) * (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
          accW K z₁.1 z₁.2 a₁ b₁ *
            massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) +
        δ * (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
          accW K z₁.1 z₁.2 a₁ b₁) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z₁ _ => ?_
    have hq : (0 : ℝ) ≤ (K.q.p z₁ : ℝ) := NNReal.coe_nonneg _
    have hinner :
        (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁ *
            valSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) ≤
          (v + ε) * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁ *
              massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) +
            δ * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b₁ _ => hstep z₁ a₁ b₁
    calc (K.q.p z₁ : ℝ) * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁ *
            valSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁))
        ≤ (K.q.p z₁ : ℝ) * ((v + ε) * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁ *
              massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) +
              δ * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁)) :=
          mul_le_mul_of_nonneg_left hinner hq
      _ = (v + ε) * ((K.q.p z₁ : ℝ) * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁ *
              massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁))) +
            δ * ((K.q.p z₁ : ℝ) * (∑ a₁ : A₁, ∑ b₁ : B₁, accW K z₁.1 z₁.2 a₁ b₁)) := by ring
  have hmass := massSubE_slice_sum_le c₁ c₂ K G F H
  have hcount := sum_accW_le (A₁ := A₁) (B₁ := B₁) K
  have h1 : (v + ε) * (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
        accW K z₁.1 z₁.2 a₁ b₁ *
          massSubE (c₂.game G) (sliceSub c₁ F z₁.1 a₁) (sliceSub' c₁ H z₁.2 b₁)) ≤
      (v + ε) * (c₁.game K).value := mul_le_mul_of_nonneg_left hmass hv
  have h2 : δ * (∑ z₁ : X₁ × Y₁, (K.q.p z₁ : ℝ) * ∑ a₁ : A₁, ∑ b₁ : B₁,
        accW K z₁.1 z₁.2 a₁ b₁) ≤
      δ * ((Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ)) := mul_le_mul_of_nonneg_left hcount hδ
  linarith [hbound, h1, h2]

variable [Nonempty C₂] [Nonempty D₂]

/-- **Proposition 4.1 of [BVY]** (classical, two factors).

`val(K' ⊗ G') ≤ (v + ε) · val(K') + δ · |A_K| · |B_K|`

for `G'` weakly `(ε, δ)`-fortified relative to `v` (the paper's `v = val(G)`), and `K'` any
concatenated game with inner game `K`.  The additive error is in the alphabet of the **inner**
game `K`. -/
theorem value_tensor_le {v ε δ : ℝ} (hδ : 0 ≤ δ) (hv : 0 ≤ v + ε)
    (hfort : IsWeaklyFortifiedE (c₂.game G) v ε δ) :
    ((c₁.tensor c₂).game (K.tensor G)).value ≤
      (v + ε) * (c₁.game K).value +
        δ * ((Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ)) := by
  classical
  refine EGame.value_le_of_forall_strategy _ fun τ => ?_
  rw [← valSubE_pureSub _ τ.1 τ.2]
  exact valSubE_tensor_le c₁ c₂ K G hδ hv hfort (pureSub τ.1) (pureSub τ.2)

end OneStep

end

end Games.BVY
