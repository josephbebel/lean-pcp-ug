import Slice.Agreement.MixedVerifier
import Games.Unique.ConstraintList
open Finset

/-!
# Mixed Unique Games instance with self-consistency edges

This file builds the mixed instance and relates it to the mixed verifier of
`Slice.Agreement.MixedVerifier`:

* a single weighted Unique Games instance `mixUG` is obtained by adding, for each original
  edge, identity-permutation edges enforcing self-consistency at both endpoints;
* the value of `mixUG` under the labeling induced by an oracle `A` equals the mixed acceptance
  `accMixAvg` (`mixUG_val_eq_accMixAvg`);
* completeness: a labeling `ℓ` of the outer instance gives the oracle `oracleOfLabeling ℓ`,
  whose induced labeling has value `pEdge * val ℓ + pU + pV` (`mixUG_val_oracleOfLabeling`).

Instances are weighted Unique Games in the sense of `Games.Unique.UG` from
`Games.Unique.ConstraintList`.
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open scoped BigOperators
open BigOperators

noncomputable section

/-- Cancellation `a * b / a = b` in `NNReal` for `a ≠ 0`. `NNReal` has no `MulDivCancelClass`
instance, so `mul_div_cancel_left₀` does not apply directly; the proof goes through the coercion
to `ℝ`. -/

lemma _root_.Slice.UniqueTester.nnreal_mul_div_cancel_left₀ (b : NNReal) {a : NNReal} (ha : a ≠ 0) : a * b / a = b := by
  ext
  have ha' : (a : ℝ) ≠ 0 := (NNReal.coe_ne_zero).2 ha
  simpa using (mul_div_cancel_left₀ (M₀ := ℝ) (b := (b : ℝ)) (a := (a : ℝ)) ha')

section

variable {n r : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]
variable {E : Type*} [Fintype E]

/-! ## Query vertices and the mixed edge index type -/

/-- Query vertices of the mixed instance: a triple `(v, i, S)` of an outer vertex, a coordinate
and an `r`-subset; the oracle answers `A v S i`. -/
abbrev _root_.Slice.UniqueTester.QVertex (n r : ℕ) (V : Type*) : Type _ :=
  V × Fin n × Slice n r

/-- `Ω_i`: the `r`-subsets of `Fin n` containing the coordinate `i`. -/
abbrev _root_.Slice.UniqueTester.Omega (n r : ℕ) (i : Fin n) : Finset (Slice n r) :=
  slicesContaining n r i

/-- `Ω_i × Ω_i`: pairs of `r`-subsets both containing `i`. -/
abbrev _root_.Slice.UniqueTester.OmegaProd (n r : ℕ) (i : Fin n) : Finset (Slice n r × Slice n r) :=
  (Omega n r i).product (Omega n r i)

/-- Index of one family of mixed edges: an outer edge `e`, a coordinate `i` and a pair
`(S, T) ∈ Ω_i × Ω_i`. -/
abbrev _root_.Slice.UniqueTester.BaseIdx (n r : ℕ) (E : Type*) : Type _ :=
  Σ _e : E, Σ i : Fin n, OmegaProd n r i

/-- Edges of the mixed instance: three copies of `BaseIdx`, for the edge test, the
self-consistency test at the first endpoint and that at the second endpoint. -/
abbrev _root_.Slice.UniqueTester.MixEdge (n r : ℕ) (E : Type*) : Type _ :=
  (BaseIdx n r E ⊕ BaseIdx n r E) ⊕ BaseIdx n r E

/-! ## Outer instance as a `Games.Unique.UG` -/

/-- The outer instance as a `Games.Unique.UG`: the constraint list `constr` with weights `w`. -/
def _root_.Slice.UniqueTester.outerUG
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    Games.Unique.UG V Label E where
  src := fun e => (constr e).u
  tgt := fun e => (constr e).v
  π := fun e => (constr e).π
  w := w

/-! ## Mixed instance -/

/-- The mixed Unique Games instance on query vertices. For an outer edge `e = (u → v, π)`, a
coordinate `i` and `(S, T) ∈ Ω_i × Ω_i` it has
* an edge `(u, i, S) → (v, i, T)` with permutation `π` and weight proportional to `pEdge`,
* an edge `(u, i, S) → (u, i, T)` with the identity and weight proportional to `pU`,
* an edge `(v, i, S) → (v, i, T)` with the identity and weight proportional to `pV`,
each weight being `w e * p / n / |Ω_i × Ω_i|`. -/
def _root_.Slice.UniqueTester.mixUG
    (pEdge pU pV : NNReal)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    Games.Unique.UG (QVertex n r V) Label (MixEdge n r E) where
  src := fun x =>
    match x with
    | Sum.inl (Sum.inl idx) =>
        ((constr idx.1).u, idx.2.1, idx.2.2.1.1)
    | Sum.inl (Sum.inr idx) =>
        ((constr idx.1).u, idx.2.1, idx.2.2.1.1)
    | Sum.inr idx =>
        ((constr idx.1).v, idx.2.1, idx.2.2.1.1)
  tgt := fun x =>
    match x with
    | Sum.inl (Sum.inl idx) =>
        ((constr idx.1).v, idx.2.1, idx.2.2.1.2)
    | Sum.inl (Sum.inr idx) =>
        ((constr idx.1).u, idx.2.1, idx.2.2.1.2)
    | Sum.inr idx =>
        ((constr idx.1).v, idx.2.1, idx.2.2.1.2)
  π := fun x =>
    match x with
    | Sum.inl (Sum.inl idx) => (constr idx.1).π
    | Sum.inl (Sum.inr _idx) => id
    | Sum.inr _idx => id
  w := fun x =>
    match x with
    | Sum.inl (Sum.inl idx) =>
        w idx.1 * pEdge
          / (Fintype.card (Fin n) : NNReal)
          / (Fintype.card (OmegaProd n r idx.2.1) : NNReal)
    | Sum.inl (Sum.inr idx) =>
        w idx.1 * pU
          / (Fintype.card (Fin n) : NNReal)
          / (Fintype.card (OmegaProd n r idx.2.1) : NNReal)
    | Sum.inr idx =>
        w idx.1 * pV
          / (Fintype.card (Fin n) : NNReal)
          / (Fintype.card (OmegaProd n r idx.2.1) : NNReal)

/-! ## The labeling induced by an oracle -/

/-- The labeling of query vertices induced by an oracle: `(v, i, S) ↦ A v S i`. -/
abbrev _root_.Slice.UniqueTester.labelingOfOracle (A : Oracle n r V Label) : QVertex n r V → Label
  | (v, i, S) => A v S i

/-! ## Total weight of the mixed instance -/

lemma _root_.Slice.UniqueTester.fintype_sum_const_mul (α : Type*) [Fintype α] (c : NNReal) :
    (∑ _ : α, c) = (Fintype.card α : NNReal) * c := by
  classical
  simp [Finset.sum_const, nsmul_eq_mul]

lemma _root_.Slice.UniqueTester.cardFin_ne_zero_of_hr (hr : 0 < r) (hrn : r ≤ n) :
    (Fintype.card (Fin n) : NNReal) ≠ 0 := by
  have hn : 0 < n := lt_of_lt_of_le hr hrn
  have : (n : NNReal) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [Fintype.card_fin] using this

lemma _root_.Slice.UniqueTester.cardOmegaProd_ne_zero_of_hr_hrn (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    (Fintype.card (OmegaProd n r i) : NNReal) ≠ 0 := by
  classical
  have hs : (Omega n r i).Nonempty := by
    have hs' : (Omega n r i).card ≠ 0 :=
      slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
    exact (Finset.card_ne_zero).1 hs'
  have hsp : (OmegaProd n r i).Nonempty := by
    rcases hs with ⟨S, hS⟩
    refine ⟨(S, S), ?_⟩
    have : (S, S) ∈ (Omega n r i).product (Omega n r i) := by
      exact Finset.mem_product.2 ⟨hS, hS⟩
    simpa [OmegaProd] using this
  have : Nonempty (OmegaProd n r i) := by
    rcases hsp with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  have : 0 < Fintype.card (OmegaProd n r i) := Fintype.card_pos
  exact_mod_cast (ne_of_gt this)

lemma _root_.Slice.UniqueTester.omegaProd_card_ne_zero_of_hr_hrn (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    (OmegaProd n r i).card ≠ 0 := by
  classical
  have hs : (Omega n r i).card ≠ 0 :=
    slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  simpa [OmegaProd, Finset.card_product] using Nat.mul_ne_zero hs hs

omit [Fintype V] [DecidableEq V] [Fintype Label] [DecidableEq Label] [Nonempty Label] in
set_option maxHeartbeats 800000 in
/-- If `pEdge + pU + pV = 1`, the total weight of `mixUG` equals the total weight of the outer
instance. -/
lemma _root_.Slice.UniqueTester.mixUG_tot_eq_totalWeight
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpSum : pEdge + pU + pV = 1)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    (mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).tot
      =
    Slice.UniqueTester.totalWeight (E := E) w := by
  classical
  have hFin0 : (Fintype.card (Fin n) : NNReal) ≠ 0 :=
    cardFin_ne_zero_of_hr (n := n) (r := r) hr hrn
  -- Unfold `tot` as a sum of weights and split the 3-way sum type.
  unfold Games.Unique.UG.tot mixUG Slice.UniqueTester.totalWeight
  let f : MixEdge n r E → NNReal :=
    fun x =>
      match x with
      | Sum.inl (Sum.inl idx) =>
          w idx.1 * pEdge / (Fintype.card (Fin n) : NNReal) /
            (Fintype.card (OmegaProd n r idx.2.1) : NNReal)
      | Sum.inl (Sum.inr idx) =>
          w idx.1 * pU / (Fintype.card (Fin n) : NNReal) /
            (Fintype.card (OmegaProd n r idx.2.1) : NNReal)
      | Sum.inr idx =>
          w idx.1 * pV / (Fintype.card (Fin n) : NNReal) /
            (Fintype.card (OmegaProd n r idx.2.1) : NNReal)
  change (∑ x : MixEdge n r E, f x) = ∑ e : E, w e
  have hsplitOuter :
      (∑ x : MixEdge n r E, f x)
        =
      (∑ x : BaseIdx n r E ⊕ BaseIdx n r E, f (Sum.inl x))
        +
      (∑ x : BaseIdx n r E, f (Sum.inr x)) := by
    simp [MixEdge]
  have hsplitInner :
      (∑ x : BaseIdx n r E ⊕ BaseIdx n r E, f (Sum.inl x))
        =
      (∑ x : BaseIdx n r E, f (Sum.inl (Sum.inl x)))
        +
      (∑ x : BaseIdx n r E, f (Sum.inl (Sum.inr x))) := by
    simp
  -- Reduce a single branch sum to `∑ e, w e * p`.
  have hbranch :
      ∀ p : NNReal,
        (∑ idx : BaseIdx n r E,
            w idx.1 * p / (Fintype.card (Fin n) : NNReal) /
              (Fintype.card (OmegaProd n r idx.2.1) : NNReal))
          =
        ∑ e : E, w e * p := by
    intro p
    -- Expand `BaseIdx = Σ e, Σ i, ΩProd i` using `Fintype.sum_sigma`.
    -- We then evaluate the inner sums using that the summand is constant in `_st` and `i`.
    change
      (∑ idx : (Σ e : E, Σ i : Fin n, OmegaProd n r i),
          w idx.1 * p / (Fintype.card (Fin n) : NNReal) /
            (Fintype.card (OmegaProd n r idx.2.1) : NNReal))
        =
      ∑ e : E, w e * p
    rw [Fintype.sum_sigma]
    refine Fintype.sum_congr _ _ ?_
    intro e
    rw [Fintype.sum_sigma]
    -- simplify the `st`-sum for each `i`
    have hΩsum :
        ∀ i : Fin n,
          (∑ _st : OmegaProd n r i,
              w e * p / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (OmegaProd n r i) : NNReal))
            =
          w e * p / (Fintype.card (Fin n) : NNReal) := by
      intro i
      have hΩ0 : (Fintype.card (OmegaProd n r i) : NNReal) ≠ 0 :=
        cardOmegaProd_ne_zero_of_hr_hrn (n := n) (r := r) hr hrn i
      let m : NNReal := (Fintype.card (OmegaProd n r i) : NNReal)
      let b : NNReal := w e * p / (Fintype.card (Fin n) : NNReal)
      have hm0 : m ≠ 0 := by
        dsimp [m]
        exact hΩ0
      have hconst :
          (∑ _st : OmegaProd n r i, b / m) = m * (b / m) := by
        dsimp [m]
        exact
          fintype_sum_const_mul (α := OmegaProd n r i)
            (b / (Fintype.card (OmegaProd n r i) : NNReal))
      calc
        (∑ _st : OmegaProd n r i, b / m)
            = m * (b / m) := hconst
        _ = m * b / m := by
              simp [div_eq_mul_inv, mul_assoc]
        _ = b := by
              simpa using (nnreal_mul_div_cancel_left₀ b hm0)
    -- now sum over `i : Fin n` (constant after `hΩsum`)
    have hn0 : (Fintype.card (Fin n) : NNReal) ≠ 0 := hFin0
    calc
      (∑ i : Fin n,
          ∑ _st : OmegaProd n r i,
            w e * p / (Fintype.card (Fin n) : NNReal) /
              (Fintype.card (OmegaProd n r i) : NNReal))
          =
        ∑ i : Fin n, w e * p / (Fintype.card (Fin n) : NNReal) := by
          refine Fintype.sum_congr _ _ ?_
          intro i
          exact hΩsum i
      _ = w e * p := by
          let m : NNReal := (Fintype.card (Fin n) : NNReal)
          let b : NNReal := w e * p
          have hm0 : m ≠ 0 := by
            dsimp [m]
            exact hn0
          have hconst :
              (∑ _i : Fin n, b / m) = m * (b / m) := by
            dsimp [m]
            exact fintype_sum_const_mul (α := Fin n) (b / (Fintype.card (Fin n) : NNReal))
          dsimp [m, b] at hconst
          calc
            (∑ _i : Fin n, w e * p / (Fintype.card (Fin n) : NNReal))
                =
              (Fintype.card (Fin n) : NNReal) *
                (w e * p / (Fintype.card (Fin n) : NNReal)) := by
                  exact hconst
            _ = (Fintype.card (Fin n) : NNReal) * (w e * p) / (Fintype.card (Fin n) : NNReal) := by
                  simp [div_eq_mul_inv, mul_assoc]
            _ = w e * p := by
                  exact nnreal_mul_div_cancel_left₀ (w e * p) hn0
  have hsum :
      (∑ x : MixEdge n r E, f x) =
        (∑ e : E, w e * pEdge) + (∑ e : E, w e * pU) + (∑ e : E, w e * pV) := by
    have hEdge :
        (∑ x : BaseIdx n r E, f (Sum.inl (Sum.inl x))) = ∑ e : E, w e * pEdge := by
      change
        (∑ x : BaseIdx n r E,
            w x.1 * pEdge / (Fintype.card (Fin n) : NNReal) /
              (Fintype.card (OmegaProd n r x.2.1) : NNReal))
          =
        ∑ e : E, w e * pEdge
      exact hbranch pEdge
    have hConsU :
        (∑ x : BaseIdx n r E, f (Sum.inl (Sum.inr x))) = ∑ e : E, w e * pU := by
      change
        (∑ x : BaseIdx n r E,
            w x.1 * pU / (Fintype.card (Fin n) : NNReal) /
              (Fintype.card (OmegaProd n r x.2.1) : NNReal))
          =
        ∑ e : E, w e * pU
      exact hbranch pU
    have hConsV :
        (∑ x : BaseIdx n r E, f (Sum.inr x)) = ∑ e : E, w e * pV := by
      change
        (∑ x : BaseIdx n r E,
            w x.1 * pV / (Fintype.card (Fin n) : NNReal) /
              (Fintype.card (OmegaProd n r x.2.1) : NNReal))
          =
        ∑ e : E, w e * pV
      exact hbranch pV
    calc
      (∑ x : MixEdge n r E, f x)
          = (∑ x : BaseIdx n r E ⊕ BaseIdx n r E, f (Sum.inl x))
              + (∑ x : BaseIdx n r E, f (Sum.inr x)) := by
                exact hsplitOuter
      _ = ((∑ x : BaseIdx n r E, f (Sum.inl (Sum.inl x)))
              + (∑ x : BaseIdx n r E, f (Sum.inl (Sum.inr x))))
              + (∑ x : BaseIdx n r E, f (Sum.inr x)) := by
                rw [hsplitInner]
      _ = (∑ e : E, w e * pEdge) + (∑ e : E, w e * pU) + (∑ e : E, w e * pV) := by
                rw [hEdge, hConsU, hConsV]
  have hsum' :
      (∑ e : E, w e * pEdge) + (∑ e : E, w e * pU) + (∑ e : E, w e * pV)
        =
      ∑ e : E, w e := by
    -- Convert each branch `∑ e, w e * p` into `(∑ e, w e) * p`, then factor.
    have hsum_mul (p : NNReal) : (∑ e : E, w e) * p = ∑ e : E, w e * p := by
      classical
      simpa using (Finset.sum_mul (s := (Finset.univ : Finset E)) (f := fun e : E => w e) p)
    have hsum_mul' (p : NNReal) : (∑ e : E, w e * p) = (∑ e : E, w e) * p := by
      exact (hsum_mul p).symm
    calc
      (∑ e : E, w e * pEdge) + (∑ e : E, w e * pU) + (∑ e : E, w e * pV)
          =
        ((∑ e : E, w e) * pEdge) + ((∑ e : E, w e) * pU) + ((∑ e : E, w e) * pV) := by
          rw [hsum_mul' pEdge, hsum_mul' pU, hsum_mul' pV]
      _ = (∑ e : E, w e) * (pEdge + pU + pV) := by
          calc
            (∑ e : E, w e) * pEdge + (∑ e : E, w e) * pU + (∑ e : E, w e) * pV
                =
              ((∑ e : E, w e) * pEdge + (∑ e : E, w e) * pU) + (∑ e : E, w e) * pV := by rfl
            _ = (∑ e : E, w e) * (pEdge + pU) + (∑ e : E, w e) * pV := by
                  rw [← mul_add (∑ e : E, w e) pEdge pU]
            _ = (∑ e : E, w e) * ((pEdge + pU) + pV) := by
                  rw [← mul_add (∑ e : E, w e) (pEdge + pU) pV]
            _ = (∑ e : E, w e) * (pEdge + pU + pV) := by rfl
      _ = (∑ e : E, w e) := by
          simp [hpSum]
  exact hsum.trans hsum'

/-! ## The value of `mixUG` equals `accMixAvg` -/

set_option maxHeartbeats 8000000 in
omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- For positive total weight, the value of `mixUG` under the labeling induced by an oracle `A`
equals the mixed acceptance `accMixAvg` of `A`. -/
theorem _root_.Slice.UniqueTester.mixUG_val_eq_accMixAvg
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpSum : pEdge + pU + pV = 1)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : Real) < (_root_.Slice.UniqueTester.totalWeight (E := E) w : Real)) :
    (mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
        (labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
      =
    accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (pEdge : Real) (pU : Real) (pV : Real) A constr w := by
  classical
  let G : Games.Unique.UG (QVertex n r V) Label (MixEdge n r E) :=
    mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w
  let ℓ : QVertex n r V → Label :=
    labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A
  have htot : G.tot = _root_.Slice.UniqueTester.totalWeight (E := E) w := by
    simpa [G] using
      (mixUG_tot_eq_totalWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (pEdge := pEdge) (pU := pU) (pV := pV) hr hrn hpSum constr w)
  have htotpos : (0 : Real) < (G.tot : Real) := by
    simpa [htot] using hposW

  have hval : G.val ℓ = ((G.satWeight ℓ : Real) / (G.tot : Real)) := by
    simpa [G] using (Games.Unique.UG.val_eq_div_of_tot_pos (G := G) (ℓ := ℓ) htotpos)
  rw [hval]
  simp [accMixAvg, acceptAvg, consUAvg, consVAvg, hposW]
  have htotR : (G.tot : Real) = (_root_.Slice.UniqueTester.totalWeight (E := E) w : Real) := by
    simp [htot]
  -- It remains to compute `satWeight` as the mixed weighted sum of the three acceptance components.
  have hSat :
      (G.satWeight ℓ : Real)
        =
      (pEdge : Real) * acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        +
      (pU : Real) * consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        +
      (pV : Real) * consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
    -- Expand `satWeight` and split into the three edge kinds.
    have hsat0 :
        (G.satWeight ℓ : Real)
          =
        ∑ x : MixEdge n r E, ((if G.sat ℓ x then G.w x else 0 : NNReal) : Real) := by
      simp [Games.Unique.UG.satWeight, G]
    have hsat :
        (G.satWeight ℓ : Real)
          =
        ∑ x : MixEdge n r E, (if G.sat ℓ x then (G.w x : Real) else 0) := by
      refine hsat0.trans ?_
      refine Fintype.sum_congr _ _ ?_
      intro x
      by_cases hx : G.sat ℓ x <;> simp [hx]
    rw [hsat]
    have hsplitOuter :
        (∑ x : MixEdge n r E, (if G.sat ℓ x then (G.w x : Real) else 0))
          =
        (∑ x : BaseIdx n r E ⊕ BaseIdx n r E, (if G.sat ℓ (Sum.inl x) then (G.w (Sum.inl x) : Real) else 0))
          +
        (∑ x : BaseIdx n r E, (if G.sat ℓ (Sum.inr x) then (G.w (Sum.inr x) : Real) else 0)) := by
      simp [MixEdge]
    have hsplitInner :
        (∑ x : BaseIdx n r E ⊕ BaseIdx n r E, (if G.sat ℓ (Sum.inl x) then (G.w (Sum.inl x) : Real) else 0))
          =
        (∑ x : BaseIdx n r E, (if G.sat ℓ (Sum.inl (Sum.inl x)) then (G.w (Sum.inl (Sum.inl x)) : Real) else 0))
          +
        (∑ x : BaseIdx n r E, (if G.sat ℓ (Sum.inl (Sum.inr x)) then (G.w (Sum.inl (Sum.inr x)) : Real) else 0)) := by
      simp
    have hEdge :
        (∑ x : BaseIdx n r E,
            (if G.sat ℓ (Sum.inl (Sum.inl x)) then (G.w (Sum.inl (Sum.inl x)) : Real) else 0))
          =
        (pEdge : Real) * acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
      -- Expand `BaseIdx = Σ e, Σ i, ΩProd i`.
      -- For each fixed `(e,i)`, the `ΩProd`-sum is the constant weight times the indicator average,
      -- which is exactly `coordConstraintAccept`.
      unfold acceptWeight
      rw [Fintype.sum_sigma]
      have hR :
          (pEdge : Real) *
              (∑ e : E, (w e : Real) *
                edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e))
            =
            ∑ e : E, (pEdge : Real) *
              ((w e : Real) *
                edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)) := by
        classical
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset E))
            (f := fun e : E =>
              (w e : Real) *
                edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e))
            (pEdge : Real))
      rw [hR]
      refine Fintype.sum_congr _ _ ?_
      intro e
      rw [Fintype.sum_sigma]
      have hperI :
          ∀ i : Fin n,
            (∑ st : OmegaProd n r i,
                if
                    A (constr e).v st.1.2 i
                      = (constr e).π (A (constr e).u st.1.1 i)
                  then
                    ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
              =
            (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real)
              * coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i := by
        intro i
        classical
        let sp : Finset (Slice n r × Slice n r) := OmegaProd n r i
        have hsp : sp.card ≠ 0 :=
          omegaProd_card_ne_zero_of_hr_hrn (n := n) (r := r) hr hrn i
        have hcard : (Fintype.card (OmegaProd n r i) : Real) = (sp.card : Real) := by
          change (Fintype.card (↥sp) : Real) = (sp.card : Real)
          exact_mod_cast (Fintype.card_coe sp)
        have hst :
            (∑ st : OmegaProd n r i,
                if
                    A (constr e).v st.1.2 i
                      = (constr e).π (A (constr e).u st.1.1 i)
                  then
                    ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
              =
            ∑ p ∈ sp,
              if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then
                ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              else 0 := by
          simpa [sp] using
            (Finset.sum_coe_sort (s := sp)
              (f := fun p : Slice n r × Slice n r =>
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then
                  ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0))
        -- Factor out the constant weight and rewrite the remaining average as `coordConstraintAccept`.
        have hcoord :
            coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i
              =
            (sp.sum (fun p : Slice n r × Slice n r =>
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0))
              /
            (sp.card : Real) := by
          simpa [coordConstraintAccept, sp] using
            (avgOn_eq_sum_div (s := sp)
              (f := fun p : Slice n r × Slice n r =>
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0) hsp)
        rw [hst]
        have hmul :
            (∑ p ∈ sp,
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then
                  ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0)
              =
            ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              *
            ∑ p ∈ sp,
              (if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0) := by
          have hpoint :
              ∀ p ∈ sp,
                (if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then
                    ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
                  =
                ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  *
                (if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0) := by
            intro p _hp
            by_cases h :
                A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) <;> simp [h]
          calc
            (∑ p ∈ sp,
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then
                  ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0)
                =
              ∑ p ∈ sp,
                ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  *
                (if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  exact hpoint p hp
            _ =
              ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                *
              ∑ p ∈ sp,
                (if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0) := by
                  simpa using (Finset.mul_sum sp
                    (fun p : Slice n r × Slice n r =>
                      if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0)
                    ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)).symm
        rw [hmul]
        rw [hcoord]
        have hcoeff :
            ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
              =
            (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real) / (sp.card : Real) := by
          calc
            ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
                =
              (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real) / (Fintype.card (sp) : Real) := by
                simp [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
            _ =
              (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real) / (sp.card : Real) := by
                have : (Fintype.card (sp) : Real) = (sp.card : Real) := by
                  exact_mod_cast (Fintype.card_coe sp)
                simp
        have hgoal :
            ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              *
              (∑ p ∈ sp,
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0)
              =
            (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real)
              *
              ((∑ p ∈ sp,
                  if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0)
                / (sp.card : Real)) := by
          change
            ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
              *
              (∑ p ∈ sp,
                if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0)
              =
            (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real)
              *
              ((∑ p ∈ sp,
                  if A (constr e).v p.2 i = (constr e).π (A (constr e).u p.1 i) then (1 : Real) else 0)
                / (sp.card : Real))
          rw [hcoeff]
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
        simpa using hgoal
      -- Now sum over `i` and match `edgeConstraintAccept`, then sum over `e` and match `acceptWeight`.
      have hsumI :
          (∑ i : Fin n,
              (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real)
                * coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i)
            =
          (w e : Real) * (pEdge : Real)
            * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) := by
        classical
        unfold edgeConstraintAccept Probability.avg
        have hfactor :
            (∑ i : Fin n,
                ((w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real))
                  * coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i)
              =
            ((w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real))
              *
            ∑ i : Fin n,
              coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n =>
                coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i)
              (((w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real)))).symm
        have hdiv :
            ((w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real))
                *
              ∑ i : Fin n,
                coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i
              =
            (w e : Real) * (pEdge : Real)
              *
              ((∑ i : Fin n,
                  coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i)
                / (Fintype.card (Fin n) : Real)) := by
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
        exact hfactor.trans hdiv
      calc
        (∑ i : Fin n,
            ∑ st : OmegaProd n r i,
              if G.sat ℓ (Sum.inl (Sum.inl ⟨e, ⟨i, st⟩⟩)) then
                (G.w (Sum.inl (Sum.inl ⟨e, ⟨i, st⟩⟩)) : Real)
              else 0)
            =
          (∑ i : Fin n,
            ∑ st : OmegaProd n r i,
              if A (constr e).v st.1.2 i = (constr e).π (A (constr e).u st.1.1 i) then
                ((w e * pEdge / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              else 0) := by
            simp [Games.Unique.UG.sat, G, mixUG, ℓ]
        _ =
          ∑ i : Fin n,
            (w e : Real) * (pEdge : Real) / (Fintype.card (Fin n) : Real)
              * coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) i := by
            refine Fintype.sum_congr _ _ ?_
            intro i
            exact hperI i
        _ =
          (w e : Real) * (pEdge : Real)
            * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e) := by
            exact hsumI
        _ =
          (pEdge : Real) *
            ((w e : Real) *
              edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)) := by
            ring_nf
    have hConsU :
        (∑ x : BaseIdx n r E,
            (if G.sat ℓ (Sum.inl (Sum.inr x)) then (G.w (Sum.inl (Sum.inr x)) : Real) else 0))
          =
        (pU : Real) * consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
      -- The same computation for the self-consistency edges at endpoint `u`.
      unfold consUWeight
      rw [Fintype.sum_sigma]
      have hR :
          (pU : Real) *
              (∑ e : E, (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
            =
            ∑ e : E, (pU : Real) *
              ((w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)) := by
        classical
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset E))
            (f := fun e : E =>
              (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
            (pU : Real))
      rw [hR]
      refine Fintype.sum_congr _ _ ?_
      intro e
      rw [Fintype.sum_sigma]
      have hperI :
          ∀ i : Fin n,
            (∑ st : OmegaProd n r i,
                if A (constr e).u st.1.2 i = A (constr e).u st.1.1 i then
                      ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                          (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
              =
            (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)
              * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i := by
        intro i
        classical
        let sp : Finset (Slice n r × Slice n r) := OmegaProd n r i
        have hsp : sp.card ≠ 0 :=
          omegaProd_card_ne_zero_of_hr_hrn (n := n) (r := r) hr hrn i
        have hcard : (Fintype.card (OmegaProd n r i) : Real) = (sp.card : Real) := by
          change (Fintype.card (↥sp) : Real) = (sp.card : Real)
          exact_mod_cast (Fintype.card_coe sp)
        have hst :
            (∑ st : OmegaProd n r i,
                if A (constr e).u st.1.2 i = A (constr e).u st.1.1 i then
                      ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
              =
            ∑ p ∈ sp,
              if A (constr e).u p.2 i = A (constr e).u p.1 i then
                    ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              else 0 := by
          simpa [sp] using
            (Finset.sum_coe_sort (s := sp)
              (f := fun p : Slice n r × Slice n r =>
                if A (constr e).u p.2 i = A (constr e).u p.1 i then
              ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                  (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0))
        have hcoord :
            coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i
              =
            (sp.sum (fun p : Slice n r × Slice n r =>
                if A (constr e).u p.1 i = A (constr e).u p.2 i then (1 : Real) else 0))
              /
            (sp.card : Real) := by
          -- `coordAgree` uses equality in the opposite orientation; use symmetry via `eq_comm`.
          simpa [coordAgree, sp, eq_comm] using
            (avgOn_eq_sum_div (s := sp)
              (f := fun p : Slice n r × Slice n r =>
                if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0) hsp)
        rw [hst]
        have hmul :
            (∑ p ∈ sp,
                if A (constr e).u p.2 i = A (constr e).u p.1 i then
              ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0)
              =
                  ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              *
            ∑ p ∈ sp,
              (if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0) := by
          have hpoint :
              ∀ p ∈ sp,
                (if A (constr e).u p.2 i = A (constr e).u p.1 i then
                    ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
                  =
              ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                  (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  *
                (if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0) := by
            intro p _hp
            by_cases h : A (constr e).u p.2 i = A (constr e).u p.1 i <;> simp [h]
          calc
            (∑ p ∈ sp,
                if A (constr e).u p.2 i = A (constr e).u p.1 i then
              ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0)
                =
                ∑ p ∈ sp,
                  ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  *
                (if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  exact hpoint p hp
            _ =
                ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                *
              ∑ p ∈ sp,
                (if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0) := by
                  simpa using (Finset.mul_sum sp
                    (fun p : Slice n r × Slice n r =>
                      if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0)
                      ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)).symm
        rw [hmul]
        rw [hcoord]
        have hcoeff :
            ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
              =
            (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real) / (sp.card : Real) := by
          calc
            ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
                =
              (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real) / (Fintype.card (sp) : Real) := by
                simp [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
            _ =
              (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real) / (sp.card : Real) := by
                have : (Fintype.card (sp) : Real) = (sp.card : Real) := by
                  exact_mod_cast (Fintype.card_coe sp)
                simp
        have hgoal :
            ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              *
              (∑ p ∈ sp,
                if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0)
              =
            (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)
              *
              ((sp.sum (fun p : Slice n r × Slice n r =>
                  if A (constr e).u p.1 i = A (constr e).u p.2 i then (1 : Real) else 0))
                / (sp.card : Real)) := by
          have hswap :
              (∑ p ∈ sp,
                  if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0)
                =
              (∑ p ∈ sp,
                  if A (constr e).u p.1 i = A (constr e).u p.2 i then (1 : Real) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            by_cases h : A (constr e).u p.2 i = A (constr e).u p.1 i
            · have : A (constr e).u p.1 i = A (constr e).u p.2 i := h.symm
              rw [ite_eq_left h, ite_eq_left this]
            · have : ¬A (constr e).u p.1 i = A (constr e).u p.2 i := fun h' => h h'.symm
              rw [ite_eq_right h, ite_eq_right this]
          change
            ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
              *
              (∑ p ∈ sp,
                if A (constr e).u p.2 i = A (constr e).u p.1 i then (1 : Real) else 0)
              =
            (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)
              *
              ((sp.sum (fun p : Slice n r × Slice n r =>
                  if A (constr e).u p.1 i = A (constr e).u p.2 i then (1 : Real) else 0))
                / (sp.card : Real))
          rw [hswap, hcoeff]
          let a : Real := (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)
          let c : Real :=
            ∑ p ∈ sp, if A (constr e).u p.1 i = A (constr e).u p.2 i then (1 : Real) else 0
          have :
              (a / (sp.card : Real)) * c = a * (c / (sp.card : Real)) := by
            calc
              (a / (sp.card : Real)) * c = a * c / (sp.card : Real) := by
                simpa using (div_mul_eq_mul_div a (sp.card : Real) c)
              _ = a * (c / (sp.card : Real)) := by
                simp [mul_div_assoc]
          simpa [a, c, div_eq_mul_inv, mul_assoc] using this
        simpa using hgoal
      have hsumI :
          (∑ i : Fin n,
              (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)
                * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i)
            =
          (w e : Real) * (pU : Real)
            * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u) := by
        classical
        unfold agr1 Probability.avg
        have hfactor :
            (∑ i : Fin n,
                ((w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real))
                  * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i)
              =
            ((w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real))
              *
            ∑ i : Fin n,
              coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n =>
                coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i)
              (((w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)))).symm
        have hdiv :
            ((w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real))
                *
              ∑ i : Fin n,
                coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i
              =
            (w e : Real) * (pU : Real)
              *
              ((∑ i : Fin n,
                  coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i)
                / (Fintype.card (Fin n) : Real)) := by
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
        exact hfactor.trans hdiv
      have hmul :
          (w e : Real) * (pU : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)
            =
            (pU : Real) *
              ((w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)) := by
        ring_nf
      calc
        (∑ i : Fin n,
            ∑ st : OmegaProd n r i,
              if G.sat ℓ (Sum.inl (Sum.inr ⟨e, ⟨i, st⟩⟩)) then
                (G.w (Sum.inl (Sum.inr ⟨e, ⟨i, st⟩⟩)) : Real)
              else 0)
            =
          (∑ i : Fin n,
            ∑ st : OmegaProd n r i,
              if A (constr e).u st.1.2 i = A (constr e).u st.1.1 i then
                ((w e * pU / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              else 0) := by
            simp [Games.Unique.UG.sat, G, mixUG, ℓ]
        _ =
          ∑ i : Fin n,
            (w e : Real) * (pU : Real) / (Fintype.card (Fin n) : Real)
              * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).u) i := by
            refine Fintype.sum_congr _ _ ?_
            intro i
            exact hperI i
        _ =
          (w e : Real) * (pU : Real)
            * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u) := by
            exact hsumI
        _ =
          (pU : Real) *
            ((w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)) := by
            simpa [mul_assoc] using hmul
    have hConsV :
        (∑ x : BaseIdx n r E,
            (if G.sat ℓ (Sum.inr x) then (G.w (Sum.inr x) : Real) else 0))
          =
        (pV : Real) * consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
      -- The same computation for the self-consistency edges at endpoint `v`.
      unfold consVWeight
      rw [Fintype.sum_sigma]
      have hR :
          (pV : Real) *
              (∑ e : E, (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))
            =
            ∑ e : E, (pV : Real) *
              ((w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)) := by
        classical
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset E))
            (f := fun e : E =>
              (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))
            (pV : Real))
      rw [hR]
      refine Fintype.sum_congr _ _ ?_
      intro e
      rw [Fintype.sum_sigma]
      have hperI :
          ∀ i : Fin n,
            (∑ st : OmegaProd n r i,
                if A (constr e).v st.1.2 i = A (constr e).v st.1.1 i then
                      ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                          (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
              =
            (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)
              * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i := by
        intro i
        classical
        let sp : Finset (Slice n r × Slice n r) := OmegaProd n r i
        have hsp : sp.card ≠ 0 :=
          omegaProd_card_ne_zero_of_hr_hrn (n := n) (r := r) hr hrn i
        have hcard : (Fintype.card (OmegaProd n r i) : Real) = (sp.card : Real) := by
          change (Fintype.card (↥sp) : Real) = (sp.card : Real)
          exact_mod_cast (Fintype.card_coe sp)
        have hst :
            (∑ st : OmegaProd n r i,
                if A (constr e).v st.1.2 i = A (constr e).v st.1.1 i then
                      ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
              =
            ∑ p ∈ sp,
              if A (constr e).v p.2 i = A (constr e).v p.1 i then
                    ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              else 0 := by
          simpa [sp] using
            (Finset.sum_coe_sort (s := sp)
              (f := fun p : Slice n r × Slice n r =>
                if A (constr e).v p.2 i = A (constr e).v p.1 i then
              ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                  (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0))
        have hcoord :
            coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i
              =
            (sp.sum (fun p : Slice n r × Slice n r =>
                if A (constr e).v p.1 i = A (constr e).v p.2 i then (1 : Real) else 0))
              /
            (sp.card : Real) := by
          simpa [coordAgree, sp, eq_comm] using
            (avgOn_eq_sum_div (s := sp)
              (f := fun p : Slice n r × Slice n r =>
                if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0) hsp)
        rw [hst]
        have hmul :
            (∑ p ∈ sp,
                if A (constr e).v p.2 i = A (constr e).v p.1 i then
              ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0)
              =
                  ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              *
            ∑ p ∈ sp,
              (if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0) := by
          have hpoint :
              ∀ p ∈ sp,
                (if A (constr e).v p.2 i = A (constr e).v p.1 i then
                    ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  else 0)
                  =
              ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                  (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  *
                (if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0) := by
            intro p _hp
            by_cases h : A (constr e).v p.2 i = A (constr e).v p.1 i <;> simp [h]
          calc
            (∑ p ∈ sp,
                if A (constr e).v p.2 i = A (constr e).v p.1 i then
              ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                else 0)
                =
                ∑ p ∈ sp,
                  ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                  *
                (if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  exact hpoint p hp
            _ =
                ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                      (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
                *
              ∑ p ∈ sp,
                (if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0) := by
                  simpa using (Finset.mul_sum sp
                    (fun p : Slice n r × Slice n r =>
                      if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0)
                      ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                        (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)).symm
        rw [hmul]
        rw [hcoord]
        have hcoeff :
            ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
              =
            (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real) / (sp.card : Real) := by
          calc
            ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
                =
              (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real) / (Fintype.card (sp) : Real) := by
                simp [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
            _ =
              (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real) / (sp.card : Real) := by
                have : (Fintype.card (sp) : Real) = (sp.card : Real) := by
                  exact_mod_cast (Fintype.card_coe sp)
                simp
        have hgoal :
            ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              *
              (∑ p ∈ sp,
                if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0)
              =
            (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)
              *
              ((sp.sum (fun p : Slice n r × Slice n r =>
                  if A (constr e).v p.1 i = A (constr e).v p.2 i then (1 : Real) else 0))
                / (sp.card : Real)) := by
          have hswap :
              (∑ p ∈ sp,
                  if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0)
                =
              (∑ p ∈ sp,
                  if A (constr e).v p.1 i = A (constr e).v p.2 i then (1 : Real) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            by_cases h : A (constr e).v p.2 i = A (constr e).v p.1 i
            · have : A (constr e).v p.1 i = A (constr e).v p.2 i := h.symm
              rw [ite_eq_left h, ite_eq_left this]
            · have : ¬A (constr e).v p.1 i = A (constr e).v p.2 i := fun h' => h h'.symm
              rw [ite_eq_right h, ite_eq_right this]
          change
            ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                (Fintype.card (sp) : NNReal) : NNReal) : Real)
              *
              (∑ p ∈ sp,
                if A (constr e).v p.2 i = A (constr e).v p.1 i then (1 : Real) else 0)
              =
            (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)
              *
              ((sp.sum (fun p : Slice n r × Slice n r =>
                  if A (constr e).v p.1 i = A (constr e).v p.2 i then (1 : Real) else 0))
                / (sp.card : Real))
          rw [hswap, hcoeff]
          let a : Real := (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)
          let c : Real :=
            ∑ p ∈ sp, if A (constr e).v p.1 i = A (constr e).v p.2 i then (1 : Real) else 0
          have :
              (a / (sp.card : Real)) * c = a * (c / (sp.card : Real)) := by
            calc
              (a / (sp.card : Real)) * c = a * c / (sp.card : Real) := by
                simpa using (div_mul_eq_mul_div a (sp.card : Real) c)
              _ = a * (c / (sp.card : Real)) := by
                simp [mul_div_assoc]
          simpa [a, c, div_eq_mul_inv, mul_assoc] using this
        simpa using hgoal
      have hsumI :
          (∑ i : Fin n,
              (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)
                * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i)
            =
          (w e : Real) * (pV : Real)
            * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v) := by
        classical
        unfold agr1 Probability.avg
        have hfactor :
            (∑ i : Fin n,
                ((w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real))
                  * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i)
              =
            ((w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real))
              *
            ∑ i : Fin n,
              coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n =>
                coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i)
              (((w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)))).symm
        have hdiv :
            ((w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real))
                *
              ∑ i : Fin n,
                coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i
              =
            (w e : Real) * (pV : Real)
              *
              ((∑ i : Fin n,
                  coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i)
                / (Fintype.card (Fin n) : Real)) := by
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
        exact hfactor.trans hdiv
      have hmul :
          (w e : Real) * (pV : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)
            =
            (pV : Real) *
              ((w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)) := by
        ring_nf
      calc
        (∑ i : Fin n,
            ∑ st : OmegaProd n r i,
              if G.sat ℓ (Sum.inr ⟨e, ⟨i, st⟩⟩) then
                (G.w (Sum.inr ⟨e, ⟨i, st⟩⟩) : Real)
              else 0)
            =
          (∑ i : Fin n,
            ∑ st : OmegaProd n r i,
              if A (constr e).v st.1.2 i = A (constr e).v st.1.1 i then
                ((w e * pV / (Fintype.card (Fin n) : NNReal) /
                    (Fintype.card (OmegaProd n r i) : NNReal) : NNReal) : Real)
              else 0) := by
            simp [Games.Unique.UG.sat, G, mixUG, ℓ]
        _ =
          ∑ i : Fin n,
            (w e : Real) * (pV : Real) / (Fintype.card (Fin n) : Real)
              * coordAgree (n := n) (r := r) (Label := Label) (A (constr e).v) i := by
            refine Fintype.sum_congr _ _ ?_
            intro i
            exact hperI i
        _ =
          (w e : Real) * (pV : Real)
            * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v) := by
            exact hsumI
        _ =
          (pV : Real) *
            ((w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)) := by
            simpa [mul_assoc] using hmul
    calc
      (∑ x : MixEdge n r E, if G.sat ℓ x then (G.w x : Real) else 0)
          =
        (∑ x : BaseIdx n r E ⊕ BaseIdx n r E,
            if G.sat ℓ (Sum.inl x) then (G.w (Sum.inl x) : Real) else 0)
          +
        (∑ x : BaseIdx n r E,
            if G.sat ℓ (Sum.inr x) then (G.w (Sum.inr x) : Real) else 0) := by
          exact hsplitOuter
      _ =
        ((∑ x : BaseIdx n r E,
              if G.sat ℓ (Sum.inl (Sum.inl x)) then (G.w (Sum.inl (Sum.inl x)) : Real) else 0)
          +
        (∑ x : BaseIdx n r E,
              if G.sat ℓ (Sum.inl (Sum.inr x)) then (G.w (Sum.inl (Sum.inr x)) : Real) else 0))
          +
        (∑ x : BaseIdx n r E,
            if G.sat ℓ (Sum.inr x) then (G.w (Sum.inr x) : Real) else 0) := by
          simp [hsplitInner]
      _ =
        (pEdge : Real) * acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
          +
        (pU : Real) * consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
          +
        (pV : Real) * consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
          simp [hEdge, hConsU, hConsV]

  rw [hSat]
  rw [htotR]
  simp [add_div, mul_div_assoc]

/-!
The proof of `mixUG_val_eq_accMixAvg` expands `Games.Unique.UG.satWeight` over the three
constructors of `MixEdge` and identifies their contributions with `acceptWeight`, `consUWeight`
and `consVWeight`. The lemmas below evaluate these three terms for the oracle
`oracleOfLabeling ℓ`, which gives the completeness theorem `mixUG_val_oracleOfLabeling`.
-/

/-! ## Completeness map `ℓ ↦ A_ℓ` -/

/-- The oracle induced by an outer labeling `ℓ`: the answer at vertex `v` is `ℓ v` for every
`r`-subset `S` and coordinate `i`. -/
def _root_.Slice.UniqueTester.oracleOfLabeling (ℓ : V → Label) : Oracle n r V Label :=
  fun v _S _i => ℓ v

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.coordAgree_oracleOfLabeling
    (hr : 0 < r) (hrn : r ≤ n) (ℓ : V → Label) (v : V) (i : Fin n) :
    coordAgree (n := n) (r := r) (Label := Label) ((oracleOfLabeling (n := n) (r := r) ℓ) v) i = 1 := by
  classical
  let sp : Finset (Slice n r × Slice n r) :=
    (slicesContaining n r i).product (slicesContaining n r i)
  have hs : (slicesContaining n r i).card ≠ 0 :=
    slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  have hsp : sp.card ≠ 0 := by
    simpa [sp, Finset.card_product] using Nat.mul_ne_zero hs hs
  have hconst : avgOn sp (fun _ : Slice n r × Slice n r => (1 : ℝ)) = (1 : ℝ) :=
    avgOn_const (s := sp) hsp (1 : ℝ)
  simpa [coordAgree, sp, oracleOfLabeling] using hconst

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.agr1_oracleOfLabeling
    (hr : 0 < r) (hrn : r ≤ n) (ℓ : V → Label) (v : V) :
    agr1 (n := n) (r := r) (Label := Label) ((oracleOfLabeling (n := n) (r := r) ℓ) v) = 1 := by
  classical
  have hcoord :
      ∀ i : Fin n,
        coordAgree (n := n) (r := r) (Label := Label) ((oracleOfLabeling (n := n) (r := r) ℓ) v) i = 1 := by
    intro i
    simpa using coordAgree_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) hr hrn ℓ v i
  have hn0 : n ≠ 0 := by
    exact Nat.ne_of_gt (lt_of_lt_of_le hr hrn)
  unfold agr1 Probability.avg
  simp [hcoord, hn0]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.consUWeight_oracleOfLabeling
    (hr : 0 < r) (hrn : r ≤ n) (ℓ : V → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      =
    (Slice.UniqueTester.totalWeight (E := E) w : ℝ) := by
  classical
  unfold consUWeight Slice.UniqueTester.totalWeight
  have hagr :
      ∀ e : E,
        agr1 (n := n) (r := r) (Label := Label)
            ((oracleOfLabeling (n := n) (r := r) ℓ) (constr e).u) = 1 := by
    intro e
    simpa using
      agr1_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) hr hrn ℓ (constr e).u
  simp [hagr]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.consVWeight_oracleOfLabeling
    (hr : 0 < r) (hrn : r ≤ n) (ℓ : V → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      =
    (Slice.UniqueTester.totalWeight (E := E) w : ℝ) := by
  classical
  unfold consVWeight Slice.UniqueTester.totalWeight
  have hagr :
      ∀ e : E,
        agr1 (n := n) (r := r) (Label := Label)
            ((oracleOfLabeling (n := n) (r := r) ℓ) (constr e).v) = 1 := by
    intro e
    simpa using
      agr1_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) hr hrn ℓ (constr e).v
  simp [hagr]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.consUAvg_oracleOfLabeling_eq_one
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hpos : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      = 1 := by
  classical
  have hWne : (Slice.UniqueTester.totalWeight (E := E) w : ℝ) ≠ 0 := ne_of_gt hpos
  have hW :
      consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (oracleOfLabeling (n := n) (r := r) ℓ) constr w
        =
      (Slice.UniqueTester.totalWeight (E := E) w : ℝ) :=
    consUWeight_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn ℓ constr w
  simp [consUAvg, hpos, hW, hWne]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.consVAvg_oracleOfLabeling_eq_one
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hpos : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      = 1 := by
  classical
  have hWne : (Slice.UniqueTester.totalWeight (E := E) w : ℝ) ≠ 0 := ne_of_gt hpos
  have hW :
      consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (oracleOfLabeling (n := n) (r := r) ℓ) constr w
        =
      (Slice.UniqueTester.totalWeight (E := E) w : ℝ) :=
    consVWeight_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn ℓ constr w
  simp [consVAvg, hpos, hW, hWne]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.edgeConstraintAccept_oracleOfLabeling
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label) (c : Games.Unique.Constraint V Label) :
    edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label)
        (oracleOfLabeling (n := n) (r := r) ℓ) c
      =
    (if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0) := by
  classical
  have hn0 : n ≠ 0 := by
    exact Nat.ne_of_gt (lt_of_lt_of_le hr hrn)
  unfold edgeConstraintAccept coordConstraintAccept Probability.avg
  -- Each coordinate-conditional acceptance is a constant average on `Ω_i × Ω_i`.
  have hcoord :
      ∀ i : Fin n,
        avgOn ((slicesContaining n r i).product (slicesContaining n r i))
            (fun ST : Slice n r × Slice n r =>
              if (oracleOfLabeling (n := n) (r := r) ℓ) c.v ST.2 i =
                    c.π ((oracleOfLabeling (n := n) (r := r) ℓ) c.u ST.1 i) then (1 : ℝ) else 0)
          =
        (if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0) := by
    intro i
    let sp : Finset (Slice n r × Slice n r) :=
      (slicesContaining n r i).product (slicesContaining n r i)
    have hs : (slicesContaining n r i).card ≠ 0 :=
      slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
    have hsp : sp.card ≠ 0 := by
      simpa [sp, Finset.card_product] using Nat.mul_ne_zero hs hs
    have hconst :
        avgOn sp (fun _ : Slice n r × Slice n r => (if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0)) =
          (if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0) :=
      avgOn_const (s := sp) hsp (if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0)
    -- The predicate is constant since the oracle ignores `S,i`.
    change
      avgOn sp
          (fun _ : Slice n r × Slice n r =>
            if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0) =
        (if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0)
    exact hconst
  -- average the constant value over `i : Fin n`
  set b : ℝ := if ℓ c.v = c.π (ℓ c.u) then (1 : ℝ) else 0
  have hsum : (∑ i : Fin n, b) = (n : ℝ) * b := by
    simp [b, Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
  have hcardne : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    simpa [Fintype.card_fin] using this
  have hsum' :
      (∑ i : Fin n,
          avgOn ((slicesContaining n r i).product (slicesContaining n r i))
              (fun ST : Slice n r × Slice n r =>
                if (oracleOfLabeling (n := n) (r := r) ℓ) c.v ST.2 i =
                      c.π ((oracleOfLabeling (n := n) (r := r) ℓ) c.u ST.1 i) then (1 : ℝ) else 0))
        =
      (∑ i : Fin n, b) := by
    refine Fintype.sum_congr _ _ ?_
    intro i
    simpa [b] using hcoord i
  rw [hsum', hsum]
  have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp [Fintype.card_fin]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  simp [hnR]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.acceptWeight_oracleOfLabeling
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      =
    ((outerUG (constr := constr) (w := w)).satWeight ℓ : ℝ) := by
  classical
  let pred : E → Prop := fun e => ℓ (constr e).v = (constr e).π (ℓ (constr e).u)
  have hsat :
      ((outerUG (constr := constr) (w := w)).satWeight ℓ : ℝ)
        =
      ∑ e : E, if pred e then (w e : ℝ) else 0 := by
    simp [Games.Unique.UG.satWeight, Games.Unique.UG.sat, outerUG, pred]
    refine Finset.sum_congr rfl ?_
    intro e _he
    by_cases h : pred e <;> simp [pred, h]
  calc
    acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
        =
      ∑ e : E, if pred e then (w e : ℝ) else 0 := by
        simp [acceptWeight, pred,
          edgeConstraintAccept_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) hr hrn ℓ,
          mul_ite, mul_one, mul_zero]
    _ = ((outerUG (constr := constr) (w := w)).satWeight ℓ : ℝ) := by
        exact hsat.symm

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.acceptAvg_oracleOfLabeling_eq_outerUG_val
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      =
    (outerUG (constr := constr) (w := w)).val ℓ := by
  classical
  by_cases hpos : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)
  · have htotpos : (0 : ℝ) < ((outerUG (constr := constr) (w := w)).tot : ℝ) := by
      simpa [Games.Unique.UG.tot, outerUG, Slice.UniqueTester.totalWeight] using hpos
    have htot :
        ((outerUG (constr := constr) (w := w)).tot : ℝ)
          =
        (Slice.UniqueTester.totalWeight (E := E) w : ℝ) := by
      simp [Games.Unique.UG.tot, outerUG, Slice.UniqueTester.totalWeight]
    have haccW :
        acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E)
            (oracleOfLabeling (n := n) (r := r) ℓ) constr w
          =
        ((outerUG (constr := constr) (w := w)).satWeight ℓ : ℝ) :=
      acceptWeight_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn ℓ constr w
    have hval :
        (outerUG (constr := constr) (w := w)).val ℓ
          =
        ((outerUG (constr := constr) (w := w)).satWeight ℓ : ℝ) /
          ((outerUG (constr := constr) (w := w)).tot : ℝ) :=
      Games.Unique.UG.val_eq_div_of_tot_pos (G := outerUG (constr := constr) (w := w)) (ℓ := ℓ) htotpos
    simp [acceptAvg, hpos, haccW, hval, htot]
  · have htotneg : ¬ (0 : ℝ) < ((outerUG (constr := constr) (w := w)).tot : ℝ) := by
      simpa [Games.Unique.UG.tot, outerUG, Slice.UniqueTester.totalWeight] using hpos
    simp [acceptAvg, hpos, Games.Unique.UG.val, htotneg]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- The mixed acceptance of the oracle `oracleOfLabeling ℓ` is
`pEdge * val ℓ + pU + pV`, where `val ℓ` is the value of `ℓ` on the outer instance. -/
lemma _root_.Slice.UniqueTester.accMixAvg_oracleOfLabeling
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hpos : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
        (pEdge : ℝ) (pU : ℝ) (pV : ℝ)
        (oracleOfLabeling (n := n) (r := r) ℓ) constr w
      =
    (pEdge : ℝ) *
        (outerUG (constr := constr) (w := w)).val ℓ
      + (pU : ℝ) + (pV : ℝ) := by
  classical
  have hacc :
      acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (oracleOfLabeling (n := n) (r := r) ℓ) constr w
        =
      (outerUG (constr := constr) (w := w)).val ℓ :=
    acceptAvg_oracleOfLabeling_eq_outerUG_val (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn ℓ constr w
  have hU :
      consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (oracleOfLabeling (n := n) (r := r) ℓ) constr w
        = 1 :=
    consUAvg_oracleOfLabeling_eq_one (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn ℓ constr w hpos
  have hV :
      consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (oracleOfLabeling (n := n) (r := r) ℓ) constr w
        = 1 :=
    consVAvg_oracleOfLabeling_eq_one (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn ℓ constr w hpos
  simp [accMixAvg, hacc, hU, hV, add_comm, add_left_comm]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- Completeness of the mixed instance: the labeling induced by `oracleOfLabeling ℓ` has value
`pEdge * val ℓ + pU + pV` on `mixUG`, where `val ℓ` is the value of `ℓ` on the outer instance. -/
theorem _root_.Slice.UniqueTester.mixUG_val_oracleOfLabeling
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpSum : pEdge + pU + pV = 1)
    (ℓ : V → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hpos : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)) :
    (mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
      (labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (oracleOfLabeling (n := n) (r := r) ℓ))
      =
    (pEdge : ℝ) * (outerUG (constr := constr) (w := w)).val ℓ
      + (pU : ℝ) + (pV : ℝ) := by
  have hbridge :=
    mixUG_val_eq_accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (pEdge := pEdge) (pU := pU) (pV := pV) hr hrn hpSum
      (A := oracleOfLabeling (n := n) (r := r) ℓ) constr w hpos
  simpa [accMixAvg_oracleOfLabeling (n := n) (r := r) (V := V) (Label := Label) (E := E)
    (pEdge := pEdge) (pU := pU) (pV := pV) hr hrn ℓ constr w hpos] using hbridge

end

end

end
end Slice
