import UniqueGames.KhotODonnell.Reduction.Regularize
import UniqueGames.KhotODonnell.Reduction.WeightApproximation

/-!
# Regularization with edge multiplicities

`UniqueGames.KhotODonnell.Reduction.Regularize` turns a `Finset`-edge `LabelCover` into a
left-regular `UniqueGames.LongCodeOuter`, with the *uniform* measure on edges.  This file does the
same for a **multiplicity-weighted** edge set: each edge `e` carries a count `mult e`, and the
outer instance reproduces the measure `e ↦ mult e / M` where `M = ∑ mult`.

Together with `UniqueGames.KhotODonnell.Reduction.WeightApproximation`, which rounds an
arbitrary real edge distribution to that form, this is what lets the Khot–O'Donnell reduction
start from a `UniqueGames.DKKMS.WeightedGame`.

## What changes, and what does not

Only the counting changes: `U := Σ e ∈ edges, Fin (mult e)` instead of `↥edges`, so the uniform
measure on `U` pushes forward to `e ↦ mult e / M`; and degrees become `∑ mult` over incident edges
instead of counts.  Every structural step of `exists_outer_of_labelCover` carries over unchanged:
the degree reweighting, the `D`-slot enumeration of a vertex's whole edge list, the cancellation of
the two multiplicities, and the reason soundness works (all copies of `a` see the same edge list,
so the best labeling of the copies is `a`'s best single label).

## Why this is not stated over `UniqueGames.DKKMS.WeightedGame` directly

A `WeightedGame` indexes its edges by an arbitrary type `Ed` with a *per-edge* constraint
`accepts : ∀ e, LA (left e) → LB (right e) → Prop`, so two edges may share endpoints and carry
different constraints — something a `LabelCover`'s `Finset (A × B)` cannot express, which is why
`exists_outer_of_labelCover` cannot be reused.  The data is taken here in the flat form the
construction needs.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

/-! ## Enumerating a multiplicity-weighted edge set -/

/-- **A multiplicity-weighted set can be enumerated uniformly by `D` slots**, provided the total
multiplicity divides `D`.  The weighted generalization of `exists_uniform_enum`: summing along the
enumeration reproduces the `mult`-weighted sum. -/
lemma exists_weighted_enum {α : Type*} (s : Finset α) (mult : α → ℕ)
    (hpos : 0 < ∑ e ∈ s, mult e) (D : ℕ) (hdvd : (∑ e ∈ s, mult e) ∣ D) :
    ∃ g : Fin D → α, (∀ k, g k ∈ s) ∧ ∀ f : α → ℝ,
      ∑ k, f (g k)
        = ((D / (∑ e ∈ s, mult e) : ℕ) : ℝ) * ∑ x ∈ s, (mult x : ℝ) * f x := by
  classical
  have hcard : Fintype.card (Σ e : ↥s, Fin (mult (e : α))) = ∑ e ∈ s, mult e := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_attach s mult
  have hne : (Finset.univ : Finset (Σ e : ↥s, Fin (mult (e : α)))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hcard]
    exact hpos
  have hdvd' : (Finset.univ : Finset (Σ e : ↥s, Fin (mult (e : α)))).card ∣ D := by
    rw [Finset.card_univ, hcard]; exact hdvd
  obtain ⟨g', hmem', hsum'⟩ := exists_uniform_enum
    (Finset.univ : Finset (Σ e : ↥s, Fin (mult (e : α)))) hne D hdvd'
  refine ⟨fun k => ((g' k).1 : α), fun k => (g' k).1.2, fun f => ?_⟩
  have hkey := hsum' (fun w => f (w.1 : α))
  rw [hkey, Finset.card_univ, hcard]
  congr 1
  -- `∑_{w : Σ e, Fin (mult e)} f e = ∑_{e ∈ s} mult e * f e`
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort s (fun x => (mult x : ℝ) * f x)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

/-- Summing a function of the underlying element over the copy type weights it by multiplicity. -/
lemma sum_over_copyType_base {α : Type*} (s : Finset α) (mult : α → ℕ) (f : α → ℝ) :
    ∑ w : Σ e : ↥s, Fin (mult (e : α)), f (w.1 : α) = ∑ x ∈ s, (mult x : ℝ) * f x := by
  classical
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort s (fun x => (mult x : ℝ) * f x)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

/-- **A multiplicity-weighted set can be enumerated approximately uniformly by *any* number of
slots.**  The approximate counterpart of `exists_weighted_enum`: the divisibility hypothesis is
dropped, at the cost of an additive error of the total multiplicity (i.e. `M / D` once the sum is
normalized by the slot count `D`). -/
lemma exists_weighted_enum_approx {α : Type*} (s : Finset α) (mult : α → ℕ)
    (hpos : 0 < ∑ e ∈ s, mult e) (D : ℕ) :
    ∃ g : Fin D → α, (∀ k, g k ∈ s) ∧ ∀ f : α → ℝ, (∀ x, |f x| ≤ 1) →
      |(∑ k, f (g k))
          - ((D : ℝ) / ((∑ e ∈ s, mult e : ℕ) : ℝ)) * ∑ x ∈ s, (mult x : ℝ) * f x|
        ≤ ((∑ e ∈ s, mult e : ℕ) : ℝ) := by
  classical
  have hcard : Fintype.card (Σ e : ↥s, Fin (mult (e : α))) = ∑ e ∈ s, mult e := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_attach s mult
  have hne : (Finset.univ : Finset (Σ e : ↥s, Fin (mult (e : α)))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hcard]
    exact hpos
  obtain ⟨g', hmem', hsum'⟩ := exists_uniform_enum_approx
    (Finset.univ : Finset (Σ e : ↥s, Fin (mult (e : α)))) hne D
  refine ⟨fun k => ((g' k).1 : α), fun k => (g' k).1.2, fun f hf => ?_⟩
  have hkey := hsum' (fun w => f (w.1 : α)) (fun w => hf _)
  rw [Finset.card_univ, hcard, sum_over_copyType_base s mult f] at hkey
  exact hkey

/-! ## Degrees and scores, weighted by multiplicity -/

variable {nA nB sA sB : ℕ} {Ed : Type}

/-- The edges incident to a left vertex. -/
def wnbr (edges : Finset Ed) (left : Ed → Fin nA) (a : Fin nA) : Finset Ed :=
  edges.filter fun e => left e = a

lemma mem_wnbr {edges : Finset Ed} {left : Ed → Fin nA} {a : Fin nA} {e : Ed} :
    e ∈ wnbr edges left a ↔ e ∈ edges ∧ left e = a := Finset.mem_filter

lemma wnbr_subset (edges : Finset Ed) (left : Ed → Fin nA) (a : Fin nA) :
    wnbr edges left a ⊆ edges := Finset.filter_subset _ _

/-- The multiplicity-weighted degree of a left vertex. -/
def wdeg (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ) (a : Fin nA) : ℕ :=
  ∑ e ∈ wnbr edges left a, mult e

lemma wdeg_le (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ) (a : Fin nA) :
    wdeg edges left mult a ≤ ∑ e ∈ edges, mult e :=
  Finset.sum_le_sum_of_subset_of_nonneg (wnbr_subset edges left a) fun _ _ _ => Nat.zero_le _

/-- The neighbourhoods partition the edge set. -/
lemma sum_wnbr_eq_sum_edges (edges : Finset Ed) (left : Ed → Fin nA) (h : Ed → ℝ) :
    ∑ a : Fin nA, ∑ e ∈ wnbr edges left a, h e = ∑ e ∈ edges, h e :=
  Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ (left e)) h

/-- **The reweighting the construction turns on.**  Summing a function of the left endpoint over
the copy type weights each left vertex by its multiplicity-weighted degree. -/
lemma sum_over_copyType (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    (g : Fin nA → ℝ) :
    ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)), g (left (u.1 : Ed))
      = ∑ a : Fin nA, ((wdeg edges left mult a : ℕ) : ℝ) * g a := by
  classical
  have hstep : ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)), g (left (u.1 : Ed))
      = ∑ e ∈ edges, (mult e : ℝ) * g (left e) := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort edges (fun e => (mult e : ℝ) * g (left e))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  rw [hstep, ← sum_wnbr_eq_sum_edges edges left (fun e => (mult e : ℝ) * g (left e))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(mem_wnbr.mp he).2], ← Finset.sum_mul, wdeg]
  push_cast
  ring

/-! ## Satisfaction -/

/-- Satisfaction of one edge under a fixed left label. -/
def wsatAt (right : Ed → Fin nB) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (l : Fin sA) (lB : Fin nB → Fin sB) (e : Ed) : ℝ :=
  if acc e l (lB (right e)) then 1 else 0

variable {right : Ed → Fin nB} {acc : Ed → Fin sA → Fin sB → Prop}

lemma wsatAt_nonneg [∀ e x y, Decidable (acc e x y)] (l : Fin sA) (lB : Fin nB → Fin sB) (e : Ed) :
    0 ≤ wsatAt right acc l lB e := by
  unfold wsatAt; split_ifs <;> norm_num

/-- Satisfaction indicators are bounded by `1`; this is what makes the approximate enumeration
bound applicable to them. -/
lemma abs_wsatAt_le_one [∀ e x y, Decidable (acc e x y)] (l : Fin sA) (lB : Fin nB → Fin sB)
    (e : Ed) : |wsatAt right acc l lB e| ≤ 1 := by
  unfold wsatAt; split_ifs <;> norm_num

/-- The multiplicity-weighted number of `a`'s incident edges satisfied by the label `l`. -/
def wscoreAt (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ) (right : Ed → Fin nB)
    (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (a : Fin nA) (l : Fin sA) (lB : Fin nB → Fin sB) : ℝ :=
  ∑ e ∈ wnbr edges left a, (mult e : ℝ) * wsatAt right acc l lB e

lemma wscoreAt_nonneg (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    [∀ e x y, Decidable (acc e x y)] (a : Fin nA) (l : Fin sA) (lB : Fin nB → Fin sB) :
    0 ≤ wscoreAt edges left mult right acc a l lB :=
  Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (wsatAt_nonneg l lB e)

lemma wscoreAt_of_wdeg_eq_zero {edges : Finset Ed} {left : Ed → Fin nA} {mult : Ed → ℕ}
    [∀ e x y, Decidable (acc e x y)] {a : Fin nA} (h : wdeg edges left mult a = 0)
    (l : Fin sA) (lB : Fin nB → Fin sB) :
    wscoreAt edges left mult right acc a l lB = 0 := by
  refine Finset.sum_eq_zero fun e he => ?_
  have : mult e = 0 := by
    have hle : mult e ≤ wdeg edges left mult a :=
      Finset.single_le_sum (f := mult) (fun _ _ => Nat.zero_le _) he
    omega
  rw [this]
  simp

/-- **The score decomposition.**  Adding up each left vertex's score under its own label recovers
the total multiplicity-weighted number of satisfied constraints. -/
lemma sum_wscoreAt_eq (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    [∀ e x y, Decidable (acc e x y)] (lA : Fin nA → Fin sA) (lB : Fin nB → Fin sB) :
    ∑ a : Fin nA, wscoreAt edges left mult right acc a (lA a) lB
      = ∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e := by
  classical
  rw [← sum_wnbr_eq_sum_edges edges left
    (fun e => (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(mem_wnbr.mp he).2]

/-- The copy type has cardinality the total multiplicity. -/
lemma card_copyType (edges : Finset Ed) (mult : Ed → ℕ) :
    Fintype.card (Σ e : ↥edges, Fin (mult (e : Ed))) = ∑ e ∈ edges, mult e := by
  rw [Fintype.card_sigma]
  simpa using Finset.sum_attach edges mult

/-- The multiplicity-weighted value of an assignment. -/
def wvalue (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (lA : Fin nA → Fin sA) (lB : Fin nB → Fin sB) : ℝ :=
  (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e)
    / ((∑ e ∈ edges, mult e : ℕ) : ℝ)

/-! ## The regularized instance and its value -/

/-- **The regularized instance's value, in terms of per-vertex scores.**  A copy of `a` contributes
`D / wdeg a` times each of `a`'s incident edges, each with its own multiplicity. -/
lemma outerValue_eq_sum_wscoreAt {D : ℕ} (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (eB : Fin sA ≃ Fin sB)
    (enum : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin D → Ed)
    (fe : Ed → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ edges → ∀ x y, acc e x y ↔ fe e x = y)
    (henum_mem : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D),
      enum u k ∈ wnbr edges left (left (u.1 : Ed)))
    (henum_sum : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (f : Ed → ℝ),
      ∑ k, f (enum u k) = ((D / wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ)
        * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x)
    (labU : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin sA) (labV : Fin nB → Fin sA) :
    UniqueGames.longCodeOuterValue (R := sA) (D := D)
        { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
          uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => right (enum u k),
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV
      = (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D / wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ)
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u)
                (fun b => eB (labV b)))
        / (((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ)) := by
  classical
  have hsat : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D),
      UniqueGames.longCodeOuterEdgeSatisfied (R := sA) (D := D)
        { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
          uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => right (enum u k),
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV u k
      = wsatAt right acc (labU u) (fun b => eB (labV b)) (enum u k) := by
    intro u k
    have hmem : enum u k ∈ edges := wnbr_subset edges left _ (henum_mem u k)
    have hiff : (eB.symm (fe (enum u k) (labU u)) = labV (right (enum u k)))
        ↔ acc (enum u k) (labU u) (eB (labV (right (enum u k)))) := by
      rw [hfe _ hmem, Equiv.symm_apply_eq]
    show (if eB.symm (fe (enum u k) (labU u)) = labV (right (enum u k)) then (1 : ℝ) else 0)
        = if acc (enum u k) (labU u) (eB (labV (right (enum u k)))) then (1 : ℝ) else 0
    exact if_congr hiff rfl rfl
  rw [UniqueGames.longCodeOuterValue, Probability.avg]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hsat u k]
    exact henum_sum u (wsatAt right acc (labU u) (fun b => eB (labV b)))
  · rw [Fintype.card_prod, card_copyType, Fintype.card_fin]
    push_cast
    ring

/-- **The two multiplicities cancel.**  Each left vertex is copied `wdeg a` times and each copy
enumerates its whole edge list `D / wdeg a` times. -/
lemma sum_wslotScore_eq {D : ℕ} (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (hdvd : ∀ a : Fin nA, 0 < wdeg edges left mult a → wdeg edges left mult a ∣ D)
    (lA : Fin nA → Fin sA) (lB : Fin nB → Fin sB) :
    ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
        ((D / wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ)
          * wscoreAt edges left mult right acc (left (u.1 : Ed)) (lA (left (u.1 : Ed))) lB
      = (D : ℝ) * ∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e := by
  classical
  rw [sum_over_copyType edges left mult
    (fun a => ((D / wdeg edges left mult a : ℕ) : ℝ)
      * wscoreAt edges left mult right acc a (lA a) lB)]
  have hterm : ∀ a : Fin nA, ((wdeg edges left mult a : ℕ) : ℝ)
      * (((D / wdeg edges left mult a : ℕ) : ℝ)
          * wscoreAt edges left mult right acc a (lA a) lB)
      = (D : ℝ) * wscoreAt edges left mult right acc a (lA a) lB := by
    intro a
    rcases Nat.eq_zero_or_pos (wdeg edges left mult a) with h | h
    · rw [wscoreAt_of_wdeg_eq_zero h, h]
      simp
    · have hc : (wdeg edges left mult a) * (D / wdeg edges left mult a) = D :=
        Nat.mul_div_cancel' (hdvd a h)
      rw [← mul_assoc, ← Nat.cast_mul, hc]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hterm a, ← Finset.mul_sum,
    sum_wscoreAt_eq]

/-! ## The regularization theorem -/

/-- **Regularization of a multiplicity-weighted unique game.**

The exact analogue of `exists_outer_of_labelCover`: the outer instance has one left vertex per
(edge, copy) pair — so the uniform measure on it pushes forward to `e ↦ mult e / M` — and `D = M!`
slots, along which each copy enumerates its vertex's whole incident edge list with multiplicity. -/
theorem exists_outer_of_weightedData (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1) :
    ∃ (D : ℕ) (Gout : UniqueGames.LongCodeOuter.{0, 0} sA D), Nonempty Gout.U ∧ NeZero D ∧
      (∀ c : ℝ, (∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) →
        ∃ labU labV, c ≤ UniqueGames.longCodeOuterValue Gout labU labV) ∧
      (∀ c : ℝ, (∀ lA lB, wvalue edges left right mult acc lA lB ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue Gout labU labV ≤ c) := by
  classical
  set M : ℕ := ∑ e ∈ edges, mult e with hMdef
  -- an edge of positive multiplicity exists
  obtain ⟨e₀, he₀, hm₀⟩ : ∃ e ∈ edges, 0 < mult e := by
    by_contra hcon
    have hzero : M = 0 := Finset.sum_eq_zero fun e he => by
      by_contra hne
      exact hcon ⟨e, he, Nat.pos_of_ne_zero hne⟩
    omega
  obtain ⟨f₀, hf₀, hf₀1⟩ := huniq e₀ he₀
  have hb₀ : Function.Bijective f₀ := bijective_of_one_preimage hf₀1
  obtain ⟨eB⟩ : Nonempty (Fin sA ≃ Fin sB) := ⟨Equiv.ofBijective f₀ hb₀⟩
  -- one bijection per edge, extended arbitrarily off the edge set
  have hpick : ∀ e : Ed, ∃ f : Fin sA → Fin sB, Function.Bijective f ∧
      (e ∈ edges → ∀ x y, acc e x y ↔ f x = y) := by
    intro e
    by_cases he : e ∈ edges
    · obtain ⟨f, hf, hf1⟩ := huniq e he
      exact ⟨f, bijective_of_one_preimage hf1, fun _ => hf⟩
    · exact ⟨f₀, hb₀, fun h => absurd h he⟩
  choose fe hfebij hfe using hpick
  -- the slot count `D = M!`, which every weighted degree divides
  have hDpos : 0 < Nat.factorial M := Nat.factorial_pos _
  have hdvd : ∀ a : Fin nA, 0 < wdeg edges left mult a →
      wdeg edges left mult a ∣ Nat.factorial M :=
    fun a h => Nat.dvd_factorial h (wdeg_le edges left mult a)
  -- the copy type is nonempty
  have hUne : Nonempty (Σ e : ↥edges, Fin (mult (e : Ed))) :=
    ⟨⟨⟨e₀, he₀⟩, ⟨0, hm₀⟩⟩⟩
  have henum : ∀ u : Σ e : ↥edges, Fin (mult (e : Ed)),
      ∃ g : Fin (Nat.factorial M) → Ed,
        (∀ k, g k ∈ wnbr edges left (left (u.1 : Ed))) ∧
        ∀ f : Ed → ℝ, ∑ k, f (g k)
          = ((Nat.factorial M / wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ)
            * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x := by
    intro u
    have hmem : (u.1 : Ed) ∈ wnbr edges left (left (u.1 : Ed)) :=
      mem_wnbr.mpr ⟨u.1.2, rfl⟩
    have hdpos : 0 < wdeg edges left mult (left (u.1 : Ed)) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := mult) (fun _ _ => Nat.zero_le _) hmem)
      exact u.2.pos
    exact exists_weighted_enum _ mult hdpos _ (hdvd _ hdpos)
  choose enum henum_mem henum_sum using henum
  -- arithmetic
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hDR : (0 : ℝ) < ((Nat.factorial M : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hcollapse : ∀ N : ℝ, (((Nat.factorial M : ℕ) : ℝ) * N)
      / ((M : ℝ) * ((Nat.factorial M : ℕ) : ℝ)) = N / (M : ℝ) := by
    intro N
    field_simp
  refine ⟨Nat.factorial M,
    { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
      uFintype := inferInstance, vFintype := inferInstance,
      edgeVertex := fun u k => right (enum u k),
      edgePerm := fun u k => (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm },
    hUne, ⟨hDpos.ne'⟩, ?_, ?_⟩
  · -- completeness
    rintro c ⟨lA, lB, hc⟩
    refine ⟨fun u => lA (left (u.1 : Ed)), fun b => eB.symm (lB b), ?_⟩
    rw [outerValue_eq_sum_wscoreAt edges left right mult acc eB enum fe hfebij hfe
      henum_mem henum_sum]
    have hlB : (fun b => eB (eB.symm (lB b))) = lB := by
      funext b; exact eB.apply_symm_apply _
    rw [hlB, sum_wslotScore_eq edges left right mult acc hdvd lA lB, hcollapse]
    exact hc
  · -- soundness
    intro c hno labU labV
    rw [outerValue_eq_sum_wscoreAt edges left right mult acc eB enum fe hfebij hfe
      henum_mem henum_sum]
    set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
    have hmax : ∀ a : Fin nA, ∃ l : Fin sA, ∀ l' : Fin sA,
        wscoreAt edges left mult right acc a l' lB
          ≤ wscoreAt edges left mult right acc a l lB := by
      intro a
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin sA))
        (fun l => wscoreAt edges left mult right acc a l lB)
        ⟨labU (Classical.choice hUne), Finset.mem_univ _⟩
      exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩
    choose lstar hlstar using hmax
    have hbound : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((Nat.factorial M / wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ)
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
        ≤ ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((Nat.factorial M / wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ)
            * wscoreAt edges left mult right acc (left (u.1 : Ed))
                (lstar (left (u.1 : Ed))) lB :=
      Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hlstar (left (u.1 : Ed)) (labU u)) (Nat.cast_nonneg _)
    refine le_trans (div_le_div_of_nonneg_right hbound ?_) ?_
    · positivity
    · rw [sum_wslotScore_eq edges left right mult acc hdvd lstar lB, hcollapse]
      exact hno lstar lB

/-! ## Approximate regularization at polynomial degree

`exists_outer_of_weightedData` takes `D = M!` purely to make every weighted degree divide `D`.
Replacing the factorial by `Nat.lcm` does not help — the degrees form a partition of `M`, and the
maximal lcm of a partition of `M` is Landau's function `e^{Θ(√(M log M))}`, still super-polynomial.
Exact uniform enumeration is therefore unattainable at polynomial degree.

What follows drops exactness instead.  Each copy enumerates its vertex's edge list cyclically over
`D` slots; every target is hit within one slot of its ideal share, so the outer value differs from
the game's value by at most `M / D`.  Taking `D = M * (⌈1/η⌉ + 1)` — polynomial in `M` and `1/η` —
makes that error at most `η`. -/

/-- The outer edge-satisfaction indicator of the regularized instance is the weighted satisfaction
indicator of the enumerated edge. -/
lemma longCodeOuterEdgeSatisfied_eq_wsatAt {D : ℕ} (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (eB : Fin sA ≃ Fin sB)
    (enum : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin D → Ed)
    (fe : Ed → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ edges → ∀ x y, acc e x y ↔ fe e x = y)
    (henum_mem : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D),
      enum u k ∈ wnbr edges left (left (u.1 : Ed)))
    (labU : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin sA) (labV : Fin nB → Fin sA)
    (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D) :
    UniqueGames.longCodeOuterEdgeSatisfied (R := sA) (D := D)
        { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
          uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => right (enum u k),
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV u k
      = wsatAt right acc (labU u) (fun b => eB (labV b)) (enum u k) := by
  have hmem : enum u k ∈ edges := wnbr_subset edges left _ (henum_mem u k)
  have hiff : (eB.symm (fe (enum u k) (labU u)) = labV (right (enum u k)))
      ↔ acc (enum u k) (labU u) (eB (labV (right (enum u k)))) := by
    rw [hfe _ hmem, Equiv.symm_apply_eq]
  show (if eB.symm (fe (enum u k) (labU u)) = labV (right (enum u k)) then (1 : ℝ) else 0)
      = if acc (enum u k) (labU u) (eB (labV (right (enum u k)))) then (1 : ℝ) else 0
  exact if_congr hiff rfl rfl

/-- **The regularized instance's value, slot by slot.**  The exact identity behind
`outerValue_eq_sum_wscoreAt`, stopped one step earlier — before the enumeration is summed — so that
an approximate enumeration can be plugged in. -/
lemma outerValue_eq_sum_wslot {D : ℕ} (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (eB : Fin sA ≃ Fin sB)
    (enum : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin D → Ed)
    (fe : Ed → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ edges → ∀ x y, acc e x y ↔ fe e x = y)
    (henum_mem : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D),
      enum u k ∈ wnbr edges left (left (u.1 : Ed)))
    (labU : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin sA) (labV : Fin nB → Fin sA) :
    UniqueGames.longCodeOuterValue (R := sA) (D := D)
        { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
          uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => right (enum u k),
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV
      = (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ∑ k, wsatAt right acc (labU u) (fun b => eB (labV b)) (enum u k))
        / (((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ)) := by
  classical
  rw [UniqueGames.longCodeOuterValue, Probability.avg]
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
      longCodeOuterEdgeSatisfied_eq_wsatAt edges left right mult acc eB enum fe hfebij hfe
        henum_mem labU labV u k
  · rw [Fintype.card_prod, card_copyType, Fintype.card_fin]
    push_cast
    ring

/-- **The two multiplicities cancel, without divisibility.**  The real-division counterpart of
`sum_wslotScore_eq`: `wdeg a * ((D : ℝ) / wdeg a) = D` holds outright when `wdeg a > 0`, and both
sides vanish when it is zero. -/
lemma sum_wslotScore_eq_real {D : ℕ} (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (lA : Fin nA → Fin sA) (lB : Fin nB → Fin sB) :
    ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
        ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
          * wscoreAt edges left mult right acc (left (u.1 : Ed)) (lA (left (u.1 : Ed))) lB
      = (D : ℝ) * ∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e := by
  classical
  rw [sum_over_copyType edges left mult
    (fun a => ((D : ℝ) / ((wdeg edges left mult a : ℕ) : ℝ))
      * wscoreAt edges left mult right acc a (lA a) lB)]
  have hterm : ∀ a : Fin nA, ((wdeg edges left mult a : ℕ) : ℝ)
      * (((D : ℝ) / ((wdeg edges left mult a : ℕ) : ℝ))
          * wscoreAt edges left mult right acc a (lA a) lB)
      = (D : ℝ) * wscoreAt edges left mult right acc a (lA a) lB := by
    intro a
    rcases Nat.eq_zero_or_pos (wdeg edges left mult a) with h | h
    · rw [wscoreAt_of_wdeg_eq_zero h, h]
      simp
    · have hne : ((wdeg edges left mult a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
      field_simp
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hterm a, ← Finset.mul_sum,
    sum_wscoreAt_eq]

/-- **The regularized instance's value, up to the enumeration error.**  Replacing the exact
enumeration by an approximate one costs `M / D`: each of the `M` copies contributes an error of at
most `M` to the numerator, and the numerator is divided by `M * D`. -/
lemma abs_outerValue_sub_sum_wscoreAt_le {D : ℕ} (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (eB : Fin sA ≃ Fin sB)
    (enum : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin D → Ed)
    (fe : Ed → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ edges → ∀ x y, acc e x y ↔ fe e x = y)
    (henum_mem : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D),
      enum u k ∈ wnbr edges left (left (u.1 : Ed)))
    (henum_approx : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (f : Ed → ℝ), (∀ x, |f x| ≤ 1) →
      |(∑ k, f (enum u k))
          - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
              * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x|
        ≤ ((∑ e ∈ edges, mult e : ℕ) : ℝ))
    (hM : 0 < ∑ e ∈ edges, mult e) (hD : 0 < D)
    (labU : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin sA) (labV : Fin nB → Fin sA) :
    |UniqueGames.longCodeOuterValue (R := sA) (D := D)
        { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
          uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => right (enum u k),
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV
      - (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u)
                (fun b => eB (labV b)))
        / (((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ))|
      ≤ ((∑ e ∈ edges, mult e : ℕ) : ℝ) / (D : ℝ) := by
  classical
  set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
  have hstep : ∀ u : Σ e : ↥edges, Fin (mult (e : Ed)),
      |(∑ k, wsatAt right acc (labU u) lB (enum u k))
        - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB|
        ≤ ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by
    intro u
    simp only [wscoreAt]
    exact henum_approx u (wsatAt right acc (labU u) lB) (fun x => abs_wsatAt_le_one _ _ _)
  have hnum := abs_sum_sub_le_card_mul
    (fun u : Σ e : ↥edges, Fin (mult (e : Ed)) =>
      ∑ k, wsatAt right acc (labU u) lB (enum u k))
    (fun u : Σ e : ↥edges, Fin (mult (e : Ed)) =>
      ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
        * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
    ((∑ e ∈ edges, mult e : ℕ) : ℝ) hstep
  rw [card_copyType] at hnum
  have hMR : (0 : ℝ) < ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by exact_mod_cast hM
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [outerValue_eq_sum_wslot edges left right mult acc eB enum fe hfebij hfe henum_mem labU labV,
    div_sub_div_same, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ)),
    div_le_div_iff₀ (by positivity) hDR]
  nlinarith [hnum, hDR, hMR]

/-- **Approximate regularization of a multiplicity-weighted unique game, at polynomial degree.**

The approximate counterpart of `exists_outer_of_weightedData`.  The construction is identical
except for the slot count: `D = M * (⌈1/η⌉ + 1)` instead of `M!`, which is polynomial in the total
multiplicity `M` and in `1/η`.  The `D` slots of a copy enumerate its vertex's incident edge list
*cyclically* rather than exactly evenly, and the two value transfers therefore acquire an additive
slack of `η`. -/
theorem exists_outer_of_weightedData_approx (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ (D : ℕ) (Gout : UniqueGames.LongCodeOuter.{0, 0} sA D), Nonempty Gout.U ∧ NeZero D ∧
      D ≤ (∑ e ∈ edges, mult e) * (⌈1 / eta⌉₊ + 1) ∧
      (∀ c : ℝ, (∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) →
        ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue Gout labU labV) ∧
      (∀ c : ℝ, (∀ lA lB, wvalue edges left right mult acc lA lB ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue Gout labU labV ≤ c + eta) := by
  classical
  set M : ℕ := ∑ e ∈ edges, mult e with hMdef
  set cc : ℕ := ⌈1 / eta⌉₊ + 1 with hccdef
  set D : ℕ := M * cc with hDdef
  have hccpos : 0 < cc := Nat.succ_pos _
  have hDpos : 0 < D := Nat.mul_pos hM hccpos
  have hslack : ((M : ℕ) : ℝ) / ((D : ℕ) : ℝ) ≤ eta := by
    rw [hDdef]
    refine weighted_slack_le hM hccpos heta (le_trans (Nat.le_ceil _) ?_)
    rw [hccdef]
    push_cast
    linarith
  -- an edge of positive multiplicity exists
  obtain ⟨e₀, he₀, hm₀⟩ : ∃ e ∈ edges, 0 < mult e := by
    by_contra hcon
    have hzero : M = 0 := Finset.sum_eq_zero fun e he => by
      by_contra hne
      exact hcon ⟨e, he, Nat.pos_of_ne_zero hne⟩
    omega
  obtain ⟨f₀, hf₀, hf₀1⟩ := huniq e₀ he₀
  have hb₀ : Function.Bijective f₀ := bijective_of_one_preimage hf₀1
  obtain ⟨eB⟩ : Nonempty (Fin sA ≃ Fin sB) := ⟨Equiv.ofBijective f₀ hb₀⟩
  have hpick : ∀ e : Ed, ∃ f : Fin sA → Fin sB, Function.Bijective f ∧
      (e ∈ edges → ∀ x y, acc e x y ↔ f x = y) := by
    intro e
    by_cases he : e ∈ edges
    · obtain ⟨f, hf, hf1⟩ := huniq e he
      exact ⟨f, bijective_of_one_preimage hf1, fun _ => hf⟩
    · exact ⟨f₀, hb₀, fun h => absurd h he⟩
  choose fe hfebij hfe using hpick
  have hUne : Nonempty (Σ e : ↥edges, Fin (mult (e : Ed))) := ⟨⟨⟨e₀, he₀⟩, ⟨0, hm₀⟩⟩⟩
  -- the approximate cyclic enumeration of each copy's edge list
  have henum : ∀ u : Σ e : ↥edges, Fin (mult (e : Ed)),
      ∃ g : Fin D → Ed,
        (∀ k, g k ∈ wnbr edges left (left (u.1 : Ed))) ∧
        ∀ f : Ed → ℝ, (∀ x, |f x| ≤ 1) →
          |(∑ k, f (g k))
              - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
                  * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x|
            ≤ ((M : ℕ) : ℝ) := by
    intro u
    have hmem : (u.1 : Ed) ∈ wnbr edges left (left (u.1 : Ed)) := mem_wnbr.mpr ⟨u.1.2, rfl⟩
    have hdpos : 0 < wdeg edges left mult (left (u.1 : Ed)) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := mult) (fun _ _ => Nat.zero_le _) hmem)
      exact u.2.pos
    obtain ⟨g, hg1, hg2⟩ :=
      exists_weighted_enum_approx (wnbr edges left (left (u.1 : Ed))) mult hdpos D
    refine ⟨g, hg1, fun f hf => le_trans (hg2 f hf) ?_⟩
    exact_mod_cast wdeg_le edges left mult (left (u.1 : Ed))
  choose enum henum_mem henum_approx using henum
  have hMR : (0 : ℝ) < ((M : ℕ) : ℝ) := by exact_mod_cast hM
  have hDR : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hcollapse : ∀ N : ℝ, ((D : ℝ) * N) / ((M : ℝ) * (D : ℝ)) = N / (M : ℝ) := by
    intro N
    field_simp
  refine ⟨D,
    { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
      uFintype := inferInstance, vFintype := inferInstance,
      edgeVertex := fun u k => right (enum u k),
      edgePerm := fun u k => (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm },
    hUne, ⟨hDpos.ne'⟩, le_of_eq hDdef, ?_, ?_⟩
  · -- completeness, up to the enumeration slack
    rintro c ⟨lA, lB, hc⟩
    refine ⟨fun u => lA (left (u.1 : Ed)), fun b => eB.symm (lB b), ?_⟩
    have habs := abs_outerValue_sub_sum_wscoreAt_le edges left right mult acc eB enum fe hfebij hfe
      henum_mem henum_approx hM hDpos (fun u => lA (left (u.1 : Ed))) (fun b => eB.symm (lB b))
    have hlB : (fun b => eB (eB.symm (lB b))) = lB := by
      funext b; exact eB.apply_symm_apply _
    rw [hlB, sum_wslotScore_eq_real edges left right mult acc lA lB, hcollapse] at habs
    have hle := (abs_le.mp habs).1
    have : wvalue edges left right mult acc lA lB
        = (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e) / (M : ℝ) := rfl
    rw [← this] at hle
    linarith [hslack, hc, hle]
  · -- soundness, up to the enumeration slack
    intro c hno labU labV
    have habs := abs_outerValue_sub_sum_wscoreAt_le edges left right mult acc eB enum fe hfebij hfe
      henum_mem henum_approx hM hDpos labU labV
    set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
    have hmax : ∀ a : Fin nA, ∃ l : Fin sA, ∀ l' : Fin sA,
        wscoreAt edges left mult right acc a l' lB
          ≤ wscoreAt edges left mult right acc a l lB := by
      intro a
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin sA))
        (fun l => wscoreAt edges left mult right acc a l lB)
        ⟨labU (Classical.choice hUne), Finset.mem_univ _⟩
      exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩
    choose lstar hlstar using hmax
    have hbound : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
        ≤ ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed))
                (lstar (left (u.1 : Ed))) lB :=
      Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hlstar (left (u.1 : Ed)) (labU u)) (by positivity)
    have hmain : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
          ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
        / ((M : ℝ) * (D : ℝ)) ≤ c := by
      refine le_trans (div_le_div_of_nonneg_right hbound (by positivity)) ?_
      rw [sum_wslotScore_eq_real edges left right mult acc lstar lB, hcollapse]
      exact hno lstar lB
    have hle := (abs_le.mp habs).2
    linarith [hslack, hmain, hle]

end

end UniqueGames.KhotODonnell
