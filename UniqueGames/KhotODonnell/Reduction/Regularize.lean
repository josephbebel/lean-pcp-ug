import UniqueGames.DKKMS.Statements
import UniqueGames.LongCode.OuterLabels

/-!
# Regularizing a bundled unique game into a left-regular outer instance

The Khot–O'Donnell reduction to Max-Cut-Gain takes a `UniqueGames.LongCodeOuter R D`: a
**left-regular** bipartite instance, in which every left vertex has exactly `D` edge slots and
`UniqueGames.longCodeOuterValue` averages uniformly over (left vertex, slot) pairs.  A
`UniqueGames.DKKMS.BundledGame` instead carries a `Finset` of edges and `Games.LabelCover.value`
averages uniformly over *edges*.  Off left-regularity these two averages differ, and this file
reconciles them.

## The construction

The representation separates the edge-indexed measure from the original vertex-indexed one:
`LongCodeOuter.U` is an arbitrary type and `edgeVertex : U → Fin D → V` may repeat.  Thus the
construction represents the multiplicities required by the edge average even though the input edge
relation is a `Finset`.

* `U := ↥Γ.edges`.  One copy of each left vertex per incident edge, so that the uniform measure on
  `U` pushes forward to the *degree-weighted* measure on left vertices — exactly the reweighting
  that turns a vertex average into an edge average.
* `D := (Nat.factorial Γ.edges.card)`, which every degree divides (`Nat.dvd_factorial`).  The `D`
  slots of a copy of `a` enumerate **all** of `a`'s incident edges, each `D / deg a` times
  (`exists_uniform_enum`).
* `edgePerm` comes from `IsUniqueGame = IsDTo1 1` via `bijective_of_one_preimage`, transported to
  `Equiv.Perm (Fin sA)` along `labelEquiv`, a bijection `Fin sA ≃ Fin sB` read off any one edge.

Soundness follows because every copy of `a` sees the same incident edge list.  Assigning different
labels to those copies cannot improve the maximum: one best label for `a` can be used on every
copy.  The duplication therefore preserves the optimum, and the value transfer of
`exists_outer_of_labelCover` is exact rather than an inequality.

## Main results

* `exists_uniform_fibers`, `exists_uniform_enum` — generic slot-enumeration lemmas.
* `bijective_of_one_preimage` — a `1`-to-`1` constraint's function is a bijection.
* `sum_scoreAt_eq_numSatisfied` — the score decomposition of `Games.LabelCover.numSatisfied`.
* `exists_outer_of_labelCover` — the construction, stated as a value transfer in both directions.
* `exists_outer_of_labelCover_approx` — the same at polynomial slot count, with an additive slack.
-/

namespace UniqueGames.KhotODonnell
open Games

open scoped BigOperators

noncomputable section

/-! ## Generic slot enumeration -/

/-- **A divisible number of slots can be split into equal fibers.**  If `d ∣ D` and `d > 0` there
is a map `Fin D → Fin d` all of whose fibers have size `D / d`, stated in the form in which it is
used: summing along it multiplies the sum by `D / d`. -/
lemma exists_uniform_fibers (D d : ℕ) (hd : 0 < d) (hdvd : d ∣ D) :
    ∃ σ : Fin D → Fin d, ∀ f : Fin d → ℝ,
      ∑ k, f (σ k) = ((D / d : ℕ) : ℝ) * ∑ j, f j := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : (d * m) / d = m := Nat.mul_div_cancel_left _ hd
  refine ⟨fun k => (finProdFinEquiv.symm k).1, fun f => ?_⟩
  rw [hm, ← Equiv.sum_comp (finProdFinEquiv (m := d) (n := m))
    (fun k => f ((finProdFinEquiv.symm k).1))]
  simp [Fintype.sum_prod_type, Finset.sum_const, ← Finset.sum_mul, mul_comm]

/-- **A nonempty finite set can be enumerated uniformly by `D` slots**, provided its cardinality
divides `D`.  This is the form the outer instance's `edgeVertex` field needs: a total map
`Fin D → α` landing in `s`, along which sums pick up a factor of `D / s.card`. -/
lemma exists_uniform_enum {α : Type*} (s : Finset α) (hs : s.Nonempty) (D : ℕ)
    (hdvd : s.card ∣ D) :
    ∃ g : Fin D → α, (∀ k, g k ∈ s) ∧ ∀ f : α → ℝ,
      ∑ k, f (g k) = ((D / s.card : ℕ) : ℝ) * ∑ x ∈ s, f x := by
  obtain ⟨σ, hσ⟩ := exists_uniform_fibers D s.card (Finset.card_pos.mpr hs) hdvd
  refine ⟨fun k => (s.equivFin.symm (σ k) : α), fun k => (s.equivFin.symm (σ k)).2, fun f => ?_⟩
  have hs' := hσ (fun j => f (s.equivFin.symm j : α))
  rw [hs', ← Finset.sum_coe_sort s f]
  congr 1
  exact Fintype.sum_equiv s.equivFin.symm _ _ (fun _ => rfl)

/-! ## Approximate slot enumeration

Exact uniform enumeration needs `d ∣ D` for every left degree `d` at once, and forcing that costs a
super-polynomial number of slots: `Nat.factorial` as used below, or — if one replaces the factorial
by `Nat.lcm` — Landau's function `e^{Θ(√(M log M))}`, since the degrees form a partition of the
total edge mass.  Exact uniformity is unattainable at polynomial degree.

The way out is to give up exactness.  The cyclic map `k ↦ k % d` spreads `D` slots over `d` targets
with every fibre within one slot of `D / d`, so the empirical distribution it induces differs from
the uniform one by at most `d / D` in total variation.  That is an additive error one can pay, and
it leaves `D` free to be polynomial in `d` and `1 / η`. -/

/-- Each `k % d = i` fibre of `Finset.range D` has at least `D / d` elements: the arithmetic
progression `i, i + d, i + 2d, …` supplies `D / d` of them. -/
lemma div_le_card_filter_mod (D d i : ℕ) (hd : 0 < d) (hi : i < d) :
    D / d ≤ ((Finset.range D).filter fun k => k % d = i).card := by
  classical
  have hkey : (Finset.range (D / d)).card
      ≤ ((Finset.range D).filter fun k => k % d = i).card := by
    refine Finset.card_le_card_of_injOn (fun j => i + j * d) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      simp only [Finset.mem_coe]
      have h1 : (j + 1) * d ≤ (D / d) * d := Nat.mul_le_mul_right d hj
      have h2 : (D / d) * d ≤ D := Nat.div_mul_le_self D d
      have h3 : j * d + d ≤ D := by
        rw [add_mul, one_mul] at h1
        exact le_trans h1 h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · calc i + j * d < d + j * d := by exact Nat.add_lt_add_right hi _
          _ = j * d + d := by ring
          _ ≤ D := h3
      · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    · intro a _ b _ hab
      have hab' : a * d = b * d := Nat.add_left_cancel hab
      exact Nat.eq_of_mul_eq_mul_right hd hab'
  simpa using hkey

/-- Each `k % d = i` fibre of `Finset.range D` has at most `D / d + 1` elements: `k ↦ k / d` is
injective on it and lands in `Finset.range (D / d + 1)`. -/
lemma card_filter_mod_le (D d i : ℕ) :
    ((Finset.range D).filter fun k => k % d = i).card ≤ D / d + 1 := by
  classical
  have hkey : ((Finset.range D).filter fun k => k % d = i).card
      ≤ (Finset.range (D / d + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun k => k / d) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_coe]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.le))
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have h1 : d * (a / d) + a % d = a := Nat.div_add_mod a d
      have h2 : d * (b / d) + b % d = b := Nat.div_add_mod b d
      have hab' : a / d = b / d := hab
      rw [hab', ha.2] at h1
      rw [hb.2] at h2
      exact h1.symm.trans h2
  simpa using hkey

/-- The floor of a natural division underestimates the real quotient. -/
lemma cast_natDiv_le_div (D d : ℕ) (hd : (0 : ℝ) < (d : ℝ)) :
    ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ hd]
  exact_mod_cast Nat.div_mul_le_self D d

/-- The floor of a natural division overestimates the real quotient by less than one. -/
lemma div_lt_cast_natDiv_add_one (D d : ℕ) (hd : (0 : ℝ) < (d : ℝ)) :
    (D : ℝ) / (d : ℝ) < ((D / d : ℕ) : ℝ) + 1 := by
  have hdn : 0 < d := by exact_mod_cast hd
  have hm : d * (D / d) + D % d = D := Nat.div_add_mod D d
  have hlt : D % d < d := Nat.mod_lt _ hdn
  have hnat : D < d * (D / d) + d := by linarith
  have hcast : (D : ℝ) < (d : ℝ) * ((D / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hnat
  rw [div_lt_iff₀ hd]
  nlinarith [hcast]

/-- **The cyclic fibres are uniform up to one slot.**  Combining the two counting bounds, the
`k % d = i` fibre of `Finset.range D` differs from the ideal size `D / d` by at most `1`. -/
lemma abs_card_filter_mod_sub_le (D d i : ℕ) (hd : 0 < d) (hi : i < d) :
    |((((Finset.range D).filter fun k => k % d = i).card : ℕ) : ℝ) - (D : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo : ((D / d : ℕ) : ℝ)
      ≤ ((((Finset.range D).filter fun k => k % d = i).card : ℕ) : ℝ) := by
    exact_mod_cast div_le_card_filter_mod D d i hd hi
  have hhi : ((((Finset.range D).filter fun k => k % d = i).card : ℕ) : ℝ)
      ≤ ((D / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_filter_mod_le D d i
  have h1 := cast_natDiv_le_div D d hd'
  have h2 := div_lt_cast_natDiv_add_one D d hd'
  rw [abs_le]
  constructor <;> linarith

/-- The same fibre count, taken inside `Fin D` instead of `Finset.range D`. -/
lemma card_filter_mod_fin (D d i : ℕ) :
    ((Finset.univ : Finset (Fin D)).filter fun k : Fin D => (k : ℕ) % d = i).card
      = ((Finset.range D).filter fun k => k % d = i).card := by
  classical
  simp only [Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if k % d = i then (1 : ℕ) else 0) D

/-- A weighted sum of coefficients each within `1` of a common value is within `d` of the
corresponding uniform sum, for weights bounded by `1` in absolute value. -/
lemma abs_sum_sub_smul_le {d : ℕ} (c : Fin d → ℝ) (t : ℝ) (F : Fin d → ℝ)
    (hc : ∀ i, |c i - t| ≤ 1) (hF : ∀ i, |F i| ≤ 1) :
    |(∑ i, c i * F i) - t * ∑ i, F i| ≤ (d : ℝ) := by
  have hrw : (∑ i, c i * F i) - t * ∑ i, F i = ∑ i : Fin d, (c i - t) * F i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
  rw [hrw]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ?_))
    (le_of_eq (by simp : (∑ _i : Fin d, (1 : ℝ)) = (d : ℝ)))
  rw [abs_mul]
  nlinarith [hc i, hF i, abs_nonneg (c i - t), abs_nonneg (F i)]

/-- **Approximately uniform fibres, at any slot count.**  For every `D` the cyclic map
`k ↦ k % d` spreads `Fin D` over `Fin d` well enough that summing along it approximates `D / d`
times the plain sum, with an additive error of at most `d` on functions bounded by `1`.

Dividing by `D`, this says the empirical distribution of `k ↦ k % d` is within `d / D` of uniform
in total variation — the price paid for dropping the divisibility hypothesis of
`exists_uniform_fibers`. -/
lemma exists_approx_fibers (D d : ℕ) (hd : 0 < d) :
    ∃ σ : Fin D → Fin d, ∀ F : Fin d → ℝ, (∀ i, |F i| ≤ 1) →
      |(∑ k, F (σ k)) - ((D : ℝ) / (d : ℝ)) * ∑ i, F i| ≤ (d : ℝ) := by
  classical
  refine ⟨fun k => ⟨(k : ℕ) % d, Nat.mod_lt _ hd⟩, fun F hF => ?_⟩
  set σ : Fin D → Fin d := fun k => ⟨(k : ℕ) % d, Nat.mod_lt _ hd⟩ with hσdef
  set c : Fin d → ℝ := fun i =>
    (((Finset.univ : Finset (Fin D)).filter fun k => σ k = i).card : ℝ) with hcdef
  have hsplit : ∑ k : Fin D, F (σ k) = ∑ i : Fin d, c i * F i := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun k (_ : k ∈ Finset.univ) => Finset.mem_univ (σ k))
      (fun k => F (σ k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2],
      Finset.sum_const, nsmul_eq_mul, hcdef]
  have hcard : ∀ i : Fin d, ((Finset.univ : Finset (Fin D)).filter fun k => σ k = i).card
      = ((Finset.range D).filter fun k => k % d = (i : ℕ)).card := by
    intro i
    rw [← card_filter_mod_fin D d (i : ℕ)]
    refine congrArg Finset.card
      (Finset.filter_congr (q := fun k : Fin D => (k : ℕ) % d = (i : ℕ)) fun k _ => ?_)
    simp [hσdef, Fin.ext_iff]
  have hc : ∀ i : Fin d, |c i - (D : ℝ) / (d : ℝ)| ≤ 1 := by
    intro i
    rw [hcdef]
    simp only [hcard i]
    exact abs_card_filter_mod_sub_le D d (i : ℕ) hd i.2
  rw [hsplit]
  exact abs_sum_sub_smul_le c ((D : ℝ) / (d : ℝ)) F hc hF

/-- **A nonempty finite set can be enumerated approximately uniformly by *any* number of slots.**
The approximate counterpart of `exists_uniform_enum`, with no divisibility hypothesis and an
additive error of `s.card` (i.e. `s.card / D` after normalizing by the slot count). -/
lemma exists_uniform_enum_approx {α : Type*} (s : Finset α) (hs : s.Nonempty) (D : ℕ) :
    ∃ g : Fin D → α, (∀ k, g k ∈ s) ∧ ∀ f : α → ℝ, (∀ x, |f x| ≤ 1) →
      |(∑ k, f (g k)) - ((D : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x| ≤ (s.card : ℝ) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_approx_fibers D s.card (Finset.card_pos.mpr hs)
  refine ⟨fun k => (s.equivFin.symm (σ k) : α), fun k => (s.equivFin.symm (σ k)).2, fun f hf => ?_⟩
  have hs' := hσ (fun j => f (s.equivFin.symm j : α)) (fun j => hf _)
  have hsum : ∑ j : Fin s.card, f (s.equivFin.symm j : α) = ∑ x ∈ s, f x := by
    rw [← Finset.sum_coe_sort s f]
    exact Fintype.sum_equiv s.equivFin.symm _ _ (fun _ => rfl)
  rwa [hsum] at hs'

/-- Two families whose terms are uniformly close have close sums. -/
lemma abs_sum_sub_le_card_mul {T : Type*} [Fintype T] (a b : T → ℝ) (B : ℝ)
    (h : ∀ t, |a t - b t| ≤ B) :
    |(∑ t, a t) - ∑ t, b t| ≤ (Fintype.card T : ℝ) * B := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h t) ?_
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The slack `M / D` is at most `η` once `D = M * (⌈1/η⌉ + 1)`.** -/
lemma weighted_slack_le {M cc : ℕ} (hM : 0 < M) (hcc : 0 < cc) {eta : ℝ} (heta : 0 < eta)
    (hle : 1 / eta ≤ (cc : ℝ)) : ((M : ℕ) : ℝ) / (((M * cc : ℕ)) : ℝ) ≤ eta := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hccR : (0 : ℝ) < (cc : ℝ) := by exact_mod_cast hcc
  rw [div_le_iff₀ heta] at hle
  rw [Nat.cast_mul, div_le_iff₀ (by positivity)]
  nlinarith [hMR, hle]

/-- **A `1`-to-`1` constraint's function is a bijection.**  `IsDTo1Constraint 1` says every label of
`Σ_B` has exactly one preimage, which is injectivity and surjectivity at once. -/
lemma bijective_of_one_preimage {LA LB : Type*} [Fintype LA] [DecidableEq LB] {f : LA → LB}
    (hf1 : ∀ b : LB, (Finset.univ.filter fun a => f a = b).card = 1) :
    Function.Bijective f := by
  classical
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hf1 (f x))
    have hx : x ∈ Finset.univ.filter fun a => f a = f x := by simp
    have hy : y ∈ Finset.univ.filter fun a => f a = f x := by simp [hxy]
    rw [ha, Finset.mem_singleton] at hx hy
    rw [hx, hy]
  · intro b
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hf1 b)
    have hmem : a ∈ Finset.univ.filter fun a => f a = b := by rw [ha]; simp
    exact ⟨a, (Finset.mem_filter.mp hmem).2⟩

/-! ## Degrees, neighbourhoods and per-vertex scores -/

variable {A B LA LB : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]

/-- The edges incident to a left vertex. -/
def nbr (Γ : LabelCover A B LA LB) (a : A) : Finset (A × B) :=
  Γ.edges.filter fun e => e.1 = a

lemma mem_nbr {Γ : LabelCover A B LA LB} {a : A} {e : A × B} :
    e ∈ nbr Γ a ↔ e ∈ Γ.edges ∧ e.1 = a := Finset.mem_filter

lemma nbr_subset (Γ : LabelCover A B LA LB) (a : A) : nbr Γ a ⊆ Γ.edges :=
  Finset.filter_subset _ _

lemma card_nbr_le (Γ : LabelCover A B LA LB) (a : A) : (nbr Γ a).card ≤ Γ.edges.card :=
  Finset.card_le_card (nbr_subset Γ a)

/-- The neighbourhoods partition the edge set. -/
lemma sum_nbr_eq_sum_edges (Γ : LabelCover A B LA LB) (h : A × B → ℝ) :
    ∑ a : A, ∑ e ∈ nbr Γ a, h e = ∑ e ∈ Γ.edges, h e :=
  Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ e.1) h

/-- Summing a function of the left endpoint over the edge *type* weights each left vertex by its
degree.  This is the reweighting the whole construction turns on. -/
lemma sum_over_edgeType (Γ : LabelCover A B LA LB) (g : A → ℝ) :
    ∑ u : ↥Γ.edges, g u.1.1 = ∑ a : A, ((nbr Γ a).card : ℝ) * g a := by
  rw [Finset.sum_coe_sort Γ.edges (fun e => g e.1), ← sum_nbr_eq_sum_edges Γ (fun e => g e.1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(mem_nbr.mp he).2], Finset.sum_const, nsmul_eq_mul]

/-- Satisfaction of one edge under a fixed left label. -/
def satAt (Γ : LabelCover A B LA LB) (l : LA) (lB : B → LB) (e : A × B) : ℝ :=
  if (l, lB e.2) ∈ Γ.constraint e then 1 else 0

lemma satAt_nonneg (Γ : LabelCover A B LA LB) (l : LA) (lB : B → LB) (e : A × B) :
    0 ≤ satAt Γ l lB e := by
  unfold satAt; split_ifs <;> norm_num

/-- The number of `a`'s incident edges satisfied by giving `a` the label `l`. -/
def scoreAt (Γ : LabelCover A B LA LB) (a : A) (l : LA) (lB : B → LB) : ℝ :=
  ∑ e ∈ nbr Γ a, satAt Γ l lB e

lemma scoreAt_nonneg (Γ : LabelCover A B LA LB) (a : A) (l : LA) (lB : B → LB) :
    0 ≤ scoreAt Γ a l lB :=
  Finset.sum_nonneg fun e _ => satAt_nonneg Γ l lB e

/-- A vertex of degree zero scores zero. -/
lemma scoreAt_of_card_eq_zero {Γ : LabelCover A B LA LB} {a : A} (h : (nbr Γ a).card = 0)
    (l : LA) (lB : B → LB) : scoreAt Γ a l lB = 0 := by
  rw [scoreAt, Finset.card_eq_zero.mp h, Finset.sum_empty]

/-- **The score decomposition of `numSatisfied`.**  Adding up each left vertex's score under its own
label recovers the total number of satisfied constraints. -/
lemma sum_scoreAt_eq_numSatisfied (Γ : LabelCover A B LA LB) (lA : A → LA) (lB : B → LB) :
    ∑ a : A, scoreAt Γ a (lA a) lB
      = ((Γ.numSatisfied ⟨lA, lB⟩ : ℕ) : ℝ) := by
  classical
  have hstep : ∀ a : A, scoreAt Γ a (lA a) lB
      = ∑ e ∈ nbr Γ a, (if (lA e.1, lB e.2) ∈ Γ.constraint e then (1 : ℝ) else 0) := by
    intro a
    refine Finset.sum_congr rfl fun e he => ?_
    rw [satAt, (mem_nbr.mp he).2]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hstep a,
    sum_nbr_eq_sum_edges Γ (fun e => if (lA e.1, lB e.2) ∈ Γ.constraint e then (1 : ℝ) else 0),
    Finset.sum_boole]
  rfl

/-! ## The regularized instance and its value

The construction is spelled out inline rather than through a `def` so that the structure's
projections reduce definitionally in the value computation below. -/

/-- **The regularized instance's value, in terms of per-vertex scores.**

Averaging over (copy, slot) pairs, a copy of `a` contributes `D / deg a` times each of `a`'s
incident edges, so the whole average is a degree-reweighted average of `scoreAt`. -/
lemma outerValue_eq_sum_scoreAt {nA nB sA sB D : ℕ}
    (Γ : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB))
    (eB : Fin sA ≃ Fin sB)
    (enum : ↥Γ.edges → Fin D → Fin nA × Fin nB)
    (fe : (Fin nA × Fin nB) → Fin sA → Fin sB)
    (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ Γ.edges → ∀ x y, (x, y) ∈ Γ.constraint e ↔ fe e x = y)
    (henum_mem : ∀ (u : ↥Γ.edges) (k : Fin D), enum u k ∈ nbr Γ u.1.1)
    (henum_sum : ∀ (u : ↥Γ.edges) (f : Fin nA × Fin nB → ℝ),
      ∑ k, f (enum u k) = ((D / (nbr Γ u.1.1).card : ℕ) : ℝ)
        * ∑ x ∈ nbr Γ u.1.1, f x)
    (labU : ↥Γ.edges → Fin sA) (labV : Fin nB → Fin sA) :
    UniqueGames.longCodeOuterValue
        (R := sA) (D := D)
        { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => (enum u k).2,
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV
      = (∑ u : ↥Γ.edges, ((D / (nbr Γ u.1.1).card : ℕ) : ℝ)
           * scoreAt Γ u.1.1 (labU u) (fun b => eB (labV b)))
        / ((Γ.edges.card : ℝ) * (D : ℝ)) := by
  classical
  have hsat : ∀ (u : ↥Γ.edges) (k : Fin D),
      UniqueGames.longCodeOuterEdgeSatisfied
        (R := sA) (D := D)
        { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => (enum u k).2,
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV u k
      = satAt Γ (labU u) (fun b => eB (labV b)) (enum u k) := by
    intro u k
    have hmem : enum u k ∈ Γ.edges := nbr_subset Γ _ (henum_mem u k)
    have hiff : (eB.symm (fe (enum u k) (labU u)) = labV ((enum u k).2))
        ↔ ((labU u, eB (labV ((enum u k).2))) ∈ Γ.constraint (enum u k)) := by
      rw [hfe _ hmem, Equiv.symm_apply_eq]
    show (if eB.symm (fe (enum u k) (labU u)) = labV ((enum u k).2) then (1 : ℝ) else 0)
        = if (labU u, eB (labV ((enum u k).2))) ∈ Γ.constraint (enum u k) then (1 : ℝ) else 0
    exact if_congr hiff rfl rfl
  rw [UniqueGames.longCodeOuterValue, Probability.avg]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hsat u k]
    exact henum_sum u (satAt Γ (labU u) (fun b => eB (labV b)))
  · simp [Fintype.card_prod, Fintype.card_coe]

/-- **Degree-reweighting collapses.**  Each left vertex is copied `deg a` times and each copy
enumerates `a`'s edge list `D / deg a` times, so the two multiplicities cancel and the total is
`D` times the number of satisfied constraints. -/
lemma sum_slotScore_eq {D : ℕ} (Γ : LabelCover A B LA LB)
    (hdvd : ∀ a : A, 0 < (nbr Γ a).card → (nbr Γ a).card ∣ D) (lA : A → LA) (lB : B → LB) :
    ∑ u : ↥Γ.edges, ((D / (nbr Γ u.1.1).card : ℕ) : ℝ)
        * scoreAt Γ u.1.1 (lA u.1.1) lB
      = (D : ℝ) * ((Γ.numSatisfied ⟨lA, lB⟩ : ℕ) : ℝ) := by
  classical
  rw [sum_over_edgeType Γ
    (fun a => ((D / (nbr Γ a).card : ℕ) : ℝ) * scoreAt Γ a (lA a) lB)]
  have hterm : ∀ a : A, ((nbr Γ a).card : ℝ)
      * (((D / (nbr Γ a).card : ℕ) : ℝ) * scoreAt Γ a (lA a) lB)
      = (D : ℝ) * scoreAt Γ a (lA a) lB := by
    intro a
    rcases Nat.eq_zero_or_pos (nbr Γ a).card with h | h
    · rw [scoreAt_of_card_eq_zero h, h]
      simp
    · have hc : ((nbr Γ a).card) * (D / (nbr Γ a).card) = D := Nat.mul_div_cancel' (hdvd a h)
      rw [← mul_assoc, ← Nat.cast_mul, hc]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hterm a, ← Finset.mul_sum,
    sum_scoreAt_eq_numSatisfied]

/-! ## The regularization theorem -/

/-- **Regularization of a unique game into a left-regular outer instance.**

The outer instance has one left vertex per *edge* — a copy of each left vertex for each edge it
carries — and `D = |E|!` slots, along which each copy enumerates its vertex's whole edge list.  The
value transfers exactly in both directions:

* **YES**: an assignment of value `≥ c` gives outer labelings of value `≥ c`, by labelling every
  copy of `a` with `a`'s label.
* **NO**: every pair of outer labelings has value at most the game's optimum, because the copies of
  `a` all see the same edge list, so replacing each copy's label by `a`'s best label only helps —
  and *that* labeling is an assignment of the original game. -/
theorem exists_outer_of_labelCover {nA nB sA sB : ℕ}
    (Γ : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB)) (huniq : Γ.IsUniqueGame) :
    ∃ (D : ℕ) (Gout : UniqueGames.LongCodeOuter.{0, 0} sA D), Nonempty Gout.U ∧ NeZero D ∧
      (∀ c : ℝ, (∃ x : Γ.Assignment, c ≤ Γ.value x) →
        ∃ labU labV, c ≤ UniqueGames.longCodeOuterValue Gout labU labV) ∧
      (∀ c : ℝ, (∀ x : Γ.Assignment, Γ.value x ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue Gout labU labV ≤ c) := by
  classical
  obtain ⟨e₀, he₀⟩ := Γ.edges_nonempty
  obtain ⟨f₀, hf₀, hf₀1⟩ := huniq e₀ he₀
  have hb₀ : Function.Bijective f₀ := bijective_of_one_preimage hf₀1
  obtain ⟨eB⟩ : Nonempty (Fin sA ≃ Fin sB) := ⟨Equiv.ofBijective f₀ hb₀⟩
  -- one bijection per edge, extended arbitrarily off the edge set
  have hpick : ∀ e : Fin nA × Fin nB, ∃ f : Fin sA → Fin sB, Function.Bijective f ∧
      (e ∈ Γ.edges → ∀ x y, (x, y) ∈ Γ.constraint e ↔ f x = y) := by
    intro e
    by_cases he : e ∈ Γ.edges
    · obtain ⟨f, hf, hf1⟩ := huniq e he
      exact ⟨f, bijective_of_one_preimage hf1, fun _ => hf⟩
    · exact ⟨f₀, hb₀, fun h => absurd h he⟩
  choose fe hfebij hfe using hpick
  -- the slot count, and the per-copy enumeration of its vertex's edge list
  have hDpos : 0 < (Nat.factorial Γ.edges.card) := Nat.factorial_pos _
  have hdvd : ∀ a : Fin nA, 0 < (nbr Γ a).card → (nbr Γ a).card ∣ (Nat.factorial Γ.edges.card) :=
    fun a h => Nat.dvd_factorial h (card_nbr_le Γ a)
  have henum : ∀ u : ↥Γ.edges, ∃ g : Fin (Nat.factorial Γ.edges.card) → Fin nA × Fin nB,
      (∀ k, g k ∈ nbr Γ u.1.1) ∧
      ∀ f : Fin nA × Fin nB → ℝ,
        ∑ k, f (g k) = (((Nat.factorial Γ.edges.card) / (nbr Γ u.1.1).card : ℕ) : ℝ) * ∑ x ∈ nbr Γ u.1.1, f x := by
    intro u
    have hne : (nbr Γ u.1.1).Nonempty := ⟨u.1, mem_nbr.mpr ⟨u.2, rfl⟩⟩
    exact exists_uniform_enum _ hne _ (hdvd _ (Finset.card_pos.mpr hne))
  choose enum henum_mem henum_sum using henum
  -- the arithmetic that turns the slot count into the edge count
  have hEpos : (0 : ℝ) < (Γ.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr Γ.edges_nonempty
  have hDR : (0 : ℝ) < ((Nat.factorial Γ.edges.card) : ℝ) := by exact_mod_cast hDpos
  have hcollapse : ∀ N : ℕ, (((Nat.factorial Γ.edges.card) : ℝ) * (N : ℝ))
      / ((Γ.edges.card : ℝ) * ((Nat.factorial Γ.edges.card) : ℝ)) = (N : ℝ) / (Γ.edges.card : ℝ) := by
    intro N
    field_simp
  refine ⟨(Nat.factorial Γ.edges.card),
    { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
      edgeVertex := fun u k => (enum u k).2,
      edgePerm := fun u k => (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm },
    ⟨⟨e₀, he₀⟩⟩, ⟨hDpos.ne'⟩, ?_, ?_⟩
  · -- completeness: label every copy of `a` with `a`'s label
    rintro c ⟨x, hx⟩
    refine ⟨fun u => x.labelA u.1.1, fun b => eB.symm (x.labelB b), ?_⟩
    rw [outerValue_eq_sum_scoreAt Γ eB enum fe hfebij hfe henum_mem henum_sum]
    have hlB : (fun b => eB (eB.symm (x.labelB b))) = x.labelB := by
      funext b; exact eB.apply_symm_apply _
    rw [hlB, sum_slotScore_eq Γ hdvd x.labelA x.labelB, hcollapse]
    exact hx
  · -- soundness: replace each copy's label by its vertex's best label
    intro c hno labU labV
    rw [outerValue_eq_sum_scoreAt Γ eB enum fe hfebij hfe henum_mem henum_sum]
    set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
    have hmax : ∀ a : Fin nA, ∃ l : Fin sA,
        ∀ l' : Fin sA, scoreAt Γ a l' lB ≤ scoreAt Γ a l lB := by
      intro a
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin sA))
        (fun l => scoreAt Γ a l lB) ⟨labU ⟨e₀, he₀⟩, Finset.mem_univ _⟩
      exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩
    choose lstar hlstar using hmax
    have hbound : (∑ u : ↥Γ.edges, (((Nat.factorial Γ.edges.card) / (nbr Γ u.1.1).card : ℕ) : ℝ)
          * scoreAt Γ u.1.1 (labU u) lB)
        ≤ ∑ u : ↥Γ.edges, (((Nat.factorial Γ.edges.card) / (nbr Γ u.1.1).card : ℕ) : ℝ)
          * scoreAt Γ u.1.1 (lstar u.1.1) lB :=
      Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hlstar u.1.1 (labU u)) (Nat.cast_nonneg _)
    refine le_trans (div_le_div_of_nonneg_right hbound ?_ ) ?_
    · positivity
    · rw [sum_slotScore_eq Γ hdvd lstar lB, hcollapse]
      exact hno ⟨lstar, lB⟩

/-! ## Approximate regularization at polynomial degree

The same trade as in `UniqueGames.KhotODonnell.Reduction.RegularizeWeighted`, for the
unweighted `LabelCover` construction: the factorial slot count exists only to make every degree
divide `D`, and dropping that requirement in favour of a cyclic enumeration costs an additive
`|E| / D` in the value transfer while making `D = |E| * (⌈1/η⌉ + 1)` polynomial. -/

/-- Satisfaction indicators are bounded by `1`. -/
lemma abs_satAt_le_one (Γ : LabelCover A B LA LB) (l : LA) (lB : B → LB) (e : A × B) :
    |satAt Γ l lB e| ≤ 1 := by
  unfold satAt; split_ifs <;> norm_num

/-- The outer edge-satisfaction indicator of the regularized instance is the satisfaction indicator
of the enumerated edge. -/
lemma longCodeOuterEdgeSatisfied_eq_satAt {nA nB sA sB D : ℕ}
    (Γ : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB)) (eB : Fin sA ≃ Fin sB)
    (enum : ↥Γ.edges → Fin D → Fin nA × Fin nB)
    (fe : (Fin nA × Fin nB) → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ Γ.edges → ∀ x y, (x, y) ∈ Γ.constraint e ↔ fe e x = y)
    (henum_mem : ∀ (u : ↥Γ.edges) (k : Fin D), enum u k ∈ nbr Γ u.1.1)
    (labU : ↥Γ.edges → Fin sA) (labV : Fin nB → Fin sA) (u : ↥Γ.edges) (k : Fin D) :
    UniqueGames.longCodeOuterEdgeSatisfied (R := sA) (D := D)
        { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => (enum u k).2,
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV u k
      = satAt Γ (labU u) (fun b => eB (labV b)) (enum u k) := by
  have hmem : enum u k ∈ Γ.edges := nbr_subset Γ _ (henum_mem u k)
  have hiff : (eB.symm (fe (enum u k) (labU u)) = labV ((enum u k).2))
      ↔ ((labU u, eB (labV ((enum u k).2))) ∈ Γ.constraint (enum u k)) := by
    rw [hfe _ hmem, Equiv.symm_apply_eq]
  show (if eB.symm (fe (enum u k) (labU u)) = labV ((enum u k).2) then (1 : ℝ) else 0)
      = if (labU u, eB (labV ((enum u k).2))) ∈ Γ.constraint (enum u k) then (1 : ℝ) else 0
  exact if_congr hiff rfl rfl

/-- **The regularized instance's value, slot by slot** — `outerValue_eq_sum_scoreAt` stopped one
step earlier, before the enumeration is summed. -/
lemma outerValue_eq_sum_slot {nA nB sA sB D : ℕ}
    (Γ : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB)) (eB : Fin sA ≃ Fin sB)
    (enum : ↥Γ.edges → Fin D → Fin nA × Fin nB)
    (fe : (Fin nA × Fin nB) → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ Γ.edges → ∀ x y, (x, y) ∈ Γ.constraint e ↔ fe e x = y)
    (henum_mem : ∀ (u : ↥Γ.edges) (k : Fin D), enum u k ∈ nbr Γ u.1.1)
    (labU : ↥Γ.edges → Fin sA) (labV : Fin nB → Fin sA) :
    UniqueGames.longCodeOuterValue (R := sA) (D := D)
        { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => (enum u k).2,
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV
      = (∑ u : ↥Γ.edges, ∑ k, satAt Γ (labU u) (fun b => eB (labV b)) (enum u k))
        / ((Γ.edges.card : ℝ) * (D : ℝ)) := by
  classical
  rw [UniqueGames.longCodeOuterValue, Probability.avg]
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
      longCodeOuterEdgeSatisfied_eq_satAt Γ eB enum fe hfebij hfe henum_mem labU labV u k
  · simp [Fintype.card_prod, Fintype.card_coe]

/-- **Degree-reweighting collapses, without divisibility** — the real-division counterpart of
`sum_slotScore_eq`. -/
lemma sum_slotScore_eq_real {D : ℕ} (Γ : LabelCover A B LA LB) (lA : A → LA) (lB : B → LB) :
    ∑ u : ↥Γ.edges, ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ)) * scoreAt Γ u.1.1 (lA u.1.1) lB
      = (D : ℝ) * ((Γ.numSatisfied ⟨lA, lB⟩ : ℕ) : ℝ) := by
  classical
  rw [sum_over_edgeType Γ (fun a => ((D : ℝ) / ((nbr Γ a).card : ℝ)) * scoreAt Γ a (lA a) lB)]
  have hterm : ∀ a : A, ((nbr Γ a).card : ℝ)
      * (((D : ℝ) / ((nbr Γ a).card : ℝ)) * scoreAt Γ a (lA a) lB)
      = (D : ℝ) * scoreAt Γ a (lA a) lB := by
    intro a
    rcases Nat.eq_zero_or_pos (nbr Γ a).card with h | h
    · rw [scoreAt_of_card_eq_zero h, h]
      simp
    · have hne : (((nbr Γ a).card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
      field_simp
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hterm a, ← Finset.mul_sum,
    sum_scoreAt_eq_numSatisfied]

/-- **The regularized instance's value, up to the enumeration error.** -/
lemma abs_outerValue_sub_sum_scoreAt_le {nA nB sA sB D : ℕ}
    (Γ : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB)) (eB : Fin sA ≃ Fin sB)
    (enum : ↥Γ.edges → Fin D → Fin nA × Fin nB)
    (fe : (Fin nA × Fin nB) → Fin sA → Fin sB) (hfebij : ∀ e, Function.Bijective (fe e))
    (hfe : ∀ e, e ∈ Γ.edges → ∀ x y, (x, y) ∈ Γ.constraint e ↔ fe e x = y)
    (henum_mem : ∀ (u : ↥Γ.edges) (k : Fin D), enum u k ∈ nbr Γ u.1.1)
    (henum_approx : ∀ (u : ↥Γ.edges) (f : Fin nA × Fin nB → ℝ), (∀ x, |f x| ≤ 1) →
      |(∑ k, f (enum u k)) - ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ)) * ∑ x ∈ nbr Γ u.1.1, f x|
        ≤ (Γ.edges.card : ℝ))
    (hD : 0 < D) (labU : ↥Γ.edges → Fin sA) (labV : Fin nB → Fin sA) :
    |UniqueGames.longCodeOuterValue (R := sA) (D := D)
        { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => (enum u k).2,
          edgePerm := fun u k =>
            (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm }
        labU labV
      - (∑ u : ↥Γ.edges, ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ))
            * scoreAt Γ u.1.1 (labU u) (fun b => eB (labV b)))
        / ((Γ.edges.card : ℝ) * (D : ℝ))|
      ≤ (Γ.edges.card : ℝ) / (D : ℝ) := by
  classical
  set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
  have hstep : ∀ u : ↥Γ.edges,
      |(∑ k, satAt Γ (labU u) lB (enum u k))
        - ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ)) * scoreAt Γ u.1.1 (labU u) lB|
        ≤ (Γ.edges.card : ℝ) := by
    intro u
    simp only [scoreAt]
    exact henum_approx u (satAt Γ (labU u) lB) (fun x => abs_satAt_le_one _ _ _ _)
  have hnum := abs_sum_sub_le_card_mul
    (fun u : ↥Γ.edges => ∑ k, satAt Γ (labU u) lB (enum u k))
    (fun u : ↥Γ.edges => ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ)) * scoreAt Γ u.1.1 (labU u) lB)
    ((Γ.edges.card : ℕ) : ℝ) hstep
  rw [Fintype.card_coe] at hnum
  have hEpos : (0 : ℝ) < (Γ.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr Γ.edges_nonempty
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [outerValue_eq_sum_slot Γ eB enum fe hfebij hfe henum_mem labU labV, div_sub_div_same,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < (Γ.edges.card : ℝ) * (D : ℝ)),
    div_le_div_iff₀ (by positivity) hDR]
  nlinarith [hnum, hDR, hEpos]

/-- **Approximate regularization of a unique game, at polynomial degree.**

The approximate counterpart of `exists_outer_of_labelCover`: `D = |E| * (⌈1/η⌉ + 1)` instead of
`|E|!`, each copy enumerating its vertex's edge list cyclically, and both value transfers carrying
an additive slack of `η`. -/
theorem exists_outer_of_labelCover_approx {nA nB sA sB : ℕ}
    (Γ : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB)) (huniq : Γ.IsUniqueGame)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ (D : ℕ) (Gout : UniqueGames.LongCodeOuter.{0, 0} sA D), Nonempty Gout.U ∧ NeZero D ∧
      D ≤ Γ.edges.card * (⌈1 / eta⌉₊ + 1) ∧
      (∀ c : ℝ, (∃ x : Γ.Assignment, c ≤ Γ.value x) →
        ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue Gout labU labV) ∧
      (∀ c : ℝ, (∀ x : Γ.Assignment, Γ.value x ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue Gout labU labV ≤ c + eta) := by
  classical
  set E : ℕ := Γ.edges.card with hEdef
  set cc : ℕ := ⌈1 / eta⌉₊ + 1 with hccdef
  set D : ℕ := E * cc with hDdef
  have hEpos : 0 < E := Finset.card_pos.mpr Γ.edges_nonempty
  have hccpos : 0 < cc := Nat.succ_pos _
  have hDpos : 0 < D := Nat.mul_pos hEpos hccpos
  have hslack : ((E : ℕ) : ℝ) / ((D : ℕ) : ℝ) ≤ eta := by
    rw [hDdef]
    refine weighted_slack_le hEpos hccpos heta (le_trans (Nat.le_ceil _) ?_)
    rw [hccdef]
    push_cast
    linarith
  obtain ⟨e₀, he₀⟩ := Γ.edges_nonempty
  obtain ⟨f₀, hf₀, hf₀1⟩ := huniq e₀ he₀
  have hb₀ : Function.Bijective f₀ := bijective_of_one_preimage hf₀1
  obtain ⟨eB⟩ : Nonempty (Fin sA ≃ Fin sB) := ⟨Equiv.ofBijective f₀ hb₀⟩
  have hpick : ∀ e : Fin nA × Fin nB, ∃ f : Fin sA → Fin sB, Function.Bijective f ∧
      (e ∈ Γ.edges → ∀ x y, (x, y) ∈ Γ.constraint e ↔ f x = y) := by
    intro e
    by_cases he : e ∈ Γ.edges
    · obtain ⟨f, hf, hf1⟩ := huniq e he
      exact ⟨f, bijective_of_one_preimage hf1, fun _ => hf⟩
    · exact ⟨f₀, hb₀, fun h => absurd h he⟩
  choose fe hfebij hfe using hpick
  have henum : ∀ u : ↥Γ.edges, ∃ g : Fin D → Fin nA × Fin nB,
      (∀ k, g k ∈ nbr Γ u.1.1) ∧
      ∀ f : Fin nA × Fin nB → ℝ, (∀ x, |f x| ≤ 1) →
        |(∑ k, f (g k)) - ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ)) * ∑ x ∈ nbr Γ u.1.1, f x|
          ≤ ((E : ℕ) : ℝ) := by
    intro u
    have hne : (nbr Γ u.1.1).Nonempty := ⟨u.1, mem_nbr.mpr ⟨u.2, rfl⟩⟩
    obtain ⟨g, hg1, hg2⟩ := exists_uniform_enum_approx (nbr Γ u.1.1) hne D
    refine ⟨g, hg1, fun f hf => le_trans (hg2 f hf) ?_⟩
    exact_mod_cast card_nbr_le Γ u.1.1
  choose enum henum_mem henum_approx using henum
  have hER : (0 : ℝ) < ((E : ℕ) : ℝ) := by exact_mod_cast hEpos
  have hDR : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hcollapse : ∀ N : ℝ, ((D : ℝ) * N) / ((E : ℝ) * (D : ℝ)) = N / (E : ℝ) := by
    intro N
    field_simp
  refine ⟨D,
    { U := ↥Γ.edges, V := Fin nB, uFintype := inferInstance, vFintype := inferInstance,
      edgeVertex := fun u k => (enum u k).2,
      edgePerm := fun u k => (Equiv.ofBijective (fe (enum u k)) (hfebij _)).trans eB.symm },
    ⟨⟨e₀, he₀⟩⟩, ⟨hDpos.ne'⟩, le_of_eq hDdef, ?_, ?_⟩
  · -- completeness, up to the enumeration slack
    rintro c ⟨x, hx⟩
    refine ⟨fun u => x.labelA u.1.1, fun b => eB.symm (x.labelB b), ?_⟩
    have habs := abs_outerValue_sub_sum_scoreAt_le Γ eB enum fe hfebij hfe henum_mem
      henum_approx hDpos (fun u => x.labelA u.1.1) (fun b => eB.symm (x.labelB b))
    have hlB : (fun b => eB (eB.symm (x.labelB b))) = x.labelB := by
      funext b; exact eB.apply_symm_apply _
    rw [hlB, sum_slotScore_eq_real Γ x.labelA x.labelB, hcollapse] at habs
    have hle := (abs_le.mp habs).1
    have hval : Γ.value x = ((Γ.numSatisfied ⟨x.labelA, x.labelB⟩ : ℕ) : ℝ) / (E : ℝ) := rfl
    rw [← hval] at hle
    linarith [hslack, hx, hle]
  · -- soundness, up to the enumeration slack
    intro c hno labU labV
    have habs := abs_outerValue_sub_sum_scoreAt_le Γ eB enum fe hfebij hfe henum_mem
      henum_approx hDpos labU labV
    set lB : Fin nB → Fin sB := fun b => eB (labV b) with hlBdef
    have hmax : ∀ a : Fin nA, ∃ l : Fin sA,
        ∀ l' : Fin sA, scoreAt Γ a l' lB ≤ scoreAt Γ a l lB := by
      intro a
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin sA))
        (fun l => scoreAt Γ a l lB) ⟨labU ⟨e₀, he₀⟩, Finset.mem_univ _⟩
      exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩
    choose lstar hlstar using hmax
    have hbound : (∑ u : ↥Γ.edges, ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ))
          * scoreAt Γ u.1.1 (labU u) lB)
        ≤ ∑ u : ↥Γ.edges, ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ))
          * scoreAt Γ u.1.1 (lstar u.1.1) lB :=
      Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hlstar u.1.1 (labU u)) (by positivity)
    have hmain : (∑ u : ↥Γ.edges, ((D : ℝ) / ((nbr Γ u.1.1).card : ℝ))
          * scoreAt Γ u.1.1 (labU u) lB) / ((E : ℝ) * (D : ℝ)) ≤ c := by
      refine le_trans (div_le_div_of_nonneg_right hbound (by positivity)) ?_
      rw [sum_slotScore_eq_real Γ lstar lB, hcollapse]
      exact hno ⟨lstar, lB⟩
    have hle := (abs_le.mp habs).2
    linarith [hslack, hmain, hle]

end

end UniqueGames.KhotODonnell
