import Hardness.BhangaleKhot.UGInstance

/-!
# Bhangale–Khot §5: Maximum Acyclic Subgraph

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (Theory of Computing 18, Article 5),
§5, which applies the strong-value Unique Games hardness to the Guruswami–Manokaran–Raghavendra
(GMR08) reduction to Maximum Acyclic Subgraph.

## Contents

* `WDigraph` — a weighted directed (multi)graph: a finite edge index with a probability weight
  and source/target maps.
* `WDigraph.fwdMass` — `Pr_{(a,b)}[O a < O b]` for an ordering `O` into any linear order.
* `WDigraph.valOrd` — the paper's `Val_t(O) = Pr[O a < O b] + ½ Pr[O a = O b]` for a
  `t`-ordering `O : V → Fin t`, and `WDigraph.valT` — `Val_t(H) = max_O Val_t(O)`.
* `WDigraph.masValue` — `Val(H)`, the maximum acyclic subgraph value, as the supremum over
  orderings `O : V → ℕ` of the forward mass (see the first formalization note below).
* `GMRGadget m η t` — the object of GMR08 Lemma 5.2; its existence is
  the Prop `GMRGadgetExists`, proved as `GMR.gmrGadgetExists`
  (module `Hardness.BhangaleKhot.GMR.Gadget`).
* `masGraph` — the reduction of the paper's Figure 2.
* `completeness` — Lemma 5.3.
* `GMRSoundness` — Lemma 5.4 (GMR08), a named Prop, proved as `GMR.gmrSoundness`
  (module `Hardness.BhangaleKhot.GMR.Soundness`).
* `theorem_1_4` — Theorem 1.4, composed from the two GMR08 results; with both proved it is
  `theorem_1_4_proved` (module `Hardness.BhangaleKhot.GMR.Theorem14`, which imports this file).

## Formalization notes

* **`Val(H)` via orderings.**  The paper defines `Val(H)` as the fraction (here: weight) of edges
  in a maximum acyclic subgraph.  An edge set is acyclic iff it is contained in the forward edges
  of some ordering of the vertices (topological sort), so `Val(H) = max_O Pr[O a < O b]`; we
  take that as the definition (`masValue`, orderings into `ℕ`).  Note that *self-loops* count
  `½` in `Val_t(O)` but `0` in `Val(H)`, and `𝒢` can have self-loops, so `Val(𝒢) ≥ Val_m(𝒪)`
  is not literally true; the paper's completeness proof only uses `Val(𝒢) ≥ Pr[𝒪 a < 𝒪 b]`,
  which is what `completeness` proves (for both `masValue` and `valOrd`).
* **Weighted UG.**  The paper picks `u ∈ A` uniformly and two neighbours `v₁, v₂` uniformly; for
  a weighted `UGInstance` we pick `u` by the left marginal of the edge distribution and the two
  edges independently from the conditional distribution given `u`: the pair `(e₁, e₂)` with a
  common left endpoint `u` has weight `w(e₁) w(e₂) / marg(u)` (`pairWeight`).  On left-regular
  uniform instances this is the paper's distribution.
* **Edges of `𝒢` as samples.**  `𝒢`'s edge index is the full random seed
  `(e₁, e₂, (a,b), ω)` with `ω i = (O_i, r_i, r'_i)`: an ordering `O_i ∼ 𝒟` and the two
  perturbation outcomes (`none` = keep, weight `1-ε`; `some k` = resample to `k`, weight
  `ε/m`).  The weight is the product of the per-stage weights, so `𝒢` is the paper's edge
  distribution (as a weighted multigraph).
-/

noncomputable section

namespace Hardness.BhangaleKhot

namespace MaxAcyclic

open scoped BigOperators

/-! ## Product-measure marginals -/

section Product

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]

/-- Expectation of a product function under a product weight. -/
theorem sum_pi_prod_mul_prod (w : S → ℝ) (f : ι → S → ℝ) :
    ∑ ω : ι → S, (∏ i, w (ω i)) * ∏ i, f i (ω i) = ∏ i, ∑ s, w s * f i s := by
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

/-- The product weight on `ι → S` is a probability weight. -/
theorem sum_pi_prod (w : S → ℝ) (hw : ∑ s, w s = 1) :
    ∑ ω : ι → S, ∏ i, w (ω i) = 1 := by
  have := sum_pi_prod_mul_prod (ι := ι) w (fun _ _ => 1)
  simpa [hw] using this

/-- One-coordinate marginal of a product weight. -/
theorem sum_pi_marg1 (w : S → ℝ) (hw : ∑ s, w s = 1) (j : ι) (F : S → ℝ) :
    ∑ ω : ι → S, (∏ i, w (ω i)) * F (ω j) = ∑ s, w s * F s := by
  have h := sum_pi_prod_mul_prod w (fun i s => if i = j then F s else 1)
  have hl : ∀ ω : ι → S, (∏ i, (fun i s => if i = j then F s else 1) i (ω i)) = F (ω j) := by
    intro ω
    simp [Finset.prod_ite_eq']
  have hr : ∀ i, ∑ s, w s * (fun i s => if i = j then F s else 1) i s
      = if i = j then ∑ s, w s * F s else 1 := by
    intro i
    by_cases hi : i = j <;> simp [hi, hw]
  simp only [hl, hr] at h
  rw [h, Finset.prod_ite_eq']
  simp

/-- Two-coordinate marginal of a product weight at distinct coordinates: independence. -/
theorem sum_pi_marg2 (w : S → ℝ) (hw : ∑ s, w s = 1) {j k : ι} (hjk : j ≠ k)
    (F G : S → ℝ) :
    ∑ ω : ι → S, (∏ i, w (ω i)) * (F (ω j) * G (ω k))
      = (∑ s, w s * F s) * ∑ s, w s * G s := by
  have h := sum_pi_prod_mul_prod w
    (fun i s => if i = j then F s else if i = k then G s else 1)
  have hl : ∀ ω : ι → S,
      (∏ i, (fun i s => if i = j then F s else if i = k then G s else 1) i (ω i))
        = F (ω j) * G (ω k) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
    rw [Finset.prod_eq_one]
    · simp [hjk.symm]
    · intro i hi
      have hik : i ≠ k := (Finset.mem_erase.1 hi).1
      have hij : i ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      simp [hij, hik]
  have hr : ∀ i, ∑ s, w s * (fun i s => if i = j then F s else if i = k then G s else 1) i s
      = if i = j then ∑ s, w s * F s else if i = k then ∑ s, w s * G s else 1 := by
    intro i
    by_cases hi : i = j
    · simp [hi]
    · by_cases hk : i = k <;> simp [hi, hk, hw]
  simp only [hl, hr] at h
  rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _
      (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
  rw [Finset.prod_eq_one]
  · simp [hjk.symm]
  · intro i hi
    have hik : i ≠ k := (Finset.mem_erase.1 hi).1
    have hij : i ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    simp [hij, hik]

end Product

/-! ## Counting ordered pairs in `Fin m` -/

/-- `#{(α, β) : α < β}` in `Fin m`, as a real: `2 S + m = m²`. -/
theorem two_mul_sum_lt_add (m : ℕ) :
    2 * (∑ α : Fin m, ∑ β : Fin m, if α < β then (1 : ℝ) else 0) + m = (m : ℝ) ^ 2 := by
  have hswap : (∑ α : Fin m, ∑ β : Fin m, if β < α then (1 : ℝ) else 0)
      = ∑ α : Fin m, ∑ β : Fin m, if α < β then (1 : ℝ) else 0 := Finset.sum_comm
  have hdiag : (∑ α : Fin m, ∑ β : Fin m, if α = β then (1 : ℝ) else 0) = m := by
    simp
  have hall : (∑ α : Fin m, ∑ β : Fin m,
      ((if α < β then (1 : ℝ) else 0) + (if β < α then 1 else 0) + (if α = β then 1 else 0)))
      = (m : ℝ) ^ 2 := by
    have : ∀ α β : Fin m,
        ((if α < β then (1 : ℝ) else 0) + (if β < α then 1 else 0) + (if α = β then 1 else 0))
          = 1 := by
      intro α β
      rcases lt_trichotomy α β with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    simp only [this]
    simp [sq]
  simp only [Finset.sum_add_distrib] at hall
  rw [hswap, hdiag] at hall
  linarith

/-- The probability that two independent uniform elements of `Fin m` are strictly increasing:
`(m choose 2)/m² = ½ - 1/(2m)`. -/
theorem sum_lt_div_sq {m : ℕ} (hm : m ≠ 0) :
    (∑ α : Fin m, ∑ β : Fin m, if α < β then (1 : ℝ) else 0) * ((1 / m) * (1 / m))
      = 1 / 2 - 1 / (2 * m) := by
  have h := two_mul_sum_lt_add m
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hS : (∑ α : Fin m, ∑ β : Fin m, if α < β then (1 : ℝ) else 0)
      = ((m : ℝ) ^ 2 - m) / 2 := by linarith
  rw [hS]
  field_simp

/-! ## Weighted directed graphs and orderings -/

/-- A **weighted directed (multi)graph** on `V`: a finite edge index `Ed` carrying a
probability weight, with source and target maps. -/
structure WDigraph (V Ed : Type*) [Fintype Ed] where
  /-- The probability of drawing an edge. -/
  weight : Ed → ℝ
  /-- The tail of an edge. -/
  src : Ed → V
  /-- The head of an edge. -/
  tgt : Ed → V
  weight_nonneg : ∀ e, 0 ≤ weight e
  weight_total : ∑ e, weight e = 1

namespace WDigraph

variable {V Ed : Type*} [Fintype Ed] (H : WDigraph V Ed)

/-- `Pr_{(a,b)}[O a < O b]`: the mass of edges an ordering `O` orients forwards. -/
def fwdMass {α : Type*} [LinearOrder α] (O : V → α) : ℝ :=
  ∑ e, H.weight e * if O (H.src e) < O (H.tgt e) then 1 else 0

/-- `Pr_{(a,b)}[O a = O b]`: the mass of edges an ordering `O` leaves tied. -/
def tieMass {α : Type*} [LinearOrder α] (O : V → α) : ℝ :=
  ∑ e, H.weight e * if O (H.src e) = O (H.tgt e) then 1 else 0

/-- **`Val_t(O)`** of a `t`-ordering: `Pr[O a < O b] + ½ Pr[O a = O b]`. -/
def valOrd {t : ℕ} (O : V → Fin t) : ℝ :=
  H.fwdMass O + 1 / 2 * H.tieMass O

/-- **`Val_t(H) = max_O Val_t(O)`** over `t`-orderings `O : V → [t]`. -/
def valT (t : ℕ) : ℝ :=
  ⨆ O : V → Fin t, H.valOrd O

/-- **`Val(H)`**, the maximum acyclic subgraph value: the largest edge mass oriented forwards
by an ordering of the vertices (an edge set is acyclic iff some ordering orients it forwards). -/
def masValue : ℝ :=
  ⨆ O : V → ℕ, H.fwdMass O

theorem fwdMass_nonneg {α : Type*} [LinearOrder α] (O : V → α) : 0 ≤ H.fwdMass O :=
  Finset.sum_nonneg fun e _ => mul_nonneg (H.weight_nonneg e) (by split <;> norm_num)

theorem tieMass_nonneg {α : Type*} [LinearOrder α] (O : V → α) : 0 ≤ H.tieMass O :=
  Finset.sum_nonneg fun e _ => mul_nonneg (H.weight_nonneg e) (by split <;> norm_num)

theorem fwdMass_le_one {α : Type*} [LinearOrder α] (O : V → α) : H.fwdMass O ≤ 1 := by
  rw [← H.weight_total]
  refine Finset.sum_le_sum fun e _ => ?_
  have := H.weight_nonneg e
  split <;> simp [this]

theorem tieMass_le_one {α : Type*} [LinearOrder α] (O : V → α) : H.tieMass O ≤ 1 := by
  rw [← H.weight_total]
  refine Finset.sum_le_sum fun e _ => ?_
  have := H.weight_nonneg e
  split <;> simp [this]

theorem bddAbove_valOrd (t : ℕ) : BddAbove (Set.range fun O : V → Fin t => H.valOrd O) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨O, rfl⟩
  have h1 := H.fwdMass_le_one O
  have h2 := H.tieMass_le_one O
  simp only [valOrd]
  linarith

theorem bddAbove_fwdMass : BddAbove (Set.range fun O : V → ℕ => H.fwdMass O) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨O, rfl⟩
  exact H.fwdMass_le_one O

theorem fwdMass_le_valOrd {t : ℕ} (O : V → Fin t) : H.fwdMass O ≤ H.valOrd O := by
  have := H.tieMass_nonneg O
  simp only [valOrd]
  linarith

theorem valOrd_le_valT {t : ℕ} (O : V → Fin t) : H.valOrd O ≤ H.valT t :=
  le_ciSup (H.bddAbove_valOrd t) O

theorem fwdMass_le_masValue (O : V → ℕ) : H.fwdMass O ≤ H.masValue :=
  le_ciSup H.bddAbove_fwdMass O

/-- A `t`-ordering's forward mass is a lower bound for `Val(H)`. -/
theorem fwdMass_fin_le_masValue {t : ℕ} (O : V → Fin t) : H.fwdMass O ≤ H.masValue := by
  have : H.fwdMass O = H.fwdMass (fun v => (O v : ℕ)) := by
    simp only [fwdMass, Fin.lt_def]
  rw [this]
  exact H.fwdMass_le_masValue _

end WDigraph

/-! ## The GMR08 gadget (Lemma 5.2) -/

/-- **The object of GMR08 Lemma 5.2**: a weighted DAG `H` on `[m]` (edge
weights `hw` on ordered pairs) together with a distribution `𝒟` (weights `dw`) on orderings
`O : [m] → [m]` such that
1. `Pr_{O∼𝒟}[O u = i] = 1/m` for all `u, i`;
2. `Pr_{O∼𝒟}[O a < O b] ≥ 1 - η` for every edge `a → b`;
3. `Val_t(H) ≤ ½ + η`. -/
structure GMRGadget (m : ℕ) (η : ℝ) (t : ℕ) where
  /-- Edge weights of `H` on ordered pairs `(a, b)`, i.e. on directed edges `a → b`. -/
  hw : Fin m × Fin m → ℝ
  hw_nonneg : ∀ p, 0 ≤ hw p
  hw_total : ∑ p, hw p = 1
  /-- `H` is acyclic: its support is oriented forwards by some ordering. -/
  acyclic : ∃ r : Fin m → ℕ, ∀ p, 0 < hw p → r p.1 < r p.2
  /-- The distribution `𝒟` on orderings `O : [m] → [m]`. -/
  dw : (Fin m → Fin m) → ℝ
  dw_nonneg : ∀ O, 0 ≤ dw O
  dw_total : ∑ O, dw O = 1
  /-- Property 1: uniform marginals. -/
  uniform : ∀ u i, ∑ O, dw O * (if O u = i then 1 else 0) = 1 / m
  /-- Property 2: every edge is oriented forwards with probability `≥ 1 - η`. -/
  forward : ∀ p, 0 < hw p → 1 - η ≤ ∑ O, dw O * (if O p.1 < O p.2 then 1 else 0)
  /-- Property 3: `Val_t(H) ≤ ½ + η`. -/
  valT_le : WDigraph.valT ⟨hw, Prod.fst, Prod.snd, hw_nonneg, hw_total⟩ t ≤ 1 / 2 + η

/-- **GMR08 Lemma 5.2** (proved as `GMR.gmrGadgetExists`): for every `η > 0` and positive
integer `t`, for every sufficiently large `m` such a gadget exists. -/
def GMRGadgetExists : Prop :=
  ∀ η : ℝ, 0 < η → ∀ t : ℕ, 0 < t → ∃ m₀ : ℕ, ∀ m ≥ m₀, Nonempty (GMRGadget m η t)

namespace GMRGadget

variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t)

theorem m_ne_zero (g : GMRGadget m η t) : m ≠ 0 := by
  rintro rfl
  have := g.hw_total
  simp at this

end GMRGadget

/-! ## The per-coordinate seed -/

/-- The per-coordinate random seed of the reduction: an ordering `O ∼ 𝒟` and the two
perturbation outcomes (`none`: keep the value; `some k`: resample it to `k`). -/
abbrev Seed (m : ℕ) := (Fin m → Fin m) × Option (Fin m) × Option (Fin m)

/-- The perturbation weight: keep with probability `1 - ε`, resample uniformly otherwise. -/
def noiseW (m : ℕ) (ε : ℝ) : Option (Fin m) → ℝ
  | none => 1 - ε
  | some _ => ε / m

/-- The weight of a per-coordinate seed. -/
def seedW {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t) (ε : ℝ) (s : Seed m) : ℝ :=
  g.dw s.1 * noiseW m ε s.2.1 * noiseW m ε s.2.2

/-- The perturbed `x`-coordinate `x̃_i` for the `H`-edge `p = (a, b)`. -/
abbrev xOf {m : ℕ} (p : Fin m × Fin m) (s : Seed m) : Fin m := s.2.1.getD (s.1 p.1)

/-- The perturbed `y`-coordinate `ỹ_i` for the `H`-edge `p = (a, b)`. -/
abbrev yOf {m : ℕ} (p : Fin m × Fin m) (s : Seed m) : Fin m := s.2.2.getD (s.1 p.2)

section Seed

variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t)

theorem noiseW_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (r : Option (Fin m)) :
    0 ≤ noiseW m ε r := by
  cases r with
  | none => simp [noiseW]; linarith
  | some _ => simp only [noiseW]; positivity

theorem sum_noiseW (hm : m ≠ 0) (ε : ℝ) : ∑ r, noiseW m ε r = 1 := by
  rw [Fintype.sum_option]
  simp only [noiseW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  field_simp
  ring

/-- Marginal of one perturbation: `Pr[r.getD z = α] = (1-ε)[z = α] + ε/m`. -/
theorem sum_noiseW_getD (ε : ℝ) (z α : Fin m) :
    ∑ r, noiseW m ε r * (if r.getD z = α then 1 else 0)
      = (1 - ε) * (if z = α then 1 else 0) + ε / m := by
  rw [Fintype.sum_option]
  simp [noiseW]

theorem seedW_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : Seed m) : 0 ≤ seedW g ε s :=
  mul_nonneg (mul_nonneg (g.dw_nonneg _) (noiseW_nonneg h0 h1 _)) (noiseW_nonneg h0 h1 _)

/-- A sum over seeds `(O, r, r')` is the iterated sum over its three components. -/
theorem sum_seed (F : Seed m → ℝ) :
    ∑ s, F s = ∑ O, ∑ r, ∑ r', F (O, r, r') := by
  simp only [Fintype.sum_prod_type]

theorem sum_seedW (ε : ℝ) : ∑ s, seedW g ε s = 1 := by
  have hm := g.m_ne_zero
  rw [sum_seed]
  simp only [seedW]
  have : ∀ O : Fin m → Fin m, ∑ r, ∑ r', g.dw O * noiseW m ε r * noiseW m ε r' = g.dw O := by
    intro O
    simp only [← Finset.mul_sum, sum_noiseW hm, mul_one]
  simp only [this, g.dw_total]

/-- **Uniform `x̃`-marginal**: `Pr[x̃_i = α] = 1/m` (property 1 plus perturbation). -/
theorem sum_seedW_xOf (ε : ℝ) (p : Fin m × Fin m) (α : Fin m) :
    ∑ s, seedW g ε s * (if xOf p s = α then 1 else 0) = 1 / m := by
  have hm := g.m_ne_zero
  rw [sum_seed]
  simp only [seedW, xOf]
  have : ∀ O : Fin m → Fin m, ∑ r, ∑ r', g.dw O * noiseW m ε r * noiseW m ε r'
        * (if r.getD (O p.1) = α then 1 else 0)
      = g.dw O * ((1 - ε) * (if O p.1 = α then 1 else 0) + ε / m) := by
    intro O
    rw [← sum_noiseW_getD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ∑ r', g.dw O * noiseW m ε r * noiseW m ε r' * (if r.getD (O p.1) = α then 1 else 0)
        = g.dw O * noiseW m ε r * (if r.getD (O p.1) = α then 1 else 0)
          * ∑ r', noiseW m ε r' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this, sum_noiseW hm]
    ring
  simp only [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hu := g.uniform p.1 α
  have h1 : ∑ O, g.dw O * ((1 - ε) * if O p.1 = α then (1 : ℝ) else 0)
      = (1 - ε) * ∑ O, g.dw O * (if O p.1 = α then 1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, hu, g.dw_total]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  field_simp
  ring

/-- **Uniform `ỹ`-marginal**: `Pr[ỹ_i = β] = 1/m`. -/
theorem sum_seedW_yOf (ε : ℝ) (p : Fin m × Fin m) (β : Fin m) :
    ∑ s, seedW g ε s * (if yOf p s = β then 1 else 0) = 1 / m := by
  have hm := g.m_ne_zero
  rw [sum_seed]
  simp only [seedW, yOf]
  have : ∀ O : Fin m → Fin m, ∑ r, ∑ r', g.dw O * noiseW m ε r * noiseW m ε r'
        * (if r'.getD (O p.2) = β then 1 else 0)
      = g.dw O * ((1 - ε) * (if O p.2 = β then 1 else 0) + ε / m) := by
    intro O
    have : ∀ r, ∑ r', g.dw O * noiseW m ε r * noiseW m ε r'
          * (if r'.getD (O p.2) = β then 1 else 0)
        = g.dw O * noiseW m ε r * ((1 - ε) * (if O p.2 = β then 1 else 0) + ε / m) := by
      intro r
      rw [← sum_noiseW_getD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, sum_noiseW hm, mul_one]
  simp only [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hu := g.uniform p.2 β
  have h1 : ∑ O, g.dw O * ((1 - ε) * if O p.2 = β then (1 : ℝ) else 0)
      = (1 - ε) * ∑ O, g.dw O * (if O p.2 = β then 1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, hu, g.dw_total]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  field_simp
  ring

/-- **Same coordinate**: `Pr[x̃_j < ỹ_j] ≥ (1-ε)² Pr_{O∼𝒟}[O a < O b]` (both kept). -/
theorem sum_seedW_lt_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (p : Fin m × Fin m) :
    (1 - ε) ^ 2 * ∑ O, g.dw O * (if O p.1 < O p.2 then 1 else 0)
      ≤ ∑ s, seedW g ε s * (if xOf p s < yOf p s then 1 else 0) := by
  rw [sum_seed, Finset.mul_sum]
  refine Finset.sum_le_sum fun O _ => ?_
  have hnn : ∀ r r', 0 ≤ seedW g ε (O, r, r') * (if xOf p (O, r, r') < yOf p (O, r, r')
      then (1 : ℝ) else 0) := fun r r' =>
    mul_nonneg (seedW_nonneg g h0 h1 _) (by split <;> norm_num)
  calc (1 - ε) ^ 2 * (g.dw O * if O p.1 < O p.2 then 1 else 0)
      = seedW g ε (O, none, none)
          * (if xOf p (O, none, none) < yOf p (O, none, none) then 1 else 0) := by
        simp only [seedW, noiseW, xOf, yOf, Option.getD_none]
        by_cases h : O p.1 < O p.2 <;> simp [h] <;> ring
    _ ≤ ∑ r', seedW g ε (O, none, r')
          * (if xOf p (O, none, r') < yOf p (O, none, r') then 1 else 0) :=
        Finset.single_le_sum (f := fun r' => seedW g ε (O, none, r')
          * (if xOf p (O, none, r') < yOf p (O, none, r') then 1 else 0))
          (fun r' _ => hnn _ r') (Finset.mem_univ _)
    _ ≤ ∑ r, ∑ r', seedW g ε (O, r, r')
          * (if xOf p (O, r, r') < yOf p (O, r, r') then 1 else 0) :=
        Finset.single_le_sum (f := fun r => ∑ r', seedW g ε (O, r, r')
          * (if xOf p (O, r, r') < yOf p (O, r, r') then 1 else 0))
          (fun r _ => Finset.sum_nonneg fun r' _ => hnn r r') (Finset.mem_univ _)

end Seed

/-- The `<`-indicator on `Fin m`, decomposed over the values. -/
theorem ite_lt_eq_sum {m : ℕ} (X Y : Fin m) :
    (if X < Y then (1 : ℝ) else 0) = ∑ α : Fin m, ∑ β : Fin m,
      (if α < β then (1 : ℝ) else 0) * ((if X = α then 1 else 0) * (if Y = β then 1 else 0)) := by
  simp [mul_ite, Finset.sum_ite_eq]

/-! ## The coordinate probability `Pr[x̃_j < ỹ_k]` -/

section Coord

variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t) {L : ℕ}

/-- `Pr[x̃_j < ỹ_k]` under the reduction's distribution of `(a,b)` and `(x̃, ỹ)`. -/
def coordProb (ε : ℝ) (j k : Fin L) : ℝ :=
  ∑ p, g.hw p * ∑ ω : Fin L → Seed m, (∏ i, seedW g ε (ω i))
    * if xOf p (ω j) < yOf p (ω k) then 1 else 0

/-- **Matching coordinates**: `Pr[x̃_j < ỹ_j] ≥ (1-ε)²(1-η)`. -/
theorem coordProb_self_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (j : Fin L) :
    (1 - ε) ^ 2 * (1 - η) ≤ coordProb g ε j j := by
  unfold coordProb
  have hsum := sum_seedW g ε
  calc (1 - ε) ^ 2 * (1 - η) = ∑ p, g.hw p * ((1 - ε) ^ 2 * (1 - η)) := by
        rw [← Finset.sum_mul, g.hw_total, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [sum_pi_marg1 (seedW g ε) hsum j (fun s => if xOf p s < yOf p s then 1 else 0)]
      rcases (g.hw_nonneg p).lt_or_eq with hp | hp
      · refine mul_le_mul_of_nonneg_left ?_ hp.le
        refine le_trans ?_ (sum_seedW_lt_ge g h0 h1 p)
        exact mul_le_mul_of_nonneg_left (g.forward p hp) (sq_nonneg _)
      · rw [← hp]; simp

/-- **Distinct coordinates**: `x̃_j` and `ỹ_k` are independent and uniform, so
`Pr[x̃_j < ỹ_k] = (m choose 2)/m² = ½ - 1/(2m)`. -/
theorem coordProb_ne {ε : ℝ} {j k : Fin L} (hjk : j ≠ k) :
    coordProb g ε j k = 1 / 2 - 1 / (2 * m) := by
  unfold coordProb
  have hsum := sum_seedW g ε
  have hinner : ∀ p, ∑ ω : Fin L → Seed m, (∏ i, seedW g ε (ω i))
      * (if xOf p (ω j) < yOf p (ω k) then 1 else 0) = 1 / 2 - 1 / (2 * m) := by
    intro p
    simp only [ite_lt_eq_sum (xOf p _) (yOf p _), Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← sum_lt_div_sq g.m_ne_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h2 := sum_pi_marg2 (seedW g ε) hsum hjk (fun s => if xOf p s = α then 1 else 0)
      (fun s => if yOf p s = β then 1 else 0)
    rw [sum_seedW_xOf, sum_seedW_yOf] at h2
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  simp only [hinner, ← Finset.sum_mul, g.hw_total, one_mul]

end Coord

/-! ## The reduction (Figure 2) -/

section Reduction

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

open Classical in
/-- The left-marginal mass of `u ∈ A`. -/
def margL (u : A) : ℝ :=
  ∑ e ∈ G.game.edges, if G.game.left e = u then G.game.weight e else 0

open Classical in
/-- The weight of the edge pair `(e₁, e₂)`: draw `e₁` (hence `u = left e₁` by the left
marginal), then `e₂` from the conditional distribution given `u`. -/
def pairWeight (e₁ e₂ : Ed) : ℝ :=
  if G.game.left e₁ = G.game.left e₂ then
    G.game.weight e₁ * G.game.weight e₂ / margL G (G.game.left e₁) else 0

theorem margL_nonneg (u : A) : 0 ≤ margL G u := by
  classical
  unfold margL
  exact Finset.sum_nonneg fun e he => by
    split
    · exact G.game.weight_nonneg e he
    · exact le_rfl

theorem pairWeight_nonneg {e₁ e₂ : Ed} (h₁ : e₁ ∈ G.game.edges) (h₂ : e₂ ∈ G.game.edges) :
    0 ≤ pairWeight G e₁ e₂ := by
  classical
  unfold pairWeight
  split
  · exact div_nonneg (mul_nonneg (G.game.weight_nonneg _ h₁) (G.game.weight_nonneg _ h₂))
      (margL_nonneg G _)
  · exact le_rfl

/-- Summing out `e₂` recovers the edge distribution of `e₁`. -/
theorem sum_pairWeight {e₁ : Ed} (h₁ : e₁ ∈ G.game.edges) :
    ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂ = G.game.weight e₁ := by
  classical
  have hsum : ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂
      = G.game.weight e₁ / margL G (G.game.left e₁) * margL G (G.game.left e₁) := by
    unfold pairWeight margL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases h : G.game.left e₁ = G.game.left e₂
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  rw [hsum]
  by_cases hM : margL G (G.game.left e₁) = 0
  · have hle : G.game.weight e₁ ≤ margL G (G.game.left e₁) := by
      unfold margL
      have := Finset.single_le_sum (f := fun e => if G.game.left e = G.game.left e₁
        then G.game.weight e else 0) (fun e he => by
          split
          · exact G.game.weight_nonneg e he
          · exact le_rfl) h₁
      simpa using this
    have h0 : G.game.weight e₁ = 0 :=
      le_antisymm (hM ▸ hle) (G.game.weight_nonneg _ h₁)
    rw [hM, h0]; simp
  · field_simp

/-- A positive pair weight forces a common left endpoint and positive edge weights. -/
theorem pos_of_pairWeight_pos {e₁ e₂ : Ed} (h₁ : e₁ ∈ G.game.edges) (h₂ : e₂ ∈ G.game.edges)
    (hp : 0 < pairWeight G e₁ e₂) :
    G.game.left e₁ = G.game.left e₂ ∧ 0 < G.game.weight e₁ ∧ 0 < G.game.weight e₂ := by
  classical
  unfold pairWeight at hp
  split at hp
  · rename_i h
    refine ⟨h, ?_, ?_⟩
    · rcases (G.game.weight_nonneg _ h₁).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hp; simp at hp
    · rcases (G.game.weight_nonneg _ h₂).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hp; simp at hp
  · exact absurd hp (lt_irrefl 0)

/-- The edge index of `𝒢`: the full random seed `(e₁, e₂, (a,b), ω)`. -/
abbrev MASEdge (m : ℕ) := G.game.edges × G.game.edges × (Fin m × Fin m) × (Fin L → Seed m)

theorem sum_masEdge {m : ℕ} (F : MASEdge G m → ℝ) :
    ∑ q, F q = ∑ e₁, ∑ e₂, ∑ p, ∑ ω, F (e₁, e₂, p, ω) := by
  simp only [Fintype.sum_prod_type]

variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t)

/-- **The reduction `𝒢`** (Figure 2): the weighted directed graph on `B × [m]^L` whose edge
`(e₁, e₂, (a,b), ω)` has weight `pairWeight e₁ e₂ · w_H(a,b) · ∏_i seedW(ω_i)` and goes
`(v₁, x̃ ∘ π₁) → (v₂, ỹ ∘ π₂)`, with `x̃_i = xOf (a,b) (ω i)`, `ỹ_i = yOf (a,b) (ω i)` and
`(x ∘ π)_i = x_{π(i)}`. -/
def masGraph (ε : Set.Icc (0 : ℝ) 1) : WDigraph (B × (Fin L → Fin m)) (MASEdge G m) where
  weight q := pairWeight G q.1 q.2.1 * g.hw q.2.2.1 * ∏ i, seedW g ε (q.2.2.2 i)
  src q := (G.game.right q.1, fun i => xOf q.2.2.1 (q.2.2.2 (G.perm q.1 i)))
  tgt q := (G.game.right q.2.1, fun i => yOf q.2.2.1 (q.2.2.2 (G.perm q.2.1 i)))
  weight_nonneg q :=
    mul_nonneg (mul_nonneg (pairWeight_nonneg G q.1.2 q.2.1.2) (g.hw_nonneg _))
      (Finset.prod_nonneg fun i _ => seedW_nonneg g ε.2.1 ε.2.2 _)
  weight_total := by
    rw [sum_masEdge]
    have hω : ∀ (e₁ e₂ : G.game.edges) (p : Fin m × Fin m),
        ∑ ω : Fin L → Seed m, pairWeight G e₁ e₂ * g.hw p * ∏ i, seedW g ε (ω i)
          = pairWeight G e₁ e₂ * g.hw p := by
      intro e₁ e₂ p
      rw [← Finset.mul_sum, sum_pi_prod _ (sum_seedW g ε), mul_one]
    simp only [hω, ← Finset.mul_sum, g.hw_total, mul_one]
    calc ∑ e₁ : G.game.edges, ∑ e₂ : G.game.edges, pairWeight G e₁ e₂
        = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂ := by
          simp only [Finset.sum_coe_sort G.game.edges]
          exact Finset.sum_coe_sort G.game.edges
            (fun e₁ => ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂)
      _ = ∑ e₁ ∈ G.game.edges, G.game.weight e₁ :=
          Finset.sum_congr rfl fun e₁ he₁ => sum_pairWeight G he₁
      _ = 1 := G.game.weight_total

/-- The ordering `𝒪(v, x) = x_{ℓ(v)}` induced by a labeling. -/
def masOrdering (c : G.Labeling) : B × (Fin L → Fin m) → Fin m :=
  fun v => v.2 (c.labelB v.1)

/-- The coordinate `π_e(ℓ(v))` that `𝒪` reads off the right endpoint `v` of `e`. -/
def readCoord (c : G.Labeling) (e : Ed) : Fin L :=
  G.perm e (c.labelB (G.game.right e))

/-- `Pr[𝒪 a < 𝒪 b]` in `𝒢`, as an average of coordinate probabilities over edge pairs. -/
theorem fwdMass_masOrdering (ε : Set.Icc (0 : ℝ) 1) (c : G.Labeling) :
    (masGraph G g ε).fwdMass (masOrdering G c)
      = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges,
          pairWeight G e₁ e₂ * coordProb g ε (readCoord G c e₁) (readCoord G c e₂) := by
  unfold WDigraph.fwdMass
  rw [sum_masEdge, ← Finset.sum_coe_sort G.game.edges]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [← Finset.sum_coe_sort G.game.edges]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  simp only [coordProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ω _ => ?_
  simp only [masGraph, masOrdering, readCoord]
  split_ifs with h <;> simp [h] <;> ring

end Reduction

/-! ## Completeness (Lemma 5.3) -/

section Completeness

/-- `(1-ε)² ≥ 1 - 2ε`, scaled by `1 - η ≥ 0`. -/
theorem one_sub_two_mul_le {ε η : ℝ} (hη : η ≤ 1) :
    (1 - 2 * ε) * (1 - η) ≤ (1 - ε) ^ 2 * (1 - η) :=
  mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (by linarith)

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)
variable {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t)

open Classical in
/-- The per-pair bound: `Pr[x̃ < ỹ | e₁, e₂] ≥ β + (α - β)·[u fully satisfied]`. -/
theorem pair_bound (ε : Set.Icc (0 : ℝ) 1) (hη : η ≤ 1)
    (hαβ : 1 / 2 - 1 / (2 * m) ≤ (1 - 2 * (ε : ℝ)) * (1 - η)) (c : G.Labeling)
    {e₁ e₂ : Ed} (h₁ : e₁ ∈ G.game.edges) (h₂ : e₂ ∈ G.game.edges) :
    pairWeight G e₁ e₂ * ((1 / 2 - 1 / (2 * m)) + ((1 - 2 * (ε : ℝ)) * (1 - η) - (1 / 2 - 1 / (2 * m)))
        * (if WeightedGame.FullySat G.game c (G.game.left e₁) then 1 else 0))
      ≤ pairWeight G e₁ e₂ * coordProb g ε (readCoord G c e₁) (readCoord G c e₂) := by
  rcases (pairWeight_nonneg G h₁ h₂).lt_or_eq with hp | hp
  · refine mul_le_mul_of_nonneg_left ?_ hp.le
    obtain ⟨hl, hw₁, hw₂⟩ := pos_of_pairWeight_pos G h₁ h₂ hp
    have hself : ∀ j : Fin L, (1 - 2 * (ε : ℝ)) * (1 - η) ≤ coordProb g ε j j := fun j =>
      (one_sub_two_mul_le hη).trans (coordProb_self_ge g ε.2.1 ε.2.2 j)
    split
    · rename_i hfull
      have hj : readCoord G c e₁ = readCoord G c e₂ := by
        unfold readCoord
        rw [G.perm_eq_of_fullySat h₁ hw₁ hfull, hl,
          G.perm_eq_of_fullySat h₂ hw₂ (hl ▸ hfull)]
      rw [hj]
      have := hself (readCoord G c e₂)
      linarith
    · by_cases hj : readCoord G c e₁ = readCoord G c e₂
      · rw [hj]
        have := hself (readCoord G c e₂)
        linarith
      · rw [coordProb_ne g hj]
        linarith
  · rw [← hp]; simp

/-- **Lemma 5.3 (Completeness).**  If the labeling `c` has `sval ≥ s` then the ordering
`𝒪(v, x) = x_{ℓ(v)}` orients forwards an edge mass of at least
`s(1-2ε)(1-η) + (1-s)(½ - 1/(2m))` of `𝒢`. -/
theorem fwdMass_ge (ε : Set.Icc (0 : ℝ) 1) (hη : η ≤ 1)
    (hαβ : 1 / 2 - 1 / (2 * m) ≤ (1 - 2 * (ε : ℝ)) * (1 - η)) (c : G.Labeling) {s : ℝ}
    (hs : s ≤ G.sval c) :
    s * ((1 - 2 * (ε : ℝ)) * (1 - η)) + (1 - s) * (1 / 2 - 1 / (2 * m))
      ≤ (masGraph G g ε).fwdMass (masOrdering G c) := by
  classical
  set α := (1 - 2 * (ε : ℝ)) * (1 - η)
  set β : ℝ := 1 / 2 - 1 / (2 * m)
  rw [fwdMass_masOrdering]
  have hlow : ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂
        * (β + (α - β) * (if WeightedGame.FullySat G.game c (G.game.left e₁) then 1 else 0))
      ≤ ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges,
          pairWeight G e₁ e₂ * coordProb g ε (readCoord G c e₁) (readCoord G c e₂) :=
    Finset.sum_le_sum fun e₁ h₁ => Finset.sum_le_sum fun e₂ h₂ =>
      pair_bound G g ε hη hαβ c h₁ h₂
  have heq : ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂
        * (β + (α - β) * (if WeightedGame.FullySat G.game c (G.game.left e₁) then 1 else 0))
      = β + (α - β) * G.sval c := by
    have h1 : ∀ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, pairWeight G e₁ e₂
        * (β + (α - β) * (if WeightedGame.FullySat G.game c (G.game.left e₁) then 1 else 0))
        = G.game.weight e₁ * β + (α - β) * (G.game.weight e₁
          * (if WeightedGame.FullySat G.game c (G.game.left e₁) then 1 else 0)) := by
      intro e₁ h₁
      rw [← Finset.sum_mul, sum_pairWeight G h₁]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
      G.game.weight_total, ← Finset.mul_sum]
    simp only [UGInstance.sval, WeightedGame.strongValue, UniqueGames.DKKMS.wexp]
    ring
  have hαβ' : 0 ≤ α - β := by linarith
  have : (α - β) * s ≤ (α - β) * G.sval c := mul_le_mul_of_nonneg_left hs hαβ'
  linarith

/-- **Lemma 5.3**, for the paper's `Val_m(𝒪)`. -/
theorem completeness_valOrd (ε : Set.Icc (0 : ℝ) 1) (hη : η ≤ 1)
    (hαβ : 1 / 2 - 1 / (2 * m) ≤ (1 - 2 * (ε : ℝ)) * (1 - η)) (c : G.Labeling) {s : ℝ}
    (hs : s ≤ G.sval c) :
    s * ((1 - 2 * (ε : ℝ)) * (1 - η)) + (1 - s) * (1 / 2 - 1 / (2 * m))
      ≤ (masGraph G g ε).valOrd (masOrdering G c) :=
  (fwdMass_ge G g ε hη hαβ c hs).trans (WDigraph.fwdMass_le_valOrd _ _)

/-- **Lemma 5.3**, for `Val_m(𝒢)`. -/
theorem completeness_valT (ε : Set.Icc (0 : ℝ) 1) (hη : η ≤ 1)
    (hαβ : 1 / 2 - 1 / (2 * m) ≤ (1 - 2 * (ε : ℝ)) * (1 - η)) (c : G.Labeling) {s : ℝ}
    (hs : s ≤ G.sval c) :
    s * ((1 - 2 * (ε : ℝ)) * (1 - η)) + (1 - s) * (1 / 2 - 1 / (2 * m))
      ≤ (masGraph G g ε).valT m :=
  (completeness_valOrd G g ε hη hαβ c hs).trans (WDigraph.valOrd_le_valT _ _)

/-- **Lemma 5.3 (Completeness)**, for the maximum acyclic subgraph value `Val(𝒢)`. -/
theorem completeness (ε : Set.Icc (0 : ℝ) 1) (hη : η ≤ 1)
    (hαβ : 1 / 2 - 1 / (2 * m) ≤ (1 - 2 * (ε : ℝ)) * (1 - η)) (c : G.Labeling) {s : ℝ}
    (hs : s ≤ G.sval c) :
    s * ((1 - 2 * (ε : ℝ)) * (1 - η)) + (1 - s) * (1 / 2 - 1 / (2 * m))
      ≤ (masGraph G g ε).masValue :=
  (fwdMass_ge G g ε hη hαβ c hs).trans (WDigraph.fwdMass_fin_le_masValue _ _)

end Completeness

/-! ## Soundness (Lemma 5.4) and Theorem 1.4 -/

/-- **GMR08 soundness (Lemma 5.4)**, proved as `GMR.gmrSoundness`.  If `val(G) ≤ δ` then
`Val(𝒢) ≤ ½ + η + o_t(1) + δ'` with `δ' → 0` as `δ → 0`.  Quantified form: for every noise
`ε > 0`, every `η > 0` and every slack `ζ > 0` (absorbing `o_t(1) + δ'`), for all large enough
`t`, for every gadget of Lemma 5.2 with parameters `(m, η, t)` there is `δ > 0` such that every
Unique Games instance with `val ≤ δ` yields `Val(𝒢) ≤ ½ + η + ζ`.  (This is implied by the
paper's form; `t₀` may depend on `ε, η, ζ` and `δ` on the gadget.) -/
def GMRSoundness : Prop :=
  ∀ ε : Set.Icc (0 : ℝ) 1, 0 < (ε : ℝ) → ∀ η : ℝ, 0 < η → ∀ ζ : ℝ, 0 < ζ →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (m : ℕ) (g : GMRGadget m η t), ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B Ed : Type) (L : ℕ) (G : UGInstance A B Ed L),
        (∀ c, G.val c ≤ δ) → (masGraph G g ε).masValue ≤ 1 / 2 + η + ζ

/-- The final parameter arithmetic of Theorem 1.4. -/
theorem final_arith {e s α β : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hs0 : 1 / 2 - e / 8 ≤ s)
    (hα : 1 - 3 * e / 8 ≤ α) (hβ0 : 1 / 2 - e / 8 ≤ β) (hβ1 : β ≤ 1 / 2) :
    3 / 4 - 3 * e / 8 ≤ s * α + (1 - s) * β := by
  have hs : 0 ≤ 1 / 2 - e / 8 := by linarith
  have hd : 1 / 2 - 3 * e / 8 ≤ α - β := by linarith
  have hd0 : 0 ≤ 1 / 2 - 3 * e / 8 := by linarith
  have h := mul_le_mul hs0 hd hd0 (hs.trans hs0)
  nlinarith

theorem alpha_ge (e : ℝ) :
    1 - 3 * e / 8 ≤ (1 - 2 * (e / 8)) * (1 - e / 8) := by
  nlinarith [sq_nonneg e]

theorem beta_ge {e : ℝ} {m : ℕ} (he0 : 0 < e) (hm : 4 / e ≤ m) :
    1 / 2 - e / 8 ≤ 1 / 2 - 1 / (2 * m) := by
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have : 4 ≤ (m : ℝ) * e := by rwa [div_le_iff₀ he0] at hm
  have h : 1 / (2 * (m : ℝ)) ≤ e / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Theorem 1.4** (from Lemmas 5.2–5.4): for every `ε' > 0` there are parameters
`(ε, η, t, m, H, 𝒟, δ)` such that for every Unique Games instance `G`,
* `sval(G) ≥ ½ - δ` implies `Val(𝒢) ≥ ¾ - ε'`, and
* `val(G) ≤ δ` implies `Val(𝒢) ≤ ½ + ε'`.
The GMR08 results (gadget existence and soundness) are hypotheses here, discharged in
`theorem_1_4_proved`; completeness is Lemma 5.3, proved above. -/
theorem theorem_1_4 (hGad : GMRGadgetExists) (hSnd : GMRSoundness) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ (ε : Set.Icc (0 : ℝ) 1) (η : ℝ) (t m : ℕ) (g : GMRGadget m η t) (δ : ℝ), 0 < δ ∧
      ∀ (A B Ed : Type) (L : ℕ) (G : UGInstance A B Ed L),
        ((∃ c, 1 / 2 - δ ≤ G.sval c) → 3 / 4 - ε' ≤ (masGraph G g ε).masValue) ∧
        ((∀ c, G.val c ≤ δ) → (masGraph G g ε).masValue ≤ 1 / 2 + ε') := by
  set e := min ε' 1 with he
  have he0 : 0 < e := lt_min hε' one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε' := min_le_left _ _
  let ε : Set.Icc (0 : ℝ) 1 := ⟨e / 8, by positivity, by linarith⟩
  have hεpos : 0 < (ε : ℝ) := by show 0 < e / 8; positivity
  obtain ⟨t₀, ht₀⟩ := hSnd ε hεpos (e / 8) (by positivity) (e / 2) (by positivity)
  obtain ⟨m₀, hm₀⟩ := hGad (e / 8) (by positivity) (max t₀ 1) (by omega)
  let m := max m₀ ⌈4 / e⌉₊
  obtain ⟨g⟩ := hm₀ m (le_max_left _ _)
  obtain ⟨δ₀, hδ₀, hsnd⟩ := ht₀ (max t₀ 1) (le_max_left _ _) m g
  have hm4 : 4 / e ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right m₀ ⌈4 / e⌉₊)
  have hβ0 := beta_ge he0 hm4
  have hβ1 : 1 / 2 - 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    have : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
    linarith
  have hα := alpha_ge e
  refine ⟨ε, e / 8, max t₀ 1, m, g, min δ₀ (e / 8), lt_min hδ₀ (by positivity), ?_⟩
  intro A B Ed L G
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hαβ : 1 / 2 - 1 / (2 * (m : ℝ)) ≤ (1 - 2 * (ε : ℝ)) * (1 - e / 8) := by
      show _ ≤ (1 - 2 * (e / 8)) * (1 - e / 8)
      linarith
    have h := completeness G g ε (by linarith) hαβ c hc
    have hs0 : 1 / 2 - e / 8 ≤ 1 / 2 - min δ₀ (e / 8) := by
      have := min_le_right δ₀ (e / 8); linarith
    have := final_arith he0 he1 hs0 hα hβ0 hβ1
    have hεv : (ε : ℝ) = e / 8 := rfl
    rw [hεv] at h
    linarith
  · intro hval
    have := hsnd A B Ed L G fun c => (hval c).trans (min_le_left _ _)
    linarith

end MaxAcyclic

end Hardness.BhangaleKhot
