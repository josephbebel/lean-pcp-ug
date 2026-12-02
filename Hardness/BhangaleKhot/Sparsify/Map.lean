import Hardness.BhangaleKhot.Poly.Target
import Hardness.BhangaleKhot.Sparsify.Prob
import Hardness.IndependentSet

/-!
# The [AKS11] post-processing: weighted graph → bounded-degree graph, as an explicit map

The post-processing theorem of [AKS11] (Austrin–Khot–Safra, Section 4), written as an explicit
function of the input instance and a coin string.

Input: a binary `WeightedTupleInstance` `T` (the AKS weighted graph `T.toWGraph`, natural vertex
multiplicities `vmult` and constraint multiplicities `cmult`) and a coin string.
Output: a `UniqueGames.DKKMS.BundledGraph` (unweighted, loopless, maximum degree `≤ Dmax`).

**Step 1 (blow-up, [AKS11] §4, "Removing vertex and edge weights").**  Vertex `v` becomes
`copies v = K · vmult v + 1` copies, `K = R · nV` (the `+1` keeps every vertex present, so that
every edge of `T` is realizable; it perturbs vertex fractions by `≤ nV / (K Σ vmult) ≤ 1/R`).  The
edge distribution of the blown-up graph `G₀'` is: pick a constraint `c` with probability
`cmult c / Σ cmult`, then a uniform copy of each endpoint.  It is **not** materialized (that
would need exponentially large common denominators); it is sampled directly.

**Step 2 (sparsification).**  `nSamples = dRate · N` independent samples, `N` the number of
copies.  A sample is a block of three uniform `bitsPer`-bit numbers `(x₀, x₁, x₂)`: the
constraint is `units[x₀ mod Σ cmult]` (`units` lists `c` exactly `cmult c` times), and the copies
are `x₁ mod copies a`, `x₂ mod copies b`.  Reducing a `bitsPer`-bit number mod `n ≤ 2^(bitsPer-7)`
is within a factor `1 ± 2⁻⁷` of uniform (`Sparsify.probU_mod_mem_ge'`).  Samples whose two
copies coincide are dropped (the output is loopless).

**Step 3 (bounded degree).**  A copy is *bad* when more than `Dmax` proper samples touch it; every
edge at a bad copy is deleted.

Finally the copies are numbered by `finSigmaFinEquiv` and a two-vertex gadget edge `(N, N+1)` is
added, so the edge set is never empty (a `BundledGraph` requires that).

Deterministic properties proved here: loopless, maximum degree `≤ Dmax` (for `1 ≤ Dmax`), and
completeness (an independent set of `T` of weight `a` gives one of density `≥ a (1 - 3/R)` for
**every** coin string).  The probabilistic soundness is in
`Hardness.BhangaleKhot.Sparsify.Correct` and `Hardness.BhangaleKhot.Sparsify.Sound`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open Finset UniqueGames.DKKMS BhangaleKhot.Poly.Apps

/-! ## Target predicates: bounded-degree unweighted graphs -/

/-- Degree of `v`: the number of (ordered) edges at `v`.  This is at least the number of
neighbours, so bounding it bounds the degree in the usual sense. -/
def gdeg (G : BundledGraph) (v : Fin G.n) : ℕ := (G.edges.filter fun e => e.1 = v ∨ e.2 = v).card

/-- No self-loops. -/
def Loopless (G : BundledGraph) : Prop := ∀ e ∈ G.edges, e.1 ≠ e.2

/-- Maximum degree at most `D`. -/
def MaxDegLE (D : ℕ) (G : BundledGraph) : Prop := ∀ v, gdeg G v ≤ D

/-- **Target YES**: a loopless graph of maximum degree `≤ D` with an independent set of density
`≥ a`. -/
def ISDegYes (D : ℕ) (a : ℝ) (G : BundledGraph) : Prop :=
  Loopless G ∧ MaxDegLE D G ∧ Hardness.GapISYes a G

/-- **Target NO**: a loopless graph of maximum degree `≤ D` all of whose independent sets have
density `≤ b`. -/
def ISDegNo (D : ℕ) (b : ℝ) (G : BundledGraph) : Prop :=
  Loopless G ∧ MaxDegLE D G ∧ Hardness.GapISNo b G

/-- Source YES: a binary instance with an independent set of weight at least `a`. -/
def IndepWeightYes (a : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = 2, ∃ S : Finset (Fin T.nV),
    (T.toWGraph hk).IsIndependent S ∧ a ≤ (T.toWGraph hk).vertexWeight S

/-! ## Parameters and the blow-up -/

/-- Parameters of the post-processing: blow-up constant `R`, samples per copy `dRate`, degree cap
`Dmax`. -/
structure Params where
  R : ℕ
  dRate : ℕ
  Dmax : ℕ

variable (P : Params) (T : WeightedTupleInstance)

/-- The blow-up factor `K = R · nV`. -/
def blowK : ℕ := P.R * T.nV

/-- The number of copies of `v` in the blow-up: `copies v = K · vmult v + 1`. -/
def copies (v : Fin T.nV) : ℕ := blowK P T * T.vmult v + 1

theorem copies_pos (v : Fin T.nV) : 0 < copies P T v := Nat.succ_pos _

/-- The vertices of the blown-up graph: pairs of a vertex `v` and a copy index `< copies v`. -/
abbrev Copy := Σ v : Fin T.nV, Fin (copies P T v)

/-- `N`, the total number of copies. -/
def nCopies : ℕ := ∑ v, copies P T v

theorem card_copy : Fintype.card (Copy P T) = nCopies P T := by
  simp [Copy, nCopies]

theorem nCopies_pos : 0 < nCopies P T := by
  have := T.nV_pos
  unfold nCopies
  exact Finset.sum_pos (fun v _ => copies_pos P T v) ⟨⟨0, this⟩, mem_univ _⟩

/-- `Σ cmult`, the total constraint multiplicity. -/
def ctot : ℕ := ∑ c, T.cmult c

theorem ctot_pos : 0 < ctot T := T.ctotal_pos

/-- Each constraint `c`, listed `cmult c` times. -/
def units : List (Fin T.nC) :=
  (List.finRange T.nC).flatMap fun c => List.replicate (T.cmult c) c

theorem length_units : (units T).length = ctot T := by
  unfold units ctot
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact (Fin.sum_univ_def _).symm

theorem count_units (c : Fin T.nC) : (units T).count c = T.cmult c := by
  unfold units
  rw [List.count_flatMap]
  have : (List.count c ∘ fun c' => List.replicate (T.cmult c') c')
      = fun c' => if c' = c then T.cmult c else 0 := by
    funext c'; simp only [Function.comp, List.count_replicate]; split_ifs <;> simp_all [beq_iff_eq]
  rw [this, ← Fin.sum_univ_def]
  simp

theorem mem_units {c : Fin T.nC} (h : c ∈ units T) : 0 < T.cmult c := by
  unfold units at h
  obtain ⟨c', -, hc'⟩ := List.mem_flatMap.1 h
  obtain ⟨hpos, rfl⟩ := List.mem_replicate.1 hc'
  exact Nat.pos_of_ne_zero hpos

/-- The constraint selected by a number `x`: `units[x mod Σ cmult]`. -/
def selC (x : ℕ) : Fin T.nC :=
  (units T)[x % ctot T]'(by rw [length_units]; exact Nat.mod_lt _ (ctot_pos T))

theorem selC_cmult_pos (x : ℕ) : 0 < T.cmult (selC T x) :=
  mem_units T (List.getElem_mem _)

/-- Bits per uniform number: enough that `n ≤ 2^(bitsPer - 7)` for every modulus used. -/
def bitsPer : ℕ := ctot T + nCopies P T + 7

/-- One sample: a block of three uniform `bitsPer`-bit numbers (constraint, first copy, second
copy). -/
abbrev Block := Fin 3 → Fin (2 ^ bitsPer P T)

/-- The number of samples, `nSamples = dRate · N`. -/
def nSamples : ℕ := P.dRate * nCopies P T

/-- The number of coins, `nSamples · 3 · bitsPer`. -/
def nCoins : ℕ := nSamples P T * 3 * bitsPer P T

/-- The coins: one block per sample. -/
abbrev Coins := Fin (nSamples P T) → Block P T

variable {T}

/-- The ordered pair of copies drawn by a block. -/
def sample (hk : T.k = 2) (b : Block P T) : Copy P T × Copy P T :=
  (⟨T.vtx (selC T (b 0)) (WeightedTupleInstance.slot0 hk),
      ⟨(b 1).val % copies P T (T.vtx (selC T (b 0)) (WeightedTupleInstance.slot0 hk)),
        Nat.mod_lt _ (copies_pos _ _ _)⟩⟩,
    ⟨T.vtx (selC T (b 0)) (WeightedTupleInstance.slot1 hk),
      ⟨(b 2).val % copies P T (T.vtx (selC T (b 0)) (WeightedTupleInstance.slot1 hk)),
        Nat.mod_lt _ (copies_pos _ _ _)⟩⟩)

/-- A sample is proper when its copies differ. -/
def Proper (q : Copy P T × Copy P T) : Prop := q.1 ≠ q.2

/-- A proper sample touching `u`. -/
def Hits (u : Copy P T) (q : Copy P T × Copy P T) : Prop := q.1 ≠ q.2 ∧ (q.1 = u ∨ q.2 = u)

open Classical in
/-- The sample degree of `u`: the number of samples that are proper and touch `u`. -/
def deg2 (hk : T.k = 2) (ω : Coins P T) (u : Copy P T) : ℕ :=
  (univ.filter fun t => Hits P u (sample P hk (ω t))).card

/-- `u` is bad: more than `Dmax` proper samples touch it. -/
def Bad (hk : T.k = 2) (ω : Coins P T) (u : Copy P T) : Prop := P.Dmax < deg2 P hk ω u

open Classical in
/-- `G₂`: the set of proper samples (as ordered pairs of copies). -/
def edges2 (hk : T.k = 2) (ω : Coins P T) : Finset (Copy P T × Copy P T) :=
  (univ.image fun t => sample P hk (ω t)).filter fun q => q.1 ≠ q.2

open Classical in
/-- `G₃`: the proper samples avoiding bad copies. -/
def edges3 (hk : T.k = 2) (ω : Coins P T) : Finset (Copy P T × Copy P T) :=
  (edges2 P hk ω).filter fun q => ¬ Bad P hk ω q.1 ∧ ¬ Bad P hk ω q.2

/-- `S` is independent in the edge set `E`: no pair in `E` has both copies in `S`. -/
def IndepIn (E : Finset (Copy P T × Copy P T)) (S : Finset (Copy P T)) : Prop :=
  ∀ q ∈ E, ¬ (q.1 ∈ S ∧ q.2 ∈ S)

/-! ## The output graph -/

/-- The numbering `Copy ≃ Fin N` of the copies (`finSigmaFinEquiv`). -/
def copyEquiv : Copy P T ≃ Fin (nCopies P T) := finSigmaFinEquiv

/-- Copies, as vertices of the output (the last two vertices are the gadget). -/
def vOf (u : Copy P T) : Fin (nCopies P T + 2) := Fin.castAdd 2 (copyEquiv P u)

theorem vOf_injective : Function.Injective (vOf (P := P) (T := T)) := by
  intro u v h
  exact (copyEquiv P).injective (Fin.castAdd_injective _ _ h)

/-- The gadget edge `(N, N+1)`. -/
def gadget : Fin (nCopies P T + 2) × Fin (nCopies P T + 2) :=
  (Fin.natAdd (nCopies P T) 0, Fin.natAdd (nCopies P T) 1)

open Classical in
/-- The output edge set: the gadget edge together with the edges of `G₃`, renumbered by `vOf`. -/
def outEdges (hk : T.k = 2) (ω : Coins P T) :
    Finset (Fin (nCopies P T + 2) × Fin (nCopies P T + 2)) :=
  insert (gadget P) ((edges3 P hk ω).image fun q => (vOf P q.1, vOf P q.2))

/-- **The output graph** on `N + 2` vertices, with edge set `outEdges`. -/
def outGraph (hk : T.k = 2) (ω : Coins P T) : BundledGraph where
  n := nCopies P T + 2
  edges := outEdges P hk ω
  edges_nonempty := ⟨_, mem_insert_self _ _⟩

theorem mem_outEdges {hk : T.k = 2} {ω : Coins P T} {e} :
    e ∈ outEdges P hk ω ↔ e = gadget P ∨ ∃ q ∈ edges3 P hk ω, (vOf P q.1, vOf P q.2) = e := by
  classical
  unfold outEdges
  rw [mem_insert, mem_image]

/-! ## Deterministic properties -/

theorem gadget_ne : (gadget P (T := T)).1 ≠ (gadget P).2 := by
  simp [gadget, Fin.ext_iff]

theorem vOf_ne_gadget (u : Copy P T) (i : Fin 2) : vOf P u ≠ Fin.natAdd (nCopies P T) i := by
  intro h
  have := congrArg Fin.val h
  simp [vOf] at this
  have h2 := ((copyEquiv P) u).2
  omega

theorem outGraph_loopless (hk : T.k = 2) (ω : Coins P T) : Loopless (outGraph P hk ω) := by
  classical
  intro e he
  rcases (mem_outEdges P).1 he with h | ⟨q, hq, h⟩
  · rw [h]; exact gadget_ne P
  · rw [← h]
    have hq2 : q ∈ edges2 P hk ω := (mem_filter.1 hq).1
    have hne : q.1 ≠ q.2 := (mem_filter.1 hq2).2
    exact fun h => hne (vOf_injective P h)

theorem card_filter_le_card_of {α : Type*} (s t : Finset α) (p : α → Prop) [DecidablePred p]
    (h : ∀ e ∈ s, p e → e ∈ t) : (s.filter p).card ≤ t.card :=
  card_le_card fun e he => h e (mem_filter.1 he).1 (mem_filter.1 he).2

theorem vOf_val_lt (u : Copy P T) : (vOf P u).val < nCopies P T := ((copyEquiv P) u).2

open Classical in
/-- Degree of a copy in `G₃` is at most its sample degree, which is `≤ Dmax` when it is not bad
(and a bad copy has no edges); a gadget vertex has degree `1`. -/
theorem outEdges_deg (hk : T.k = 2) (ω : Coins P T) (hD : 1 ≤ P.Dmax)
    (v : Fin (nCopies P T + 2)) :
    ((outEdges P hk ω).filter fun e => e.1 = v ∨ e.2 = v).card ≤ P.Dmax := by
  by_cases hv : v.val < nCopies P T
  · -- a copy
    set u := (copyEquiv P).symm ⟨v.val, hv⟩
    have hvu : v = vOf P u := by
      apply Fin.ext; simp [vOf, u]
    by_cases hb : Bad P hk ω u
    · have hnone : ∀ e ∈ outEdges P hk ω, e ∈ (∅ : Finset (Fin (nCopies P T + 2) ×
          Fin (nCopies P T + 2))) ∨ ¬ (e.1 = v ∨ e.2 = v) := by
        intro e he
        right
        intro hev
        rcases (mem_outEdges P).1 he with h | ⟨q, hq, h⟩
        · rw [h] at hev
          rcases hev with h1 | h1
          · exact vOf_ne_gadget P u 0 (hvu ▸ h1).symm
          · exact vOf_ne_gadget P u 1 (hvu ▸ h1).symm
        · rw [← h] at hev
          obtain ⟨-, hb1, hb2⟩ := (mem_filter.1 hq)
          rcases hev with h1 | h1
          · exact hb1 (vOf_injective P (h1.trans hvu) ▸ hb)
          · exact hb2 (vOf_injective P (h1.trans hvu) ▸ hb)
      refine (card_filter_le_card_of _ ∅ _ fun e he hev => ?_).trans (by simp)
      rcases hnone e he with h | h
      · exact h
      · exact absurd hev h
    · refine (card_filter_le_card_of _ ((univ.filter fun t => Hits P u (sample P hk (ω t))).image
            fun t => (vOf P (sample P hk (ω t)).1, vOf P (sample P hk (ω t)).2)) _
          fun e he hev => ?_).trans ?_
      · rcases (mem_outEdges P).1 he with h | ⟨q, hq, h⟩
        · exfalso
          rw [h] at hev
          rcases hev with h1 | h1
          · exact vOf_ne_gadget P u 0 (hvu ▸ h1).symm
          · exact vOf_ne_gadget P u 1 (hvu ▸ h1).symm
        · rw [← h] at hev ⊢
          have hq2 := (mem_filter.1 hq).1
          obtain ⟨hqi, hne⟩ := mem_filter.1 hq2
          obtain ⟨t, -, rfl⟩ := mem_image.1 hqi
          refine mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, hne, ?_⟩, rfl⟩
          rcases hev with h1 | h1
          · exact Or.inl (vOf_injective P (h1.trans hvu))
          · exact Or.inr (vOf_injective P (h1.trans hvu))
      · refine card_image_le.trans ?_
        have : (univ.filter fun t => Hits P u (sample P hk (ω t))).card = deg2 P hk ω u := by
          unfold deg2; congr
        rw [this]
        exact not_lt.1 hb
  · -- a gadget vertex: only the gadget edge
    refine (card_filter_le_card_of _ {gadget P} _ fun e he hev => ?_).trans
      (by rw [card_singleton]; exact hD)
    rcases (mem_outEdges P).1 he with h | ⟨q, -, h⟩
    · exact mem_singleton.2 h
    · exfalso
      rw [← h] at hev
      rcases hev with h1 | h1
      · have := vOf_val_lt P q.1
        rw [show vOf P q.1 = v from h1] at this
        exact hv this
      · have := vOf_val_lt P q.2
        rw [show vOf P q.2 = v from h1] at this
        exact hv this

theorem outGraph_maxDeg (hk : T.k = 2) (ω : Coins P T) (hD : 1 ≤ P.Dmax) :
    MaxDegLE P.Dmax (outGraph P hk ω) :=
  fun v => outEdges_deg P hk ω hD v

/-- **Completeness (deterministic).**  If `S` is independent in `T` (no positive-multiplicity
constraint inside `S`) with `vw(S) ≥ a`, then for every coin string the copies of `S` together
with one gadget vertex are independent in the output, of density `≥ a (1 - 3/R)`. -/
theorem outGraph_yes (hk : T.k = 2) (ω : Coins P T) (hR : 3 ≤ P.R) {a : ℝ}
    {S : Finset (Fin T.nV)} (hS : (T.toWGraph hk).IsIndependent S)
    (hw : a ≤ (T.toWGraph hk).vertexWeight S) :
    Hardness.GapISYes (a * (1 - 3 / P.R)) (outGraph P hk ω) := by
  classical
  set SC : Finset (Copy P T) := S.sigma fun v => (univ : Finset (Fin (copies P T v)))
  set I : Finset (Fin (nCopies P T + 2)) :=
    insert (Fin.natAdd (nCopies P T) 0) (SC.map ⟨vOf P, vOf_injective P⟩)
  have hSind := (WeightedTupleInstance.toWGraph_isIndependent_iff hk S).1 hS
  have hmemI : ∀ u : Copy P T, vOf P u ∈ I → u.1 ∈ S := by
    intro u hu
    rcases mem_insert.1 hu with h | h
    · exact absurd h (vOf_ne_gadget P u 0)
    · obtain ⟨u', hu', he⟩ := mem_map.1 h
      have : u' = u := vOf_injective P he
      subst this
      exact (mem_sigma.1 hu').1
  refine ⟨I, ?_, ?_⟩
  · intro e he hboth
    rcases (mem_outEdges P).1 he with h | ⟨q, hq, h⟩
    · rw [h] at hboth
      rcases mem_insert.1 hboth.2 with h1 | h1
      · have := congrArg Fin.val h1; simp [gadget] at this
      · obtain ⟨u', -, he'⟩ := mem_map.1 h1
        exact vOf_ne_gadget P u' 1 he'
    · rw [← h] at hboth
      have hq2 := (mem_filter.1 hq).1
      obtain ⟨hqi, -⟩ := mem_filter.1 hq2
      obtain ⟨t, -, rfl⟩ := mem_image.1 hqi
      exact hSind _ (selC_cmult_pos T _) ⟨hmemI _ hboth.1, hmemI _ hboth.2⟩
  · -- size
    have hcardI : (I.card : ℝ) = (∑ v ∈ S, copies P T v : ℕ) + 1 := by
      have hnot : Fin.natAdd (nCopies P T) 0 ∉ SC.map ⟨vOf P, vOf_injective P⟩ := by
        intro h
        obtain ⟨u', -, he'⟩ := mem_map.1 h
        exact vOf_ne_gadget P u' 0 he'
      rw [card_insert_of_notMem hnot, card_map, card_sigma]
      simp
    change a * (1 - 3 / (P.R : ℝ)) * ((nCopies P T + 2 : ℕ) : ℝ) ≤ (I.card : ℝ)
    rw [hcardI]
    set V := ∑ v, T.vmult v with hV
    have hVpos : (1 : ℝ) ≤ V := by exact_mod_cast T.vtotal_pos
    have hnV : (1 : ℝ) ≤ T.nV := by exact_mod_cast T.nV_pos
    have hRR : (3 : ℝ) ≤ P.R := by exact_mod_cast hR
    have hRpos : (0 : ℝ) < P.R := by linarith
    -- `N = K V + nV`
    have hN : ((nCopies P T : ℕ) : ℝ) = P.R * T.nV * V + T.nV := by
      unfold nCopies copies blowK
      push_cast
      rw [sum_add_distrib, ← mul_sum]
      simp [hV]
    -- copies of `S`
    have hSV : (P.R * T.nV * V : ℝ) * a ≤ ((∑ v ∈ S, copies P T v : ℕ) : ℝ) := by
      have hw' := hw
      rw [WeightedTupleInstance.toWGraph_vertexWeight] at hw'
      have hVR : (0 : ℝ) < ((∑ v, T.vmult v : ℕ) : ℝ) := T.vtotal_cast_pos
      rw [le_div_iff₀ hVR] at hw'
      have h1 : ((∑ v ∈ S, copies P T v : ℕ) : ℝ) ≥ P.R * T.nV * ((∑ v ∈ S, T.vmult v : ℕ) : ℝ) := by
        unfold copies blowK
        push_cast
        rw [sum_add_distrib, ← mul_sum]
        have : (0 : ℝ) ≤ ∑ v ∈ S, (1 : ℝ) := sum_nonneg fun _ _ => zero_le_one
        linarith
      have hRn : (0 : ℝ) ≤ P.R * T.nV := by positivity
      have := mul_le_mul_of_nonneg_left hw' hRn
      have hVcast : (V : ℝ) = ∑ x, (T.vmult x : ℝ) := by simp [hV]
      push_cast at this h1 ⊢
      rw [hVcast]
      nlinarith
    rw [show ((nCopies P T + 2 : ℕ) : ℝ) = P.R * T.nV * V + T.nV + 2 by push_cast; rw [hN]]
    rcases le_or_gt a 0 with ha0 | ha0
    · have h3 : (0 : ℝ) ≤ 1 - 3 / P.R := by
        rw [sub_nonneg, div_le_one hRpos]; exact hRR
      have : a * (1 - 3 / P.R) * (P.R * T.nV * V + T.nV + 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha0 h3) (by positivity)
      have : (0 : ℝ) ≤ ((∑ v ∈ S, copies P T v : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · -- `(1 - 3/R)(K V + nV + 2) ≤ K V`
      have key : (1 - 3 / (P.R : ℝ)) * (P.R * T.nV * V + T.nV + 2) ≤ P.R * T.nV * V := by
        have e : (1 - 3 / (P.R : ℝ)) * (P.R * T.nV * V + T.nV + 2)
            = P.R * T.nV * V + T.nV + 2 - 3 * T.nV * V - 3 * (T.nV + 2) / P.R := by
          field_simp
          ring
        rw [e]
        have : (0 : ℝ) ≤ 3 * (T.nV + 2) / P.R := by positivity
        nlinarith
      have : a * (1 - 3 / (P.R : ℝ)) * (P.R * T.nV * V + T.nV + 2) ≤ a * (P.R * T.nV * V) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key ha0.le
      linarith

/-! ## The source promise of the post-processing

The post-processing needs two properties of its (binary) input `T` on the NO side, both stated
on constraints:

* **fractional density** with respect to a threshold function `Γ`: for every `f : V → [0,1]`,
  `Γ(Σ_v vw(v) f(v)) - ε ≤ Σ_c cw(c) f(a_c) f(b_c)`.  This is what the blow-up turns into set
  density of the copy graph (a set of copies is a fractional set of vertices);
* **near-regularity**: both edge marginals are within `κ` (in `ℓ¹`) of the vertex weights.  This
  is the condition in the main theorem of [AKS11] (Section 3) that the weight of every vertex is
  proportional to the weight of its incident edges, needed for the degree step (Step 3).
-/

variable (T) in
/-- The left edge marginal of `v`. -/
def margL (hk : T.k = 2) (v : Fin T.nV) : ℝ :=
  ∑ c, if T.vtx c (WeightedTupleInstance.slot0 hk) = v then T.cw c else 0

variable (T) in
/-- The right edge marginal of `v`. -/
def margR (hk : T.k = 2) (v : Fin T.nV) : ℝ :=
  ∑ c, if T.vtx c (WeightedTupleInstance.slot1 hk) = v then T.cw c else 0

variable (T) in
/-- The fractional vertex weight `Σ_v vw(v) f(v)` of `f : V → [0,1]`. -/
def cFracWeight (f : Fin T.nV → ℝ) : ℝ := ∑ v, T.vw v * f v

variable (T) in
/-- The fractional edge weight `Σ_c cw(c) f(a_c) f(b_c)` of `f : V → [0,1]`. -/
def cFracEdge (hk : T.k = 2) (f : Fin T.nV → ℝ) : ℝ :=
  ∑ c, T.cw c * f (T.vtx c (WeightedTupleInstance.slot0 hk)) *
    f (T.vtx c (WeightedTupleInstance.slot1 hk))

/-- **The NO promise of the post-processing**: `T` is binary, fractionally `(Γ, ε)`-dense, and
`κ`-near-regular. -/
def FracNo (Γ : ℝ → ℝ) (ε κ : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = 2,
    (∀ f : Fin T.nV → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      Γ (cFracWeight T f) - ε ≤ cFracEdge T hk f) ∧
    (∑ v, |margL T hk v - T.vw v|) + (∑ v, |margR T hk v - T.vw v|) ≤ κ

end Hardness.BhangaleKhot.Sparsify
