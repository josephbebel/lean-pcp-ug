import PCP.RobustLTC.Product

/-!
# Self-improvement for the product graph

This file formalizes the counting step of Lemma 3.4 (self-improvement) of Ben-Sasson–Sudan,
"Robust locally testable codes and products of codes" (arXiv:cs/0408066v1). Given a word `r`, a
product codeword `c` with `δ(r, c) ≤ 1/4`, and the local codewords `c' v` closest to the views of
`r`, the edges at which `r` disagrees with `c'` bound `δ(r, c)` from above, via the expansion
estimate `Product.axisProductExpansion`. The local closest words are kept explicitly, so the
proof retains the paper's two endpoint sets `S = {r ≠ c}`, `T = {view of c ≠ c'}` and its
`n^k - d^k` correction.

## Main result

* `relativeDistance_le_eight_expectedRobustness`: `δ(r, c) ≤ 8 ρ(r)`.
-/

namespace PCP.RobustLTC
section
namespace SelfImprove

open Product
open scoped BigOperators

noncomputable section

/-- The left vertices at which `r` and `c` differ (the set `S` of Lemma 3.4). -/
def axisDisagreementSet {F : Type*} [DecidableEq F]
    (n k : ℕ) (r c : AxisLeft n k → F) :
    Finset (AxisLeft n k) :=
  (Finset.univ : Finset (AxisLeft n k)).filter (fun u => r u ≠ c u)

/-- The right vertices whose view of `c` differs from the local word `c' v` (the set `T` of
Lemma 3.4). -/
def axisMismatchSet {F : Type*} [DecidableEq F]
    (n k : ℕ) (c : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :
    Finset (AxisRight n k) :=
  (Finset.univ : Finset (AxisRight n k)).filter (fun v =>
    OrderedBipartiteGraph.view (axisProductGraph n k) c v ≠ c' v)

/-- Bad edges: incidences `(v, q)` at which `r` disagrees with the local word `c' v`. -/
abbrev AxisBadEdgeType {F : Type*}
    (n k : ℕ) (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :=
  {e : AxisIncidence n k //
    r (incidenceLeft n k e) ≠ c' e.1 e.2}

/-- Cut edges of `Γ(S ∪ T)` that are not bad. -/
abbrev AxisBoundaryNonbadType {F : Type*}
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :=
  {e : axisProductBoundaryType n k S T //
    ¬ r (incidenceLeft n k e.1) ≠ c' e.1.1 e.1.2}

/-- Pairs of a right vertex `v ∈ T` and a coordinate at which the view of `c` at `v` agrees with
`c' v`. -/
abbrev AxisEqualTarget {F : Type*}
    (n k : ℕ) (T : Finset (AxisRight n k))
    (c : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :=
  Sigma (fun v : {v : AxisRight n k // v ∈ T} =>
    {q : Fin (n ^ k) //
      OrderedBipartiteGraph.view (axisProductGraph n k) c v.1 q =
        c' v.1 q})

theorem axisEqualFiber_card_eq_sub_hamming
    {F : Type*} [Fintype F] [DecidableEq F]
    (N : ℕ) (x y : Fin N → F) :
    Fintype.card {q : Fin N // x q = y q} =
      N - hammingDistance x y := by
  rw [Fintype.card_subtype]
  unfold hammingDistance
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N)))
    (p := fun q => x q ≠ y q)
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  rw [hcard] at hsplit
  have hneg :
      (Finset.univ : Finset (Fin N)).filter
          (fun q => ¬ x q ≠ y q) =
        (Finset.univ : Finset (Fin N)).filter
          (fun q => x q = y q) := by
    ext q
    simp
  rw [← congrArg Finset.card hneg]
  omega

/-- Sort a cut edge into the bad edges or the non-bad cut edges. -/
def axisBoundaryToBadOrNonbad {F : Type*} [DecidableEq F]
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :
    axisProductBoundaryType n k S T →
      AxisBadEdgeType n k r c' ⊕ AxisBoundaryNonbadType n k S T r c' := by
  intro e
  by_cases hbad : r (incidenceLeft n k e.1) ≠ c' e.1.1 e.1.2
  · exact Sum.inl ⟨e.1, hbad⟩
  · exact Sum.inr ⟨e, hbad⟩

/-- The underlying incidence of a bad edge or a non-bad cut edge. -/
def axisBoundaryToBadOrNonbadForget {F : Type*}
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :
    AxisBadEdgeType n k r c' ⊕ AxisBoundaryNonbadType n k S T r c' →
      AxisIncidence n k
  | Sum.inl e => e.1
  | Sum.inr e => e.1.1

theorem axisBoundaryToBadOrNonbad_forget_map
    {F : Type*} [DecidableEq F]
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F)
    (e : axisProductBoundaryType n k S T) :
    axisBoundaryToBadOrNonbadForget n k S T r c'
        (axisBoundaryToBadOrNonbad n k S T r c' e) = e.1 := by
  classical
  by_cases hbad : r (incidenceLeft n k e.1) ≠ c' e.1.1 e.1.2 <;>
    simp [axisBoundaryToBadOrNonbad, axisBoundaryToBadOrNonbadForget, hbad]

theorem axisBoundaryToBadOrNonbad_injective
    {F : Type*} [DecidableEq F]
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :
    Function.Injective (axisBoundaryToBadOrNonbad n k S T r c') := by
  intro e₁ e₂ h
  apply Subtype.ext
  rw [← axisBoundaryToBadOrNonbad_forget_map n k S T r c' e₁,
    ← axisBoundaryToBadOrNonbad_forget_map n k S T r c' e₂]
  exact congrArg (axisBoundaryToBadOrNonbadForget n k S T r c') h

theorem axisBoundary_card_le_bad_add_nonbad
    {F : Type*} [DecidableEq F]
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :
    Fintype.card (axisProductBoundaryType n k S T) ≤
      Fintype.card (AxisBadEdgeType n k r c') +
        Fintype.card (AxisBoundaryNonbadType n k S T r c') := by
  have hcard := Fintype.card_le_of_injective
    (axisBoundaryToBadOrNonbad n k S T r c')
    (axisBoundaryToBadOrNonbad_injective n k S T r c')
  simpa using hcard

/-- A non-bad cut edge has its right endpoint in `T`, and there the view of `c` agrees with
`c'`; this map records that right endpoint and coordinate. -/
def axisNonbadBoundaryToEqualTarget
    {F : Type*} [DecidableEq F]
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r c : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F)
    (hS : ∀ u, u ∈ S ↔ r u ≠ c u)
    (hT : ∀ v, v ∈ T ↔
      OrderedBipartiteGraph.view (axisProductGraph n k) c v ≠ c' v) :
    AxisBoundaryNonbadType n k S T r c' → AxisEqualTarget n k T c c' := by
  intro e
  have hrightT : e.1.1.1 ∈ T := by
    by_contra hnotT
    rcases e.1.2 with h | h
    · apply e.2
      intro hbad
      have hleft : r (incidenceLeft n k e.1.1) ≠
          c (incidenceLeft n k e.1.1) := (hS _).mp h.1
      have hnotMismatch :
          ¬ OrderedBipartiteGraph.view (axisProductGraph n k) c e.1.1.1 ≠
            c' e.1.1.1 := by
        intro hneq
        exact h.2 ((hT _).mpr hneq)
      have hvieweq :
          OrderedBipartiteGraph.view (axisProductGraph n k) c e.1.1.1 =
            c' e.1.1.1 := not_ne_iff.mp hnotMismatch
      have hpoint :
          c (incidenceLeft n k e.1.1) = c' e.1.1.1 e.1.1.2 := by
        calc
          c (incidenceLeft n k e.1.1) =
              OrderedBipartiteGraph.view (axisProductGraph n k) c
                e.1.1.1 e.1.1.2 := by rfl
          _ = c' e.1.1.1 e.1.1.2 := congrFun hvieweq e.1.1.2
      apply hleft
      calc
        r (incidenceLeft n k e.1.1) = c' e.1.1.1 e.1.1.2 := hbad
        _ = c (incidenceLeft n k e.1.1) := hpoint.symm
    · exact hnotT h.2
  have hleftnot : incidenceLeft n k e.1.1 ∉ S := by
    intro hleft
    rcases e.1.2 with h | h
    · apply e.2
      intro hbad
      have hleft' : r (incidenceLeft n k e.1.1) ≠
          c (incidenceLeft n k e.1.1) := (hS _).mp h.1
      have hnotMismatch :
          ¬ OrderedBipartiteGraph.view (axisProductGraph n k) c e.1.1.1 ≠
            c' e.1.1.1 := by
        intro hneq
        exact h.2 ((hT _).mpr hneq)
      have hvieweq :
          OrderedBipartiteGraph.view (axisProductGraph n k) c e.1.1.1 =
            c' e.1.1.1 := not_ne_iff.mp hnotMismatch
      have hpoint :
          c (incidenceLeft n k e.1.1) = c' e.1.1.1 e.1.1.2 := by
        calc
          c (incidenceLeft n k e.1.1) =
              OrderedBipartiteGraph.view (axisProductGraph n k) c
                e.1.1.1 e.1.1.2 := by rfl
          _ = c' e.1.1.1 e.1.1.2 := congrFun hvieweq e.1.1.2
      apply hleft'
      calc
        r (incidenceLeft n k e.1.1) = c' e.1.1.1 e.1.1.2 := hbad
        _ = c (incidenceLeft n k e.1.1) := hpoint.symm
    · exact h.1 hleft
  refine ⟨⟨e.1.1.1, hrightT⟩, ⟨e.1.1.2, ?_⟩⟩
  have hleftEq : r (incidenceLeft n k e.1.1) =
      c (incidenceLeft n k e.1.1) := by
    apply not_ne_iff.mp
    exact fun hne => hleftnot ((hS _).mpr hne)
  have hbadEq : r (incidenceLeft n k e.1.1) =
      c' e.1.1.1 e.1.1.2 := not_ne_iff.mp e.2
  calc
    OrderedBipartiteGraph.view (axisProductGraph n k) c
        e.1.1.1 e.1.1.2 = c (incidenceLeft n k e.1.1) := by rfl
    _ = r (incidenceLeft n k e.1.1) := hleftEq.symm
    _ = c' e.1.1.1 e.1.1.2 := hbadEq

theorem axisNonbadBoundaryToEqualTarget_injective
    {F : Type*} [DecidableEq F]
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r c : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F)
    (hS : ∀ u, u ∈ S ↔ r u ≠ c u)
    (hT : ∀ v, v ∈ T ↔
      OrderedBipartiteGraph.view (axisProductGraph n k) c v ≠ c' v) :
    Function.Injective
      (axisNonbadBoundaryToEqualTarget n k S T r c c' hS hT) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Subtype.ext
  have hv : e₁.1.1.1 = e₂.1.1.1 := congrArg (fun z => z.1.1) h
  have hq : e₁.1.1.2 = e₂.1.1.2 := congrArg (fun z => z.2.1) h
  exact Prod.ext hv hq

/-- Let `S` and `T` be the disagreement and mismatch sets of Lemma 3.4, with every view of `c`
and every `c' v` in `C`. If distinct codewords of `C` are at distance at least `d^k`, there are
at most `(n^k - d^k) |T|` non-bad cut edges. -/
theorem axisBoundaryNonbad_card_le
    {F : Type*} [Fintype F] [DecidableEq F]
    {n k : ℕ} {C : Set (Word (Fin (n ^ k)) F)}
    (d : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (r c : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F)
    (hS : ∀ u, u ∈ S ↔ r u ≠ c u)
    (hT : ∀ v, v ∈ T ↔
      OrderedBipartiteGraph.view (axisProductGraph n k) c v ≠ c' v)
    (hC : ∀ v : AxisRight n k,
      OrderedBipartiteGraph.view (axisProductGraph n k) c v ∈ C)
    (hC' : ∀ v : AxisRight n k, c' v ∈ C)
    (hmin : ∀ x y : Word (Fin (n ^ k)) F, x ∈ C → y ∈ C → x ≠ y →
      d ^ k ≤ hammingDistance x y) :
    Fintype.card (AxisBoundaryNonbadType n k S T r c') ≤
      (n ^ k - d ^ k) * T.card := by
  have hinj := Fintype.card_le_of_injective
    (axisNonbadBoundaryToEqualTarget n k S T r c c' hS hT)
    (axisNonbadBoundaryToEqualTarget_injective n k S T r c c' hS hT)
  have hper : ∀ v : {v : AxisRight n k // v ∈ T},
      Fintype.card {q : Fin (n ^ k) //
        OrderedBipartiteGraph.view (axisProductGraph n k) c v.1 q =
          c' v.1 q} ≤ n ^ k - d ^ k := by
    intro v
    have hvneq := (hT v.1).mp v.2
    have hdist := hmin
      (OrderedBipartiteGraph.view (axisProductGraph n k) c v.1)
      (c' v.1) (hC v.1) (hC' v.1) hvneq
    rw [axisEqualFiber_card_eq_sub_hamming]
    exact Nat.sub_le_sub_left hdist (n ^ k)
  have hsum :
      (∑ v : {v : AxisRight n k // v ∈ T},
        Fintype.card {q : Fin (n ^ k) //
          OrderedBipartiteGraph.view (axisProductGraph n k) c v.1 q =
            c' v.1 q}) ≤
        ∑ _v : {v : AxisRight n k // v ∈ T}, (n ^ k - d ^ k) := by
    apply Finset.sum_le_sum
    intro v hv
    exact hper v
  calc
    Fintype.card (AxisBoundaryNonbadType n k S T r c') ≤
        Fintype.card (AxisEqualTarget n k T c c') := hinj
    _ = ∑ v : {v : AxisRight n k // v ∈ T},
        Fintype.card {q : Fin (n ^ k) //
          OrderedBipartiteGraph.view (axisProductGraph n k) c v.1 q =
            c' v.1 q} := by rw [Fintype.card_sigma]
    _ ≤ _ := hsum
    _ = (n ^ k - d ^ k) * T.card := by
      rw [Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact Nat.mul_comm _ _

theorem axisBadEdge_card_eq_sum_hamming
    {F : Type*} [Fintype F] [DecidableEq F]
    (n k : ℕ) (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F) :
    Fintype.card (AxisBadEdgeType n k r c') =
      ∑ v : AxisRight n k,
        hammingDistance
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) (c' v) := by
  classical
  rw [Fintype.card_subtype]
  rw [Finset.card_filter]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_product]
  apply Fintype.sum_congr
  intro v
  unfold hammingDistance
  rw [Finset.card_filter]
  apply Fintype.sum_congr
  intro q
  rfl

/-- When each `c' v` is a closest codeword to the view of `r` at `v`, the fraction of bad edges is
the expected robustness `ρ(r)` of the axis-parallel tester. -/
theorem axisBadEdge_fraction_eq_expectedRobustness
    {F : Type*} [Fintype F] [DecidableEq F]
    {n k : ℕ} {C : Set (Word (Fin (n ^ k)) F)}
    (r : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F)
    (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hclosest : ∀ v : AxisRight n k,
      distanceToCode C
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) =
        relativeDistance
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) (c' v)) :
    (Fintype.card (AxisBadEdgeType n k r c') : ℝ) /
        (Fintype.card (AxisIncidence n k) : ℝ) =
      expectedRobustness (axisProductGraph n k) C r := by
  classical
  let _ : Nonempty (AxisRight n k) :=
    ⟨(⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : AxisRight n k)⟩
  let _ : Nonempty (Fin (n ^ k)) := ⟨⟨0, by positivity⟩⟩
  have havg :
      Probability.avg (fun v : AxisRight n k =>
        distanceToCode C
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v)) =
      Probability.avg (fun v : AxisRight n k =>
        relativeDistance
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) (c' v)) := by
    apply Probability.avg_eq_of_const
    intro v
    exact hclosest v
  unfold expectedRobustness
  rw [havg, axisBadEdge_card_eq_sum_hamming]
  unfold relativeDistance Probability.avg
  rw [Fintype.card_prod]
  simp only [Nat.cast_sum]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  field_simp
  rw [Nat.cast_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- The counting step of Lemma 3.4 of Ben-Sasson–Sudan. Let `k, n ≥ 2` and `d ≤ n`, let `C` have
minimum distance at least `d^k` with `d^k / n^k ≥ 7/8`, let every view of `c` lie in `C`, and let
`c' v ∈ C` be closest to the view of `r` at `v`. If `δ(r, c) ≤ 1/4`, then `δ(r, c) ≤ 8 ρ(r)`,
where `ρ` is the expected robustness of the axis-parallel tester on `G^n_(k+1)`. -/
theorem relativeDistance_le_eight_expectedRobustness
    {F : Type*} [Fintype F] [DecidableEq F]
    {n k d : ℕ} {C : Set (Word (Fin (n ^ k)) F)}
    (r c : AxisLeft n k → F)
    (c' : AxisRight n k → Word (Fin (n ^ k)) F)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hd : d ≤ n)
    (hdegree : (7 : ℝ) / 8 ≤
      ((d ^ k : ℕ) : ℝ) / ((n ^ k : ℕ) : ℝ))
    (hC : ∀ v : AxisRight n k,
      OrderedBipartiteGraph.view (axisProductGraph n k) c v ∈ C)
    (hC' : ∀ v : AxisRight n k, c' v ∈ C)
    (hclosest : ∀ v : AxisRight n k,
      distanceToCode C
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) =
        relativeDistance
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) (c' v))
    (hmin : ∀ x y : Word (Fin (n ^ k)) F, x ∈ C → y ∈ C → x ≠ y →
      d ^ k ≤ hammingDistance x y)
    (hδ : relativeDistance r c ≤ 1 / 4) :
    relativeDistance r c ≤
      8 * expectedRobustness (axisProductGraph n k) C r := by
  let S : Finset (AxisLeft n k) := axisDisagreementSet n k r c
  let T : Finset (AxisRight n k) := axisMismatchSet n k c c'
  have hSmem : ∀ u : AxisLeft n k, u ∈ S ↔ r u ≠ c u := by
    intro u
    simp [S, axisDisagreementSet]
  have hTmem : ∀ v : AxisRight n k, v ∈ T ↔
      OrderedBipartiteGraph.view (axisProductGraph n k) c v ≠ c' v := by
    intro v
    simp [T, axisMismatchSet]
  have hScard : S.card = hammingDistance r c := by
    simp [S, axisDisagreementSet, hammingDistance]
  have hleftcard : Fintype.card (AxisLeft n k) = n ^ (k + 1) := by
    simp [AxisLeft]
  have hleftpos : (0 : ℝ) < Fintype.card (AxisLeft n k) := by
    rw [hleftcard]
    positivity
  have hδ' := (div_le_iff₀ hleftpos).mp (show
      (hammingDistance r c : ℝ) /
          (Fintype.card (AxisLeft n k) : ℝ) ≤ 1 / 4 from hδ)
  rw [← hScard] at hδ'
  have hSrealCard : (4 : ℝ) * (S.card : ℝ) ≤
      (Fintype.card (AxisLeft n k) : ℝ) := by
    nlinarith [hδ']
  have hSnatCard : 4 * S.card ≤ Fintype.card (AxisLeft n k) := by
    exact_mod_cast hSrealCard
  have hSnat : 4 * S.card ≤ n ^ (k + 1) := by
    simpa [hleftcard] using hSnatCard
  have hnonbad := axisBoundaryNonbad_card_le d S T r c c'
    hSmem hTmem hC hC' hmin
  have hsplit := axisBoundary_card_le_bad_add_nonbad n k S T r c'
  have hcountNat :
      Fintype.card (axisProductBoundaryType n k S T) ≤
        Fintype.card (AxisBadEdgeType n k r c') +
          (n ^ k - d ^ k) * T.card := by
    exact hsplit.trans (Nat.add_le_add_left hnonbad _)
  have hdk_le_nk : d ^ k ≤ n ^ k := Nat.pow_le_pow_left hd k
  have hcountR :
      (Fintype.card (axisProductBoundaryType n k S T) : ℝ) ≤
        (Fintype.card (AxisBadEdgeType n k r c') : ℝ) +
          ((n : ℝ) ^ k - (d : ℝ) ^ k) * (T.card : ℝ) := by
    have hcountR0 :
        (Fintype.card (axisProductBoundaryType n k S T) : ℝ) ≤
          (Fintype.card (AxisBadEdgeType n k r c') : ℝ) +
            (((n ^ k - d ^ k) * T.card : ℕ) : ℝ) := by
      exact_mod_cast hcountNat
    rw [Nat.cast_mul, Nat.cast_sub hdk_le_nk, Nat.cast_pow,
      Nat.cast_pow] at hcountR0
    exact hcountR0
  have hNkpos : (0 : ℝ) < (n ^ k : ℕ) := by positivity
  have hdegree' := (le_div_iff₀ hNkpos).mp hdegree
  have hcoef : 0 ≤ (n : ℝ) ^ k / 8 -
      ((n : ℝ) ^ k - (d : ℝ) ^ k) := by
    norm_num [Nat.cast_pow] at hdegree' ⊢
    nlinarith [hdegree']
  have hexp := axisProductExpansion n k S T hk hn hSnat
  norm_num [Nat.cast_pow] at hexp
  have hnonnegT : 0 ≤ (T.card : ℝ) := by positivity
  have hcorr : 0 ≤
      ((n : ℝ) ^ k / 8 - ((n : ℝ) ^ k - (d : ℝ) ^ k)) *
        (T.card : ℝ) := mul_nonneg hcoef hnonnegT
  have hbadS :
      ((k + 1 : ℝ) / 8) * (S.card : ℝ) ≤
        (Fintype.card (AxisBadEdgeType n k r c') : ℝ) := by
    nlinarith [hexp, hcountR, hcorr]
  have hedgecard :
      Fintype.card (AxisIncidence n k) =
        Fintype.card (AxisLeft n k) * (k + 1) := by
    simp [AxisIncidence, AxisRight, AxisLeft, pow_succ]
    ring
  have hedgepos : (0 : ℝ) < Fintype.card (AxisIncidence n k) := by
    rw [hedgecard]
    rw [Nat.cast_mul]
    have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by
      exact_mod_cast (show 0 < k + 1 by omega)
    exact mul_pos hleftpos hk1pos
  have hbadfrac0 :
      (((k + 1 : ℝ) / 8) * (S.card : ℝ)) /
          (Fintype.card (AxisIncidence n k) : ℝ) ≤
        (Fintype.card (AxisBadEdgeType n k r c') : ℝ) /
          (Fintype.card (AxisIncidence n k) : ℝ) :=
    div_le_div_of_nonneg_right hbadS (le_of_lt hedgepos)
  have hleft_eq :
      (((k + 1 : ℝ) / 8) * (S.card : ℝ)) /
          (Fintype.card (AxisIncidence n k) : ℝ) =
        relativeDistance r c / 8 := by
    unfold relativeDistance
    rw [← hScard, hedgecard, Nat.cast_mul]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp
  have hbadfrac :
      relativeDistance r c / 8 ≤
        (Fintype.card (AxisBadEdgeType n k r c') : ℝ) /
          (Fintype.card (AxisIncidence n k) : ℝ) := by
    rw [← hleft_eq]
    exact hbadfrac0
  rw [axisBadEdge_fraction_eq_expectedRobustness r c' hk hn hclosest] at hbadfrac
  nlinarith [hbadfrac]

end
end SelfImprove
end
end PCP.RobustLTC
