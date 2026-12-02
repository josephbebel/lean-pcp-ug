import Slice.LowDegreeTest.Lemma62.Claim65PolynomialTransport
import Slice.LowDegreeTest.Lemma61.StarErrorAggregation
import Slice.LowDegreeTest.EdgeRestrictionTransport

/-!
# TR26-152 Claim 6.5: pairwise consistency of the local polynomials

Claim 6.5 (pairwise consistencies) states that for two selected edges `i ≠ j` of the star or
matching, the local polynomials `Q_i` and `Q_j` agree on the overlap `S_i ∩ S_j`. The proof
bounds their disagreements on each overlap fiber by the local errors and compares this with the
distance lower bound for mixed cube/slice polynomials. This file carries this out for the first
two canonical edges (`claim65_star_agreement`, `claim65_matching_agreement`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-! ### Finite error bound on a Claim 6.5 overlap fiber

The paper's upper bound keeps four sets distinct: the overlap fiber `E`, the common
restriction set `H ⊇ E`, and the two local restriction sets `S₁, S₂ ⊇ H`.  The first lemma
records this finite-cardinality step, which precedes the mixed-slice distance lower bound.
-/

lemma claim65_overlap_disagreement_card_le
    {α G : Type*}
    (E H S₁ S₂ : Finset α)
    (f q₁ q₂ : α → G)
    (hEH : E ⊆ H)
    (hHS₁ : H ⊆ S₁)
    (hHS₂ : H ⊆ S₂)
    (kappa eta delta : ℝ)
    (heta : 0 ≤ eta) (hdelta : 0 ≤ delta)
    (hH : (H.card : ℝ) ≤ kappa * (E.card : ℝ))
    (hS₁ : (S₁.card : ℝ) ≤ eta * (H.card : ℝ))
    (hS₂ : (S₂.card : ℝ) ≤ eta * (H.card : ℝ))
    (hbad₁ : ((S₁.filter (fun z => f z ≠ q₁ z)).card : ℝ) ≤
      delta * (S₁.card : ℝ))
    (hbad₂ : ((S₂.filter (fun z => f z ≠ q₂ z)).card : ℝ) ≤
      delta * (S₂.card : ℝ)) :
    ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
      2 * kappa * eta * delta * (E.card : ℝ) := by
  classical
  have hEsub : E.filter (fun z => q₁ z ≠ q₂ z) ⊆
      H.filter (fun z => q₁ z ≠ q₂ z) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hEH (Finset.mem_filter.mp hz).1,
      (Finset.mem_filter.mp hz).2⟩
  have htri : H.filter (fun z => q₁ z ≠ q₂ z) ⊆
      (H.filter (fun z => f z ≠ q₁ z)) ∪
        (H.filter (fun z => f z ≠ q₂ z)) := by
    intro z hz
    have hzH : z ∈ H := (Finset.mem_filter.mp hz).1
    have hzneq : q₁ z ≠ q₂ z := (Finset.mem_filter.mp hz).2
    by_cases h₁ : f z = q₁ z
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨hzH, ?_⟩
      intro h₂
      exact hzneq (h₁.symm.trans h₂)
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨hzH, h₁⟩
  have hHtoS₁ : H.filter (fun z => f z ≠ q₁ z) ⊆
      S₁.filter (fun z => f z ≠ q₁ z) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hHS₁ (Finset.mem_filter.mp hz).1,
      (Finset.mem_filter.mp hz).2⟩
  have hHtoS₂ : H.filter (fun z => f z ≠ q₂ z) ⊆
      S₂.filter (fun z => f z ≠ q₂ z) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hHS₂ (Finset.mem_filter.mp hz).1,
      (Finset.mem_filter.mp hz).2⟩
  have hEcard :
      (E.filter (fun z => q₁ z ≠ q₂ z)).card ≤
        (H.filter (fun z => q₁ z ≠ q₂ z)).card :=
    Finset.card_le_card hEsub
  have hHcard :
      (H.filter (fun z => q₁ z ≠ q₂ z)).card ≤
        (S₁.filter (fun z => f z ≠ q₁ z)).card +
          (S₂.filter (fun z => f z ≠ q₂ z)).card := by
    calc
      (H.filter (fun z => q₁ z ≠ q₂ z)).card ≤
          ((H.filter (fun z => f z ≠ q₁ z)) ∪
            (H.filter (fun z => f z ≠ q₂ z))).card :=
        Finset.card_le_card htri
      _ ≤ (H.filter (fun z => f z ≠ q₁ z)).card +
          (H.filter (fun z => f z ≠ q₂ z)).card :=
        Finset.card_union_le _ _
      _ ≤ (S₁.filter (fun z => f z ≠ q₁ z)).card +
          (S₂.filter (fun z => f z ≠ q₂ z)).card := by
        exact Nat.add_le_add
          (Finset.card_le_card hHtoS₁) (Finset.card_le_card hHtoS₂)
  have hEcardR :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        ((H.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) := by
    exact_mod_cast hEcard
  have hHcardR :
      ((H.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        ((S₁.filter (fun z => f z ≠ q₁ z)).card : ℝ) +
          ((S₂.filter (fun z => f z ≠ q₂ z)).card : ℝ) := by
    exact_mod_cast hHcard
  have hSsum :
      (S₁.card : ℝ) + (S₂.card : ℝ) ≤
        eta * (H.card : ℝ) + eta * (H.card : ℝ) :=
    add_le_add hS₁ hS₂
  calc
    ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        ((H.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) := hEcardR
    _ ≤ ((S₁.filter (fun z => f z ≠ q₁ z)).card : ℝ) +
        ((S₂.filter (fun z => f z ≠ q₂ z)).card : ℝ) := hHcardR
    _ ≤ delta * (S₁.card : ℝ) + delta * (S₂.card : ℝ) :=
      add_le_add hbad₁ hbad₂
    _ = delta * ((S₁.card : ℝ) + (S₂.card : ℝ)) := by ring
    _ ≤ delta * (eta * (H.card : ℝ) + eta * (H.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hSsum hdelta
    _ = (2 * eta * delta) * (H.card : ℝ) := by ring
    _ ≤ (2 * eta * delta) * (kappa * (E.card : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hH
        (mul_nonneg (mul_nonneg (by norm_num) heta) hdelta)
    _ = 2 * kappa * eta * delta * (E.card : ℝ) := by ring

lemma claim65_edgeCompletion_unique
    {N r : ℕ} (i j : Fin N) (hij : i ≠ j)
    (S : Slice N (r + 1))
    (hS : i ∈ S.1 ↔ ¬ j ∈ S.1) :
    ∃! z : Bool × EdgeSlice N r i j,
      edgeCompletion i j hij z.1 z.2 = S := by
  obtain ⟨b, y, hby⟩ :=
    edgeCompletion_surjective_on_mismatch i j hij S hS
  refine ⟨(b, y), hby, ?_⟩
  intro z hz
  exact edgeCompletion_injective i j hij (hz.trans hby.symm)

/-- The unique edge-completion preimage `(b, y)` of a slice point `S` containing exactly one of
`i` and `j` (`claim65_edgeCompletion_unique`): `edgeCompletion i j hij b y = S`. -/
noncomputable def claim65_edgeCompletionPoint
    {N r : ℕ} (i j : Fin N) (hij : i ≠ j) (hr : 0 < r)
    (S : Slice N r)
    (hS : i ∈ S.1 ↔ ¬ j ∈ S.1) :
    Bool × EdgeSlice N (r - 1) i j :=
  let S' : Slice N ((r - 1) + 1) := ⟨S.1, by omega⟩
  (claim65_edgeCompletion_unique i j hij S' hS).choose

lemma claim65_edgeCompletionPoint_spec
    {N r : ℕ} (i j : Fin N) (hij : i ≠ j) (hr : 0 < r)
    (S : Slice N r)
    (hS : i ∈ S.1 ↔ ¬ j ∈ S.1) :
    edgeCompletion i j hij
        (claim65_edgeCompletionPoint i j hij hr S hS).1
        (claim65_edgeCompletionPoint i j hij hr S hS).2 =
      ⟨S.1, by omega⟩ := by
  let S' : Slice N ((r - 1) + 1) := ⟨S.1, by omega⟩
  apply Subtype.ext
  exact congrArg Subtype.val
    (claim65_edgeCompletion_unique i j hij S' hS).choose_spec.1

/-- The lift of an edge polynomial `p` to `BooleanCube n₁ × Slice (2 * n₀) r`: at a point whose
slice part contains exactly one of `i` and `j`, evaluate `p` at the edge-completion preimage
(`claim65_edgeCompletionPoint`); elsewhere the value is `0`. -/
noncomputable def claim65_edgePolynomialLift
    {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j) (hr : 0 < r)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (z : BooleanCube n₁ × Slice (2 * n₀) r) : G :=
  if h : i ∈ z.2.1 ↔ ¬ j ∈ z.2.1 then
    GroupPolynomial.eval p (edgeCoordinate i j)
      (z.1, claim65_edgeCompletionPoint i j hij hr z.2 h)
  else 0

lemma claim65_edgePolynomialLift_on_edgeCompletion
    {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j) (hr : 0 < r)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (x : BooleanCube n₁) (b : Bool)
    (y : EdgeSlice (2 * n₀) (r - 1) i j) :
    let S : Slice (2 * n₀) r :=
      ⟨(edgeCompletion i j hij b y).1, by
        calc
          _ = (r - 1) + 1 := (edgeCompletion i j hij b y).2
          _ = r := by omega⟩
    claim65_edgePolynomialLift i j hij hr p (x, S) =
      GroupPolynomial.eval p (edgeCoordinate i j) (x, (b, y)) := by
  dsimp
  have hcardS :
      (edgeCompletion i j hij b y).1.card = r := by
    calc
      _ = (r - 1) + 1 := (edgeCompletion i j hij b y).2
      _ = r := by omega
  let S : Slice (2 * n₀) r := ⟨(edgeCompletion i j hij b y).1, hcardS⟩
  have hS := edgeCompletion_mem_mismatch i j hij b y
  have hS' : i ∈ S.1 ↔ ¬ j ∈ S.1 := by
    simpa [S] using hS
  have hpoint :
      claim65_edgeCompletionPoint i j hij hr S hS = (b, y) := by
    apply edgeCompletion_injective i j hij
    have hspec := claim65_edgeCompletionPoint_spec i j hij hr S hS
    have hcomp :
        edgeCompletion i j hij b y = ⟨S.1, by omega⟩ := by
      apply Subtype.ext
      rfl
    exact hspec.trans hcomp.symm
  change claim65_edgePolynomialLift i j hij hr p (x, S) =
    GroupPolynomial.eval p (edgeCoordinate i j) (x, (b, y))
  simp only [claim65_edgePolynomialLift, dite_eq_left hS', hpoint]

/-- The ambient realization of a local edge polynomial computes its lifted
function throughout the corresponding mismatch set `S_i`. -/
lemma eval_edgeAmbientPolynomial_eq_edgePolynomialLift_of_mismatch
    {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j) (hr : 0 < r)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (z : BooleanCube n₁ × Slice (2 * n₀) r)
    (hz : i ∈ z.2.1 ↔ ¬ j ∈ z.2.1) :
    GroupPolynomial.eval (edgeAmbientPolynomial i j p) sourceCoordinate z =
      claim65_edgePolynomialLift i j hij hr p z := by
  let w := claim65_edgeCompletionPoint i j hij hr z.2 hz
  have hw := claim65_edgeCompletionPoint_spec i j hij hr z.2 hz
  have hval :
      (edgeCompletion i j hij w.1 w.2).1 = z.2.1 := by
    exact congrArg Subtype.val hw
  have hcoord :
      ∀ v : SourceVariable n₁ n₀,
        sourceCoordinate z v =
          sourceCoordinate (z.1, edgeCompletion i j hij w.1 w.2) v := by
    intro v
    cases v with
    | inl a =>
        rfl
    | inr k =>
        change (if k ∈ z.2.1 then true else false) =
          (if k ∈ (edgeCompletion i j hij w.1 w.2).1 then true else false)
        rw [hval]
  have hambient :
      GroupPolynomial.eval (edgeAmbientPolynomial i j p) sourceCoordinate z =
        GroupPolynomial.eval (edgeAmbientPolynomial i j p) sourceCoordinate
          (z.1, edgeCompletion i j hij w.1 w.2) := by
    exact eval_groupPolynomial_congr
      (edgeAmbientPolynomial i j p) sourceCoordinate sourceCoordinate
      z (z.1, edgeCompletion i j hij w.1 w.2) hcoord
  calc
    GroupPolynomial.eval (edgeAmbientPolynomial i j p) sourceCoordinate z =
        GroupPolynomial.eval (edgeAmbientPolynomial i j p) sourceCoordinate
          (z.1, edgeCompletion i j hij w.1 w.2) := hambient
    _ = GroupPolynomial.eval p (edgeCoordinate i j) (z.1, w) :=
      eval_edgeAmbientPolynomial i j hij z.1 w.1 w.2 p
    _ = claim65_edgePolynomialLift i j hij hr p z := by
      simp [claim65_edgePolynomialLift, hz, w]

lemma claim65_edgePolynomialLift_on_fixedEndpointSliceMap
    {n₁ n₀ M r s : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (hr : 0 < r)
    (hi : i ∈ pset) (hj : j ∈ qset)
    (x : BooleanCube n₁) (S : Slice M s)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    claim65_edgePolynomialLift i j hij hr p
        (x, fixedEndpointSliceMap pset qset hdisjoint hcard hpr S) =
      GroupPolynomial.eval p
        (fun z : BooleanCube n₁ × Slice M s =>
          claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr true z.1 z.2)
        (x, S) := by
  classical
  let T := fixedEndpointSliceMap pset qset hdisjoint hcard hpr S
  have hT := fixedEndpointSliceMap_mem pset qset hdisjoint hcard hpr S
  have hiT : i ∈ T.1 := hT.1 hi
  have hjT : j ∉ T.1 := by
    intro hjT
    have hm : j ∈ T.1 ∩ qset := Finset.mem_inter.mpr ⟨hjT, hj⟩
    rw [hT.2] at hm
    simp at hm
  have hmis : i ∈ T.1 ↔ ¬ j ∈ T.1 := by simp [hiT, hjT]
  let z := claim65_edgeCompletionPoint i j hij hr T hmis
  have hz : edgeCompletion i j hij z.1 z.2 =
      ⟨T.1, by omega⟩ :=
    claim65_edgeCompletionPoint_spec i j hij hr T hmis
  have hzb : z.1 = true := by
    apply (edgeCompletion_mem_left_iff i j hij z.1 z.2).mp
    rw [hz]
    exact hiT
  have hzi : i ∉ z.2.1 := by
    intro hmem
    have hcarrier : i ∈ edgeCarrier (2 * n₀) i j := z.2.2.1 hmem
    simp [edgeCarrier] at hcarrier
  have hzj : j ∉ z.2.1 := by
    intro hmem
    have hcarrier : j ∈ edgeCarrier (2 * n₀) i j := z.2.2.1 hmem
    simp [edgeCarrier] at hcarrier
  have hcoord :
      ∀ v : EdgeVariable n₁ n₀,
        edgeCoordinate i j (x, z) v =
          claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr true x S v := by
    intro v
    cases v with
    | inl a =>
        rfl
    | inr v =>
        cases v with
        | inl u =>
            simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate, hzb]
        | inr m =>
            by_cases hmi : m = i
            · simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate,
                hmi, hzi]
            · by_cases hmj : m = j
              · simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate,
                  hmj, hzj]
              · have hres : m ∈ z.2.1 ↔ m ∈ T.1 := by
                  calc
                    m ∈ z.2.1 ↔
                        m ∈ (edgeCompletion i j hij z.1 z.2).1 :=
                      (edgeCompletion_mem_residual_iff i j hij z.1 z.2
                        hmi hmj).symm
                    _ ↔ m ∈ T.1 := by rw [hz]
                have hres' : m ∈ z.2.1 ↔ m ∈
                    (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1 := by
                  simpa [T] using hres
                simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate,
                  hmi, hmj, hres']
  have hmono :
      ∀ t : G × Finset (EdgeVariable n₁ n₀),
        GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, z) =
          GroupPolynomial.monomialEval
            (fun w : BooleanCube n₁ × Slice M s =>
              claim65_fixedEndpointEdgeCoordinate i j pset qset
                hdisjoint hcard hpr true w.1 w.2)
            t.1 t.2 (x, S) := by
    intro t
    unfold GroupPolynomial.monomialEval
    by_cases ht :
        ∀ v ∈ t.2, edgeCoordinate i j (x, z) v = true
    · have ht' :
          ∀ v ∈ t.2,
            claim65_fixedEndpointEdgeCoordinate i j pset qset
              hdisjoint hcard hpr true x S v = true := by
        intro v hv
        rw [← hcoord v]
        exact ht v hv
      rw [ite_eq_left ht, ite_eq_left ht']
    · have ht' :
          ¬∀ v ∈ t.2,
            claim65_fixedEndpointEdgeCoordinate i j pset qset
              hdisjoint hcard hpr true x S v = true := by
        intro ht'
        apply ht
        intro v hv
        rw [hcoord v]
        exact ht' v hv
      rw [ite_eq_right ht, ite_eq_right ht']
  change claim65_edgePolynomialLift i j hij hr p (x, T) =
    GroupPolynomial.eval p
      (fun w : BooleanCube n₁ × Slice M s =>
        claim65_fixedEndpointEdgeCoordinate i j pset qset
          hdisjoint hcard hpr true w.1 w.2) (x, S)
  simp only [claim65_edgePolynomialLift, dite_eq_left hmis]
  cases p with
  | mk terms =>
      change
        (terms.map (fun t =>
          GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, z))).sum =
        (terms.map (fun t =>
          GroupPolynomial.monomialEval
            (fun w : BooleanCube n₁ × Slice M s =>
              claim65_fixedEndpointEdgeCoordinate i j pset qset
                hdisjoint hcard hpr true w.1 w.2)
            t.1 t.2 (x, S))).sum
      induction terms with
      | nil => rfl
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hmono t, ih]

lemma claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
    {n₁ n₀ M r s : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (hr : 0 < r) (b : Bool)
    (hpi : b = true → i ∈ pset) (hqi : b = false → i ∈ qset)
    (hpj : b = true → j ∈ qset) (hqj : b = false → j ∈ pset)
    (x : BooleanCube n₁) (S : Slice M s)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    claim65_edgePolynomialLift i j hij hr p
        (x, fixedEndpointSliceMap pset qset hdisjoint hcard hpr S) =
      GroupPolynomial.eval p
        (fun z : BooleanCube n₁ × Slice M s =>
          claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr b z.1 z.2)
        (x, S) := by
  classical
  let T := fixedEndpointSliceMap pset qset hdisjoint hcard hpr S
  have hT := fixedEndpointSliceMap_mem pset qset hdisjoint hcard hpr S
  have hmis : i ∈ T.1 ↔ ¬ j ∈ T.1 := by
    cases hb : b with
    | false =>
        have hiT : i ∉ T.1 := by
          intro hiT
          have hm : i ∈ T.1 ∩ qset :=
            Finset.mem_inter.mpr ⟨hiT, hqi hb⟩
          rw [hT.2] at hm
          simp at hm
        have hjT : j ∈ T.1 := hT.1 (hqj hb)
        simp [hiT, hjT]
    | true =>
        have hiT : i ∈ T.1 := hT.1 (hpi hb)
        have hjT : j ∉ T.1 := by
          intro hjT
          have hm : j ∈ T.1 ∩ qset :=
            Finset.mem_inter.mpr ⟨hjT, hpj hb⟩
          rw [hT.2] at hm
          simp at hm
        simp [hiT, hjT]
  let z := claim65_edgeCompletionPoint i j hij hr T hmis
  have hz : edgeCompletion i j hij z.1 z.2 =
      ⟨T.1, by omega⟩ :=
    claim65_edgeCompletionPoint_spec i j hij hr T hmis
  have hzb : z.1 = b := by
    cases hb : b with
    | false =>
        have hjT : j ∈ T.1 := hT.1 (hqj hb)
        have hzj : j ∈ (edgeCompletion i j hij z.1 z.2).1 := by
          rw [hz]
          exact hjT
        have hbit : z.1 = false :=
          (edgeCompletion_mem_right_iff i j hij z.1 z.2).mp hzj
        exact hbit
    | true =>
        have hiT : i ∈ T.1 := hT.1 (hpi hb)
        have hzi : i ∈ (edgeCompletion i j hij z.1 z.2).1 := by
          rw [hz]
          exact hiT
        have hbit : z.1 = true :=
          (edgeCompletion_mem_left_iff i j hij z.1 z.2).mp hzi
        exact hbit
  have hzi : i ∉ z.2.1 := by
    intro hmem
    have hcarrier : i ∈ edgeCarrier (2 * n₀) i j := z.2.2.1 hmem
    simp [edgeCarrier] at hcarrier
  have hzj : j ∉ z.2.1 := by
    intro hmem
    have hcarrier : j ∈ edgeCarrier (2 * n₀) i j := z.2.2.1 hmem
    simp [edgeCarrier] at hcarrier
  have hcoord :
      ∀ v : EdgeVariable n₁ n₀,
        edgeCoordinate i j (x, z) v =
          claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr b x S v := by
    intro v
    cases v with
    | inl a =>
        rfl
    | inr v =>
        cases v with
        | inl u =>
            simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate, hzb]
        | inr m =>
            by_cases hmi : m = i
            · simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate,
                hmi, hzi]
            · by_cases hmj : m = j
              · simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate,
                  hmj, hzj]
              · have hres : m ∈ z.2.1 ↔ m ∈ T.1 := by
                  calc
                    m ∈ z.2.1 ↔
                        m ∈ (edgeCompletion i j hij z.1 z.2).1 :=
                      (edgeCompletion_mem_residual_iff i j hij z.1 z.2
                        hmi hmj).symm
                    _ ↔ m ∈ T.1 := by rw [hz]
                have hres' : m ∈ z.2.1 ↔ m ∈
                    (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1 := by
                  simpa [T] using hres
                simp [edgeCoordinate, claim65_fixedEndpointEdgeCoordinate,
                  hmi, hmj, hres']
  have hmono :
      ∀ t : G × Finset (EdgeVariable n₁ n₀),
        GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, z) =
          GroupPolynomial.monomialEval
            (fun w : BooleanCube n₁ × Slice M s =>
              claim65_fixedEndpointEdgeCoordinate i j pset qset
                hdisjoint hcard hpr b w.1 w.2)
            t.1 t.2 (x, S) := by
    intro t
    unfold GroupPolynomial.monomialEval
    by_cases ht :
        ∀ v ∈ t.2, edgeCoordinate i j (x, z) v = true
    · have ht' :
          ∀ v ∈ t.2,
            claim65_fixedEndpointEdgeCoordinate i j pset qset
              hdisjoint hcard hpr b x S v = true := by
        intro v hv
        rw [← hcoord v]
        exact ht v hv
      rw [ite_eq_left ht, ite_eq_left ht']
    · have ht' :
          ¬∀ v ∈ t.2,
            claim65_fixedEndpointEdgeCoordinate i j pset qset
              hdisjoint hcard hpr b x S v = true := by
        intro ht'
        apply ht
        intro v hv
        rw [hcoord v]
        exact ht' v hv
      rw [ite_eq_right ht, ite_eq_right ht']
  change claim65_edgePolynomialLift i j hij hr p (x, T) =
    GroupPolynomial.eval p
      (fun w : BooleanCube n₁ × Slice M s =>
        claim65_fixedEndpointEdgeCoordinate i j pset qset
          hdisjoint hcard hpr b w.1 w.2) (x, S)
  simp only [claim65_edgePolynomialLift, dite_eq_left hmis]
  cases p with
  | mk terms =>
      change
        (terms.map (fun t =>
          GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, z))).sum =
        (terms.map (fun t =>
          GroupPolynomial.monomialEval
            (fun w : BooleanCube n₁ × Slice M s =>
              claim65_fixedEndpointEdgeCoordinate i j pset qset
                hdisjoint hcard hpr b w.1 w.2)
            t.1 t.2 (x, S))).sum
      induction terms with
      | nil => rfl
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hmono t, ih]

/-- The union of the two overlap fibers `claim65_starOverlapFiber` of the first two star
edges. -/
def claim65_starCommonFiber {n₁ n : ℕ} (hn : 2 ≤ n) :
    Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  claim65_starOverlapFiber (n₁ := n₁) hn 0 ∪
    claim65_starOverlapFiber (n₁ := n₁) hn 1

lemma claim65_starOverlapFiber_subset_starRestrictions
    {n₁ n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    claim65_starOverlapFiber (n₁ := n₁) hn b ⊆
      claim61_starSet (n₁ := n₁) (t := 2) (by omega) ⟨0, by omega⟩ ∩
        claim61_starSet (n₁ := n₁) (t := 2) (by omega) ⟨1, by omega⟩ := by
  intro z hz
  have hz' : z.2 ∈ claim65_starOverlapSet hn b := by
    simpa [claim65_starOverlapFiber] using hz
  simp only [Finset.mem_inter]
  constructor <;>
    simp only [claim61_starSet, Finset.mem_filter, Finset.mem_univ, true_and]
  · fin_cases b
    · have hzero : claim65_coord hn 0 ∉ z.2.val := by
        have hz0 : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
            z.2.val ∩ {claim65_coord hn 0} = ∅ := by
          simpa [claim65_starOverlapSet] using hz'
        intro hzero
        have hmem : claim65_coord hn 0 ∈ z.2.val ∩ {claim65_coord hn 0} :=
          Finset.mem_inter.mpr ⟨hzero, by simp⟩
        rw [hz0.2] at hmem
        simp at hmem
      intro heq
      have heq' : claim65_coord hn 0 ∈ z.2.val ↔
          claim65_coord hn 1 ∈ z.2.val := by
        simpa [claim61_starCoordinate, claim65_coord] using heq
      exact hzero (heq'.mpr (by
        have hz0 : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
            z.2.val ∩ {claim65_coord hn 0} = ∅ := by
          simpa [claim65_starOverlapSet] using hz'
        exact hz0.1 (by simp)))
    · have hone : claim65_coord hn 1 ∉ z.2.val := by
        have hz1 : {claim65_coord hn 0} ⊆ z.2.val ∧
            z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
          simpa [claim65_starOverlapSet] using hz'
        intro hone
        have hmem : claim65_coord hn 1 ∈
            z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} :=
          Finset.mem_inter.mpr ⟨hone, by simp⟩
        rw [hz1.2] at hmem
        simp at hmem
      intro heq
      have heq' : claim65_coord hn 0 ∈ z.2.val ↔
          claim65_coord hn 1 ∈ z.2.val := by
        simpa [claim61_starCoordinate, claim65_coord] using heq
      have hz1 : {claim65_coord hn 0} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
        simpa [claim65_starOverlapSet] using hz'
      exact hone (heq'.mp (hz1.1 (by simp)))
  · fin_cases b
    · have hzero : claim65_coord hn 0 ∉ z.2.val := by
        have hz0 : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
            z.2.val ∩ {claim65_coord hn 0} = ∅ := by
          simpa [claim65_starOverlapSet] using hz'
        intro hzero
        have hmem : claim65_coord hn 0 ∈ z.2.val ∩ {claim65_coord hn 0} :=
          Finset.mem_inter.mpr ⟨hzero, by simp⟩
        rw [hz0.2] at hmem
        simp at hmem
      intro heq
      have heq' : claim65_coord hn 0 ∈ z.2.val ↔
          claim65_coord hn 2 ∈ z.2.val := by
        simpa [claim61_starCoordinate, claim65_coord] using heq
      have hz0 : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 0} = ∅ := by
        simpa [claim65_starOverlapSet] using hz'
      exact hzero (heq'.mpr (hz0.1 (by simp)))
    · have htwo : claim65_coord hn 2 ∉ z.2.val := by
        have hz1 : {claim65_coord hn 0} ⊆ z.2.val ∧
            z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
          simpa [claim65_starOverlapSet] using hz'
        intro htwo
        have hmem : claim65_coord hn 2 ∈
            z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} :=
          Finset.mem_inter.mpr ⟨htwo, by simp⟩
        rw [hz1.2] at hmem
        simp at hmem
      intro heq
      have heq' : claim65_coord hn 0 ∈ z.2.val ↔
          claim65_coord hn 2 ∈ z.2.val := by
        simpa [claim61_starCoordinate, claim65_coord] using heq
      have hz1 : {claim65_coord hn 0} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
        simpa [claim65_starOverlapSet] using hz'
      exact htwo (heq'.mp (hz1.1 (by simp)))

lemma claim65_starCommonFiber_disjoint_orientations
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    Disjoint (claim65_starOverlapFiber (n₁ := n₁) hn 0)
      (claim65_starOverlapFiber (n₁ := n₁) hn 1) := by
  rw [Finset.disjoint_left]
  intro z hz0 hz1
  have h0 : z.2 ∈ claim65_starOverlapSet hn 0 := by
    simpa [claim65_starOverlapFiber] using hz0
  have h1 : z.2 ∈ claim65_starOverlapSet hn 1 := by
    simpa [claim65_starOverlapFiber] using hz1
  have h0' : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
      z.2.val ∩ {claim65_coord hn 0} = ∅ := by
    simpa [claim65_starOverlapSet] using h0
  have h1' : {claim65_coord hn 0} ⊆ z.2.val ∧
      z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
    simpa [claim65_starOverlapSet] using h1
  have hzero : claim65_coord hn 0 ∉ z.2.val := by
    intro hzero
    have hmem : claim65_coord hn 0 ∈ z.2.val ∩ {claim65_coord hn 0} :=
      Finset.mem_inter.mpr ⟨hzero, by simp⟩
    rw [h0'.2] at hmem
    simp at hmem
  exact hzero (h1'.1 (by simp))

lemma claim65_starCommonFiber_card {n₁ n : ℕ} (hn : 2 ≤ n) :
    (claim65_starCommonFiber (n₁ := n₁) hn).card =
      2 * (2 ^ n₁ * (2 * n - 3).choose (n - 1)) := by
  rw [claim65_starCommonFiber,
    Finset.card_union_of_disjoint (claim65_starCommonFiber_disjoint_orientations hn),
    claim65_starOverlapFiber_card hn, claim65_starOverlapFiber_card hn]
  ring

lemma claim65_star_overlap_card_le
    {n₁ n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    (claim65_starCommonFiber (n₁ := n₁) hn).card ≤
      2 * (claim65_starOverlapFiber (n₁ := n₁) hn b).card := by
  rw [claim65_starCommonFiber_card hn, claim65_starOverlapFiber_card hn]

lemma claim65_star_choose_two_mul {n : ℕ} (hn : 2 ≤ n) :
    (2 * n - 2).choose (n - 1) =
      2 * (2 * n - 3).choose (n - 1) := by
  have hp := Nat.choose_succ_left (2 * n - 3) (n - 1) (by omega)
  have hp' : (2 * n - 2).choose (n - 1) =
      (2 * n - 3).choose (n - 2) + (2 * n - 3).choose (n - 1) := by
    simpa [show 2 * n - 3 + 1 = 2 * n - 2 by omega,
      show n - 1 - 1 = n - 2 by omega] using hp
  have hs : (2 * n - 3).choose (n - 2) =
      (2 * n - 3).choose (n - 1) := by
    have h := Nat.choose_symm (n := 2 * n - 3) (k := n - 2) (by omega)
    rw [show 2 * n - 3 - (n - 2) = n - 1 by omega] at h
    exact h.symm
  rw [hp', hs]
  ring

lemma claim65_star_restriction_card_le_common
    {n₁ n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    (claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨b.val, by omega⟩).card ≤
      2 * (claim65_starCommonFiber (n₁ := n₁) hn).card := by
  rw [claim61_starSet_card (by omega) ⟨b.val, by omega⟩,
    claim65_starCommonFiber_card hn]
  rw [claim65_star_choose_two_mul hn]
  ring_nf
  omega

lemma claim65_star_overlap_disagreement_card_le
    {n₁ n : ℕ} {G : Type*}
    (hn : 2 ≤ n) (b : Fin 2) (delta : ℝ)
    (f q₁ q₂ : BooleanCube n₁ × Slice (2 * n) n → G)
    (hbad₁ :
      (((claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).filter (fun z => f z ≠ q₁ z)).card : ℝ) ≤
      delta * (claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card)
    (hbad₂ :
      (((claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).filter (fun z => f z ≠ q₂ z)).card : ℝ) ≤
      delta * (claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card)
    (hdelta : 0 ≤ delta) :
    (((claim65_starOverlapFiber (n₁ := n₁) hn b).filter
      (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
      8 * delta * (claim65_starOverlapFiber (n₁ := n₁) hn b).card := by
  classical
  have hEH :
      claim65_starOverlapFiber (n₁ := n₁) hn b ⊆
        claim65_starCommonFiber (n₁ := n₁) hn := by
    rw [claim65_starCommonFiber]
    intro z hz
    fin_cases b
    · exact Finset.mem_union.mpr (Or.inl hz)
    · exact Finset.mem_union.mpr (Or.inr hz)
  have hHS₁ :
      claim65_starCommonFiber (n₁ := n₁) hn ⊆
        claim61_starSet (n₁ := n₁) (t := 2) (by omega) ⟨0, by omega⟩ := by
    rw [claim65_starCommonFiber]
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_inter.mp
        (claim65_starOverlapFiber_subset_starRestrictions hn 0 hz)).1
    · exact (Finset.mem_inter.mp
        (claim65_starOverlapFiber_subset_starRestrictions hn 1 hz)).1
  have hHS₂ :
      claim65_starCommonFiber (n₁ := n₁) hn ⊆
        claim61_starSet (n₁ := n₁) (t := 2) (by omega) ⟨1, by omega⟩ := by
    rw [claim65_starCommonFiber]
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_inter.mp
        (claim65_starOverlapFiber_subset_starRestrictions hn 0 hz)).2
    · exact (Finset.mem_inter.mp
        (claim65_starOverlapFiber_subset_starRestrictions hn 1 hz)).2
  have hH :
      ((claim65_starCommonFiber (n₁ := n₁) hn).card : ℝ) ≤
        2 * (claim65_starOverlapFiber (n₁ := n₁) hn b).card := by
    exact_mod_cast claim65_star_overlap_card_le hn b
  have hS₁ :
      ((claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card : ℝ) ≤
        2 * (claim65_starCommonFiber (n₁ := n₁) hn).card := by
    exact_mod_cast claim65_star_restriction_card_le_common hn
      (⟨0, by omega⟩ : Fin 2)
  have hS₂ :
      ((claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card : ℝ) ≤
        2 * (claim65_starCommonFiber (n₁ := n₁) hn).card := by
    exact_mod_cast claim65_star_restriction_card_le_common hn
      (⟨1, by omega⟩ : Fin 2)
  have hmain := claim65_overlap_disagreement_card_le
    (E := claim65_starOverlapFiber (n₁ := n₁) hn b)
    (H := claim65_starCommonFiber (n₁ := n₁) hn)
    (S₁ := claim61_starSet (n₁ := n₁) (t := 2) (by omega) ⟨0, by omega⟩)
    (S₂ := claim61_starSet (n₁ := n₁) (t := 2) (by omega) ⟨1, by omega⟩)
    (f := f) (q₁ := q₁) (q₂ := q₂)
    (hEH := hEH) (hHS₁ := hHS₁) (hHS₂ := hHS₂)
    (kappa := 2) (eta := 2) (delta := delta)
    (heta := by norm_num) (hdelta := hdelta)
    (hH := hH) (hS₁ := hS₁) (hS₂ := hS₂)
    (hbad₁ := hbad₁) (hbad₂ := hbad₂)
  calc
    ((claim65_starOverlapFiber (n₁ := n₁) hn b).filter
      (fun z => q₁ z ≠ q₂ z)).card ≤
        2 * 2 * 2 * delta *
          (claim65_starOverlapFiber (n₁ := n₁) hn b).card := hmain
    _ = 8 * delta * (claim65_starOverlapFiber (n₁ := n₁) hn b).card := by ring

/-- The union of the four overlap fibers `claim65_matchingOverlapFiber` of the first two
matching edges. -/
def claim65_matchingCommonFiber {n₁ n : ℕ} (hn : 2 ≤ n) :
    Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0 ∪
    claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1 ∪
    claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0 ∪
    claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1

lemma claim65_matchingOverlapFiber_subset_matchingRestrictions
    {n₁ n : ℕ} (hn : 2 ≤ n) (b c : Fin 2) :
    claim65_matchingOverlapFiber (n₁ := n₁) hn b c ⊆
      claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) ⟨0, by omega⟩ ∩
        claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) ⟨1, by omega⟩ := by
  intro z hz
  have hz' : z.2 ∈ claim65_matchingOverlapSet hn b c := by
    simpa [claim65_matchingOverlapFiber] using hz
  have hnot {Q : Finset (Fin (2 * n))} (hQ : z.2.val ∩ Q = ∅)
      {a : Fin (2 * n)} (haQ : a ∈ Q) : a ∉ z.2.val := by
    intro ha
    have hm : a ∈ z.2.val ∩ Q := Finset.mem_inter.mpr ⟨ha, haQ⟩
    rw [hQ] at hm
    simp at hm
  have hneq {a b : Fin (2 * n)} (ha : a ∈ z.2.val) (hb : b ∉ z.2.val) :
      ¬ (a ∈ z.2.val ↔ b ∈ z.2.val) := by
    intro h
    exact hb (h.mp ha)
  have hneqRev {a b : Fin (2 * n)} (ha : a ∈ z.2.val) (hb : b ∉ z.2.val) :
      ¬ (b ∈ z.2.val ↔ a ∈ z.2.val) := by
    intro h
    exact hb (h.mpr ha)
  simp only [Finset.mem_inter]
  constructor
  · simp only [claim61_matchingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases b <;> fin_cases c
    · have h : {claim65_coord hn 0, claim65_coord hn 2} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 3} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneq (a := claim65_coord hn 0) (b := claim65_coord hn 1)
          (h.1 (by simp [claim65_coord]))
          (hnot h.2 (by simp [claim65_coord]))
    · have h : {claim65_coord hn 0, claim65_coord hn 3} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneq (a := claim65_coord hn 0) (b := claim65_coord hn 1)
          (h.1 (by simp [claim65_coord]))
          (hnot h.2 (by simp [claim65_coord]))
    · have h : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 3} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneqRev (a := claim65_coord hn 1) (b := claim65_coord hn 0)
        (h.1 (by simp [claim65_coord])) (hnot h.2 (by simp [claim65_coord]))
    · have h : {claim65_coord hn 1, claim65_coord hn 3} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 2} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneqRev (a := claim65_coord hn 1) (b := claim65_coord hn 0)
        (h.1 (by simp [claim65_coord])) (hnot h.2 (by simp [claim65_coord]))
  · simp only [claim61_matchingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases b <;> fin_cases c
    · have h : {claim65_coord hn 0, claim65_coord hn 2} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 3} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneq (a := claim65_coord hn 2) (b := claim65_coord hn 3)
          (h.1 (by simp [claim65_coord]))
          (hnot h.2 (by simp [claim65_coord]))
    · have h : {claim65_coord hn 0, claim65_coord hn 3} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneqRev (a := claim65_coord hn 3) (b := claim65_coord hn 2)
        (h.1 (by simp [claim65_coord])) (hnot h.2 (by simp [claim65_coord]))
    · have h : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 3} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneq (a := claim65_coord hn 2) (b := claim65_coord hn 3)
          (h.1 (by simp [claim65_coord]))
          (hnot h.2 (by simp [claim65_coord]))
    · have h : {claim65_coord hn 1, claim65_coord hn 3} ⊆ z.2.val ∧
          z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 2} = ∅ := by
        simpa [claim65_matchingOverlapSet] using hz'
      simpa [claim64_pairCoordinate, claim65_coord] using
        hneqRev (a := claim65_coord hn 3) (b := claim65_coord hn 2)
        (h.1 (by simp [claim65_coord])) (hnot h.2 (by simp [claim65_coord]))

lemma claim65_matchingOverlapFiber_pairwise_disjoint
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1) ∧
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0) ∧
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) ∧
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0) ∧
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) ∧
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) := by
  classical
  have hcross :
      ∀ {z : BooleanCube n₁ × Slice (2 * n) n}
        {p q : Finset (Fin (2 * n))} {a : Fin (2 * n)},
        p ⊆ z.2.val → z.2.val ∩ q = ∅ → a ∈ p → a ∈ q → False := by
    intro z p q a hP hQ haP haQ
    have ha : a ∈ z.2.val := hP haP
    have hm : a ∈ z.2.val ∩ q := Finset.mem_inter.mpr ⟨ha, haQ⟩
    rw [hQ] at hm
    simp at hm
  have h00_01 :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h0 : z.2 ∈ claim65_matchingOverlapSet hn 0 0 := by
      simpa [claim65_matchingOverlapFiber] using hz
    have h1 : z.2 ∈ claim65_matchingOverlapSet hn 0 1 := by
      simpa [claim65_matchingOverlapFiber] using hz'
    have h0' : {claim65_coord hn 0, claim65_coord hn 2} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 3} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h0
    have h1' : {claim65_coord hn 0, claim65_coord hn 3} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h1
    exact hcross (a := claim65_coord hn 2) h0'.1 h1'.2
      (by simp [claim65_coord]) (by simp [claim65_coord])
  have h00_10 :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h0 : z.2 ∈ claim65_matchingOverlapSet hn 0 0 := by
      simpa [claim65_matchingOverlapFiber] using hz
    have h1 : z.2 ∈ claim65_matchingOverlapSet hn 1 0 := by
      simpa [claim65_matchingOverlapFiber] using hz'
    have h0' : {claim65_coord hn 0, claim65_coord hn 2} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 3} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h0
    have h1' : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 3} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h1
    exact hcross (a := claim65_coord hn 0) h0'.1 h1'.2
      (by simp [claim65_coord]) (by simp [claim65_coord])
  have h00_11 :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h0 : z.2 ∈ claim65_matchingOverlapSet hn 0 0 := by
      simpa [claim65_matchingOverlapFiber] using hz
    have h1 : z.2 ∈ claim65_matchingOverlapSet hn 1 1 := by
      simpa [claim65_matchingOverlapFiber] using hz'
    have h0' : {claim65_coord hn 0, claim65_coord hn 2} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 3} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h0
    have h1' : {claim65_coord hn 1, claim65_coord hn 3} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 2} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h1
    exact hcross (a := claim65_coord hn 0) h0'.1 h1'.2
      (by simp [claim65_coord]) (by simp [claim65_coord])
  have h01_10 :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h0 : z.2 ∈ claim65_matchingOverlapSet hn 0 1 := by
      simpa [claim65_matchingOverlapFiber] using hz
    have h1 : z.2 ∈ claim65_matchingOverlapSet hn 1 0 := by
      simpa [claim65_matchingOverlapFiber] using hz'
    have h0' : {claim65_coord hn 0, claim65_coord hn 3} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h0
    have h1' : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 3} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h1
    exact hcross (a := claim65_coord hn 0) h0'.1 h1'.2
      (by simp [claim65_coord]) (by simp [claim65_coord])
  have h01_11 :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h0 : z.2 ∈ claim65_matchingOverlapSet hn 0 1 := by
      simpa [claim65_matchingOverlapFiber] using hz
    have h1 : z.2 ∈ claim65_matchingOverlapSet hn 1 1 := by
      simpa [claim65_matchingOverlapFiber] using hz'
    have h0' : {claim65_coord hn 0, claim65_coord hn 3} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 1, claim65_coord hn 2} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h0
    have h1' : {claim65_coord hn 1, claim65_coord hn 3} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 2} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h1
    exact hcross (a := claim65_coord hn 0) h0'.1 h1'.2
      (by simp [claim65_coord]) (by simp [claim65_coord])
  have h10_11 :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h0 : z.2 ∈ claim65_matchingOverlapSet hn 1 0 := by
      simpa [claim65_matchingOverlapFiber] using hz
    have h1 : z.2 ∈ claim65_matchingOverlapSet hn 1 1 := by
      simpa [claim65_matchingOverlapFiber] using hz'
    have h0' : {claim65_coord hn 1, claim65_coord hn 2} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 3} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h0
    have h1' : {claim65_coord hn 1, claim65_coord hn 3} ⊆ z.2.val ∧
        z.2.val ∩ {claim65_coord hn 0, claim65_coord hn 2} = ∅ := by
      simpa [claim65_matchingOverlapSet] using h1
    exact hcross (a := claim65_coord hn 2) h0'.1 h1'.2
      (by simp [claim65_coord]) (by simp [claim65_coord])
  exact ⟨h00_01, h00_10, h00_11, h01_10, h01_11, h10_11⟩

lemma claim65_matchingCommonFiber_card {n₁ n : ℕ} (hn : 2 ≤ n) :
    (claim65_matchingCommonFiber (n₁ := n₁) hn).card =
      4 * (2 ^ n₁ * (2 * n - 4).choose (n - 2)) := by
  have hp := claim65_matchingOverlapFiber_pairwise_disjoint (n₁ := n₁) hn
  have hAB_D :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0 ∪
          claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hp.2.2.1, hp.2.2.2.2.1⟩
  have hABC_D :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0 ∪
          claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1 ∪
          claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 1) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAB_D, hp.2.2.2.2.2⟩
  have hAB_C :
      Disjoint
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0 ∪
          claim65_matchingOverlapFiber (n₁ := n₁) hn 0 1)
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 1 0) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hp.2.1, hp.2.2.2.1⟩
  rw [claim65_matchingCommonFiber,
    Finset.card_union_of_disjoint hABC_D,
    Finset.card_union_of_disjoint hAB_C,
    Finset.card_union_of_disjoint hp.1,
    claim65_matchingOverlapFiber_card hn,
    claim65_matchingOverlapFiber_card hn,
    claim65_matchingOverlapFiber_card hn,
    claim65_matchingOverlapFiber_card hn]
  ring

lemma claim65_matching_choose_four_bound {n : ℕ} (hn : 2 ≤ n) :
    (2 * n - 2).choose (n - 1) ≤
      4 * (2 * n - 4).choose (n - 2) := by
  by_cases hN : n = 2
  · subst n
    norm_num
  · have hn3 : 3 ≤ n := by omega
    have hsumSymm : n - 2 + (n - 1) = 2 * n - 3 := by omega
    have hposMid : 0 < n - 2 := by
      exact Nat.sub_pos_of_lt (by omega)
    have hsumMid : 2 * n - 4 + 1 = 2 * n - 3 := by omega
    have hidxMid : n - 2 - 1 = n - 3 := by omega
    have hsumLeft : 2 * n - 3 + 1 = 2 * n - 2 := by omega
    have hidxLeft : n - 1 - 1 = n - 2 := by omega
    have hposLeft : 0 < n - 1 := by
      exact Nat.sub_pos_of_lt (by omega)
    have hdiv : (2 * n - 4) / 2 = n - 2 := by
      apply Nat.div_eq_of_lt_le (k := n - 2) (n := 2) (m := 2 * n - 4)
      · omega
      · omega
    have hmonoCond : n - 3 < (2 * n - 4) / 2 := by
      rw [hdiv]
      omega
    have hidxMono : n - 3 + 1 = n - 2 := by omega
    have hsymm : (2 * n - 3).choose (n - 2) =
        (2 * n - 3).choose (n - 1) := by
      have h := Nat.choose_symm_add (a := n - 2) (b := n - 1)
      rw [hsumSymm] at h
      exact h
    have hmid := Nat.choose_succ_left (2 * n - 4) (n - 2) hposMid
    have hmid' : (2 * n - 3).choose (n - 2) =
        (2 * n - 4).choose (n - 3) +
          (2 * n - 4).choose (n - 2) := by
      rw [hsumMid, hidxMid] at hmid
      exact hmid
    have hmono_raw := Nat.choose_le_succ_of_lt_half_left
      (r := n - 3) (n := 2 * n - 4) hmonoCond
    have hmono : (2 * n - 4).choose (n - 3) ≤
        (2 * n - 4).choose (n - 2) := by
      rw [hidxMono] at hmono_raw
      exact hmono_raw
    have hmid_le : (2 * n - 3).choose (n - 2) ≤
        2 * (2 * n - 4).choose (n - 2) := by
      rw [hmid']
      calc
        (2 * n - 4).choose (n - 3) +
            (2 * n - 4).choose (n - 2) ≤
            (2 * n - 4).choose (n - 2) +
              (2 * n - 4).choose (n - 2) :=
          Nat.add_le_add_right hmono _
        _ = 2 * (2 * n - 4).choose (n - 2) := by omega
    have hleft := Nat.choose_succ_left (2 * n - 3) (n - 1) hposLeft
    have hleft' : (2 * n - 2).choose (n - 1) =
        (2 * n - 3).choose (n - 2) +
          (2 * n - 3).choose (n - 1) := by
      rw [hsumLeft, hidxLeft] at hleft
      exact hleft
    rw [hleft', ← hsymm]
    calc
      (2 * n - 3).choose (n - 2) +
          (2 * n - 3).choose (n - 2) ≤
          2 * (2 * n - 4).choose (n - 2) +
            2 * (2 * n - 4).choose (n - 2) :=
        Nat.add_le_add hmid_le hmid_le
      _ = 4 * (2 * n - 4).choose (n - 2) := by omega

lemma claim65_matching_restriction_card_le_common
    {n₁ n : ℕ} (hn : 2 ≤ n) (i : Fin 2) :
    (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) i).card ≤
      2 * (claim65_matchingCommonFiber (n₁ := n₁) hn).card := by
  rw [claim61_matchingSet_card (by omega) i,
    claim65_matchingCommonFiber_card hn]
  have hchoose := claim65_matching_choose_four_bound hn
  calc
    2 ^ n₁ * (2 * (2 * n - 2).choose (n - 1)) =
        (2 ^ n₁ * 2) * (2 * n - 2).choose (n - 1) := by ring
    _ ≤ (2 ^ n₁ * 2) * (4 * (2 * n - 4).choose (n - 2)) :=
      Nat.mul_le_mul_left _ hchoose
    _ = 2 * (4 * (2 ^ n₁ * (2 * n - 4).choose (n - 2))) := by ring

lemma claim65_matching_overlap_disagreement_card_le
    {n₁ n : ℕ} {G : Type*}
    (hn : 2 ≤ n) (b c : Fin 2) (delta : ℝ)
    (f q₁ q₂ : BooleanCube n₁ × Slice (2 * n) n → G)
    (hbad₁ :
      (((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).filter (fun z => f z ≠ q₁ z)).card : ℝ) ≤
      delta * (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card)
    (hbad₂ :
      (((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).filter (fun z => f z ≠ q₂ z)).card : ℝ) ≤
      delta * (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card)
    (hdelta : 0 ≤ delta) :
    (((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
      (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
      16 * delta * (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card := by
  classical
  have hEH :
      claim65_matchingOverlapFiber (n₁ := n₁) hn b c ⊆
        claim65_matchingCommonFiber (n₁ := n₁) hn := by
    rw [claim65_matchingCommonFiber]
    fin_cases b
    · fin_cases c
      · intro z hz
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl hz)))))
      · intro z hz
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inr hz)))))
    · fin_cases c
      · intro z hz
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inr hz)))
      · intro z hz
        exact Finset.mem_union.mpr (Or.inr hz)
  have hHS₁ :
      claim65_matchingCommonFiber (n₁ := n₁) hn ⊆
        claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) ⟨0, by omega⟩ := by
    intro z hz
    simp only [claim65_matchingCommonFiber, Finset.mem_union] at hz
    rcases hz with hz | hz
    · rcases hz with hz | hz
      · rcases hz with hz | hz
        · exact (Finset.mem_inter.mp
            (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 0 0 hz)).1
        · exact (Finset.mem_inter.mp
            (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 0 1 hz)).1
      · exact (Finset.mem_inter.mp
          (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 1 0 hz)).1
    · exact (Finset.mem_inter.mp
        (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 1 1 hz)).1
  have hHS₂ :
      claim65_matchingCommonFiber (n₁ := n₁) hn ⊆
        claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) ⟨1, by omega⟩ := by
    intro z hz
    simp only [claim65_matchingCommonFiber, Finset.mem_union] at hz
    rcases hz with hz | hz
    · rcases hz with hz | hz
      · rcases hz with hz | hz
        · exact (Finset.mem_inter.mp
            (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 0 0 hz)).2
        · exact (Finset.mem_inter.mp
            (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 0 1 hz)).2
      · exact (Finset.mem_inter.mp
          (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 1 0 hz)).2
    · exact (Finset.mem_inter.mp
        (claim65_matchingOverlapFiber_subset_matchingRestrictions hn 1 1 hz)).2
  have hH :
      ((claim65_matchingCommonFiber (n₁ := n₁) hn).card : ℝ) ≤
        4 * (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card := by
    rw [claim65_matchingCommonFiber_card hn,
      claim65_matchingOverlapFiber_card hn b c]
    norm_num [Nat.cast_mul]
  have hS₁ :
      ((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card : ℝ) ≤
        2 * (claim65_matchingCommonFiber (n₁ := n₁) hn).card := by
    exact_mod_cast claim65_matching_restriction_card_le_common hn
      (⟨0, by omega⟩ : Fin 2)
  have hS₂ :
      ((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card : ℝ) ≤
        2 * (claim65_matchingCommonFiber (n₁ := n₁) hn).card := by
    exact_mod_cast claim65_matching_restriction_card_le_common hn
      (⟨1, by omega⟩ : Fin 2)
  have hmain := claim65_overlap_disagreement_card_le
    (E := claim65_matchingOverlapFiber (n₁ := n₁) hn b c)
    (H := claim65_matchingCommonFiber (n₁ := n₁) hn)
    (S₁ := claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) ⟨0, by omega⟩)
    (S₂ := claim61_matchingSet (n₁ := n₁) (t := 2) (by omega) ⟨1, by omega⟩)
    (f := f) (q₁ := q₁) (q₂ := q₂)
    (kappa := 4) (eta := 2) (delta := delta)
    (hEH := hEH) (hHS₁ := hHS₁) (hHS₂ := hHS₂)
    (heta := by norm_num) (hdelta := hdelta)
    (hH := hH) (hS₁ := hS₁) (hS₂ := hS₂)
    (hbad₁ := hbad₁) (hbad₂ := hbad₂)
  calc
    (((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
      (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        2 * 4 * 2 * delta *
          (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card := hmain
    _ = 16 * delta *
        (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card := by ring

lemma claim65_matching00_disagreement_card_eq_residual
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (bad : BooleanCube n₁ × Slice (2 * n) n → Prop) :
    ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card =
      ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z =>
          bad ((claim65_matching00OverlapFiberEquiv hn z).1))).card := by
  classical
  let e := claim65_matching00OverlapFiberEquiv (n₁ := n₁) hn
  let bad' :
      BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → Prop :=
    fun z => bad (e z).1
  have he :
      {z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) // bad' z} ≃
        {z : BooleanCube n₁ × Slice (2 * n) n //
          z ∈ (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad} := by
    refine
      { toFun := fun z => ?_
        invFun := fun z => ?_
        left_inv := ?_
        right_inv := ?_ }
    · refine ⟨(e z.1).1, ?_⟩
      rw [Finset.mem_filter]
      constructor
      · simpa [claim65_matchingOverlapFiber] using (e z.1).property
      · simpa [bad'] using z.property
    · have hzE :
          z.1 ∈ claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0 :=
        (Finset.mem_filter.mp z.property).1
      have hzO : z.1.2 ∈ claim65_matchingOverlapSet hn 0 0 := by
        simpa [claim65_matchingOverlapFiber] using hzE
      let z' :
          {y : BooleanCube n₁ × Slice (2 * n) n //
            y.2 ∈ claim65_matchingOverlapSet hn 0 0} :=
        ⟨z.1, hzO⟩
      refine ⟨e.symm z', ?_⟩
      dsimp [bad']
      rw [e.apply_symm_apply]
      exact (Finset.mem_filter.mp z.property).2
    · intro z
      apply Subtype.ext
      simp [e]
    · intro z
      have hzE :
          z.1 ∈ claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0 :=
        (Finset.mem_filter.mp z.property).1
      have hzO : z.1.2 ∈ claim65_matchingOverlapSet hn 0 0 := by
        simpa [claim65_matchingOverlapFiber] using hzE
      let z' :
          {y : BooleanCube n₁ × Slice (2 * n) n //
            y.2 ∈ claim65_matchingOverlapSet hn 0 0} :=
        ⟨z.1, hzO⟩
      apply Subtype.ext
      change (e (e.symm z')).1 = z.1
      exact congrArg Subtype.val (e.apply_symm_apply z')
  calc
    ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card =
        Fintype.card {z // z ∈
          (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) // bad' z} :=
      (Fintype.card_congr he).symm
    _ = ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter bad').card := by
      rw [Fintype.card_subtype]

lemma claim65_matching_disagreement_card_eq_residual
    {n₁ n : ℕ} (hn : 2 ≤ n) (b c : Fin 2)
    (bad : BooleanCube n₁ × Slice (2 * n) n → Prop) :
    let e :
        BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
          {z : BooleanCube n₁ × Slice (2 * n) n //
            z.2 ∈ claim65_matchingOverlapSet hn b c} :=
      Fin.cases
        (Fin.cases (claim65_matching00OverlapFiberEquiv hn)
          (fun c => claim65_matching01OverlapFiberEquiv hn))
        (fun b => Fin.cases (claim65_matching10OverlapFiberEquiv hn)
          (fun c => claim65_matching11OverlapFiberEquiv hn)) b c
    ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card =
      ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z => bad (e z).1)).card := by
  classical
  intros e
  let bad' :
      BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → Prop :=
    fun z => bad (e z).1
  have he :
      {z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) // bad' z} ≃
        {z : BooleanCube n₁ × Slice (2 * n) n //
          z ∈ (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad} := by
    refine
      { toFun := fun z => ?_
        invFun := fun z => ?_
        left_inv := ?_
        right_inv := ?_ }
    · refine ⟨(e z.1).1, ?_⟩
      rw [Finset.mem_filter]
      constructor
      · simpa [claim65_matchingOverlapFiber] using (e z.1).property
      · simpa [bad'] using z.property
    · have hzE :
          z.1 ∈ claim65_matchingOverlapFiber (n₁ := n₁) hn b c :=
        (Finset.mem_filter.mp z.property).1
      have hzO : z.1.2 ∈ claim65_matchingOverlapSet hn b c := by
        simpa [claim65_matchingOverlapFiber] using hzE
      let z' :
          {y : BooleanCube n₁ × Slice (2 * n) n //
            y.2 ∈ claim65_matchingOverlapSet hn b c} :=
        ⟨z.1, hzO⟩
      refine ⟨e.symm z', ?_⟩
      dsimp [bad']
      rw [e.apply_symm_apply]
      exact (Finset.mem_filter.mp z.property).2
    · intro z
      apply Subtype.ext
      simp [e]
    · intro z
      have hzE :
          z.1 ∈ claim65_matchingOverlapFiber (n₁ := n₁) hn b c :=
        (Finset.mem_filter.mp z.property).1
      have hzO : z.1.2 ∈ claim65_matchingOverlapSet hn b c := by
        simpa [claim65_matchingOverlapFiber] using hzE
      let z' :
          {y : BooleanCube n₁ × Slice (2 * n) n //
            y.2 ∈ claim65_matchingOverlapSet hn b c} :=
        ⟨z.1, hzO⟩
      apply Subtype.ext
      change (e (e.symm z')).1 = z.1
      exact congrArg Subtype.val (e.apply_symm_apply z')
  calc
    ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card =
        Fintype.card {z // z ∈
          (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card
        {z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) // bad' z} :=
      (Fintype.card_congr he).symm
    _ = ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter bad').card := by
      rw [Fintype.card_subtype]
    _ = ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z => bad (e z).1)).card := by
      rfl

lemma claim65_matching00_lift_disagreement_iff_residual
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) :
    (claim65_edgePolynomialLift
        (claim65_coord hn 0) (claim65_coord hn 1)
        (by simp [claim65_coord]) (by omega) p
        ((claim65_matching00OverlapFiberEquiv hn z).1) ≠
      claim65_edgePolynomialLift
        (claim65_coord hn 2) (claim65_coord hn 3)
        (by simp [claim65_coord]) (by omega) q
        ((claim65_matching00OverlapFiberEquiv hn z).1)) ↔
    (GroupPolynomial.eval p
          (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
            claim65_fixedEndpointEdgeCoordinate (r := n)
              (claim65_coord hn 0) (claim65_coord hn 1)
              ({claim65_coord hn 0, claim65_coord hn 2} :
                Finset (Fin (2 * n)))
              {claim65_coord hn 1, claim65_coord hn 3}
              (by
                rw [Finset.disjoint_left]
                simp [claim65_coord])
              (by
                have hd : Disjoint
                    ({claim65_coord hn 0, claim65_coord hn 2} :
                      Finset (Fin (2 * n)))
                    {claim65_coord hn 1, claim65_coord hn 3} := by
                  rw [Finset.disjoint_left]
                  simp [claim65_coord]
                rw [fixedEndpointResidual_card _ _ hd]
                simp [claim65_coord]
                omega)
              (by
                simp [claim65_coord]
                omega)
              true w.1 w.2)
          z ≠
      GroupPolynomial.eval q
          (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
            claim65_fixedEndpointEdgeCoordinate (r := n)
              (claim65_coord hn 2) (claim65_coord hn 3)
              ({claim65_coord hn 0, claim65_coord hn 2} :
                Finset (Fin (2 * n)))
              {claim65_coord hn 1, claim65_coord hn 3}
              (by
                rw [Finset.disjoint_left]
                simp [claim65_coord])
              (by
                have hd : Disjoint
                    ({claim65_coord hn 0, claim65_coord hn 2} :
                      Finset (Fin (2 * n)))
                    {claim65_coord hn 1, claim65_coord hn 3} := by
                  rw [Finset.disjoint_left]
                  simp [claim65_coord]
                rw [fixedEndpointResidual_card _ _ hd]
                simp [claim65_coord]
                omega)
              (by
                simp [claim65_coord]
                omega)
              true w.1 w.2)
          z) := by
  classical
  let pset : Finset (Fin (2 * n)) :=
    {claim65_coord hn 0, claim65_coord hn 2}
  let qset : Finset (Fin (2 * n)) :=
    {claim65_coord hn 1, claim65_coord hn 3}
  have hdisjoint : Disjoint pset qset := by
    rw [Finset.disjoint_left]
    simp [pset, qset, claim65_coord]
  have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [pset, qset, claim65_coord]
    omega
  have hpr : pset.card + (n - 2) = n := by
    simp [pset, claim65_coord]
    omega
  have heval₁ :
      claim65_edgePolynomialLift
          (claim65_coord hn 0) (claim65_coord hn 1)
          (by simp [claim65_coord]) (by omega) p
          ((claim65_matching00OverlapFiberEquiv hn z).1) =
        GroupPolynomial.eval p
          (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
            claim65_fixedEndpointEdgeCoordinate (r := n)
              (claim65_coord hn 0) (claim65_coord hn 1)
              pset qset hdisjoint hcard hpr true w.1 w.2)
          z := by
    have hmap :
        (claim65_matching00OverlapFiberEquiv hn z).1 =
          (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
      rfl
    rw [hmap]
    exact claim65_edgePolynomialLift_on_fixedEndpointSliceMap
      (claim65_coord hn 0) (claim65_coord hn 1)
      (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
      (by omega) (by simp [pset, claim65_coord]) (by simp [qset, claim65_coord])
      z.1 z.2 p
  have heval₂ :
      claim65_edgePolynomialLift
          (claim65_coord hn 2) (claim65_coord hn 3)
          (by simp [claim65_coord]) (by omega) q
          ((claim65_matching00OverlapFiberEquiv hn z).1) =
        GroupPolynomial.eval q
          (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
            claim65_fixedEndpointEdgeCoordinate (r := n)
              (claim65_coord hn 2) (claim65_coord hn 3)
              pset qset hdisjoint hcard hpr true w.1 w.2)
          z := by
    have hmap :
        (claim65_matching00OverlapFiberEquiv hn z).1 =
          (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
      rfl
    rw [hmap]
    exact claim65_edgePolynomialLift_on_fixedEndpointSliceMap
      (claim65_coord hn 2) (claim65_coord hn 3)
      (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
      (by omega) (by simp [pset, claim65_coord]) (by simp [qset, claim65_coord])
      z.1 z.2 q
  rw [heval₁, heval₂]

lemma claim65_matching00_lift_disagreement_card_eq_residual
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G) :
    let pset : Finset (Fin (2 * n)) :=
      {claim65_coord hn 0, claim65_coord hn 2}
    let qset : Finset (Fin (2 * n)) :=
      {claim65_coord hn 1, claim65_coord hn 3}
    let hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, claim65_coord]
    let hcard : (fixedEndpointResidual pset qset).card = 2 * n - 4 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, claim65_coord]
      omega
    let hpr : pset.card + (n - 2) = n := by
      simp [pset, claim65_coord]
      omega
    let bad : BooleanCube n₁ × Slice (2 * n) n → Prop :=
      fun z =>
        claim65_edgePolynomialLift
            (claim65_coord hn 0) (claim65_coord hn 1)
            (by simp [claim65_coord]) (by omega) p z ≠
          claim65_edgePolynomialLift
            (claim65_coord hn 2) (claim65_coord hn 3)
            (by simp [claim65_coord]) (by omega) q z
    ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card =
      ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z =>
          GroupPolynomial.eval p
              (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
                claim65_fixedEndpointEdgeCoordinate (r := n)
                  (claim65_coord hn 0) (claim65_coord hn 1)
                  pset qset hdisjoint hcard hpr true w.1 w.2)
              z ≠
            GroupPolynomial.eval q
              (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
                claim65_fixedEndpointEdgeCoordinate (r := n)
                  (claim65_coord hn 2) (claim65_coord hn 3)
                  pset qset hdisjoint hcard hpr true w.1 w.2)
              z)).card := by
  classical
  intros pset qset hdisjoint hcard hpr bad
  calc
    ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card =
        (@Finset.filter
          (BooleanCube n₁ × Slice (2 * n) n)
          bad (fun a => Classical.propDecidable (bad a))
          (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0)).card := by
      congr 1
      ext z
      simp
    _ = (@Finset.filter
        (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))
        (fun z => bad ((claim65_matching00OverlapFiberEquiv hn z).1))
        (fun z => Classical.propDecidable
          (bad ((claim65_matching00OverlapFiberEquiv hn z).1)))
        (Finset.univ :
          Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)))).card :=
      claim65_matching00_disagreement_card_eq_residual hn bad
    _ = ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z =>
          GroupPolynomial.eval p
              (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
                claim65_fixedEndpointEdgeCoordinate (r := n)
                  (claim65_coord hn 0) (claim65_coord hn 1)
                  pset qset hdisjoint hcard hpr true w.1 w.2)
              z ≠
            GroupPolynomial.eval q
              (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
                claim65_fixedEndpointEdgeCoordinate (r := n)
                  (claim65_coord hn 2) (claim65_coord hn 3)
                  pset qset hdisjoint hcard hpr true w.1 w.2)
              z)).card := by
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [bad, pset, qset] using
        (claim65_matching00_lift_disagreement_iff_residual hn p q z)


lemma claim65_fixedEndpoint_pair_disagreement_prob_ge
    {n₁ n₀ M r s d : ℕ} {G : Type*} [AddCommGroup G]
    (i₁ j₁ i₂ j₂ : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (hs : s = M / 2) (hN : 2 * d ≤ M)
    (b₁ b₂ : Bool)
    (p q : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne : ∃ z : BooleanCube n₁ × Slice M s,
      GroupPolynomial.eval p
          (fun w : BooleanCube n₁ × Slice M s =>
            claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
              hdisjoint hcard hpr b₁ w.1 w.2)
          z ≠
        GroupPolynomial.eval q
          (fun w : BooleanCube n₁ × Slice M s =>
            claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
              hdisjoint hcard hpr b₂ w.1 w.2)
          z) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((Finset.univ : Finset (BooleanCube n₁ × Slice M s)).filter
        (fun z =>
          GroupPolynomial.eval p
              (fun w : BooleanCube n₁ × Slice M s =>
                claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
                  hdisjoint hcard hpr b₁ w.1 w.2)
              z ≠
            GroupPolynomial.eval q
              (fun w : BooleanCube n₁ × Slice M s =>
                claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
                  hdisjoint hcard hpr b₂ w.1 w.2)
              z)).card : ℚ) /
        (Fintype.card (BooleanCube n₁ × Slice M s) : ℚ) := by
  subst s
  let p' :=
    claim65_fixedEndpointEdgeSubstitutePolynomial i₁ j₁ pset qset
      hdisjoint hcard b₁ p
  let q' :=
    claim65_fixedEndpointEdgeSubstitutePolynomial i₂ j₂ pset qset
      hdisjoint hcard b₂ q
  have hp' : p'.HasDegreeAtMost d := by
    exact hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
      i₁ j₁ pset qset hdisjoint hcard b₁ p hp
  have hq' : q'.HasDegreeAtMost d := by
    exact hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
      i₂ j₂ pset qset hdisjoint hcard b₂ q hq
  have hne' : ∃ z : BooleanCube n₁ × Slice M (M / 2),
      GroupPolynomial.eval p' mixedSliceCoordinate z ≠
        GroupPolynomial.eval q' mixedSliceCoordinate z := by
    rcases hne with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [show p' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₁ j₁ pset qset
            hdisjoint hcard b₁ p by rfl,
      show q' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₂ j₂ pset qset
            hdisjoint hcard b₂ q by rfl]
    rw [eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₁ j₁ pset qset hdisjoint hcard hpr b₁ z.1 z.2 p,
      eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₂ j₂ pset qset hdisjoint hcard hpr b₂ z.1 z.2 q]
    exact hz
  have hdist := mixedSlice_disagreement_prob_ge
    (hN := hN) p' q' hp' hq' hne'
  have hcard' :
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M / 2))).filter
        (fun z =>
          GroupPolynomial.eval p
              (fun w : BooleanCube n₁ × Slice M (M / 2) =>
                claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
                  hdisjoint hcard hpr b₁ w.1 w.2)
              z ≠
            GroupPolynomial.eval q
              (fun w : BooleanCube n₁ × Slice M (M / 2) =>
                claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
                  hdisjoint hcard hpr b₂ w.1 w.2)
              z)).card =
        (mixedSliceDisagreement (r := M / 2) p' q').card := by
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mixedSliceDisagreement]
    rw [show p' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₁ j₁ pset qset
            hdisjoint hcard b₁ p by rfl,
      show q' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₂ j₂ pset qset
            hdisjoint hcard b₂ q by rfl]
    rw [eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₁ j₁ pset qset hdisjoint hcard hpr b₁ z.1 z.2 p,
      eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₂ j₂ pset qset hdisjoint hcard hpr b₂ z.1 z.2 q]
  rw [← hcard'] at hdist
  exact hdist

lemma claim65_matching00_disagreement_prob_ge
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne :
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 2) (claim65_coord hn 3)
              (by simp [claim65_coord]) (by omega) q z)).Nonempty) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 2) (claim65_coord hn 3)
              (by simp [claim65_coord]) (by omega) q z)).card : ℚ) /
        ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).card : ℚ) := by
  classical
  let pset : Finset (Fin (2 * n)) :=
    {claim65_coord hn 0, claim65_coord hn 2}
  let qset : Finset (Fin (2 * n)) :=
    {claim65_coord hn 1, claim65_coord hn 3}
  have hdisjoint : Disjoint pset qset := by
    rw [Finset.disjoint_left]
    simp [pset, qset, claim65_coord]
  have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [pset, qset, claim65_coord]
    omega
  have hpr : pset.card + (n - 2) = n := by
    simp [pset, claim65_coord]
    omega
  have hs : n - 2 = (2 * n - 4) / 2 := by omega
  let bad : BooleanCube n₁ × Slice (2 * n) n → Prop :=
    fun z =>
      claim65_edgePolynomialLift
          (claim65_coord hn 0) (claim65_coord hn 1)
          (by simp [claim65_coord]) (by omega) p z ≠
        claim65_edgePolynomialLift
          (claim65_coord hn 2) (claim65_coord hn 3)
          (by simp [claim65_coord]) (by omega) q z
  let evalP : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → G :=
    fun z =>
      GroupPolynomial.eval p
        (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
          claim65_fixedEndpointEdgeCoordinate (r := n)
            (claim65_coord hn 0) (claim65_coord hn 1)
            pset qset hdisjoint hcard hpr true w.1 w.2) z
  let evalQ : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → G :=
    fun z =>
      GroupPolynomial.eval q
        (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
          claim65_fixedEndpointEdgeCoordinate (r := n)
            (claim65_coord hn 2) (claim65_coord hn 3)
            pset qset hdisjoint hcard hpr true w.1 w.2) z
  have hcard_eq :
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card =
        ((Finset.univ :
          Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
    have hcard_eq0 :=
      claim65_matching00_lift_disagreement_card_eq_residual hn p q
    dsimp at hcard_eq0
    simpa [bad, evalP, evalQ, pset, qset] using hcard_eq0
  have hfull_pos : 0 <
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card := by
    apply Finset.card_pos.mpr
    simpa [bad] using hne
  have hres_pos :
      0 < ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z => evalP z ≠ evalQ z)).card := by
    rw [← hcard_eq]
    exact hfull_pos
  have hres_ne : ∃ z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2),
      evalP z ≠ evalQ z := by
    rcases Finset.card_pos.mp hres_pos with ⟨z, hz⟩
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  have hlower := claim65_fixedEndpoint_pair_disagreement_prob_ge
    (n₁ := n₁) (n₀ := n) (M := 2 * n - 4) (r := n) (s := n - 2) (d := d)
    (claim65_coord hn 0) (claim65_coord hn 1)
    (claim65_coord hn 2) (claim65_coord hn 3)
    pset qset hdisjoint hcard hpr hs hN true true p q hp hq hres_ne
  have hden :
      Fintype.card (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) =
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).card := by
    rw [Fintype.card_prod, _root_.Slice.card]
    simp [BooleanCube, claim65_matchingOverlapFiber_card hn]
  calc
    (1 / 2 : ℚ) ^ (2 * d) ≤
        (((Finset.univ :
          Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card : ℚ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) : ℚ) :=
      hlower
    _ = (((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter bad).card : ℚ) /
        ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).card : ℚ) := by
      rw [hcard_eq, hden]

lemma claim65_matching_disagreement_prob_ge
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (b c : Fin 2)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne :
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 2) (claim65_coord hn 3)
              (by simp [claim65_coord]) (by omega) q z)).Nonempty) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 2) (claim65_coord hn 3)
              (by simp [claim65_coord]) (by omega) q z)).card : ℚ) /
        ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card : ℚ) := by
  classical
  let pset : Finset (Fin (2 * n)) :=
    if b = 0 then
      if c = 0 then {claim65_coord hn 0, claim65_coord hn 2}
      else {claim65_coord hn 0, claim65_coord hn 3}
    else if c = 0 then
      {claim65_coord hn 1, claim65_coord hn 2}
    else {claim65_coord hn 1, claim65_coord hn 3}
  let qset : Finset (Fin (2 * n)) :=
    if b = 0 then
      if c = 0 then {claim65_coord hn 1, claim65_coord hn 3}
      else {claim65_coord hn 1, claim65_coord hn 2}
    else if c = 0 then
      {claim65_coord hn 0, claim65_coord hn 3}
    else {claim65_coord hn 0, claim65_coord hn 2}
  have hdisjoint : Disjoint pset qset := by
    dsimp [pset, qset]
    fin_cases b <;> fin_cases c <;> simp [claim65_coord]
  have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    fin_cases b <;> fin_cases c
    all_goals
      simp [pset, qset, claim65_coord]
      omega
  have hpr : pset.card + (n - 2) = n := by
    fin_cases b <;> fin_cases c <;>
      simp [pset, claim65_coord] <;> omega
  have hs : n - 2 = (2 * n - 4) / 2 := by omega
  let bit₁ : Bool := if b = 0 then true else false
  let bit₂ : Bool := if c = 0 then true else false
  let e :
      BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
        {z : BooleanCube n₁ × Slice (2 * n) n //
          z.2 ∈ claim65_matchingOverlapSet hn b c} :=
    Fin.cases
        (Fin.cases (claim65_matching00OverlapFiberEquiv hn)
          (fun _ => claim65_matching01OverlapFiberEquiv hn))
        (fun _ => Fin.cases (claim65_matching10OverlapFiberEquiv hn)
          (fun _ => claim65_matching11OverlapFiberEquiv hn)) b c
  let bad : BooleanCube n₁ × Slice (2 * n) n → Prop :=
    fun z =>
      claim65_edgePolynomialLift
          (claim65_coord hn 0) (claim65_coord hn 1)
          (by simp [claim65_coord]) (by omega) p z ≠
        claim65_edgePolynomialLift
          (claim65_coord hn 2) (claim65_coord hn 3)
          (by simp [claim65_coord]) (by omega) q z
  let evalP : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → G :=
    fun z =>
      GroupPolynomial.eval p
        (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
          claim65_fixedEndpointEdgeCoordinate
            (claim65_coord hn 0) (claim65_coord hn 1)
            pset qset hdisjoint hcard hpr bit₁ w.1 w.2) z
  let evalQ : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → G :=
    fun z =>
      GroupPolynomial.eval q
        (fun w : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) =>
          claim65_fixedEndpointEdgeCoordinate
            (claim65_coord hn 2) (claim65_coord hn 3)
            pset qset hdisjoint hcard hpr bit₂ w.1 w.2) z
  have hcard_eq :
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card =
        ((Finset.univ :
          Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
    have hcard0 :
        (@Finset.filter
          (BooleanCube n₁ × Slice (2 * n) n)
          bad (fun a => Classical.propDecidable (bad a))
          (claim65_matchingOverlapFiber (n₁ := n₁) hn b c)).card =
          (@Finset.filter
            (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))
            (fun z => bad ((e z).1))
            (fun z => Classical.propDecidable (bad ((e z).1)))
            (Finset.univ :
              Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)))).card := by
      simpa [e] using
        (claim65_matching_disagreement_card_eq_residual hn b c bad)
    have hiff : ∀ z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2),
        bad ((e z).1) ↔ evalP z ≠ evalQ z := by
      intro z
      have hmap :
          (e z).1 =
            (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
        fin_cases b <;> fin_cases c <;> rfl
      rw [hmap]
      dsimp [bad, evalP, evalQ]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        (claim65_coord hn 0) (claim65_coord hn 1)
        (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
        (by omega) bit₁
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₁, pset, claim65_coord])
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₁, qset, claim65_coord])
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₁, qset, claim65_coord])
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₁, pset, claim65_coord])
        z.1 z.2 p]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        (claim65_coord hn 2) (claim65_coord hn 3)
        (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
        (by omega) bit₂
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₂, pset, claim65_coord])
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₂, qset, claim65_coord])
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₂, qset, claim65_coord])
        (by fin_cases b <;> fin_cases c <;>
          simp [bit₂, pset, claim65_coord])
        z.1 z.2 q]
    calc
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card =
          (@Finset.filter
            (BooleanCube n₁ × Slice (2 * n) n)
            bad (fun a => Classical.propDecidable (bad a))
            (claim65_matchingOverlapFiber (n₁ := n₁) hn b c)).card := by
        congr 1
        ext z
        simp
      _ = (@Finset.filter
          (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))
          (fun z => bad ((e z).1))
          (fun z => Classical.propDecidable (bad ((e z).1)))
          (Finset.univ :
            Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)))).card := hcard0
      _ = ((Finset.univ :
          Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => bad ((e z).1))).card := by
        congr 1
        ext z
        simp
      _ = ((Finset.univ :
          Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro z hz
        exact hiff z
  have hfull_pos : 0 <
      ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card := by
    apply Finset.card_pos.mpr
    simpa [bad] using hne
  have hres_pos : 0 <
      ((Finset.univ :
        Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z => evalP z ≠ evalQ z)).card := by
    rw [← hcard_eq]
    exact hfull_pos
  have hres_ne : ∃ z : BooleanCube n₁ × Slice (2 * n - 4) (n - 2),
      evalP z ≠ evalQ z := by
    rcases Finset.card_pos.mp hres_pos with ⟨z, hz⟩
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  have hlower := claim65_fixedEndpoint_pair_disagreement_prob_ge
    (claim65_coord hn 0) (claim65_coord hn 1)
    (claim65_coord hn 2) (claim65_coord hn 3)
    pset qset hdisjoint hcard hpr hs hN bit₁ bit₂ p q hp hq hres_ne
  have hden :
      Fintype.card (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) =
        (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card := by
    rw [Fintype.card_prod, _root_.Slice.card]
    simp [BooleanCube, claim65_matchingOverlapFiber_card hn]
  have hfinal :
      (1 / 2 : ℚ) ^ (2 * d) ≤
        (((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card : ℚ) /
          ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card : ℚ) := by
    calc
      (1 / 2 : ℚ) ^ (2 * d) ≤
          (((Finset.univ :
            Finset (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
            (fun z => evalP z ≠ evalQ z)).card : ℚ) /
            (Fintype.card (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) : ℚ) :=
        hlower
      _ = (((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter bad).card : ℚ) /
          ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card : ℚ) := by
        rw [hcard_eq, hden]
  simpa [bad] using hfinal

lemma claim65_star_disagreement_prob_ge
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 3) (b : Fin 2)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne :
      ((claim65_starOverlapFiber (n₁ := n₁) hn b).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 2)
              (by simp [claim65_coord]) (by omega) q z)).Nonempty) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((claim65_starOverlapFiber (n₁ := n₁) hn b).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 2)
              (by simp [claim65_coord]) (by omega) q z)).card : ℚ) /
        ((claim65_starOverlapFiber (n₁ := n₁) hn b).card : ℚ) := by
  classical
  let bad : BooleanCube n₁ × Slice (2 * n) n → Prop :=
    fun z =>
      claim65_edgePolynomialLift
          (claim65_coord hn 0) (claim65_coord hn 1)
          (by simp [claim65_coord]) (by omega) p z ≠
        claim65_edgePolynomialLift
          (claim65_coord hn 0) (claim65_coord hn 2)
          (by simp [claim65_coord]) (by omega) q z
  have filter_card_eq_of_equiv
      {β : Type} [Fintype β] [DecidableEq β]
      (E : Finset (BooleanCube n₁ × Slice (2 * n) n))
      (carrier : BooleanCube n₁ × Slice (2 * n) n → Prop)
      (e : β ≃ {z : BooleanCube n₁ × Slice (2 * n) n // carrier z})
      (hcarrier : ∀ z, carrier z ↔ z ∈ E) :
      (E.filter bad).card =
        ((Finset.univ : Finset β).filter (fun z => bad (e z).1)).card := by
    let ef :
        {z : β // bad (e z).1} ≃
          {z : BooleanCube n₁ × Slice (2 * n) n // z ∈ E.filter bad} :=
      { toFun := fun z =>
          ⟨(e z.1).1, Finset.mem_filter.mpr
            ⟨(hcarrier _).mp (e z.1).property, z.property⟩⟩
        invFun := fun z =>
          ⟨e.symm ⟨z.1, (hcarrier _).mpr (Finset.mem_filter.mp z.property).1⟩,
            by simpa using (Finset.mem_filter.mp z.property).2⟩
        left_inv := by
          intro z
          apply Subtype.ext
          simp
        right_inv := by
          intro z
          apply Subtype.ext
          change (e (e.symm ⟨z.1, _⟩)).1 = z.1
          exact congrArg Subtype.val (e.apply_symm_apply ⟨z.1, _⟩) }
    calc
      (E.filter bad).card =
          Fintype.card {z // z ∈ E.filter bad} := (Fintype.card_coe _).symm
      _ = Fintype.card {z : β // bad (e z).1} :=
        (Fintype.card_congr ef).symm
      _ = ((Finset.univ : Finset β).filter (fun z => bad (e z).1)).card := by
        rw [Fintype.card_subtype]
  fin_cases b
  · let pset : Finset (Fin (2 * n)) :=
      {claim65_coord hn 1, claim65_coord hn 2}
    let qset : Finset (Fin (2 * n)) := {claim65_coord hn 0}
    have hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, claim65_coord]
    have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 3 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, claim65_coord]
      omega
    have hpr : pset.card + (n - 2) = n := by
      simp [pset, claim65_coord]
      omega
    have hs : n - 2 = (2 * n - 3) / 2 := by omega
    let e := claim65_starZeroOverlapFiberEquiv (n₁ := n₁) hn
    let evalP : BooleanCube n₁ × Slice (2 * n - 3) (n - 2) → G :=
      fun z => GroupPolynomial.eval p
        (fun w => claim65_fixedEndpointEdgeCoordinate
          (claim65_coord hn 0) (claim65_coord hn 1)
          pset qset hdisjoint hcard hpr false w.1 w.2) z
    let evalQ : BooleanCube n₁ × Slice (2 * n - 3) (n - 2) → G :=
      fun z => GroupPolynomial.eval q
        (fun w => claim65_fixedEndpointEdgeCoordinate
          (claim65_coord hn 0) (claim65_coord hn 2)
          pset qset hdisjoint hcard hpr false w.1 w.2) z
    have hiff : ∀ z, bad (e z).1 ↔ evalP z ≠ evalQ z := by
      intro z
      have hmap : (e z).1 =
          (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
        rfl
      rw [hmap]
      dsimp [bad, evalP, evalQ]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        (claim65_coord hn 0) (claim65_coord hn 1)
        (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
        (by omega) false
        (by simp) (by simp [qset, claim65_coord]) (by simp)
        (by simp [pset, claim65_coord]) z.1 z.2 p]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        (claim65_coord hn 0) (claim65_coord hn 2)
        (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
        (by omega) false
        (by simp) (by simp [qset, claim65_coord]) (by simp)
        (by simp [pset, claim65_coord]) z.1 z.2 q]
    have hcard_eq :
        ((claim65_starOverlapFiber (n₁ := n₁) hn 0).filter bad).card =
          ((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
            (fun z => evalP z ≠ evalQ z)).card := by
      calc
        _ = ((Finset.univ : Finset
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
              (fun z => bad (e z).1)).card := by
          exact filter_card_eq_of_equiv
            (claim65_starOverlapFiber (n₁ := n₁) hn 0)
            (fun z => z.2 ∈ claim65_starOverlapSet hn 0) e
            (by intro z; simp [claim65_starOverlapFiber])
        _ = _ := by
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro z hz
          exact hiff z
    have hres_ne : ∃ z, evalP z ≠ evalQ z := by
      have hpos : 0 < ((Finset.univ : Finset
          (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
        rw [← hcard_eq]
        exact Finset.card_pos.mpr (by simpa [bad] using hne)
      rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2⟩
    have hlower := claim65_fixedEndpoint_pair_disagreement_prob_ge
      (claim65_coord hn 0) (claim65_coord hn 1)
      (claim65_coord hn 0) (claim65_coord hn 2)
      pset qset hdisjoint hcard hpr hs hN false false p q hp hq hres_ne
    have hden :
        Fintype.card (BooleanCube n₁ × Slice (2 * n - 3) (n - 2)) =
          (claim65_starOverlapFiber (n₁ := n₁) hn 0).card := by
      calc
        _ = Fintype.card {z : BooleanCube n₁ × Slice (2 * n) n //
            z.2 ∈ claim65_starOverlapSet hn 0} := Fintype.card_congr e
        _ = _ := by
          rw [claim65_starOverlapSubtype_card hn 0,
            claim65_starOverlapFiber_card hn 0]
    simpa [bad] using (show
      (1 / 2 : ℚ) ^ (2 * d) ≤
        (((claim65_starOverlapFiber (n₁ := n₁) hn 0).filter bad).card : ℚ) /
          ((claim65_starOverlapFiber (n₁ := n₁) hn 0).card : ℚ) by
      calc
        _ ≤ (((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 2))).filter
            (fun z => evalP z ≠ evalQ z)).card : ℚ) /
            (Fintype.card
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 2)) : ℚ) := hlower
        _ = _ := by rw [hcard_eq, hden])
  · let pset : Finset (Fin (2 * n)) := {claim65_coord hn 0}
    let qset : Finset (Fin (2 * n)) :=
      {claim65_coord hn 1, claim65_coord hn 2}
    have hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, claim65_coord]
    have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 3 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, claim65_coord]
      omega
    have hpr : pset.card + (n - 1) = n := by
      simp [pset, claim65_coord]
      omega
    have hs : n - 2 = (2 * n - 3) / 2 := by omega
    have hupperSize : n - 1 = (2 * n - 3) - (n - 2) := by omega
    let e := claim65_starOneDirectOverlapFiberEquiv (n₁ := n₁) hn
    let evalP : BooleanCube n₁ × Slice (2 * n - 3) (n - 1) → G :=
      fun z => GroupPolynomial.eval p
        (fun w => claim65_fixedEndpointEdgeCoordinate
          (claim65_coord hn 0) (claim65_coord hn 1)
          pset qset hdisjoint hcard hpr true w.1 w.2) z
    let evalQ : BooleanCube n₁ × Slice (2 * n - 3) (n - 1) → G :=
      fun z => GroupPolynomial.eval q
        (fun w => claim65_fixedEndpointEdgeCoordinate
          (claim65_coord hn 0) (claim65_coord hn 2)
          pset qset hdisjoint hcard hpr true w.1 w.2) z
    have hiff : ∀ z, bad (e z).1 ↔ evalP z ≠ evalQ z := by
      intro z
      have hmap : (e z).1 =
          (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
        rfl
      rw [hmap]
      dsimp [bad, evalP, evalQ]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        (claim65_coord hn 0) (claim65_coord hn 1)
        (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
        (by omega) true
        (by simp [pset, claim65_coord]) (by simp)
        (by simp [qset, claim65_coord]) (by simp) z.1 z.2 p]
      rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
        (claim65_coord hn 0) (claim65_coord hn 2)
        (by simp [claim65_coord]) pset qset hdisjoint hcard hpr
        (by omega) true
        (by simp [pset, claim65_coord]) (by simp)
        (by simp [qset, claim65_coord]) (by simp) z.1 z.2 q]
    have hcard_eq :
        ((claim65_starOverlapFiber (n₁ := n₁) hn 1).filter bad).card =
          ((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
            (fun z => evalP z ≠ evalQ z)).card := by
      calc
        _ = ((Finset.univ : Finset
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
              (fun z => bad (e z).1)).card := by
          exact filter_card_eq_of_equiv
            (claim65_starOverlapFiber (n₁ := n₁) hn 1)
            (fun z => z.2 ∈ claim65_starOverlapSet hn 1) e
            (by intro z; simp [claim65_starOverlapFiber])
        _ = _ := by
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro z hz
          exact hiff z
    have hres_ne : ∃ z, evalP z ≠ evalQ z := by
      have hpos : 0 < ((Finset.univ : Finset
          (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
        rw [← hcard_eq]
        exact Finset.card_pos.mpr (by simpa [bad] using hne)
      rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2⟩
    have hlower := claim65_fixedEndpoint_upper_disagreement_prob_ge
      (n₁ := n₁) (n₀ := n) (M := 2 * n - 3) (r := n)
      (s := n - 2) (u := n - 1) (d := d)
      (claim65_coord hn 0) (claim65_coord hn 1)
      (claim65_coord hn 0) (claim65_coord hn 2)
      pset qset hdisjoint hcard (by omega)
      hpr hupperSize hs hN true p q hp hq (by
        simpa only [evalP, evalQ] using hres_ne)
    have hden :
        Fintype.card (BooleanCube n₁ × Slice (2 * n - 3) (n - 1)) =
          (claim65_starOverlapFiber (n₁ := n₁) hn 1).card := by
      calc
        _ = Fintype.card {z : BooleanCube n₁ × Slice (2 * n) n //
            z.2 ∈ claim65_starOverlapSet hn 1} := Fintype.card_congr e
        _ = _ := by
          rw [claim65_starOverlapSubtype_card hn 1,
            claim65_starOverlapFiber_card hn 1]
    simpa [bad] using (show
      (1 / 2 : ℚ) ^ (2 * d) ≤
        (((claim65_starOverlapFiber (n₁ := n₁) hn 1).filter bad).card : ℚ) /
          ((claim65_starOverlapFiber (n₁ := n₁) hn 1).card : ℚ) by
      calc
        _ ≤ (((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 3) (n - 1))).filter
            (fun z => evalP z ≠ evalQ z)).card : ℚ) /
            (Fintype.card
              (BooleanCube n₁ × Slice (2 * n - 3) (n - 1)) : ℚ) := by
          simpa only [evalP, evalQ] using hlower
        _ = _ := by rw [hcard_eq, hden])

/-- Two functions agree everywhere on `E` if their disagreement density on `E` is at most
`16 δ` with `δ ≤ 2^(-(2d+6))`, while any nonempty disagreement set has density at least
`2^(-2d)`. -/
lemma claim65_exact_agreement_of_card_upper_and_distance_lower
    {α G : Type*}
    (E : Finset α) (q₁ q₂ : α → G) (d : ℕ) (delta : ℝ)
    (hE : 0 < E.card)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hupper :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        16 * delta * (E.card : ℝ))
    (hlower :
      ∀ _hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty,
        (1 / 2 : ℝ) ^ (2 * d) ≤
          ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
            (E.card : ℝ)) :
    E.filter (fun z => q₁ z ≠ q₂ z) = ∅ := by
  classical
  by_contra hne
  have hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne
  have hEreal : (0 : ℝ) < (E.card : ℝ) := by
    exact_mod_cast hE
  have hlower' := hlower hbad
  have hratio :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
          (E.card : ℝ) ≤ 16 * delta := by
    calc
      _ ≤ (16 * delta * (E.card : ℝ)) /
          (E.card : ℝ) :=
        div_le_div_of_nonneg_right hupper (by positivity)
      _ = 16 * delta := by field_simp
  have hbase : (1 / 2 : ℝ) ^ (2 * d) ≤ 16 * delta :=
    le_trans hlower' hratio
  have hpowpos : 0 < (1 / 2 : ℝ) ^ (2 * d) := by positivity
  have hupperpow :
      16 * delta ≤ 16 * (1 / 2 : ℝ) ^ (2 * d + 6) := by
    gcongr
  have hstrict :
      16 * (1 / 2 : ℝ) ^ (2 * d + 6) <
        (1 / 2 : ℝ) ^ (2 * d) := by
    rw [pow_add]
    norm_num
    nlinarith
  nlinarith

/-- TR26-152 Claim 6.5, star case, for the first two star edges `(0, 1)` and `(0, 2)`: if the
lifted local degree-`d` polynomials of `p` and `q` each disagree with `f` on at most a `δ`
fraction of their restriction sets, with `δ ≤ 2^(-(2d+6))` and `2d ≤ 2n - 3`, then the two
lifts agree on the overlap fiber `claim65_starOverlapFiber hn b`. -/
lemma claim65_star_agreement
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 3) (b : Fin 2) (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).filter
        (fun z =>
          f z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z)).card : ℝ) ≤
      delta * (claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card)
    (hbad₂ :
      (((claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).filter
        (fun z =>
          f z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 2)
              (by simp [claim65_coord]) (by omega) q z)).card : ℝ) ≤
      delta * (claim61_starSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card) :
    (claim65_starOverlapFiber (n₁ := n₁) hn b).filter
      (fun z : BooleanCube n₁ × Slice (2 * n) n =>
        claim65_edgePolynomialLift
            (claim65_coord hn 0) (claim65_coord hn 1)
            (by simp [claim65_coord]) (by omega) p z ≠
          claim65_edgePolynomialLift
            (claim65_coord hn 0) (claim65_coord hn 2)
            (by simp [claim65_coord]) (by omega) q z) = ∅ := by
  classical
  let E := claim65_starOverlapFiber (n₁ := n₁) hn b
  let q₁ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z => claim65_edgePolynomialLift
      (claim65_coord hn 0) (claim65_coord hn 1)
      (by simp [claim65_coord]) (by omega) p z
  let q₂ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z => claim65_edgePolynomialLift
      (claim65_coord hn 0) (claim65_coord hn 2)
      (by simp [claim65_coord]) (by omega) q z
  have hE : 0 < E.card := by
    dsimp [E]
    rw [claim65_starOverlapFiber_card hn]
    have hchoose : 0 < (2 * n - 3).choose (n - 1) :=
      Nat.choose_pos (by omega)
    positivity
  have hupperEight :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        8 * delta * (E.card : ℝ) := by
    dsimp [E]
    exact claim65_star_overlap_disagreement_card_le hn b delta f q₁ q₂
      (by simpa [q₁] using hbad₁)
      (by simpa [q₂] using hbad₂)
      hdelta_nonneg
  have hupper :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        16 * delta * (E.card : ℝ) := by
    calc
      _ ≤ 8 * delta * (E.card : ℝ) := hupperEight
      _ ≤ 16 * delta * (E.card : ℝ) := by
        have hcard_nonneg : (0 : ℝ) ≤ E.card := by positivity
        nlinarith
  have hlower :
      ∀ _hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty,
        (1 / 2 : ℝ) ^ (2 * d) ≤
          ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
            (E.card : ℝ) := by
    intro hbad
    have hbad' :
        (claim65_starOverlapFiber (n₁ := n₁) hn b).filter
          (fun z => q₁ z ≠ q₂ z) |>.Nonempty := by
      simpa [E] using hbad
    have hrat := claim65_star_disagreement_prob_ge hn hN b p q hp hq
      (by simpa [q₁, q₂] using hbad')
    have hrat' :
        ((1 / 2 : ℚ) : ℝ) ^ (2 * d) ≤
          ((((claim65_starOverlapFiber (n₁ := n₁) hn b).filter
            (fun z => q₁ z ≠ q₂ z)).card : ℚ) /
            ((claim65_starOverlapFiber (n₁ := n₁) hn b).card : ℚ) : ℝ) := by
      exact_mod_cast hrat
    norm_num at hrat'
    simpa [E] using hrat'
  have hexact := claim65_exact_agreement_of_card_upper_and_distance_lower
    E q₁ q₂ d delta hE hdelta hupper hlower
  simpa [E, q₁, q₂] using hexact

lemma claim65_matching00_agreement
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4) (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).filter
        (fun z =>
          f z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z)).card : ℝ) ≤
      delta * (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card)
    (hbad₂ :
      (((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).filter
        (fun z =>
          f z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 2) (claim65_coord hn 3)
              (by simp [claim65_coord]) (by omega) q z)).card : ℝ) ≤
      delta * (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card) :
    (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter
      (fun z : BooleanCube n₁ × Slice (2 * n) n =>
        claim65_edgePolynomialLift
            (claim65_coord hn 0) (claim65_coord hn 1)
            (by simp [claim65_coord]) (by omega) p z ≠
          claim65_edgePolynomialLift
            (claim65_coord hn 2) (claim65_coord hn 3)
            (by simp [claim65_coord]) (by omega) q z) = ∅ := by
  classical
  let E := claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0
  let q₁ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z =>
      claim65_edgePolynomialLift
        (claim65_coord hn 0) (claim65_coord hn 1)
        (by simp [claim65_coord]) (by omega) p z
  let q₂ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z =>
      claim65_edgePolynomialLift
        (claim65_coord hn 2) (claim65_coord hn 3)
        (by simp [claim65_coord]) (by omega) q z
  have hE : 0 < E.card := by
    dsimp [E]
    rw [claim65_matchingOverlapFiber_card hn]
    have hchoose : 0 < (2 * n - 4).choose (n - 2) :=
      Nat.choose_pos (by omega)
    positivity
  have hupper :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        16 * delta * (E.card : ℝ) := by
    dsimp [E]
    exact claim65_matching_overlap_disagreement_card_le hn 0 0 delta f q₁ q₂
      (by simpa [q₁] using hbad₁)
      (by simpa [q₂] using hbad₂)
      hdelta_nonneg
  have hlower :
      ∀ _hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty,
        (1 / 2 : ℝ) ^ (2 * d) ≤
          ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
            (E.card : ℝ) := by
    intro hbad
    have hbad' :
        (claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter
          (fun z => q₁ z ≠ q₂ z) |>.Nonempty := by
      simpa [E] using hbad
    have hrat := claim65_matching00_disagreement_prob_ge hn hN p q hp hq
      (by simpa [q₁, q₂] using hbad')
    have hrat' :
        ((1 / 2 : ℚ) : ℝ) ^ (2 * d) ≤
          ((((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).filter
            (fun z => q₁ z ≠ q₂ z)).card : ℚ) /
            ((claim65_matchingOverlapFiber (n₁ := n₁) hn 0 0).card : ℚ) : ℝ) := by
      exact_mod_cast hrat
    norm_num at hrat'
    simpa [E] using hrat'
  have hexact := claim65_exact_agreement_of_card_upper_and_distance_lower
    E q₁ q₂ d delta hE hdelta hupper hlower
  simpa [E, q₁, q₂] using hexact

/-- TR26-152 Claim 6.5, matching case, for the first two matching edges `(0, 1)` and `(2, 3)`:
under the same local error bounds as `claim65_star_agreement` and `2d ≤ 2n - 4`, the two
lifted local polynomials agree on every overlap fiber `claim65_matchingOverlapFiber hn b c`. -/
lemma claim65_matching_agreement
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4) (b c : Fin 2) (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).filter
        (fun z =>
          f z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 0) (claim65_coord hn 1)
              (by simp [claim65_coord]) (by omega) p z)).card : ℝ) ≤
      delta * (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨0, by omega⟩).card)
    (hbad₂ :
      (((claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).filter
        (fun z =>
          f z ≠
            claim65_edgePolynomialLift
              (claim65_coord hn 2) (claim65_coord hn 3)
              (by simp [claim65_coord]) (by omega) q z)).card : ℝ) ≤
      delta * (claim61_matchingSet (n₁ := n₁) (t := 2) (by omega)
        ⟨1, by omega⟩).card) :
    (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
      (fun z : BooleanCube n₁ × Slice (2 * n) n =>
        claim65_edgePolynomialLift
            (claim65_coord hn 0) (claim65_coord hn 1)
            (by simp [claim65_coord]) (by omega) p z ≠
          claim65_edgePolynomialLift
            (claim65_coord hn 2) (claim65_coord hn 3)
            (by simp [claim65_coord]) (by omega) q z) = ∅ := by
  classical
  let E := claim65_matchingOverlapFiber (n₁ := n₁) hn b c
  let q₁ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z =>
      claim65_edgePolynomialLift
        (claim65_coord hn 0) (claim65_coord hn 1)
        (by simp [claim65_coord]) (by omega) p z
  let q₂ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z =>
      claim65_edgePolynomialLift
        (claim65_coord hn 2) (claim65_coord hn 3)
        (by simp [claim65_coord]) (by omega) q z
  have hE : 0 < E.card := by
    dsimp [E]
    rw [claim65_matchingOverlapFiber_card hn]
    have hchoose : 0 < (2 * n - 4).choose (n - 2) :=
      Nat.choose_pos (by omega)
    positivity
  have hupper :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        16 * delta * (E.card : ℝ) := by
    dsimp [E]
    exact claim65_matching_overlap_disagreement_card_le hn b c delta f q₁ q₂
      (by simpa [q₁] using hbad₁)
      (by simpa [q₂] using hbad₂)
      hdelta_nonneg
  have hlower :
      ∀ _hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty,
        (1 / 2 : ℝ) ^ (2 * d) ≤
          ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
            (E.card : ℝ) := by
    intro hbad
    have hbad' :
        (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
          (fun z => q₁ z ≠ q₂ z) |>.Nonempty := by
      simpa [E] using hbad
    have hrat := claim65_matching_disagreement_prob_ge hn hN b c p q hp hq
      (by simpa [q₁, q₂] using hbad')
    have hrat' :
        ((1 / 2 : ℚ) : ℝ) ^ (2 * d) ≤
          ((((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).filter
            (fun z => q₁ z ≠ q₂ z)).card : ℚ) /
            ((claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card : ℚ) : ℝ) := by
      exact_mod_cast hrat
    norm_num at hrat'
    simpa [E] using hrat'
  have hexact := claim65_exact_agreement_of_card_upper_and_distance_lower
    E q₁ q₂ d delta hE hdelta hupper hlower
  simpa [E, q₁, q₂] using hexact

end

end Slice.LowDegreeTest
