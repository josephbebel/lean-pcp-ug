import UniqueGames.KMS.Transitive.Family
import UniqueGames.DKKMS.Soundness.LemS
import Mathlib.Tactic

/-!
# KMS Appendix: the Biased Long Code conflict graph

The appendix of Khot–Minzer–Safra reduces 2-to-2 Games to Independent Set through the Biased
Long Code (BLC), and allows the Kneser graph to be added inside each cloud. This file defines
the resulting graph as a finite conflict relation. Its vertices are pairs `(x, A)` of a game
vertex and a subset `A` of the labels, and two vertices conflict when the game edge between
their clouds accepts no pair of labels from `A × B`. The diagonal edge `G.edge x x`, the
identity 1-to-1 constraint of `TransitiveGame.Game`, makes `(x, A)` and `(x, B)` conflict exactly
when `A` and `B` are disjoint, which gives the within-cloud Kneser edges.

The file also proves completeness (`exists_weightedIndependentSet_of_oneColoring`) and the
averaging step that starts the soundness analysis (`exists_large_cloud_subset_of_weight`).
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace BiasedLongCodeGraph
open Boolean

open TransitiveFamily
open TransitiveGame

noncomputable section

/-- A pair of BLC vertices is in conflict when the game edge has no compatible
pair of colors in their two labels. -/
def conflict
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t)
    (p q : α × Boolean.BooleanCube n) : Prop :=
  ∃ c : Constraint n t,
    G.edge p.1 q.1 = some c ∧ ¬ cloudCompatible c p.2 q.2

lemma conflict_symm
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t)
    {p q : α × Boolean.BooleanCube n}
    (h : conflict G p q) : conflict G q p := by
  obtain ⟨c, hedge, hnot⟩ := h
  obtain ⟨c', hedge', _, hiff⟩ := G.symmetric hedge
  refine ⟨c', hedge', ?_⟩
  intro hcompatible
  obtain ⟨b, hb, a, ha, hab⟩ := hcompatible
  exact hnot ⟨a, ha, b, hb, (hiff (a := a) (b := b)).2 hab⟩

/-- A finite independent set in the Kneser-augmented BLC conflict relation. -/
def independentSet
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t)
    (I : Finset (α × Boolean.BooleanCube n)) : Prop :=
  ∀ ⦃p q : α × Boolean.BooleanCube n⦄,
    p ∈ I → q ∈ I → ¬ conflict G p q

/-- The fiber of a BLC independent set inside one game cloud. -/
def fiberFamily
    {α : Type*} [DecidableEq α] {n : ℕ}
    (I : Finset (α × Boolean.BooleanCube n)) (x : α) :
    Finset (Boolean.BooleanCube n) :=
  (I.filter (fun p => p.1 = x)).image Prod.snd

@[simp] theorem mem_fiberFamily_iff
    {α : Type*} [DecidableEq α] {n : ℕ}
    (I : Finset (α × Boolean.BooleanCube n)) (x : α)
    (A : Boolean.BooleanCube n) :
    A ∈ fiberFamily I x ↔ (x, A) ∈ I := by
  constructor
  · intro hA
    obtain ⟨p, hp, hpA⟩ := Finset.mem_image.mp hA
    rcases p with ⟨y, B⟩
    have hp' := Finset.mem_filter.mp hp
    have hBA : B = A := by simpa using hpA
    have hxy : y = x := by simpa using hp'.2
    simpa [hxy, hBA] using hp'.1
  · intro hA
    exact Finset.mem_image.mpr ⟨(x, A),
      Finset.mem_filter.mpr ⟨hA, rfl⟩, rfl⟩

/-! ### From the paper's independent sets to independent families -/

/-- The fibers of a conflict-free BLC vertex set form an independent family of cloud families. -/
theorem independentFamily_of_independentSet
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t)
    (I : Finset (α × Boolean.BooleanCube n))
    (hI : independentSet G I) :
    independentFamily G (fiberFamily I) := by
  intro u v c hedge A hA B hB
  have hA' : (u, A) ∈ I :=
    (mem_fiberFamily_iff I u A).mp hA
  have hB' : (v, B) ∈ I :=
    (mem_fiberFamily_iff I v B).mp hB
  by_contra hcompatible
  exact (hI hA' hB') ⟨c, hedge, hcompatible⟩

/-- Conversely, the fiber family records exactly the conflict-free condition
on the product vertices. -/
theorem independentSet_of_independentFamily_fiberFamily
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t)
    (I : Finset (α × Boolean.BooleanCube n))
    (hF : independentFamily G (fiberFamily I)) :
    independentSet G I := by
  intro p q hp hq hconflict
  rcases p with ⟨u, A⟩
  rcases q with ⟨v, B⟩
  obtain ⟨c, hedge, hnot⟩ := hconflict
  have hA : A ∈ fiberFamily I u :=
    (mem_fiberFamily_iff I u A).mpr hp
  have hB : B ∈ fiberFamily I v :=
    (mem_fiberFamily_iff I v B).mpr hq
  exact hnot (hF hedge A hA B hB)

/-! ### Restricting the game to the retained cloud set -/

/-- The transitive game induced by a finite retained cloud set. -/
def restrictGame
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) :
    Game {x : α // x ∈ X} n t where
  edge u v := G.edge u.1 v.1
  valid_edge := by
    intro u v c h
    exact G.valid_edge h
  diagonal := by
    intro u
    exact G.diagonal u.1
  symmetric := by
    intro u v c h
    exact G.symmetric h
  transitive := by
    intro u v w σ c hσ hc
    exact G.transitive hσ hc

@[simp] theorem restrictGame_edge
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α)
    (u v : {x : α // x ∈ X}) :
    (restrictGame G X).edge u v = G.edge u.1 v.1 :=
  rfl

theorem independentFamily_restrict_of_independentSet
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α)
    (I : Finset (α × Boolean.BooleanCube n))
    (hI : independentSet G I) :
    independentFamily (restrictGame G X)
      (fun x : {x : α // x ∈ X} => fiberFamily I x.1) := by
  intro u v c hedge A hA B hB
  have hA' : (u.1, A) ∈ I :=
    (mem_fiberFamily_iff I u.1 A).mp hA
  have hB' : (v.1, B) ∈ I :=
    (mem_fiberFamily_iff I v.1 B).mp hB
  have hedge' : G.edge u.1 v.1 = some c := by
    simpa [restrictGame] using hedge
  by_contra hcompatible
  exact (hI hA' hB') ⟨c, hedge', hcompatible⟩

/-! ### The completeness star family -/

/-- The biased Long-Code family containing a fixed coordinate. -/
def coordinateStar (n : ℕ) (a : Fin n) : Finset (Boolean.BooleanCube n) :=
  Finset.univ.filter (fun x => x a = true)

/-- The paper's one-cloud completeness calculation: the family of sets containing a fixed
coordinate has `p`-biased weight `p`. -/
theorem cubeWeight_sum_coordinateStar (n : ℕ) (p : ℝ) (a : Fin n) :
    (∑ x ∈ coordinateStar n a, Boolean.MultilinearPoly.cubeWeight n p x) = p := by
  classical
  have hfactor (x : Boolean.BooleanCube n) :
      (if x a = true then Boolean.MultilinearPoly.cubeWeight n p x else 0) =
        ∏ i : Fin n,
          if i = a then (if x i then p else 0)
            else if x i then p else 1 - p := by
    by_cases hxa : x a = true
    · have hprod :
          (∏ i : Fin n,
            if i = a then (if x i then p else 0)
            else if x i then p else 1 - p) =
            (if x a then p else 0) *
              ∏ i ∈ (Finset.univ.erase a), if x i then p else 1 - p := by
        calc
          (∏ i : Fin n,
              if i = a then (if x i then p else 0)
              else if x i then p else 1 - p) =
              (if x a then p else 0) *
                ∏ i ∈ (Finset.univ.erase a),
                  (if i = a then (if x i then p else 0)
                    else if x i then p else 1 - p) := by
            simpa using
              (Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
                (fun i => if i = a then (if x i then p else 0)
                  else if x i then p else 1 - p)
                (Finset.mem_univ a)).symm
          _ = (if x a then p else 0) *
                ∏ i ∈ (Finset.univ.erase a), if x i then p else 1 - p := by
            congr 1
            apply Finset.prod_congr rfl
            intro i hi
            have hia : i ≠ a := (Finset.mem_erase.mp hi).1
            simp [hia]
      rw [hprod]
      simp only [hxa, ↓reduceIte]
      unfold Boolean.MultilinearPoly.cubeWeight
      simpa [hxa] using
        (Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
          (fun i => if x i then p else 1 - p) (Finset.mem_univ a)).symm
    · simp only [hxa]
      have hprod_zero :
          (∏ i : Fin n,
            if i = a then (if x i then p else 0)
            else if x i then p else 1 - p) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        simp [hxa]
      simp [hprod_zero]
  have hsum :
      (∑ x : Boolean.BooleanCube n,
        if x a = true then Boolean.MultilinearPoly.cubeWeight n p x else 0) = p := by
    simp_rw [hfactor]
    rw [← Fintype.piFinset_univ]
    rw [Finset.sum_prod_piFinset
      (s := (Finset.univ : Finset Bool))
      (g := fun i b => if i = a then (if b then p else 0)
        else if b then p else 1 - p)]
    simp
  simpa [coordinateStar, Finset.sum_filter] using hsum

/-- The product set used by the paper's completeness construction. -/
def starIndependentSet
    {α : Type*} [DecidableEq α] {n : ℕ}
    (X : Finset α) (C : α → Fin n) : Finset (α × Boolean.BooleanCube n) :=
  (X.product (Finset.univ : Finset (Boolean.BooleanCube n))).filter
    (fun z => z.2 (C z.1) = true)

@[simp] theorem mem_starIndependentSet_iff
    {α : Type*} [DecidableEq α] {n : ℕ}
    (X : Finset α) (C : α → Fin n)
    (z : α × Boolean.BooleanCube n) :
    z ∈ starIndependentSet X C ↔
      z.1 ∈ X ∧ z.2 (C z.1) = true := by
  simp [starIndependentSet]

theorem fiberFamily_starIndependentSet
    {α : Type*} [DecidableEq α] {n : ℕ}
    (X : Finset α) (C : α → Fin n) (x : α) :
    fiberFamily (starIndependentSet X C) x =
      if x ∈ X then coordinateStar n (C x) else ∅ := by
  classical
  ext A
  by_cases hx : x ∈ X <;> simp [fiberFamily, starIndependentSet, coordinateStar, hx]

/-! ### The paper's explicit completeness independent set -/

/-- A single-valued colouring of `X` satisfying all constraints between vertices of `X` gives a
conflict-free star-product set. The hypothesis also covers `u = v`, so it includes the diagonal
edges that carry the within-cloud Kneser conflicts. -/
theorem independentSet_starIndependentSet_of_coloring
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) (C : α → Fin n)
    (hcompatible :
      ∀ ⦃u v : α⦄, u ∈ X → v ∈ X →
        ∀ ⦃c : Constraint n t⦄,
          G.edge u v = some c → accepts c (C u) (C v)) :
    independentSet G (starIndependentSet X C) := by
  intro p q hp hq hconflict
  rcases p with ⟨u, A⟩
  rcases q with ⟨v, B⟩
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hu : u ∈ X := (Finset.mem_product.mp hp'.1).1
  have hv : v ∈ X := (Finset.mem_product.mp hq'.1).1
  have hA : A (C u) = true := hp'.2
  have hB : B (C v) = true := hq'.2
  obtain ⟨c, hedge, hnot⟩ := hconflict
  exact hnot ⟨C u, hA, C v, hB, hcompatible hu hv hedge⟩

/-! ### The paper's normalized cloud-weight decomposition -/

/-- The normalized BLC weight of a finite product-vertex set. -/
def weightedIndependentSetMass
    {α : Type*} [Fintype α] {n : ℕ}
    (p : ℝ) (I : Finset (α × Boolean.BooleanCube n)) : ℝ :=
  (∑ z ∈ I, Boolean.MultilinearPoly.cubeWeight n p z.2) /
    (Fintype.card α : ℝ)

/-- The full BLC vertex set has total weight one, as required by the paper's graph definition. -/
theorem weightedBLCVertexMass_eq_one
    {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} (p : ℝ) :
    weightedIndependentSetMass p
        (Finset.univ : Finset (α × Boolean.BooleanCube n)) = 1 := by
  unfold weightedIndependentSetMass
  rw [show
      (∑ z ∈ (Finset.univ : Finset (α × Boolean.BooleanCube n)),
          Boolean.MultilinearPoly.cubeWeight n p z.2) =
        ∑ z : α × Boolean.BooleanCube n,
          Boolean.MultilinearPoly.cubeWeight n p z.2 by simp]
  rw [Fintype.sum_prod_type]
  simp [Boolean.MultilinearPoly.sum_cubeWeight_eq_one, Fintype.card_ne_zero]

/-- Every finite BLC vertex set has mass in `[0, 1]` when `0 ≤ p ≤ 1`. -/
theorem weightedIndependentSetMass_mem_Icc
    {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset (α × Boolean.BooleanCube n)) :
    weightedIndependentSetMass p I ∈ Set.Icc (0 : ℝ) 1 := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hweight : ∀ z : α × Boolean.BooleanCube n,
      0 ≤ Boolean.MultilinearPoly.cubeWeight n p z.2 := by
    intro z
    unfold Boolean.MultilinearPoly.cubeWeight
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith
  constructor
  · unfold weightedIndependentSetMass
    exact div_nonneg (Finset.sum_nonneg fun z _ => hweight z) hcard.le
  · have hsubset :
        (∑ z ∈ I, Boolean.MultilinearPoly.cubeWeight n p z.2) ≤
          ∑ z ∈ (Finset.univ : Finset (α × Boolean.BooleanCube n)),
            Boolean.MultilinearPoly.cubeWeight n p z.2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun z _ _ => hweight z)
    have huniv :
        (∑ z ∈ (Finset.univ : Finset (α × Boolean.BooleanCube n)),
            Boolean.MultilinearPoly.cubeWeight n p z.2) = (Fintype.card α : ℝ) := by
      have htotal := weightedBLCVertexMass_eq_one (α := α) (n := n) p
      unfold weightedIndependentSetMass at htotal
      calc
        (∑ z ∈ (Finset.univ : Finset (α × Boolean.BooleanCube n)),
            Boolean.MultilinearPoly.cubeWeight n p z.2) =
            ((∑ z ∈ (Finset.univ : Finset (α × Boolean.BooleanCube n)),
              Boolean.MultilinearPoly.cubeWeight n p z.2) /
                (Fintype.card α : ℝ)) * (Fintype.card α : ℝ) := by
              field_simp [ne_of_gt hcard]
        _ = 1 * (Fintype.card α : ℝ) := by rw [htotal]
        _ = (Fintype.card α : ℝ) := by ring
    unfold weightedIndependentSetMass
    rw [div_le_iff₀ hcard]
    simpa [huniv] using hsubset

/-- The BLC vertex weight decomposes exactly into the average of the biased
  weights of its cloud fibers. -/
theorem weightedIndependentSetMass_eq_avg_fiberWeight
    {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}
    (p : ℝ) (I : Finset (α × Boolean.BooleanCube n)) :
    weightedIndependentSetMass p I =
      Probability.avg (fun x =>
        RussoMargulis.biasedFamilyWeight n p (fiberFamily I x)) := by
  unfold weightedIndependentSetMass Probability.avg RussoMargulis.biasedFamilyWeight
  simp only [RussoMargulis.familyIndicator, mem_fiberFamily_iff]
  rw [← Fintype.sum_prod_type
    (fun z : α × Boolean.BooleanCube n =>
      (if z ∈ I then (1 : ℝ) else 0) *
        Boolean.MultilinearPoly.cubeWeight n p z.2)]
  simp

theorem weightedIndependentSetMass_starIndependentSet
    {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}
    (p : ℝ) (X : Finset α) (C : α → Fin n) :
    weightedIndependentSetMass p (starIndependentSet X C) =
      ((X.card : ℝ) / (Fintype.card α : ℝ)) * p := by
  rw [weightedIndependentSetMass_eq_avg_fiberWeight]
  have hfamily : ∀ x : α,
      RussoMargulis.biasedFamilyWeight n p
          (fiberFamily (starIndependentSet X C) x) =
        if x ∈ X then p else 0 := by
    intro x
    rw [fiberFamily_starIndependentSet]
    by_cases hx : x ∈ X
    · simp only [hx, ↓reduceIte]
      unfold RussoMargulis.biasedFamilyWeight
      simp only [RussoMargulis.familyIndicator]
      simpa [coordinateStar, Finset.sum_filter] using
        (cubeWeight_sum_coordinateStar n p (C x))
    · simp [hx, RussoMargulis.biasedFamilyWeight, RussoMargulis.familyIndicator]
  unfold Probability.avg
  simp_rw [hfamily]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-! ### Completeness -/

/-- Completeness: if a single-valued colouring `C` satisfies every constraint inside a set `X` of at
least a `1 - δ` fraction of the vertices, then the star-product set is independent and has weight
at least `(1 - δ) p`. -/
theorem exists_weightedIndependentSet_of_oneColoring
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t) (X : Finset α) (C : α → Fin n)
    (p δ : ℝ) (hp0 : 0 ≤ p)
    (hsupport : (1 - δ) * (Fintype.card α : ℝ) ≤ (X.card : ℝ))
    (hcompatible :
      ∀ ⦃u v : α⦄, u ∈ X → v ∈ X →
        ∀ ⦃c : Constraint n t⦄,
          G.edge u v = some c → accepts c (C u) (C v)) :
    ∃ I : Finset (α × Boolean.BooleanCube n),
      independentSet G I ∧
        (1 - δ) * p ≤ weightedIndependentSetMass p I := by
  have hcardpos : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hratio : 1 - δ ≤ (X.card : ℝ) / (Fintype.card α : ℝ) := by
    exact (le_div_iff₀ hcardpos).2 hsupport
  refine ⟨starIndependentSet X C,
    independentSet_starIndependentSet_of_coloring G X C hcompatible, ?_⟩
  rw [weightedIndependentSetMass_starIndependentSet]
  exact mul_le_mul_of_nonneg_right hratio hp0

/-! ### The paper's large-cloud averaging step -/

/-- A weighted independent set of total mass at least `ε` has a set of clouds
of density at least `ε / 2` whose fibers each have mass at least `ε / 2`. -/
theorem exists_large_cloud_subset_of_weight
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n : ℕ} (p ε : ℝ)
    (I : Finset (α × Boolean.BooleanCube n))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hweight : ε ≤ weightedIndependentSetMass p I) :
    ∃ X : Finset α,
      ε / 2 * (Fintype.card α : ℝ) ≤ (X.card : ℝ) ∧
        ∀ x ∈ X,
          ε / 2 ≤ RussoMargulis.biasedFamilyWeight n p (fiberFamily I x) := by
  let f : α → ℝ := fun x =>
    RussoMargulis.biasedFamilyWeight n p (fiberFamily I x)
  have havg : ε ≤ Probability.avg f := by
    rw [← weightedIndependentSetMass_eq_avg_fiberWeight p I]
    exact hweight
  have havgOn : ε ≤ Probability.avgOn (Finset.univ : Finset α) f := by
    have huniv : Probability.avgOn (Finset.univ : Finset α) f = Probability.avg f := by
      simp [Probability.avgOn, Probability.avg, Fintype.card_ne_zero]
    rw [huniv]
    exact havg
  have hf1 : ∀ x ∈ (Finset.univ : Finset α), f x ≤ 1 := by
    intro x hx
    exact (RussoMargulis.biasedFamilyWeight_mem_Icc n p
      (fiberFamily I x) hp0 hp1).2
  have hcard := DKKMS.card_filter_le_of_le_avgOn
    (s := (Finset.univ : Finset α)) (f := f) hε hf1 havgOn
  refine ⟨(Finset.univ : Finset α).filter (fun x => ε / 2 ≤ f x), ?_, ?_⟩
  · simpa [f] using hcard
  · intro x hx
    simpa [f] using (Finset.mem_filter.mp hx).2

end
end BiasedLongCodeGraph
end UniqueGames.KMS
