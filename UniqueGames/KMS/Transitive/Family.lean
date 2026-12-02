import UniqueGames.KMS.Transitive.Game
import Mathlib.Tactic

/-!
# KMS: maximal cloud families and 1-to-1 transport

In the independent-set reduction of Khot–Minzer–Safra (KMS), an independent set gives one family
of Boolean-cube labels in each cloud. This file defines independence and maximality at the level
of these families, proves that every independent family extends to a maximal one whose families
are monotone, and proves a step the paper leaves implicit: for a maximal family, a 1-to-1 edge
`u → v` with permutation `σ` forces the family at `v` to be the `σ`-image of the family at `u`
(`family_eq_permute_of_oneToOne`). The last theorems use this to choose junta data consistently
on each class of vertices joined by 1-to-1 edges.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace TransitiveFamily

open TransitiveColoring
open TransitiveGame
open FriedgutRounding
open Boolean.RussoMargulis

noncomputable section

/-- Two cloud labels `A, B ⊆ Fin n` (as Boolean vectors) are compatible for the constraint `c`:
some `a ∈ A` and `b ∈ B` satisfy `c`. -/
def cloudCompatible {n t : ℕ} (c : Constraint n t)
    (A B : Boolean.BooleanCube n) : Prop :=
  ∃ a, A a = true ∧ ∃ b, B b = true ∧ accepts c a b

/-- The family assignment `F` is independent: across every edge `u → v` with constraint `c`,
every label in `F u` is compatible with every label in `F v`. -/
def independentFamily
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (F : α → Finset (Boolean.BooleanCube n)) : Prop :=
  ∀ ⦃u v : α⦄, ∀ {c : Constraint n t},
    G.edge u v = some c →
      ∀ A ∈ F u, ∀ B ∈ F v, cloudCompatible c A B

/-- Adds the label `B` to the family at `v`, leaving all other families unchanged. -/
def insertFamily
    {α : Type*} [DecidableEq α] {n : ℕ}
    (F : α → Finset (Boolean.BooleanCube n))
    (v : α) (B : Boolean.BooleanCube n) :
    α → Finset (Boolean.BooleanCube n) :=
  fun x => if x = v then insert B (F x) else F x

/-- `F` is a maximal independent family: it is independent, and adding any new label to any
vertex destroys independence. -/
def maximalIndependentFamily
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (F : α → Finset (Boolean.BooleanCube n)) : Prop :=
  independentFamily G F ∧
    ∀ v B, B ∉ F v →
      ¬ independentFamily G (insertFamily F v B)

/-! ## Finite maximal-family extension -/

lemma cloudCompatible_mono_left {n t : ℕ} (c : Constraint n t)
    {A A' B : Boolean.BooleanCube n} (hAA' : A ≤ A')
    (h : cloudCompatible c A B) : cloudCompatible c A' B := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  refine ⟨a, ?_, b, hb, hab⟩
  have hle : (true : Bool) ≤ A' a := by
    simpa [ha] using hAA' a
  exact Bool.eq_true_of_true_le hle

lemma cloudCompatible_mono_right {n t : ℕ} (c : Constraint n t)
    {A B B' : Boolean.BooleanCube n} (hBB' : B ≤ B')
    (h : cloudCompatible c A B) : cloudCompatible c A B' := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  refine ⟨a, ha, b, ?_, hab⟩
  have hle : (true : Bool) ≤ B' b := by
    simpa [hb] using hBB' b
  exact Bool.eq_true_of_true_le hle

lemma cloudCompatible_mono {n t : ℕ} (c : Constraint n t)
    {A A' B B' : Boolean.BooleanCube n} (hAA' : A ≤ A') (hBB' : B ≤ B')
    (h : cloudCompatible c A B) : cloudCompatible c A' B' :=
  cloudCompatible_mono_right c hBB' (cloudCompatible_mono_left c hAA' h)

lemma independentFamily_insert_of_superset
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (F : α → Finset (Boolean.BooleanCube n))
    (hF : independentFamily G F) {v : α}
    {A B : Boolean.BooleanCube n} (hA : A ∈ F v) (hAB : A ≤ B) :
    independentFamily G (insertFamily F v B) := by
  intro u w c hedge C hC D hD
  by_cases huv : u = v
  · subst u
    have hC' : C = B ∨ C ∈ F v := by
      simpa [insertFamily] using hC
    by_cases hwv : w = v
    · subst w
      have hD' : D = B ∨ D ∈ F v := by
        simpa [insertFamily] using hD
      rcases hC' with rfl | hC'
      · rcases hD' with rfl | hD'
        · exact cloudCompatible_mono c hAB hAB
            (hF hedge A hA A hA)
        · exact cloudCompatible_mono_left c hAB (hF hedge A hA D hD')
      · rcases hD' with rfl | hD'
        · exact cloudCompatible_mono_right c hAB (hF hedge C hC' A hA)
        · exact hF hedge C hC' D hD'
    · have hD' : D ∈ F w := by
        simpa [insertFamily, hwv] using hD
      rcases hC' with rfl | hC'
      · exact cloudCompatible_mono_left c hAB (hF hedge A hA D hD')
      · exact hF hedge C hC' D hD'
  · have hC' : C ∈ F u := by
      simpa [insertFamily, huv] using hC
    by_cases hwv : w = v
    · subst w
      have hD' : D = B ∨ D ∈ F v := by
        simpa [insertFamily] using hD
      rcases hD' with rfl | hD'
      · exact cloudCompatible_mono_right c hAB (hF hedge C hC' A hA)
      · exact hF hedge C hC' D hD'
    · have hD' : D ∈ F w := by
        simpa [insertFamily, hwv] using hD
      exact hF hedge C hC' D hD'

/-- The finite set of all family assignments `α → Finset (BooleanCube n)`. -/
def allCloudFamilies
    {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} [Fintype (Boolean.BooleanCube n)]
    [DecidableEq (Boolean.BooleanCube n)] :
    Finset (α → Finset (Boolean.BooleanCube n)) :=
  Fintype.piFinset (fun _ : α => (Finset.univ : Finset (Finset (Boolean.BooleanCube n))))

/-- The total number of labels in a family assignment. -/
def cloudFamilyCard
    {α : Type*} [Fintype α] {n : ℕ}
    (F : α → Finset (Boolean.BooleanCube n)) : ℕ :=
  ∑ x : α, (F x).card

/-- Every independent family `F₀` extends to a maximal independent family `F ⊇ F₀` whose families
are all monotone. -/
theorem exists_maximalIndependentFamily_of_independentFamily
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t : ℕ} (G : Game α n t)
    (F₀ : α → Finset (Boolean.BooleanCube n))
    (hF₀ : independentFamily G F₀) :
    ∃ F : α → Finset (Boolean.BooleanCube n),
      maximalIndependentFamily G F ∧
        (∀ x, F₀ x ⊆ F x) ∧
        (∀ x, monotoneFamily (F x)) := by
  classical
  let candidates : Finset (α → Finset (Boolean.BooleanCube n)) :=
    (allCloudFamilies (α := α) (n := n)).filter fun F =>
      independentFamily G F ∧ ∀ x, F₀ x ⊆ F x
  have hF₀all : F₀ ∈ allCloudFamilies (α := α) (n := n) := by
    apply Fintype.mem_piFinset.mpr
    intro x
    exact Finset.mem_univ _
  have hF₀cand : F₀ ∈ candidates := by
    rw [Finset.mem_filter]
    exact ⟨hF₀all, hF₀, fun x => Finset.Subset.rfl⟩
  have hcand : candidates.Nonempty := ⟨F₀, hF₀cand⟩
  obtain ⟨F, hFcand, hFmax⟩ :=
    Finset.exists_max_image candidates cloudFamilyCard hcand
  have hFdata := Finset.mem_filter.mp hFcand
  have hFind : independentFamily G F := hFdata.2.1
  have hFsub : ∀ x, F₀ x ⊆ F x := hFdata.2.2
  have hFmaximal : ∀ v B, B ∉ F v →
      ¬ independentFamily G (insertFamily F v B) := by
    intro v B hB hInsert
    have hInsertAll : insertFamily F v B ∈
        allCloudFamilies (α := α) (n := n) := by
      apply Fintype.mem_piFinset.mpr
      intro x
      exact Finset.mem_univ _
    have hInsertSub : ∀ x, F₀ x ⊆ (insertFamily F v B) x := by
      intro x C hC
      by_cases hx : x = v
      · subst x
        simpa [insertFamily] using Finset.mem_insert_of_mem (hFsub v hC)
      · simpa [insertFamily, hx] using hFsub x hC
    have hInsertCand : insertFamily F v B ∈ candidates := by
      simp only [candidates, Finset.mem_filter]
      exact ⟨hInsertAll, hInsert, hInsertSub⟩
    have hcard_le := hFmax (insertFamily F v B) hInsertCand
    have hcard_lt : cloudFamilyCard F < cloudFamilyCard (insertFamily F v B) := by
      unfold cloudFamilyCard
      apply Finset.sum_lt_sum
      · intro x _
        by_cases hxv : x = v
        · subst x
          simp only [insertFamily]
          change (F v).card ≤ (insert B (F v)).card
          rw [Finset.card_insert_of_notMem hB]
          omega
        · simp [insertFamily, hxv]
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        simp only [insertFamily]
        change (F v).card < (insert B (F v)).card
        rw [Finset.card_insert_of_notMem hB]
        omega
    exact (Nat.not_lt_of_ge hcard_le) hcard_lt
  have hFmaximalFamily : maximalIndependentFamily G F :=
    ⟨hFind, hFmaximal⟩
  have hFmono : ∀ x, monotoneFamily (F x) := by
    intro x A B hA hAB
    by_contra hB
    have hInsert := independentFamily_insert_of_superset G F hFind hA hAB
    exact hB (False.elim ((hFmaximal x B hB) hInsert))
  exact ⟨F, hFmaximalFamily, hFsub, hFmono⟩

/-- `u` and `v` are equal or joined by a 1-to-1 edge. In a transitive game this is an
equivalence relation (`oneToOneSetoidOn`). -/
def oneToOneRelated
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (u v : α) : Prop :=
  u = v ∨ ∃ σ : Equiv.Perm (Fin n),
    G.edge u v = some (.oneToOne σ)

lemma oneToOneRelated_refl
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (u : α) : oneToOneRelated G u u :=
  Or.inl rfl

lemma oneToOneRelated_symm
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) {u v : α} (h : oneToOneRelated G u v) :
    oneToOneRelated G v u := by
  rcases h with rfl | ⟨σ, hσ⟩
  · exact Or.inl rfl
  · obtain ⟨ρ, hρ, hρsymm⟩ := symmetric_oneToOne G hσ
    exact Or.inr ⟨σ.symm, hρsymm ▸ hρ⟩

lemma oneToOneRelated_trans
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) {u v w : α}
    (huv : oneToOneRelated G u v) (hvw : oneToOneRelated G v w) :
    oneToOneRelated G u w := by
  rcases huv with rfl | ⟨σ, hσ⟩
  · exact hvw
  rcases hvw with rfl | ⟨τ, hτ⟩
  · exact Or.inr ⟨σ, hσ⟩
  · obtain ⟨ρ, hρ, hρcomp⟩ := transitive_oneToOne G hσ hτ
    exact Or.inr ⟨σ.trans τ, hρcomp ▸ hρ⟩

/-- The relation `oneToOneRelated` as a setoid on the vertices of `X`. -/
def oneToOneSetoidOn
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) :
    Setoid {x : α // x ∈ X} where
  r := fun x y => oneToOneRelated G x.val y.val
  iseqv := ⟨fun x => oneToOneRelated_refl G x.val,
    fun h => oneToOneRelated_symm G h,
    fun hxy hyz => oneToOneRelated_trans G hxy hyz⟩

/-- The vertices of `X` that are equal or 1-to-1 related to `x₀`. -/
def oneToOneClass
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) (x₀ : α) : Finset α :=
  by
    classical
    exact X.filter (oneToOneRelated G x₀)

lemma mem_oneToOneClass
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) (x₀ x : α) :
    x ∈ oneToOneClass G X x₀ ↔ x ∈ X ∧ oneToOneRelated G x₀ x := by
  simp [oneToOneClass]

lemma oneToOneClass_hclique
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) (x₀ : α) {x : α}
    (hx : x ∈ oneToOneClass G X x₀) :
    x = x₀ ∨ ∃ σ : Equiv.Perm (Fin n),
      G.edge x₀ x = some (.oneToOne σ) := by
  rcases (mem_oneToOneClass G X x₀ x).1 hx |>.2 with h | ⟨σ, hσ⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨σ, hσ⟩

lemma mem_oneToOneClass_self
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (X : Finset α) (x₀ : α) (hx₀ : x₀ ∈ X) :
    x₀ ∈ oneToOneClass G X x₀ := by
  exact (mem_oneToOneClass G X x₀ x₀).2 ⟨hx₀, oneToOneRelated_refl G x₀⟩

lemma cloudCompatible_reverse {n t : ℕ} (c : Constraint n t)
    (A B : Boolean.BooleanCube n)
    (h : cloudCompatible (reverseConstraint c) B A) :
    cloudCompatible c A B := by
  obtain ⟨b, hb, a, ha, hacc⟩ := h
  exact ⟨a, ha, b, hb, (accepts_reverse_iff c a b).1 hacc⟩

lemma cloudCompatible_of_composeOne {n t : ℕ}
    (σ : Equiv.Perm (Fin n)) (c : Constraint n t)
    (A B : Boolean.BooleanCube n)
    (h : cloudCompatible (composeOne σ c) A B) :
    cloudCompatible c (permuteCube σ A) B := by
  obtain ⟨a, ha, b, hb, hacc⟩ := h
  obtain ⟨m, hσ, hc⟩ := (accepts_composeOne_iff σ c a b).1 hacc
  have hσ' : σ a = m := by
    simpa [accepts] using hσ
  refine ⟨m, ?_, b, hb, hc⟩
  rw [← hσ']
  change A (σ.symm (σ a)) = true
  simpa using ha

/-- In a maximal independent family, a 1-to-1 edge `u → v` with permutation `σ` sends every label
of `F u` to a label `permuteCube σ A` of `F v`. -/
theorem mem_family_of_oneToOne
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (F : α → Finset (Boolean.BooleanCube n))
    (hmax : maximalIndependentFamily G F)
    {u v : α} {σ : Equiv.Perm (Fin n)}
    (hedge : G.edge u v = some (.oneToOne σ))
    (A : Boolean.BooleanCube n) (hA : A ∈ F u) :
    permuteCube σ A ∈ F v := by
  classical
  have hnew_left :
      ∀ {y : α}, ∀ {c : Constraint n t},
        G.edge v y = some c →
          ∀ B, B ∈ F y → cloudCompatible c (permuteCube σ A) B := by
    intro y c hcy B hB
    obtain ⟨c', hcomp, _, hcompRel⟩ :=
      transitive_composeOne G hedge hcy
    have hcompose : cloudCompatible (composeOne σ c) A B := by
      obtain ⟨a, ha, b, hb, hab⟩ := hmax.1 hcomp A hA B hB
      exact ⟨a, ha, b, hb, (hcompRel a b).1 hab⟩
    exact cloudCompatible_of_composeOne σ c A B hcompose
  by_contra hB
  apply hmax.2 v (permuteCube σ A) hB
  intro x y c hxyedge a ha b hb
  by_cases hx : x = v
  · subst x
    have ha' : a = permuteCube σ A ∨ a ∈ F v := by
      simpa [insertFamily, eq_comm] using ha
    by_cases hy : y = v
    · subst y
      have hc : c = (.oneToOne (1 : Equiv.Perm (Fin n))) := by
        rw [G.diagonal v] at hxyedge
        exact Option.some.inj hxyedge.symm
      subst c
      have hb' : b = permuteCube σ A ∨ b ∈ F v := by
        simpa [insertFamily, eq_comm] using hb
      rcases ha' with rfl | haF
      · rcases hb' with rfl | hbF
        · obtain ⟨a₀, ha₀, _, _, _⟩ :=
            hmax.1 (G.diagonal u) A hA A hA
          refine ⟨σ a₀, ?_, σ a₀, ?_, ?_⟩
          · change A (σ.symm (σ a₀)) = true
            simpa using ha₀
          · change A (σ.symm (σ a₀)) = true
            simpa using ha₀
          · simp [accepts]
        · exact hnew_left hxyedge b hbF
      · rcases hb' with rfl | hbF
        · obtain ⟨c', hrev, _, hrevIff⟩ := G.symmetric hxyedge
          obtain ⟨p, hp, q, hq, hpq⟩ :=
            hnew_left hrev a haF
          refine ⟨q, hq, p, hp, ?_⟩
          exact (hrevIff (a := q) (b := p)).2 hpq
        · exact hmax.1 hxyedge a haF b hbF
    · have hby : b ∈ F y := by
        simpa [insertFamily, hy] using hb
      rcases ha' with rfl | haF
      · exact hnew_left hxyedge b hby
      · exact hmax.1 hxyedge a haF b hby
  · have haf : a ∈ F x := by
      simpa [insertFamily, hx] using ha
    by_cases hy : y = v
    · subst y
      have hb' : b = permuteCube σ A ∨ b ∈ F v := by
        simpa [insertFamily, eq_comm] using hb
      rcases hb' with rfl | hbF
      · obtain ⟨c', hrev, _, hrevIff⟩ := G.symmetric hxyedge
        obtain ⟨p, hp, q, hq, hpq⟩ :=
          hnew_left hrev a haf
        refine ⟨q, hq, p, hp, ?_⟩
        exact (hrevIff (a := q) (b := p)).2 hpq
      · exact hmax.1 hxyedge a haf b hbF
    · have hbf : b ∈ F y := by
        simpa [insertFamily, hy] using hb
      exact hmax.1 hxyedge a haf b hbf

/-- In a maximal independent family, a 1-to-1 edge `u → v` with permutation `σ` gives
`F v = permuteFamily σ (F u)`. -/
theorem family_eq_permute_of_oneToOne
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (F : α → Finset (Boolean.BooleanCube n))
    (hmax : maximalIndependentFamily G F)
    {u v : α} {σ : Equiv.Perm (Fin n)}
    (hedge : G.edge u v = some (.oneToOne σ)) :
    F v = permuteFamily σ (F u) := by
  classical
  ext B
  constructor
  · intro hB
    have hedge' : G.edge v u = some (.oneToOne σ.symm) := by
      obtain ⟨ρ, hρ, hρsymm⟩ := symmetric_oneToOne G hedge
      exact hρsymm ▸ hρ
    have hpre := mem_family_of_oneToOne G F hmax hedge' B hB
    exact Finset.mem_map.mpr ⟨permuteCube σ.symm B, hpre, by
      ext i
      simp [permuteCube]⟩
  · intro hB
    obtain ⟨A, hA, hmap⟩ := Finset.mem_map.mp hB
    have htransport := mem_family_of_oneToOne G F hmax hedge A hA
    have hmap' : permuteCube σ A = B := by
      simpa using hmap
    rw [← hmap']
    exact htransport

/-- Let `F` be a maximal independent family. On a set `C` of vertices that are equal to `x₀` or
joined to it by a 1-to-1 edge, junta data `(J₀, a₀)` for the family at `x₀` transports along the
edge permutations to junta data at every vertex of `C`, with the families, sets, points and
extended juntas all related by the same permutation. -/
theorem exists_clique_equivariant_trace_data
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) (F : α → Finset (Boolean.BooleanCube n))
    (hmax : maximalIndependentFamily G F)
    (C : Finset α) (x₀ : α) (hx₀ : x₀ ∈ C)
    (hclique : ∀ x ∈ C,
      x = x₀ ∨ ∃ σ : Equiv.Perm (Fin n),
        G.edge x₀ x = some (.oneToOne σ))
    (q τ : ℝ) (J₀ : Finset (Fin n)) (a₀ : Boolean.BooleanCube n)
    (ha₀ : a₀ ∈ cubeThresholdFamily n J₀ q (F x₀) (3 / 4 : ℝ)) :
    ∃ σ : α → Equiv.Perm (Fin n), ∃ J : α → Finset (Fin n),
      ∃ a : α → Boolean.BooleanCube n,
        (∀ x ∈ C, x = x₀ ∨
          G.edge x₀ x = some (.oneToOne (σ x))) ∧
        (∀ x ∈ C, F x = permuteFamily (σ x) (F x₀)) ∧
        (∀ x ∈ C, J x = J₀.image (σ x)) ∧
        (∀ x ∈ C, a x = permuteCube (σ x) a₀) ∧
        (∀ x ∈ C,
          a x ∈ cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)) ∧
        (∀ x ∈ C, (J x).card = J₀.card) ∧
        (∀ x ∈ C,
          extendedJunta n q (F x) (J x) τ =
            (extendedJunta n q (F x₀) J₀ τ).image (σ x)) ∧
        (∀ u ∈ C, ∀ v ∈ C, ∀ ρ,
          G.edge u v = some (.oneToOne ρ) →
            J v = (J u).image ρ) := by
  classical
  let C' := {x : α // x ∈ C}
  have hedge_exists : ∀ x : C', x.val ≠ x₀ →
      ∃ σ : Equiv.Perm (Fin n),
        G.edge x₀ x.val = some (.oneToOne σ) := by
    intro x hx
    rcases hclique x.val x.property with h | h
    · exact (hx h).elim
    · exact h
  let σ' : C' → Equiv.Perm (Fin n) := fun x =>
    if h : x.val = x₀ then 1 else Classical.choose (hedge_exists x h)
  have hσ'edge : ∀ x : C', x.val ≠ x₀ →
      G.edge x₀ x.val = some (.oneToOne (σ' x)) := by
    intro x hx
    dsimp [σ']
    rw [dite_eq_right hx]
    exact Classical.choose_spec (hedge_exists x hx)
  have hpermuteFamily_one (S : Finset (Boolean.BooleanCube n)) :
      permuteFamily (1 : Equiv.Perm (Fin n)) S = S := by
    ext B
    simp [permuteFamily, permuteCube]
  have hfamily' : ∀ x : C',
      F x.val = permuteFamily (σ' x) (F x₀) := by
    intro x
    by_cases hx : x.val = x₀
    · have hxeq : x = ⟨x₀, hx₀⟩ := Subtype.ext hx
      subst x
      simp only [σ', dite_eq_left]
      rw [hpermuteFamily_one]
    · exact family_eq_permute_of_oneToOne G F hmax (hσ'edge x hx)
  obtain ⟨J', a', hJ', ha', hthreshold', hcard', hEJ'⟩ :=
    exists_equivariant_trace_data (α := C') ⟨x₀, hx₀⟩ q τ σ'
      (fun x => F x.val) J₀ a₀ hfamily' ha₀
  let σ : α → Equiv.Perm (Fin n) := fun x =>
    if hx : x ∈ C then σ' ⟨x, hx⟩ else 1
  let J : α → Finset (Fin n) := fun x =>
    if hx : x ∈ C then J' ⟨x, hx⟩ else J₀
  let a : α → Boolean.BooleanCube n := fun x =>
    if hx : x ∈ C then a' ⟨x, hx⟩ else a₀
  have hσ_rep : σ x₀ = 1 := by
    simp [σ, hx₀, σ']
  have hJ_rep : J x₀ = J₀ := by
    have h := hJ' ⟨x₀, hx₀⟩
    simpa [J, hx₀, σ'] using h
  refine ⟨σ, J, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxx : x = x₀
    · exact Or.inl hxx
    · right
      simpa [σ, hx] using hσ'edge ⟨x, hx⟩ hxx
  · intro x hx
    simpa [σ, hx] using hfamily' ⟨x, hx⟩
  · intro x hx
    simpa [σ, J, hx] using hJ' ⟨x, hx⟩
  · intro x hx
    simpa [σ, a, hx] using ha' ⟨x, hx⟩
  · intro x hx
    simpa [σ, J, a, hx] using hthreshold' ⟨x, hx⟩
  · intro x hx
    simpa [J, hx] using hcard' ⟨x, hx⟩
  · intro x hx
    simpa [σ, J, hx] using hEJ' ⟨x, hx⟩
  · intro u hu v hv ρ hedge
    by_cases hu₀ : u = x₀
    · subst u
      by_cases hv₀ : v = x₀
      · subst v
        have hρ : ρ = (1 : Equiv.Perm (Fin n)) := by
          simpa using Option.some.inj (hedge.symm.trans (G.diagonal x₀))
        simp [hρ]
      · have hσv : G.edge x₀ v = some (.oneToOne (σ v)) := by
          simpa [σ, hv] using hσ'edge ⟨v, hv⟩ hv₀
        have hρ : σ v = ρ := by
          simpa using Option.some.inj (hσv.symm.trans hedge)
        have hJv := hJ' ⟨v, hv⟩
        have hσv' : σ' ⟨v, hv⟩ = σ v := by
          simp [σ, hv]
        rw [show J v = J' ⟨v, hv⟩ by simp [J, hv], hJv, hσv', hρ, hJ_rep]
    · have hσu : G.edge x₀ u = some (.oneToOne (σ u)) := by
        simpa [σ, hu] using hσ'edge ⟨u, hu⟩ hu₀
      have hcomp : G.edge x₀ v =
          some (.oneToOne ((σ u).trans ρ)) := by
        obtain ⟨ρ', hcomp, hρ'⟩ := transitive_oneToOne G hσu hedge
        rw [← hρ']
        exact hcomp
      have hJu := hJ' ⟨u, hu⟩
      have hσu' : σ' ⟨u, hu⟩ = σ u := by
        simp [σ, hu]
      by_cases hv₀ : v = x₀
      · subst v
        have hcompOne : (σ u).trans ρ = (1 : Equiv.Perm (Fin n)) := by
          simpa using Option.some.inj (hcomp.symm.trans (G.diagonal x₀))
        have hρ : ρ = (σ u).symm := by
          apply Equiv.ext
          intro b
          have hb := congrArg
            (fun e : Equiv.Perm (Fin n) => e ((σ u).symm b)) hcompOne
          simpa using hb
        rw [hJ_rep, show J u = J' ⟨u, hu⟩ by simp [J, hu], hJu, hσu', hρ]
        simp [Finset.image_image, Function.comp_def]
      · have hσv : G.edge x₀ v = some (.oneToOne (σ v)) := by
          simpa [σ, hv] using hσ'edge ⟨v, hv⟩ hv₀
        have hρ : (σ u).trans ρ = σ v := by
          simpa using Option.some.inj (hcomp.symm.trans hσv)
        have hJv := hJ' ⟨v, hv⟩
        have hσv' : σ' ⟨v, hv⟩ = σ v := by
          simp [σ, hv]
        rw [show J v = J' ⟨v, hv⟩ by simp [J, hv],
          show J u = J' ⟨u, hu⟩ by simp [J, hu], hJv, hJu, hσv', hσu']
        rw [← hρ]
        simp [Finset.image_image, Function.comp_def]

/-- Let `F` be a maximal independent family. If every vertex of `X` has junta data (a set `J` of
size at most `k`, a nonempty `3/4`-threshold family, and an extended junta of size at most `j`),
then the sets `J x` can be chosen with these three properties and so that every 1-to-1 edge
`u → v` of `X` with permutation `σ` satisfies `J v = σ(J u)`. The proof fixes one representative
per 1-to-1 class and transports its data. -/
theorem exists_classwise_transported_focus
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t : ℕ} (G : Game α n t) (X : Finset α)
    (F : α → Finset (Boolean.BooleanCube n))
    (hmax : maximalIndependentFamily G F)
    (q : ℝ) (k j : ℕ) (τ : ℝ)
    (hdata : ∀ x ∈ X, ∃ J : Finset (Fin n), ∃ a : Boolean.BooleanCube n,
      J.card ≤ k ∧
      a ∈ cubeThresholdFamily n J q (F x) (3 / 4 : ℝ) ∧
      ((extendedJunta n q (F x) J τ).card : ℝ) ≤ (j : ℝ)) :
    ∃ J : α → Finset (Fin n),
      (∀ x ∈ X,
        (J x).card ≤ k ∧
          (cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)).Nonempty ∧
          ((extendedJunta n q (F x) (J x) τ).card : ℝ) ≤ (j : ℝ)) ∧
      (∀ u ∈ X, ∀ v ∈ X, ∀ σ,
        G.edge u v = some (.oneToOne σ) →
          J v = (J u).image σ) := by
  classical
  let β := {x : α // x ∈ X}
  let : Setoid β := oneToOneSetoidOn G X
  let : DecidableRel ((· ≈ ·) : β → β → Prop) :=
    fun x y => Classical.propDecidable _
  let Q := Quotient (inferInstance : Setoid β)
  let : Fintype Q :=
    Fintype.ofSurjective Quotient.mk'' Quotient.mk''_surjective
  let classCarrier : Q → Finset α := fun r =>
    (X.attach.filter (fun x : β => Quotient.mk' x = r)).image Subtype.val
  have hrep_mem (r : Q) : (Quotient.out r).val ∈ classCarrier r := by
    apply Finset.mem_image.mpr
    refine ⟨Quotient.out r, ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_attach X (Quotient.out r), Quotient.out_eq r⟩
  have hclass_rel (r : Q) {x : α} (hx : x ∈ classCarrier r) :
      oneToOneRelated G (Quotient.out r).val x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hrel : (Quotient.out r : β) ≈ y := by
      apply Quotient.exact
      exact (Quotient.out_eq r).trans (Finset.mem_filter.mp hy).2.symm
    exact hrel
  have hbase (r : Q) :
      ∃ J : Finset (Fin n), ∃ a : Boolean.BooleanCube n,
        J.card ≤ k ∧
        a ∈ cubeThresholdFamily n J q
          (F (Quotient.out r).val) (3 / 4 : ℝ) ∧
        ((extendedJunta n q (F (Quotient.out r).val) J τ).card : ℝ) ≤
          (j : ℝ) := by
    exact hdata (Quotient.out r).val (Quotient.out r).property
  let Jbase : Q → Finset (Fin n) := fun r =>
    Classical.choose (hbase r)
  let abase : Q → Boolean.BooleanCube n := fun r =>
    Classical.choose (Classical.choose_spec (hbase r))
  have hbase_spec (r : Q) :
      (Jbase r).card ≤ k ∧
        abase r ∈ cubeThresholdFamily n (Jbase r) q
          (F (Quotient.out r).val) (3 / 4 : ℝ) ∧
        ((extendedJunta n q (F (Quotient.out r).val) (Jbase r) τ).card : ℝ) ≤
          (j : ℝ) := by
    dsimp [Jbase, abase]
    exact Classical.choose_spec (Classical.choose_spec (hbase r))
  have hlocal (r : Q) :
      ∃ σ : α → Equiv.Perm (Fin n), ∃ J : α → Finset (Fin n),
        ∃ a : α → Boolean.BooleanCube n,
          (∀ x ∈ classCarrier r, x = (Quotient.out r).val ∨
            G.edge (Quotient.out r).val x =
              some (.oneToOne (σ x))) ∧
          (∀ x ∈ classCarrier r,
            F x = permuteFamily (σ x) (F (Quotient.out r).val)) ∧
          (∀ x ∈ classCarrier r,
            J x = (Jbase r).image (σ x)) ∧
          (∀ x ∈ classCarrier r,
            a x = permuteCube (σ x) (abase r)) ∧
          (∀ x ∈ classCarrier r,
            a x ∈ cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)) ∧
          (∀ x ∈ classCarrier r, (J x).card = (Jbase r).card) ∧
          (∀ x ∈ classCarrier r,
            extendedJunta n q (F x) (J x) τ =
              (extendedJunta n q (F (Quotient.out r).val)
                (Jbase r) τ).image (σ x)) ∧
          (∀ u ∈ classCarrier r, ∀ v ∈ classCarrier r, ∀ ρ,
            G.edge u v = some (.oneToOne ρ) →
              J v = (J u).image ρ) := by
    apply exists_clique_equivariant_trace_data G F hmax
      (classCarrier r) (Quotient.out r).val (hrep_mem r)
      (fun x hx => by
        rcases hclass_rel r hx with h | ⟨σ, hσ⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨σ, hσ⟩)
      q τ (Jbase r) (abase r)
    exact (hbase_spec r).2.1
  let σQ : Q → α → Equiv.Perm (Fin n) := fun r =>
    Classical.choose (hlocal r)
  let JQ : Q → α → Finset (Fin n) := fun r =>
    Classical.choose (Classical.choose_spec (hlocal r))
  let aQ : Q → α → Boolean.BooleanCube n := fun r =>
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hlocal r)))
  have hlocal_spec (r : Q) :
      (∀ x ∈ classCarrier r, x = (Quotient.out r).val ∨
        G.edge (Quotient.out r).val x =
          some (.oneToOne (σQ r x))) ∧
      (∀ x ∈ classCarrier r,
        F x = permuteFamily (σQ r x) (F (Quotient.out r).val)) ∧
      (∀ x ∈ classCarrier r,
        JQ r x = (Jbase r).image (σQ r x)) ∧
      (∀ x ∈ classCarrier r,
        aQ r x = permuteCube (σQ r x) (abase r)) ∧
      (∀ x ∈ classCarrier r,
        aQ r x ∈ cubeThresholdFamily n (JQ r x) q (F x) (3 / 4 : ℝ)) ∧
      (∀ x ∈ classCarrier r, (JQ r x).card = (Jbase r).card) ∧
      (∀ x ∈ classCarrier r,
        extendedJunta n q (F x) (JQ r x) τ =
          (extendedJunta n q (F (Quotient.out r).val)
            (Jbase r) τ).image (σQ r x)) ∧
      (∀ u ∈ classCarrier r, ∀ v ∈ classCarrier r, ∀ ρ,
        G.edge u v = some (.oneToOne ρ) →
          JQ r v = (JQ r u).image ρ) := by
    dsimp [σQ, JQ, aQ]
    exact Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hlocal r)))
  let J : α → Finset (Fin n) := fun x =>
    if hx : x ∈ X then JQ (Quotient.mk' ⟨x, hx⟩) x else ∅
  refine ⟨J, ?_, ?_⟩
  · intro x hx
    let r : Q := Quotient.mk' ⟨x, hx⟩
    have hxc : x ∈ classCarrier r := by
      apply Finset.mem_image.mpr
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_attach X ⟨x, hx⟩, rfl⟩
    rcases hlocal_spec r with ⟨_, _, hJ, ha, hthreshold, hcard, hEJ, _⟩
    have hJcard : (J x).card ≤ k := by
      have hcard' := hcard x hxc
      calc
        (J x).card = (Jbase r).card := by simpa [J, hx, r] using hcard'
        _ ≤ k := (hbase_spec r).1
    have hthreshold' :
        (cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)).Nonempty := by
      refine ⟨aQ r x, ?_⟩
      simpa [J, hx, r] using hthreshold x hxc
    have hEJ' :
        ((extendedJunta n q (F x) (J x) τ).card : ℝ) ≤ (j : ℝ) := by
      have hEq := hEJ x hxc
      have hcardEq :
          (extendedJunta n q (F x) (J x) τ).card =
            (extendedJunta n q (F (Quotient.out r).val)
              (Jbase r) τ).card := by
        rw [show extendedJunta n q (F x) (J x) τ =
            extendedJunta n q (F x) (JQ r x) τ by simp [J, hx, r],
          hEq]
        exact Finset.card_image_of_injective _ (σQ r x).injective
      rw [hcardEq]
      exact (hbase_spec r).2.2
    exact ⟨hJcard, hthreshold', hEJ'⟩
  · intro u hu v hv ρ hedge
    let ru : Q := Quotient.mk' ⟨u, hu⟩
    let rv : Q := Quotient.mk' ⟨v, hv⟩
    have hqeq : ru = rv := by
      apply Quotient.sound
      change oneToOneRelated G u v
      exact Or.inr ⟨ρ, hedge⟩
    have huc : u ∈ classCarrier ru := by
      apply Finset.mem_image.mpr
      refine ⟨⟨u, hu⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_attach X ⟨u, hu⟩, rfl⟩
    have hvc : v ∈ classCarrier ru := by
      apply Finset.mem_image.mpr
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_attach X ⟨v, hv⟩, by simpa [rv] using hqeq.symm⟩
    rcases hlocal_spec ru with ⟨_, _, _, _, _, _, _, htransport⟩
    have hJpair := htransport u huc v hvc ρ hedge
    simpa [J, hu, hv, ru, rv, hqeq] using hJpair

end
end TransitiveFamily
end UniqueGames.KMS
