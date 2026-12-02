import Hardness.Feige.Dinur.FrontierDegree
import CslibFrontier.Computability.PCP.Encoded.GenericComposition
import CslibFrontier.Computability.PCP.Encoded.Power
import CslibFrontier.Computability.PCP.Encoded.Amplification.Iteration
import CslibFrontier.Computability.PCP.Encoded.GapTheorem

/-! The generic composition import requires Frontier's Lean 4.36.0 fix in
`Foundations.Data.Nat.Log`. -/

namespace Hardness.Feige.DinurCNF

open Cslib.PCP Cslib.PCP.Encoded AssignmentTester

/-- The source block identifies the old edge. The destination block identifies either that
edge or one of its endpoints. -/
theorem composeEdge_endpoint_blocks {α I P R Q Γ : Type} {width : ℕ}
    (impl : Implementation α I P R Q Γ)
    (number : ComposeSlot I P R ≃ Fin width) (edge : Edge (α → α → Bool))
    (index : ℕ) (coins : R) (query : Q) :
    (impl.composeEdge number edge index coins query).src / width = index ∧
      let block := (impl.composeEdge number edge index coins query).dst / width
      block = index ∨ block = edge.src ∨ block = edge.dst := by
  have hblock (owner : ℕ) (slot : ComposeSlot I P R) :
      (owner * width + (number slot).val) / width = owner := by
    have hpos : 0 < width := Nat.zero_lt_of_lt (number slot).isLt
    rw [Nat.mul_comm owner width, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt (number slot).isLt, Nat.add_zero]
  refine ⟨hblock index _, ?_⟩
  let position := fun slot => Implementation.composePosition number index edge.src edge.dst slot / width
  change position (impl.query edge.constraint coins query) = index ∨
    position (impl.query edge.constraint coins query) = edge.src ∨
    position (impl.query edge.constraint coins query) = edge.dst
  rcases impl.query edge.constraint coins query with ⟨endpoint, slot⟩ | slot
  · by_cases h : endpoint = 0
    · exact Or.inr (Or.inl (by simp [position, Implementation.composePosition, h, hblock]))
    · exact Or.inr (Or.inr (by simp [position, Implementation.composePosition, h, hblock]))
  · exact Or.inl (hblock index _)

/-- Each incident composed edge comes from an incident original edge or from the unique original
edge with that block number, and has one of finitely many coin/query pairs. -/
theorem incidentDegreeLE_compose {α I P R Q Γ : Type} [Fintype R] [Fintype Q]
    {width D : ℕ} (impl : Implementation α I P R Q Γ)
    (number : ComposeSlot I P R ≃ Fin width) (coins : List R) (queries : List Q)
    (hc : coins.Nodup) (hq : queries.Nodup) (hmc : ∀ r, r ∈ coins) (hmq : ∀ q, q ∈ queries)
    (g : Graph (α → α → Bool)) (hw : g.WellFormed) (hd : incidentDegreeLE g D) :
    incidentDegreeLE (impl.compose number coins queries g)
      ((D + 1) * Fintype.card (R × Q)) := by
  classical
  intro v
  let b := v.val / width
  let S : Finset (Fin g.edges.length) := Finset.univ.filter fun e =>
    (g.edges.get e).src = b ∨ (g.edges.get e).dst = b
  have hS : S.card ≤ D := by
    by_cases hb : b < g.vertices
    · exact hd ⟨b, hb⟩
    · have hempty : S = ∅ := by
        ext e
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        obtain ⟨hs, ht⟩ := hw (g.edges.get e) (List.get_mem _ e)
        omega
      simp [hempty]
  let J : Finset (Fin g.edges.length) := Finset.univ.filter fun e => e.val = b
  have hJ : J.card ≤ 1 := Finset.card_le_one.mpr (fun e he f hf =>
    Fin.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
  let E := impl.composeEnumeration number coins queries g hc hq hmc hmq
  let idx : Fin (impl.compose number coins queries g).edges.length → Fin g.edges.length × (R × Q) :=
    fun i => let p := E.equiv i; (p.1.1, p.1.2, p.2)
  have hinj : Function.Injective idx := by
    intro i j h
    apply E.equiv.injective
    exact Prod.ext (Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h))
      (congrArg (fun p => p.2.2) h)
  have hcount := Finset.card_le_card_of_injOn (t := (S ∪ J).product (Finset.univ : Finset (R × Q)))
    idx (s := Finset.univ.filter fun e : Fin (impl.compose number coins queries g).edges.length =>
      ((impl.compose number coins queries g).edges.get e).src = v.val ∨
      ((impl.compose number coins queries g).edges.get e).dst = v.val) (fun i hi => by
      have hv := (Finset.mem_filter.mp hi).2
      rw [E.get_eq] at hv
      let p := E.equiv i
      have hedge : g.edgeAt (fun _ _ => false) p.1.1.val = g.edges.get p.1.1 :=
        List.getD_eq_getElem _ _ p.1.1.isLt
      change (impl.composeEdge number (g.edgeAt (fun _ _ => false) p.1.1.val)
        p.1.1.val p.1.2 p.2).src = v.val ∨
        (impl.composeEdge number (g.edgeAt (fun _ _ => false) p.1.1.val)
          p.1.1.val p.1.2 p.2).dst = v.val at hv
      rw [hedge] at hv
      obtain ⟨hs, ht⟩ := composeEdge_endpoint_blocks impl number (g.edges.get p.1.1)
        p.1.1.val p.1.2 p.2
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      change p.1.1 ∈ S ∪ J
      rcases hv with hv | hv
      · rw [hv] at hs
        exact Finset.mem_union_right S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩)
      · dsimp only at ht
        rw [hv] at ht
        rcases ht with he | hs | ht
        · exact Finset.mem_union_right S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩)
        · exact Finset.mem_union_left J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs.symm⟩)
        · exact Finset.mem_union_left J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ht.symm⟩))
    hinj.injOn
  refine hcount.trans ?_
  change ((S ∪ J) ×ˢ (Finset.univ : Finset (R × Q))).card ≤ _
  rw [Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Finset.card_union_le S J).trans (Nat.add_le_add hS hJ))

open Cslib Cslib.PCP.Encoded.Graph in
/-- The encoded powering stage inherits the fixed label bound of the killed-walk rotation. -/
theorem incidentDegreeLE_powerPreprocess {C α D : Type} [DecidableEq α] [DecidableEq D]
    [Fintype D] (g : Graph C) (eval : C → α → α → Bool) (fallback : C)
    (family : (n : ℕ) → RotationMap (Fin n) D)
    (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q : ℕ) [NeZero q] (walks : List (PowerLabel D T q))
    (hwalks : walks.Nodup) (hmem : ∀ d, d ∈ walks) :
    incidentDegreeLE (g.powerPreprocess eval fallback rotate T q walks)
      (2 * Fintype.card (PowerLabel D T q)) :=
  incidentDegreeLE_of_regular _ id ((g.regularPreprocess eval fallback family).power T q)
    ⟨fun v => halfEdgeNumber (v.1.val, v.2), halfEdgeNumber_fin_injective _⟩
    (g.powerPreprocessEnumeration eval fallback rotate T q walks hwalks hmem).equiv
    (g.toGraph_powerPreprocess eval fallback family rotate hrotate T q walks hwalks hmem)

/-- Changing only constraint tables preserves the incident-edge bound. -/
theorem incidentDegreeLE_mapConstraints {C C' : Type} (g : Graph C) (f : C → C')
    {D : ℕ} (h : incidentDegreeLE g D) : incidentDegreeLE (g.mapConstraints f) D := by
  classical
  intro v
  let e : Fin (g.mapConstraints f).edges.length ≃ Fin g.edges.length :=
    finCongr (List.length_map ..)
  refine (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun i : Fin g.edges.length =>
    (g.edges.get i).src = v.val ∨ (g.edges.get i).dst = v.val) e ?_ e.injective.injOn).trans (h v)
  intro i hi
  have hp := (Finset.mem_filter.mp hi).2
  have he : (g.mapConstraints f).edges.get i =
      ⟨(g.edges.get (e i)).src, (g.edges.get (e i)).dst, f (g.edges.get (e i)).constraint⟩ := by
    change (g.edges.map fun a => (⟨a.src, a.dst, f a.constraint⟩ : Edge C'))[i.val] = _
    rw [List.getElem_map]
    rfl
  rw [he] at hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩

open Cslib Cslib.PCP.Encoded.Graph HadamardTester

attribute [local instance] HadamardTester.instFinEnumBool HadamardTester.Rand.finEnum
  SelectedComposeSlot.finEnum

theorem incidentDegreeLE_amplify {C α D : Type} [FinEnum α] [FinEnum D]
    (g : Graph C) (eval : C → α → α → Bool) (fallback : C)
    (family : (n : ℕ) → RotationMap (Fin n) D)
    (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q : ℕ) [NeZero q] :
    incidentDegreeLE (g.amplify eval fallback rotate T q)
      ((2 * Fintype.card (PowerLabel D T q) + 1) *
        Fintype.card ((Fin 5 × HadamardTester.Rand (PowerAlphabet D α T)) × Fin 6)) := by
  classical
  unfold Graph.amplify Graph.composeSelectedEnumerated Implementation.composeEnumerated
    Implementation.composeTabulated
  apply incidentDegreeLE_mapConstraints
  apply incidentDegreeLE_compose
  · exact FinEnum.nodup_toList
  · exact FinEnum.nodup_toList
  · exact FinEnum.mem_toList
  · exact FinEnum.mem_toList
  · exact wellFormed_powerPreprocess g eval fallback family rotate hrotate T q _
  · exact incidentDegreeLE_powerPreprocess g eval fallback family rotate hrotate T q _
      FinEnum.nodup_toList FinEnum.mem_toList

theorem incidentDegreeLE_amplifyIter_succ {D : Type} [FinEnum D]
    (g : Graph (SelectedAlphabet → SelectedAlphabet → Bool))
    (fallback : SelectedAlphabet → SelectedAlphabet → Bool)
    (family : (n : ℕ) → RotationMap (Fin n) D)
    (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q k : ℕ) [NeZero q] :
    incidentDegreeLE (Graph.amplifyIter fallback rotate T q (k + 1) g)
      ((2 * Nat.card (PowerLabel D T q) + 1) *
        Nat.card ((Fin 5 × HadamardTester.Rand (PowerAlphabet D SelectedAlphabet T)) × Fin 6)) := by
  unfold Graph.amplifyIter
  rw [Function.iterate_succ_apply']
  let next := (Graph.amplify id fallback rotate T q)^[k] g
  have h := incidentDegreeLE_amplify (α := SelectedAlphabet)
    next id fallback family rotate hrotate T q
  simpa only [Fintype.card_eq_nat_card] using h

open Cslib.RotationMap Cslib.PCP.ConstraintGraph.Amplification.Arithmetic

local instance : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

/-- A constant incidence bound for the arithmetic gap construction, including the case
where the input is small enough to require no amplification rounds. -/
noncomputable def arithmeticGapDegree : ℕ :=
  let D := AffinePlaneFamilyLabel (ZMod 257) 257
  (2 * Nat.card (PowerLabel D walkLength killRate) + 1) *
    Nat.card ((Fin 5 × HadamardTester.Rand (PowerAlphabet D SelectedAlphabet walkLength)) × Fin 6) + 1

theorem incidentDegreeLE_arithmeticAmplify
    (g : Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    incidentDegreeLE g.arithmeticAmplify arithmeticGapDegree := by
  unfold Graph.arithmeticAmplify
  cases hk : Nat.clog 2 g.edges.length with
  | zero =>
    unfold Graph.amplifyIter
    rw [Function.iterate_zero_apply]
    intro v
    have hlen : g.edges.length ≤ 1 := by
      by_contra! h
      exact (Nat.clog_pos (by decide) h).ne' hk
    have hcard := Finset.card_filter_le Finset.univ (fun e : Fin g.edges.length =>
      (g.edges.get e).src = v.val ∨ (g.edges.get e).dst = v.val)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (hlen.trans (Nat.succ_le_succ (Nat.zero_le _)))
  | succ k =>
    have h := incidentDegreeLE_amplifyIter_succ g (fun _ _ => true)
      arithmeticExpander arithmeticExpanderRotate arithmeticExpanderRotate_eq walkLength killRate k
    intro v
    exact (h v).trans (Nat.le_succ _)

theorem incidentDegreeLE_gapGraph {V : Type} [DecidableEq V] (φ : Cslib.Logic.PL.CNF V) :
    incidentDegreeLE (gapGraph φ) arithmeticGapDegree :=
  incidentDegreeLE_arithmeticAmplify _

attribute [local irreducible] arithmeticGapDegree
  Cslib.PCP.ConstraintGraph.Amplification.Arithmetic.gap

open Cslib.Complexity Turing.MultiTapeTM in
theorem sat_reduces_arithmeticGapGraph :
    PromiseProblem.PolyTimeReducible encCNF
      (Graph.encoding (encConstraintTable (α := SelectedAlphabet)))
      (PromiseProblem.ofSet SAT) (boundedGraphGap (A := SelectedAlphabet) id
        arithmeticGapDegree gap gap_pos) := by
  refine ⟨gapGraph, isPolyTime_gapGraph ComputableInPolyTime.id', ?_, ?_⟩
  · intro φ hφ
    exact ⟨wellFormed_gapGraph φ, incidentDegreeLE_gapGraph φ,
      (satisfiable_gapGraph_iff φ).mpr hφ⟩
  · intro φ hφ
    exact ⟨wellFormed_gapGraph φ, incidentDegreeLE_gapGraph φ,
      gap_le_unsatVal_gapGraph φ hφ⟩

open Cslib.Complexity Turing.MultiTapeTM in
/-- Frontier's concrete gap construction followed by the bounded-occurrence CNF writer. -/
theorem frontierBoundedCNF_npHard :
    ∃ (B : ℕ) (δ : ℝ) (hδ : 0 < δ),
      1 ≤ B ∧ PromiseProblem.NPHard cnfBEncoding (boundedCNFGap B δ hδ) := by
  refine ⟨_, _, _, ?_, PromiseProblem.npHard_of_polyTimeReducible_SAT
    (sat_reduces_arithmeticGapGraph.trans (boundedGraphGap_reduces_cnf (by decide)
      selectedAlphabetBits id encConstraintTable arithmeticGapDegree gap_pos))⟩
  exact (by decide : 1 ≤ 3).trans (Nat.le_add_right _ _)

end Hardness.Feige.DinurCNF
