import PCP.BGHSV04.Routing.Benes.RouteTable

namespace PCP.BGHSV04
section

/-!
# Vertex-disjoint Beneš routes for one permutation

`exists_benes_edgeDisjointRouteTable` routes a permutation of `{0,1}^n` through the Beneš network
along edge-disjoint paths, and `exists_benes_twoPacketEdgeDisjointRouteTable` gives edge-disjoint
paths for two packets.  Routing one permutation on the wrapped de
Bruijn graph (`PCP.BGHSV04.Routing.OnePermutation`) needs the stronger fact that the selected
paths occupy distinct vertices at every stage.  This file proves it,
`exists_benes_vertexDisjointRouteTable`, by the same recursion on `n` through the two color
classes: the map `(x, s) ↦ (s, vertex of the route of x entering stage s)` is injective.  Vertex
disjointness for two-packet routing is not proved here.
-/

/-- The inductive step of `exists_benes_vertexDisjointRouteTable`: if the two subnetwork routes
`subroute b` realize the fiber permutations induced by the coloring `c, d` and are vertex-disjoint
at every stage, then so is the recursive route `benesRecursiveRoute p c subroute` on
`(n+1)`-bit words. -/
lemma benesRecursiveRoute_prefix_injective {n : ℕ} (hN : 0 < n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c d : (Fin (n + 1) → Bool) → Bool)
    (hp : ∀ x, d (p x) = c x)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (hd : ∀ x, d (benesHeadTwin x) = ! d x)
    (subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hsub : ∀ b y,
      benesStageWalk hN (2 * n - 1) (by omega) (subroute b y) y =
        benesWordInducedFiberPermutation p c d hp hc hd b y)
    (hsub_prefix : ∀ b, Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN (fun y s => subroute b y s) z.1 z.2))) :
    Function.Injective (fun z : (Fin (n + 1) → Bool) × Fin (2 * (n + 1) - 1) =>
      (z.2, benesStagePrefix (n := n + 1) (by omega)
        (fun x s => benesRecursiveRoute p c subroute x s) z.1 z.2)) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hstage : s = t := by
    exact congrArg Prod.fst h
  subst t
  have hvertex :
      benesStagePrefix (n := n + 1) (by omega)
          (fun u r => benesRecursiveRoute p c subroute u r) x s =
        benesStagePrefix (n := n + 1) (by omega)
          (fun u r => benesRecursiveRoute p c subroute u r) y s := by
    exact congrArg Prod.snd h
  by_cases hs0 : s.1 = 0
  · have hs_eq : s = (⟨0, by omega⟩ : Fin (2 * (n + 1) - 1)) := by
      apply Fin.ext
      simpa using hs0
    rw [hs_eq] at hvertex
    have hxy : x = y := by
      simpa [benesStagePrefix, benesStageWalk] using hvertex
    subst y
    rfl
  · by_cases hslast : s.1 = 2 * n
    · have hprefix_x :
          benesStagePrefix (n := n + 1) (by omega)
              (fun u r => benesRecursiveRoute p c subroute u r) x
              ⟨2 * n, by omega⟩ =
            Fin.cons (c x)
              (benesStageWalk hN (2 * n - 1) (by omega)
                (subroute (c x) (Fin.tail x)) (Fin.tail x)) := by
        have hbranch :
            (fun i : Fin (2 * n - 1 + 1) =>
              benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) =
            benesShiftBranch (benesToggleBranch (x 0) (c x))
              (subroute (c x) (Fin.tail x)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [benesRecursiveRoute, benesShiftBranch]
          · simp [benesRecursiveRoute, benesShiftBranch]
            omega
        have hfirst :
            benesStageWalk (n := n + 1) (by omega) (2 * n - 1 + 1) (by omega)
                (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) x =
              Fin.cons (c x)
                (benesStageWalk hN (2 * n - 1) (by omega)
                  (subroute (c x) (Fin.tail x)) (Fin.tail x)) := by
          rw [hbranch]
          simpa only [Fin.cons_self_tail] using
            benesStageWalk_succ_cons hN (2 * n - 1) (by omega)
              (x 0) (c x) (subroute (c x) (Fin.tail x)) (Fin.tail x)
        have hlen : 2 * n - 1 + 1 = 2 * n := by omega
        have hcast := benesStageWalk_cast (n := n + 1) (by omega) hlen
          (by omega) (by omega)
          (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩)
          x
        rw [← hcast] at hfirst
        simpa [benesStagePrefix, Fin.cast] using hfirst
      have hprefix_y :
          benesStagePrefix (n := n + 1) (by omega)
              (fun u r => benesRecursiveRoute p c subroute u r) y
              ⟨2 * n, by omega⟩ =
            Fin.cons (c y)
              (benesStageWalk hN (2 * n - 1) (by omega)
                (subroute (c y) (Fin.tail y)) (Fin.tail y)) := by
        have hbranch :
            (fun i : Fin (2 * n - 1 + 1) =>
              benesRecursiveRoute p c subroute y ⟨i.1, by omega⟩) =
            benesShiftBranch (benesToggleBranch (y 0) (c y))
              (subroute (c y) (Fin.tail y)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [benesRecursiveRoute, benesShiftBranch]
          · simp [benesRecursiveRoute, benesShiftBranch]
            omega
        have hfirst :
            benesStageWalk (n := n + 1) (by omega) (2 * n - 1 + 1) (by omega)
                (fun i => benesRecursiveRoute p c subroute y ⟨i.1, by omega⟩) y =
              Fin.cons (c y)
                (benesStageWalk hN (2 * n - 1) (by omega)
                  (subroute (c y) (Fin.tail y)) (Fin.tail y)) := by
          rw [hbranch]
          simpa only [Fin.cons_self_tail] using
            benesStageWalk_succ_cons hN (2 * n - 1) (by omega)
              (y 0) (c y) (subroute (c y) (Fin.tail y)) (Fin.tail y)
        have hlen : 2 * n - 1 + 1 = 2 * n := by omega
        have hcast := benesStageWalk_cast (n := n + 1) (by omega) hlen
          (by omega) (by omega)
          (fun i => benesRecursiveRoute p c subroute y ⟨i.1, by omega⟩)
          y
        rw [← hcast] at hfirst
        simpa [benesStagePrefix, Fin.cast] using hfirst
      have hs_last : s = (⟨2 * n, by omega⟩ : Fin (2 * (n + 1) - 1)) := by
        apply Fin.ext
        simpa using hslast
      rw [hs_last, hprefix_x, hprefix_y] at hvertex
      have hcolor : c x = c y := congrArg (fun w : Fin (n + 1) → Bool => w 0) hvertex
      have htail : Fin.tail (p x) = Fin.tail (p y) := by
        have hwalk := congrArg (fun w : Fin (n + 1) → Bool => Fin.tail w) hvertex
        have htail' :
            benesWordInducedFiberPermutation p c d hp hc hd (c x) (Fin.tail x) =
              benesWordInducedFiberPermutation p c d hp hc hd (c y) (Fin.tail y) := by
          rw [← hsub (c x) (Fin.tail x), ← hsub (c y) (Fin.tail y)]
          exact hwalk
        have htx := benesWordInducedFiberPermutation_tail_apply p c d hp hc hd
          (c x) ⟨x, rfl⟩
        have hty := benesWordInducedFiberPermutation_tail_apply p c d hp hc hd
          (c y) ⟨y, rfl⟩
        calc
          Fin.tail (p x) =
              benesWordInducedFiberPermutation p c d hp hc hd (c x)
                (Fin.tail x) := htx.symm
          _ = benesWordInducedFiberPermutation p c d hp hc hd (c y)
                (Fin.tail y) := htail'
          _ = Fin.tail (p y) := hty
      have htarget : p x = p y := by
        let ux : {w : Fin (n + 1) → Bool // d w = c x} := ⟨p x, hp x⟩
        let uy : {w : Fin (n + 1) → Bool // d w = c x} :=
          ⟨p y, (hp y).trans hcolor.symm⟩
        have huy : (benesHeadFiberEquiv d (c x) hd) ux =
            (benesHeadFiberEquiv d (c x) hd) uy := by
          simpa [ux, uy, benesHeadFiberEquiv] using htail
        have huxy : ux = uy := (benesHeadFiberEquiv d (c x) hd).injective huy
        exact congrArg Subtype.val huxy
      exact Prod.ext (p.injective htarget) rfl
    · let j : Fin (2 * n - 1) := ⟨s.1 - 1, by omega⟩
      have hs_eq : s = ⟨j.1 + 1, by omega⟩ := by
        have hspos : 0 < s.1 := Nat.pos_of_ne_zero hs0
        apply Fin.ext
        simp [j]
        omega
      rw [hs_eq] at hvertex
      have hpx := benesRecursiveRoute_prefix_internal hN p c subroute x j
      have hpy := benesRecursiveRoute_prefix_internal hN p c subroute y j
      have hpx' :
          benesStagePrefix (n := n + 1) (by omega)
              (fun u r => benesRecursiveRoute p c subroute u r) x
              ⟨j.1 + 1, by omega⟩ =
            Fin.cons (c x)
              (benesStageWalk hN j.1 (by omega)
                (fun i => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩)
                (Fin.tail x)) := by
        change benesStageWalk (n := n + 1) (by omega) (j.1 + 1) (by omega)
            (fun i => benesRecursiveRoute p c subroute x ⟨i.1, by omega⟩) x = _
        exact hpx
      have hpy' :
          benesStagePrefix (n := n + 1) (by omega)
              (fun u r => benesRecursiveRoute p c subroute u r) y
              ⟨j.1 + 1, by omega⟩ =
            Fin.cons (c y)
              (benesStageWalk hN j.1 (by omega)
                (fun i => subroute (c y) (Fin.tail y) ⟨i.1, by omega⟩)
                (Fin.tail y)) := by
        change benesStageWalk (n := n + 1) (by omega) (j.1 + 1) (by omega)
            (fun i => benesRecursiveRoute p c subroute y ⟨i.1, by omega⟩) y = _
        exact hpy
      rw [hpx', hpy'] at hvertex
      have hcolor : c x = c y := congrArg (fun w : Fin (n + 1) → Bool => w 0) hvertex
      have hsmall :
          benesStageWalk hN j.1 (by omega)
              (fun i => subroute (c x) (Fin.tail x) ⟨i.1, by omega⟩) (Fin.tail x) =
            benesStageWalk hN j.1 (by omega)
              (fun i => subroute (c x) (Fin.tail y) ⟨i.1, by omega⟩) (Fin.tail y) := by
        have ht := congrArg
          (fun w : Fin (n + 1) → Bool => Fin.tail w) hvertex
        simpa [hcolor] using ht
      have hsubedge :
          (j, benesStagePrefix hN (fun u r => subroute (c x) u r)
            (Fin.tail x) j) =
            (j, benesStagePrefix hN (fun u r => subroute (c x) u r)
              (Fin.tail y) j) := by
        exact Prod.ext (by rfl) (by simpa [benesStagePrefix] using hsmall)
      have hsubedge' :
          (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
            (z.2, benesStagePrefix hN (fun u r => subroute (c x) u r) z.1 z.2))
              (Fin.tail x, j) =
            (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
              (z.2, benesStagePrefix hN (fun u r => subroute (c x) u r) z.1 z.2))
              (Fin.tail y, j) := by
        simpa using hsubedge
      have hpair := hsub_prefix (c x) hsubedge'
      have htail : Fin.tail x = Fin.tail y := congrArg Prod.fst hpair
      have hfiber :
          (⟨x, rfl⟩ : {w : Fin (n + 1) → Bool // c w = c x}) =
            ⟨y, hcolor.symm⟩ := by
        apply (benesHeadFiberEquiv c (c x) hc).injective
        simpa [benesHeadFiberEquiv] using htail
      exact Prod.ext (congrArg Subtype.val hfiber) rfl

/-- **Vertex-disjoint Beneš routing.**  For every permutation `p` of `{0,1}^n` with `n > 0` there
is a route table through the `2n - 1` switches of the Beneš network that sends each word `x` to
`p x` and whose routes occupy distinct vertices at every stage: the map
`(x, s) ↦ (s, benesStagePrefix hN route x s)` is injective. -/
theorem exists_benes_vertexDisjointRouteTable {n : ℕ} (hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool),
      (∀ x, benesStageWalk hN (2 * n - 1) (by omega) (route x) x = p x) ∧
    Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
        (z.2, benesStagePrefix hN route z.1 z.2)) := by
  revert hN p
  induction n with
  | zero =>
      intro hN
      omega
  | succ n ih =>
      intro hN p
      by_cases hn : n = 0
      · subst n
        obtain ⟨route, hroute, _⟩ := exists_benes_edgeDisjointRouteTable_one p
        refine ⟨route, hroute, ?_⟩
        rintro ⟨x, s⟩ ⟨y, t⟩ h
        have hs : s = t := by
          apply Fin.ext
          omega
        subst t
        have hs0 : s = 0 := Fin.eq_zero s
        rw [hs0] at h
        have hxy : x = y := by
          simpa [benesStagePrefix, benesStageWalk] using congrArg Prod.snd h
        exact Prod.ext hxy rfl
      · have htail : 0 < n := Nat.pos_of_ne_zero hn
        rcases exists_benes_word_coloring_with_target p with ⟨c, d, hc, hd, hp⟩
        let q : Bool → (Fin n → Bool) ≃ (Fin n → Bool) := fun b =>
          benesWordInducedFiberPermutation p c d hp hc hd b
        let subroute : Bool → (Fin n → Bool) → (Fin (2 * n - 1) → Bool) :=
          fun b y => (Classical.choose (ih htail (q b))) y
        have hsub : ∀ b y,
            benesStageWalk htail (2 * n - 1) (by omega) (subroute b y) y = q b y := by
          intro b y
          dsimp [subroute]
          exact (Classical.choose_spec (ih htail (q b))).1 y
        have hsub_prefix : ∀ b, Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
            (z.2, benesStagePrefix htail (fun y s => subroute b y s) z.1 z.2)) := by
          intro b
          dsimp [subroute]
          exact (Classical.choose_spec (ih htail (q b))).2
        let route : (Fin (n + 1) → Bool) →
            (Fin (2 * (n + 1) - 1) → Bool) := fun x s =>
          benesRecursiveRoute p c subroute x s
        refine ⟨route, ?_, ?_⟩
        · intro x
          exact benesRecursiveRoute_endpoint htail p c d hp hc hd subroute hsub x
        · simpa [route] using benesRecursiveRoute_prefix_injective htail p c d hp hc hd
            subroute hsub hsub_prefix

end
end PCP.BGHSV04
