import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The coloring step of Beneš permutation routing

The recursive step of Beneš routing splits a permutation `p` of `n + 1`-bit words between the two
half-size subnetworks.  This file proves the two-coloring that makes the split possible.

For two fixed-point-free involutions `s` and `t`, every closed walk in the graph with edges
`x — s x` and `x — t x` has even length (`benesConstraintGraph_walk_even`, from
`benesOdd_no_fixed`: an odd alternating word in `s` and `t` has no fixed point), so the graph is
two-colorable and there is a coloring flipped by both `s` and `t`
(`exists_bool_coloring_of_involutions`).  Applied to `benesHeadTwin`, which flips the first bit,
and its pull-back along `p`, this gives `exists_benes_word_coloring_with_target`: compatible
input and output colorings, each flipped by the head twin.  `benesWordInducedFiberPermutation`
is the permutation induced on each color class, i.e. the permutation routed by each
subnetwork.
-/

namespace PCP.BGHSV04
section

/-- One letter of a word in `s` and `t`: apply `s` if the letter is `true`, `t` if it is `false`. -/
def benesStep {α : Type*} (s t : α → α) (c : Bool) (x : α) : α :=
  if c then s x else t x

/-- Evaluation of a word in `s` and `t`, applying its letters from left to right. -/
def benesEval {α : Type*} (s t : α → α) : List Bool → α → α
  | [], x => x
  | c :: cs, x => benesEval s t cs (benesStep s t c x)

/-- Free reduction of a word whose letters stand for involutions: adjacent equal letters cancel.
The result is an alternating word (`benesReduce_chain_ne`) of the same length parity
(`benesReduce_length_mod_two`). -/
def benesReduce : List Bool → List Bool
  | [] => []
  | c :: cs =>
      match benesReduce cs with
      | [] => [c]
      | d :: ds => if c = d then ds else c :: d :: ds

lemma benesStep_involutive {α : Type*} {s t : α → α}
    (hs : Function.Involutive s) (ht : Function.Involutive t) :
    ∀ c, Function.Involutive (benesStep s t c) := by
  intro c x
  cases c
  · exact ht x
  · exact hs x

lemma benesEval_append {α : Type*} (s t : α → α) :
    ∀ (xs ys : List Bool) (x : α),
      benesEval s t (xs ++ ys) x =
        benesEval s t ys (benesEval s t xs x) := by
  intro xs
  induction xs with
  | nil => intro ys x; rfl
  | cons c cs ih =>
      intro ys x
      simp only [List.cons_append, benesEval]
      exact ih ys (benesStep s t c x)

lemma benesEval_benesReduce {α : Type*} {s t : α → α}
    (hs : Function.Involutive s) (ht : Function.Involutive t) :
    ∀ (cs : List Bool) (x : α),
      benesEval s t (benesReduce cs) x = benesEval s t cs x := by
  intro cs
  induction cs with
  | nil => intro x; rfl
  | cons c cs ih =>
      intro x
      simp only [benesReduce]
      generalize hred : benesReduce cs = red
      cases red with
      | nil =>
          have hi := ih (benesStep s t c x)
          rw [hred] at hi
          simpa [benesEval] using hi
      | cons d ds =>
          by_cases hcd : c = d
          · subst d
            have hi := ih (benesStep s t c x)
            rw [hred] at hi
            simpa [benesEval, benesStep_involutive hs ht c x] using hi
          · have hi := ih (benesStep s t c x)
            rw [hred] at hi
            simpa [benesEval, hcd] using hi

lemma benesReduce_chain_ne : ∀ cs : List Bool,
    List.IsChain (fun a b : Bool => a ≠ b) (benesReduce cs) := by
  intro cs
  induction cs with
  | nil => simp [benesReduce]
  | cons c cs ih =>
      simp only [benesReduce]
      generalize hred : benesReduce cs = red
      cases red with
      | nil => exact List.IsChain.singleton c
      | cons d ds =>
          by_cases hcd : c = d
          · subst d
            change List.IsChain (fun a b : Bool => a ≠ b)
              (if c = c then ds else c :: c :: ds)
            simp
            rw [hred] at ih
            exact ih.tail
          · change List.IsChain (fun a b : Bool => a ≠ b)
              (if c = d then ds else c :: d :: ds)
            simp only [ite_eq_right hcd]
            rw [hred] at ih
            apply List.IsChain.cons ih
            simpa using hcd

lemma benesReduce_length_mod_two : ∀ cs : List Bool,
    (benesReduce cs).length % 2 = cs.length % 2 := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [benesReduce]
      generalize hred : benesReduce cs = red
      cases red with
      | nil =>
          rw [hred] at ih
          simp [List.length_cons, Nat.add_mod] at ih ⊢
          omega
      | cons d ds =>
          by_cases hcd : c = d
          · subst d
            rw [hred] at ih
            simp [List.length_cons, Nat.add_mod] at ih ⊢
            omega
          · rw [hred] at ih
            simp [hcd, List.length_cons, Nat.add_mod] at ih ⊢
            omega

lemma chain_ne_bool_last_eq_head :
    ∀ (a : Bool) (l : List Bool),
      List.IsChain (fun x y : Bool => x ≠ y) (a :: l) →
      Odd (a :: l).length →
      (a :: l).getLast (by simp) = a := by
  intro a l
  induction l using List.twoStepInduction generalizing a with
  | nil =>
      intro _ _
      simp
  | singleton b =>
      intro hchain hodd
      rcases hodd with ⟨k, hk⟩
      simp at hk
  | @cons_cons b c l ih =>
      intro hchain hodd
      have hab : a ≠ b := (List.isChain_cons_cons.mp hchain).1
      have hbc : b ≠ c := (List.isChain_cons_cons.mp hchain.tail).1
      have hac : c = a := by
        cases a <;> cases b <;> cases c <;> simp_all
      have htail : List.IsChain (fun x y : Bool => x ≠ y) (a :: l) := by
        simpa [hac] using hchain.tail.tail
      have hodd' : Odd (a :: l).length := by
        rcases hodd with ⟨k, hk⟩
        have hkpos : 0 < k := by
          simp only [List.length_cons] at hk
          omega
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk ⊢
        omega
      have hi := ih a htail hodd'
      simpa [hac] using hi

lemma benesOddReduced_no_fixed {α : Type*} {s t : α → α}
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hsfix : ∀ x, s x ≠ x) (htfix : ∀ x, t x ≠ x) :
    ∀ (cs : List Bool), List.IsChain (fun a b : Bool => a ≠ b) cs →
      Odd cs.length → ∀ x, benesEval s t cs x ≠ x := by
  intro cs
  induction hlen : cs.length using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
      intro hchain hodd x
      have hoddcs : Odd cs.length := by
        simpa only [hlen] using hodd
      cases cs with
      | nil =>
          simp at hoddcs
      | cons a rest =>
          by_cases hrest : rest = []
          · subst rest
            simp only [benesEval]
            cases a
            · exact htfix x
            · exact hsfix x
          · have hlast : (a :: rest).getLast (by simp) = a := by
              apply chain_ne_bool_last_eq_head a rest hchain hoddcs
            have hrestlast : rest.getLast hrest = a := by
              calc
                rest.getLast hrest = (a :: rest).getLast (by simp) :=
                  (List.getLast_cons hrest).symm
                _ = a := hlast
            have hrestpos : 0 < rest.length := List.length_pos_iff.mpr hrest
            have hlenrest : 2 ≤ rest.length := by
              rcases hoddcs with ⟨k, hk⟩
              simp only [List.length_cons] at hk
              omega
            let mid := rest.dropLast
            have hrest_decomp : mid ++ [a] = rest := by
              dsimp [mid]
              rw [← hrestlast]
              exact List.dropLast_append_getLast hrest
            have hmidchain : List.IsChain (fun u v : Bool => u ≠ v) mid := by
              dsimp [mid]
              exact hchain.tail.dropLast
            have hmidodd : Odd mid.length := by
              rcases hoddcs with ⟨k, hk⟩
              have hkpos : 0 < k := by
                simp only [List.length_cons] at hk
                omega
              refine ⟨k - 1, ?_⟩
              simp only [mid, List.length_dropLast, List.length_cons] at *
              omega
            have hmidlt : mid.length < (a :: rest).length := by
              simp only [mid, List.length_dropLast, List.length_cons]
              omega
            have hmidltN : mid.length < n := by omega
            have hmidfix := ih mid.length hmidltN mid rfl hmidchain hmidodd
              (benesStep s t a x)
            intro hclose
            rw [← hrest_decomp] at hclose
            have hclosed' :
                benesEval s t [a]
                    (benesEval s t (a :: mid) x) = x := by
              calc
                benesEval s t [a] (benesEval s t (a :: mid) x) =
                    benesEval s t ((a :: mid) ++ [a]) x :=
                  (benesEval_append s t (a :: mid) [a] x).symm
                _ = x := by simpa only [List.cons_append] using hclose
            simp only [benesEval] at hclosed'
            have hclosed'' := congrArg (benesStep s t a) hclosed'
            have hinv :
                benesStep s t a
                    (benesStep s t a
                      (benesEval s t mid (benesStep s t a x))) =
                  benesEval s t mid (benesStep s t a x) :=
              benesStep_involutive hs ht a
                (benesEval s t mid (benesStep s t a x))
            rw [hinv] at hclosed''
            exact hmidfix hclosed''

/-- For fixed-point-free involutions `s` and `t`, a word of odd length in `s` and `t` has no fixed
point. -/
lemma benesOdd_no_fixed {α : Type*} {s t : α → α}
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hsfix : ∀ x, s x ≠ x) (htfix : ∀ x, t x ≠ x) :
    ∀ (cs : List Bool), Odd cs.length → ∀ x, benesEval s t cs x ≠ x := by
  intro cs hodd x hfixed
  have hredodd : Odd (benesReduce cs).length := by
    simpa only [Nat.odd_iff, benesReduce_length_mod_two] using hodd
  have hredchain := benesReduce_chain_ne cs
  have hredfixed : benesEval s t (benesReduce cs) x = x := by
    calc
      benesEval s t (benesReduce cs) x = benesEval s t cs x :=
        benesEval_benesReduce hs ht cs x
      _ = x := hfixed
  exact benesOddReduced_no_fixed hs ht hsfix htfix
    (benesReduce cs) hredchain hredodd x hredfixed

/-- The constraint graph of `s` and `t`: `x` is adjacent to `s x` and to `t x`. -/
def benesConstraintGraph {α : Type*} (s t : α → α) : SimpleGraph α :=
  SimpleGraph.fromRel (fun u v => s u = v ∨ t u = v)

/-- The label of an edge of `benesConstraintGraph s t`: `true` if it is an `s`-edge `u — s u` read
from `u`, `false` otherwise. -/
def benesEdgeLabel {α : Type*} [DecidableEq α] {s t : α → α}
    {u v : α} (_h : (benesConstraintGraph s t).Adj u v) : Bool :=
  if s u = v then true else false

/-- The list of edge labels along a walk. -/
def benesWalkLabels {α : Type*} {G : SimpleGraph α}
    (lab : ∀ {u v}, G.Adj u v → Bool) :
    ∀ {u v}, G.Walk u v → List Bool
  | _, _, .nil => []
  | _, _, .cons h p => lab h :: benesWalkLabels lab p

lemma benesWalkLabels_length {α : Type*} {G : SimpleGraph α}
    (lab : ∀ {u v}, G.Adj u v → Bool) :
    ∀ {u v} (p : G.Walk u v),
      (benesWalkLabels lab p).length = p.length := by
  intro u v p
  induction p with
  | nil => rfl
  | cons h p ih => simp [benesWalkLabels, ih]

lemma benesEval_benesWalkLabels {α : Type*} {G : SimpleGraph α}
    (s t : α → α) (lab : ∀ {u v}, G.Adj u v → Bool)
    (hstep : ∀ {u v} (h : G.Adj u v),
      benesStep s t (lab h) u = v) :
    ∀ {u v} (p : G.Walk u v),
      benesEval s t (benesWalkLabels lab p) u = v := by
  intro u v p
  induction p with
  | nil => rfl
  | cons h p ih =>
      simp only [benesWalkLabels, benesEval]
      rw [hstep h]
      exact ih

lemma benesConstraintGraph_label_step {α : Type*} [DecidableEq α]
    {s t : α → α} (hs : Function.Involutive s) (ht : Function.Involutive t)
    {u v : α} (h : (benesConstraintGraph s t).Adj u v) :
    benesStep s t (benesEdgeLabel h) u = v := by
  have hadj := (SimpleGraph.fromRel_adj
    (fun a b : α => s a = b ∨ t a = b) u v).mp h
  have hsu : s u = v ∨ t u = v := by
    rcases hadj.2 with hforward | hbackward
    · exact hforward
    · rcases hbackward with hsv | htv
      · left
        have h' := congrArg s hsv
        simpa [hs v] using h'.symm
      · right
        have h' := congrArg t htv
        simpa [ht v] using h'.symm
  by_cases huv : s u = v
  · simp [benesEdgeLabel, benesStep, huv]
  · have htuv : t u = v := by
      rcases hsu with hsu | htu
      · exact False.elim (huv hsu)
      · exact htu
    simp [benesEdgeLabel, benesStep, huv, htuv]

/-- For fixed-point-free involutions `s` and `t`, every closed walk in `benesConstraintGraph s t`
has even length. -/
lemma benesConstraintGraph_walk_even {α : Type*} [DecidableEq α]
    {s t : α → α} (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hsfix : ∀ x, s x ≠ x) (htfix : ∀ x, t x ≠ x) :
    ∀ {u : α} (p : (benesConstraintGraph s t).Walk u u), Even p.length := by
  intro u p
  by_contra hne
  have hodd : Odd p.length := Nat.not_even_iff_odd.mp hne
  let lab : ∀ {a b}, (benesConstraintGraph s t).Adj a b → Bool :=
    fun {_ _} h => benesEdgeLabel h
  have hlabelsodd : Odd (benesWalkLabels lab p).length := by
    simpa only [benesWalkLabels_length lab p] using hodd
  have hfixed : benesEval s t (benesWalkLabels lab p) u = u :=
    benesEval_benesWalkLabels s t lab
      (benesConstraintGraph_label_step hs ht) p
  exact benesOdd_no_fixed hs ht hsfix htfix
    (benesWalkLabels lab p) hlabelsodd u hfixed

/-- Two fixed-point-free involutions `s` and `t` admit a Boolean coloring flipped by both. -/
lemma exists_bool_coloring_of_involutions {α : Type*} [DecidableEq α]
    (s t : α → α)
    (hs : Function.Involutive s)
    (ht : Function.Involutive t)
    (hsfix : ∀ x, s x ≠ x)
    (htfix : ∀ x, t x ≠ x) :
    ∃ c : α → Bool, ∀ x, c (s x) = ! c x ∧ c (t x) = ! c x := by
  have hcolor : (benesConstraintGraph s t).Colorable 2 := by
    apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
    intro u p
    exact benesConstraintGraph_walk_even hs ht hsfix htfix p
  let cFin : (benesConstraintGraph s t).Coloring (Fin 2) := hcolor.some
  let cBool : (benesConstraintGraph s t).Coloring Bool :=
    SimpleGraph.recolorOfEquiv (benesConstraintGraph s t) finTwoEquiv cFin
  refine ⟨cBool, ?_⟩
  intro x
  have hsAdj : (benesConstraintGraph s t).Adj x (s x) := by
    change (SimpleGraph.fromRel (fun u v : α => s u = v ∨ t u = v)).Adj x (s x)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨(hsfix x).symm, Or.inl (Or.inl (rfl : s x = s x))⟩
  have htAdj : (benesConstraintGraph s t).Adj x (t x) := by
    change (SimpleGraph.fromRel (fun u v : α => s u = v ∨ t u = v)).Adj x (t x)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨(htfix x).symm, Or.inl (Or.inr (rfl : t x = t x))⟩
  exact ⟨Bool.eq_not_of_ne (cBool.valid hsAdj).symm,
    Bool.eq_not_of_ne (cBool.valid htAdj).symm⟩

/-- An involution `s` that flips the coloring `c` maps the color class `b` bijectively onto the
class `!b`. -/
def benesColorFiberEquiv {α : Type*}
    (s : α → α) (c : α → Bool)
    (hs : Function.Involutive s)
    (hc : ∀ x, c (s x) = ! c x) (b : Bool) :
    {x : α // c x = b} ≃ {x : α // c x = ! b} where
  toFun x := ⟨s x, by rw [hc x, x.property]⟩
  invFun y := ⟨s y, by rw [hc y, y.property]; simp⟩
  left_inv x := Subtype.ext (hs x)
  right_inv y := Subtype.ext (hs y)

lemma benesColorFiberEquiv_apply {α : Type*}
    (s : α → α) (c : α → Bool)
    (hs : Function.Involutive s)
    (hc : ∀ x, c (s x) = ! c x) (b : Bool)
    (x : {x : α // c x = b}) :
    benesColorFiberEquiv s c hs hc b x = ⟨s x, by rw [hc x, x.property]⟩ := by
  rfl

lemma benesColorFiber_card_eq {α : Type*} [Fintype α]
    (s : α → α) (c : α → Bool)
    (hs : Function.Involutive s)
    (hc : ∀ x, c (s x) = ! c x) (b : Bool) :
    Fintype.card {x : α // c x = b} = Fintype.card {x : α // c x = ! b} := by
  exact Fintype.card_congr (benesColorFiberEquiv s c hs hc b)

/-- A bijection `p` carrying the coloring `c` to `d` restricts to a bijection between the color
classes `b` of `c` and of `d`. -/
def benesFiberMapEquiv {α β : Type*} (p : α ≃ β)
    (c : α → Bool) (d : β → Bool)
    (hp : ∀ x, d (p x) = c x) (b : Bool) :
    {x : α // c x = b} ≃ {y : β // d y = b} where
  toFun x := ⟨p x, by rw [hp x, x.property]⟩
  invFun y := ⟨p.symm y, by
    have h := hp (p.symm y)
    rw [p.apply_symm_apply] at h
    rw [← h, y.property]⟩
  left_inv x := Subtype.ext (p.left_inv x)
  right_inv y := Subtype.ext (p.right_inv y)

/-- The permutation of `γ` induced by `p` on the color class `b`, after identifying the source and
target classes with `γ`. -/
def benesInducedFiberPermutation {α β γ : Type*}
    (p : α ≃ β) (c : α → Bool) (d : β → Bool)
    (hp : ∀ x, d (p x) = c x) (b : Bool)
    (sourceId : {x : α // c x = b} ≃ γ)
    (targetId : {y : β // d y = b} ≃ γ) : γ ≃ γ :=
  sourceId.symm.trans ((benesFiberMapEquiv p c d hp b).trans targetId)

lemma benesInducedFiberPermutation_spec {α β γ : Type*}
    (p : α ≃ β) (c : α → Bool) (d : β → Bool)
    (hp : ∀ x, d (p x) = c x) (b : Bool)
    (sourceId : {x : α // c x = b} ≃ γ)
    (targetId : {y : β // d y = b} ≃ γ) (z : γ) :
    benesFiberMapEquiv p c d hp b (sourceId.symm z) =
      targetId.symm (benesInducedFiberPermutation p c d hp b sourceId targetId z) := by
  simp [benesInducedFiberPermutation]

/-- The word obtained by flipping the first bit. -/
def benesHeadTwin {n : ℕ} (x : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (! x 0) (Fin.tail x)

lemma benesHeadTwin_involutive {n : ℕ} :
    Function.Involutive (@benesHeadTwin n) := by
  intro x
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [benesHeadTwin]
  · change Fin.tail (benesHeadTwin x) j = x j.succ
    simp [benesHeadTwin, Fin.tail_def]

/-- The conjugate `p⁻¹ ∘ benesHeadTwin ∘ p` of the head twin by the permutation `p`. -/
def benesPulledHeadTwin {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (x : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  p.symm (benesHeadTwin (p x))

lemma benesHeadTwin_fixed_free {n : ℕ} :
    ∀ x : Fin (n + 1) → Bool, benesHeadTwin x ≠ x := by
  intro x h
  have hzero := congrFun h 0
  cases x 0 <;> simp [benesHeadTwin] at hzero

lemma benesPulledHeadTwin_involutive {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool)) :
    Function.Involutive (benesPulledHeadTwin p) := by
  intro x
  change p.symm (benesHeadTwin (p (p.symm (benesHeadTwin (p x))))) = x
  rw [p.apply_symm_apply, benesHeadTwin_involutive, p.symm_apply_apply]

lemma benesPulledHeadTwin_fixed_free {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool)) :
    ∀ x, benesPulledHeadTwin p x ≠ x := by
  intro x h
  have hp := congrArg p h
  have hhead : benesHeadTwin (p x) = p x := by
    simpa [benesPulledHeadTwin] using hp
  exact benesHeadTwin_fixed_free (p x) hhead

lemma exists_benes_word_coloring {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool)) :
    ∃ c : (Fin (n + 1) → Bool) → Bool,
      (∀ x, c (benesHeadTwin x) = ! c x) ∧
      (∀ x, c (benesPulledHeadTwin p x) = ! c x) := by
  rcases exists_bool_coloring_of_involutions
      (@benesHeadTwin (n := n)) (benesPulledHeadTwin p)
      benesHeadTwin_involutive (benesPulledHeadTwin_involutive p)
      benesHeadTwin_fixed_free (benesPulledHeadTwin_fixed_free p) with ⟨c, hc⟩
  exact ⟨c, fun x => (hc x).1, fun x => (hc x).2⟩

/-- The output coloring `c ∘ p⁻¹` induced from an input coloring `c` by the permutation `p`. -/
def benesWordTargetColoring {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c : (Fin (n + 1) → Bool) → Bool)
    (y : Fin (n + 1) → Bool) : Bool :=
  c (p.symm y)

lemma benesWordTargetColoring_head_flip {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c : (Fin (n + 1) → Bool) → Bool)
    (hc : ∀ x, c (benesPulledHeadTwin p x) = ! c x) :
    ∀ y, benesWordTargetColoring p c (benesHeadTwin y) =
      ! benesWordTargetColoring p c y := by
  intro y
  simpa [benesWordTargetColoring, benesPulledHeadTwin] using hc (p.symm y)

/-- The coloring step of Beneš routing: for every permutation `p` of `n + 1`-bit words there are an
input coloring `c` and an output coloring `d`, both flipped by `benesHeadTwin`, with `d ∘ p = c`. -/
lemma exists_benes_word_coloring_with_target {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool)) :
    ∃ c d : (Fin (n + 1) → Bool) → Bool,
      (∀ x, c (benesHeadTwin x) = ! c x) ∧
      (∀ y, d (benesHeadTwin y) = ! d y) ∧
      (∀ x, d (p x) = c x) := by
  rcases exists_benes_word_coloring p with ⟨c, hc, hcp⟩
  refine ⟨c, benesWordTargetColoring p c, hc, ?_, ?_⟩
  · exact benesWordTargetColoring_head_flip p c hcp
  · intro x
    simp [benesWordTargetColoring]

/-- The first bit `h` that puts the word `h :: y` in color class `b` of `c`, when `c` is flipped by
`benesHeadTwin` (`benesHeadChoice_mem`). -/
def benesHeadChoice {n : ℕ} (c : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (y : Fin n → Bool) : Bool :=
  if c (Fin.cons (α := fun _ : Fin (n + 1) => Bool) false y) = b then false else true

lemma benesHeadChoice_mem {n : ℕ} (c : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x) (y : Fin n → Bool) :
    c (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
      (benesHeadChoice c b y) y) = b := by
  unfold benesHeadChoice
  by_cases h : c (Fin.cons (α := fun _ : Fin (n + 1) => Bool) false y) = b
  · simp [h]
  · have hflip := hc (Fin.cons (α := fun _ : Fin (n + 1) => Bool) false y)
    simp [benesHeadTwin, h] at hflip ⊢
    cases hcf : c (Fin.cons (α := fun _ : Fin (n + 1) => Bool) false y) <;>
      cases hb : b <;> simp_all

lemma benesHeadChoice_eq_head_of_mem {n : ℕ}
    (c : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (x : {x : Fin (n + 1) → Bool // c x = b}) :
    benesHeadChoice c b (Fin.tail (x : Fin (n + 1) → Bool)) =
      (x : Fin (n + 1) → Bool) 0 := by
  cases hhead : (x : Fin (n + 1) → Bool) 0 with
  | false =>
      have hx : Fin.cons (α := fun _ : Fin (n + 1) => Bool)
          false (Fin.tail (x : Fin (n + 1) → Bool)) = (x : Fin (n + 1) → Bool) := by
        simpa [hhead] using (Fin.cons_self_tail (x : Fin (n + 1) → Bool))
      have hcolor : c (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
          false (Fin.tail (x : Fin (n + 1) → Bool))) = b := by
        rw [hx]
        exact x.property
      simp [benesHeadChoice, hcolor]
  | true =>
      have hx : Fin.cons (α := fun _ : Fin (n + 1) => Bool)
          true (Fin.tail (x : Fin (n + 1) → Bool)) = (x : Fin (n + 1) → Bool) := by
        simpa [hhead] using (Fin.cons_self_tail (x : Fin (n + 1) → Bool))
      have hcolor : c (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
          true (Fin.tail (x : Fin (n + 1) → Bool))) = b := by
        rw [hx]
        exact x.property
      have hflip := hc (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
        false (Fin.tail (x : Fin (n + 1) → Bool)))
      have hnot : ¬ c (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
          false (Fin.tail (x : Fin (n + 1) → Bool))) = b := by
        intro hfalse
        simp [benesHeadTwin] at hflip
        rw [hflip, hfalse] at hcolor
        cases b <;> simp_all
      simp [benesHeadChoice, hnot]

/-- For a coloring flipped by `benesHeadTwin`, dropping the first bit identifies each color class of
`n + 1`-bit words with the set of `n`-bit words. -/
def benesHeadFiberEquiv {n : ℕ}
    (c : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x) :
    {x : Fin (n + 1) → Bool // c x = b} ≃ (Fin n → Bool) where
  toFun x := Fin.tail (x : Fin (n + 1) → Bool)
  invFun y := ⟨Fin.cons (α := fun _ : Fin (n + 1) => Bool)
    (benesHeadChoice c b y) y, benesHeadChoice_mem c b hc y⟩
  left_inv x := by
    apply Subtype.ext
    change Fin.cons (α := fun _ : Fin (n + 1) => Bool)
      (benesHeadChoice c b (Fin.tail (x : Fin (n + 1) → Bool)))
      (Fin.tail (x : Fin (n + 1) → Bool)) = (x : Fin (n + 1) → Bool)
    rw [benesHeadChoice_eq_head_of_mem c b hc x]
    exact Fin.cons_self_tail (x : Fin (n + 1) → Bool)
  right_inv y := by
    apply funext
    intro i
    simp

/-- The permutation of `n`-bit words routed by the half-size subnetwork of color `b`: the
permutation that `p` induces on color class `b`, with both classes identified with `n`-bit words
by dropping the first bit. -/
def benesWordInducedFiberPermutation {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c d : (Fin (n + 1) → Bool) → Bool)
    (hp : ∀ x, d (p x) = c x) (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (hd : ∀ x, d (benesHeadTwin x) = ! d x) (b : Bool) :
    (Fin n → Bool) ≃ (Fin n → Bool) :=
  benesInducedFiberPermutation p c d hp b
    (benesHeadFiberEquiv c b hc) (benesHeadFiberEquiv d b hd)

lemma benesWordInducedFiberPermutation_spec {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c d : (Fin (n + 1) → Bool) → Bool)
    (hp : ∀ x, d (p x) = c x) (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (hd : ∀ x, d (benesHeadTwin x) = ! d x) (b : Bool) (z : Fin n → Bool) :
    benesFiberMapEquiv p c d hp b ((benesHeadFiberEquiv c b hc).symm z) =
      (benesHeadFiberEquiv d b hd).symm
        (benesWordInducedFiberPermutation p c d hp hc hd b z) := by
  exact benesInducedFiberPermutation_spec p c d hp b
    (benesHeadFiberEquiv c b hc) (benesHeadFiberEquiv d b hd) z

/-- The induced permutation on color class `b` sends the tail of `x` to the tail of `p x`. -/
lemma benesWordInducedFiberPermutation_tail_apply {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (c d : (Fin (n + 1) → Bool) → Bool)
    (hp : ∀ x, d (p x) = c x)
    (hc : ∀ x, c (benesHeadTwin x) = ! c x)
    (hd : ∀ x, d (benesHeadTwin x) = ! d x) (b : Bool)
    (x : {x : Fin (n + 1) → Bool // c x = b}) :
    benesWordInducedFiberPermutation p c d hp hc hd b
        (Fin.tail (x : Fin (n + 1) → Bool)) =
      Fin.tail (p (x : Fin (n + 1) → Bool)) := by
  have hspec := benesWordInducedFiberPermutation_spec p c d hp hc hd b
    (Fin.tail (x : Fin (n + 1) → Bool))
  have hsource :
      (benesHeadFiberEquiv c b hc).symm
          (Fin.tail (x : Fin (n + 1) → Bool)) = x := by
    simpa [benesHeadFiberEquiv] using
      (benesHeadFiberEquiv c b hc).symm_apply_apply x
  rw [hsource] at hspec
  have hmap := congrArg
    (fun y : {y : Fin (n + 1) → Bool // d y = b} =>
      Fin.tail (y : Fin (n + 1) → Bool)) hspec
  simpa [benesFiberMapEquiv, benesHeadFiberEquiv] using hmap.symm

end
end PCP.BGHSV04
