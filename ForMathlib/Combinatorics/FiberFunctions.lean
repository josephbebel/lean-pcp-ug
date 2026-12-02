import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A multinomial cardinality lemma

This file proves the multinomial cardinality formula for functions with prescribed fibre sizes,
`|{u : ι → α | #u⁻¹(i) = κ i for i ∈ s}| · ∏_{i ∈ s} (κ i)! = |ι|!` when `∑_{i ∈ s} κ i = |ι|`.
It uses only Mathlib's `Finset`/`Fintype` API; `Slice.FKN.Multislice.card` specializes it to the
multislice `U_κ`.

## Main definitions and results

* `FiberFun ι α s κ` — functions `ι → α` whose fibre over every colour `i ∈ s` has the
  prescribed size `κ i`. (`Multislice n c κ` is the special case `s = Finset.univ`.)
* `fiberFun_mem` — if the fibre sizes over `s` already sum to the whole domain, every value of a
  member of `FiberFun ι α s κ` automatically lies in `s`.
* `peelMap`, `peelMap_bijective`, `sum_fiberFun_peel` — a member of `FiberFun ι α (insert a s) κ`
  is the same as a choice of its `a`-fibre `A` (a `κ a`-subset of `ι`) together with a member of
  `FiberFun` on the complement of `A`; sums over `FiberFun` split accordingly.
* `card_fiberFun` — the multinomial cardinality formula for `FiberFun`, proved by induction on
  `s`, peeling one colour off at a time (mirroring `Nat.multinomial_insert`).
-/

noncomputable section

open scoped BigOperators Nat
open Finset

namespace ForMathlib

/-- **Functions with prescribed fibre sizes.** `FiberFun ι α s κ` is the type of functions
`u : ι → α` such that, for every colour `i ∈ s`, exactly `κ i` elements of `ι` map to `i`.
`Slice.FKN.Multislice n c κ` is the special case `ι = Fin n`, `α = Fin c`, `s = univ`. -/
def FiberFun (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] (s : Finset α) (κ : α → ℕ) :
    Type :=
  {u : ι → α // ∀ i ∈ s, (Finset.univ.filter (fun j => u j = i)).card = κ i}

instance instFintypeFiberFun (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α]
    (s : Finset α) (κ : α → ℕ) : Fintype (FiberFun ι α s κ) := by
  classical
  unfold FiberFun; infer_instance

/-- **Distinct fibres (over `s`) are disjoint.** A function value cannot land in two different
fibres at once. -/
theorem fiberFun_disjoint (ι α : Type) [Fintype ι] [DecidableEq α] (s : Finset α) (u : ι → α) :
    ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' →
      Disjoint (Finset.univ.filter (fun j => u j = i)) (Finset.univ.filter (fun j => u j = i')) := by
  intro i _ i' _ hne
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  exact hne (hj.symm.trans hj')

/-- **If the fibre sizes over `s` sum to the whole domain, every value lies in `s`.** The `n`
elements of `ι` are already accounted for by the fibres over `s`, so no element can map outside
`s`. -/
theorem fiberFun_mem (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι]
    {s : Finset α} {κ : α → ℕ} (hsum : ∑ i ∈ s, κ i = Fintype.card ι)
    (u : ι → α) (hu : ∀ i ∈ s, (Finset.univ.filter (fun j => u j = i)).card = κ i) :
    ∀ j : ι, u j ∈ s := by
  classical
  have hbunion : s.biUnion (fun i => Finset.univ.filter (fun j => u j = i)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion (fiberFun_disjoint ι α s u), Finset.sum_congr rfl hu, hsum]
  intro j
  have hj : j ∈ s.biUnion (fun i => Finset.univ.filter (fun j => u j = i)) := by
    rw [hbunion]; exact Finset.mem_univ j
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨i, hi, hui⟩ := hj
  rwa [hui]

/-! ## Peeling one colour off -/

/-- **Restricting a fibre-respecting function to the complement of one colour's fibre still
respects the remaining fibre sizes.** This is the forward half of the "peel off colour `a`"
bijection used in the inductive step of `card_fiberFun`. -/
theorem peelOff_fiber_card (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι]
    {a : α} {s : Finset α} (has : a ∉ s) {u : ι → α}
    {A : Finset ι} (hA : Finset.univ.filter (fun j => u j = a) = A)
    {i : α} (hi : i ∈ s) :
    (Finset.univ.filter (fun x : {x : ι // x ∉ A} => u x.val = i)).card
      = (Finset.univ.filter (fun j : ι => u j = i)).card := by
  classical
  have hine : i ≠ a := fun h => has (h ▸ hi)
  have hmap : (Finset.univ.filter (fun x : {x : ι // x ∉ A} => u x.val = i)).map
        (Function.Embedding.subtype (fun x : ι => x ∉ A))
      = Finset.univ.filter (fun j : ι => u j = i) := by
    ext j
    constructor
    · intro hj
      rw [Finset.mem_map] at hj
      obtain ⟨x, hx, hxj⟩ := hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Function.Embedding.subtype_apply] at hxj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hxj]; exact hx
    · intro hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjnotA : j ∉ A := by
        rw [← hA]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hja
        exact hine (hj.symm.trans hja)
      rw [Finset.mem_map]
      refine ⟨⟨j, hjnotA⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
      · exact Function.Embedding.subtype_apply ⟨j, hjnotA⟩
  have := congrArg Finset.card hmap
  rwa [Finset.card_map] at this

/-- **Reconstructing a function from a colour-`a` fibre `A` and a function on its complement.**
On `A` the reconstruction takes the value `a`; elsewhere it agrees with `u'`. -/
def extendFun (ι α : Type) [DecidableEq ι] (a : α) (A : Finset ι)
    (u' : {x : ι // x ∉ A} → α) : ι → α :=
  fun j => if h : j ∈ A then a else u' ⟨j, h⟩

theorem extendFun_of_mem (ι α : Type) [DecidableEq ι] {a : α} {A : Finset ι}
    {u' : {x : ι // x ∉ A} → α} {j : ι} (h : j ∈ A) : extendFun ι α a A u' j = a := by
  unfold extendFun; rw [dite_eq_left h]

theorem extendFun_of_not_mem (ι α : Type) [DecidableEq ι] {a : α} {A : Finset ι}
    {u' : {x : ι // x ∉ A} → α} {j : ι} (h : j ∉ A) :
    extendFun ι α a A u' j = u' ⟨j, h⟩ := by
  unfold extendFun; rw [dite_eq_right h]

/-- The reconstruction restricted back to the complement of `A` is literally `u'`. -/
theorem extendFun_restrict (ι α : Type) [DecidableEq ι] {a : α} {A : Finset ι}
    (u' : {x : ι // x ∉ A} → α) (x : {x : ι // x ∉ A}) :
    extendFun ι α a A u' x.val = u' x := by
  rw [extendFun_of_not_mem ι α x.property]

/-- **The `a`-fibre of the reconstructed function is exactly `A`**, provided `u'` never takes the
value `a`. -/
theorem extendFun_fiber_a (ι α : Type) [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {a : α} {A : Finset ι} {u' : {x : ι // x ∉ A} → α} (hu'a : ∀ x, u' x ≠ a) :
    Finset.univ.filter (fun j => extendFun ι α a A u' j = a) = A := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro heq
    by_contra hj
    rw [extendFun_of_not_mem ι α hj] at heq
    exact hu'a ⟨j, hj⟩ heq
  · intro hj
    exact extendFun_of_mem ι α hj

/-- **The reconstruction respects a remaining colour's fibre size**, given that `u'` does. -/
theorem extendFun_fiber_of_mem (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι]
    {a : α} {s' : Finset α} (has : a ∉ s') {A : Finset ι} {u' : {x : ι // x ∉ A} → α}
    (hu'a : ∀ x, u' x ≠ a) {κ : α → ℕ}
    (hu'fib : ∀ i ∈ s', (Finset.univ.filter (fun x : {x : ι // x ∉ A} => u' x = i)).card = κ i)
    {i : α} (hi : i ∈ s') :
    (Finset.univ.filter (fun j : ι => extendFun ι α a A u' j = i)).card = κ i := by
  have hpeel := peelOff_fiber_card ι α has (u := extendFun ι α a A u')
    (hA := extendFun_fiber_a ι α hu'a) hi
  rw [← hpeel]
  have hfe : (Finset.univ.filter (fun x : {x : ι // x ∉ A} => extendFun ι α a A u' x.val = i))
      = Finset.univ.filter (fun x : {x : ι // x ∉ A} => u' x = i) := by
    apply Finset.filter_congr
    intro x _
    rw [extendFun_restrict ι α u' x]
  rw [hfe]
  exact hu'fib i hi

/-- **Restricting a fibre-respecting function on `insert a s'` (with `a`-fibre exactly `A`) to
the complement of `A`.** The result respects the fibre sizes over `s'`; this is the forward half of
the "peel off colour `a`" bijection in `card_fiberFun`. -/
def restrictFiber (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι]
    {a : α} {s' : Finset α} (has : a ∉ s') {κ : α → ℕ} {A : Finset ι}
    (p : {v : FiberFun ι α (insert a s') κ //
      Finset.univ.filter (fun j => v.val j = a) = A}) :
    FiberFun {x : ι // x ∉ A} α s' κ :=
  ⟨fun x => p.val.val x.val, fun i hi => by
    rw [peelOff_fiber_card ι α has (u := p.val.val) (hA := p.property) hi]
    exact p.val.property i (Finset.mem_insert_of_mem hi)⟩

/-! ## Splitting a `FiberFun` sum along the peeled fibre -/

/-- The `κ a`-element subsets of `ι`: the possible fibres of the peeled colour `a`. -/
abbrev peelSetType {ι α : Type} [Fintype ι] [DecidableEq ι]
    {a : α} (κ : α → ℕ) :=
  {A : Finset ι // A ∈ (Finset.univ : Finset ι).powersetCard (κ a)}

/-- Reconstruct a function in `FiberFun ι α (insert a s) κ` from its `a`-fibre `A` (a
`κ a`-subset of `ι`) and a function in `FiberFun` on the complement of `A`, via `extendFun`. -/
def peelMap {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] {a : α} {s : Finset α} (has : a ∉ s)
    {κ : α → ℕ} (hsum : κ a + ∑ i ∈ s, κ i = Fintype.card ι) :
    (Σ A : peelSetType (α := α) (a := a) κ,
      FiberFun {x : ι // x ∉ A.1} α s κ) →
      FiberFun ι α (insert a s) κ := fun p =>
  ⟨extendFun ι α a p.1.1 p.2.1, by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [extendFun_fiber_a ι α (by
        intro x hx
        exact has (hx ▸ fiberFun_mem
          {x : ι // x ∉ p.1.1} α (by
            have hA := (Finset.mem_powersetCard.mp p.1.property).2
            have hcomp : Fintype.card {x : ι // x ∉ p.1.1} =
                Fintype.card ι - κ i := by
              have heqf : (Finset.univ.filter (fun x : ι => x ∉ p.1.1)) =
                  p.1.1ᶜ := by
                ext x
                simp [Finset.mem_compl]
              rw [Fintype.card_subtype, heqf, Finset.card_compl, hA]
            rw [hcomp]
            omega)
          p.2.1 p.2.2 x)),
        (Finset.mem_powersetCard.mp p.1.property).2]
    · exact extendFun_fiber_of_mem ι α has
        (by
          intro x hx
          exact has (hx ▸ fiberFun_mem
            {x : ι // x ∉ p.1.1} α (by
              have hA := (Finset.mem_powersetCard.mp p.1.property).2
              have hcomp : Fintype.card {x : ι // x ∉ p.1.1} =
                  Fintype.card ι - κ a := by
                have heqf : (Finset.univ.filter (fun x : ι => x ∉ p.1.1)) =
                    p.1.1ᶜ := by
                  ext x
                  simp [Finset.mem_compl]
                rw [Fintype.card_subtype, heqf, Finset.card_compl, hA]
              rw [hcomp]
              omega)
            p.2.1 p.2.2 x))
        p.2.2 hi'⟩

/-- `peelMap` is a bijection: a function with prescribed fibre sizes over `insert a s`
corresponds exactly to its `a`-fibre together with its restriction to the complement. -/
theorem peelMap_bijective {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] {a : α} {s : Finset α} (has : a ∉ s)
    {κ : α → ℕ} (hsum : κ a + ∑ i ∈ s, κ i = Fintype.card ι) :
    Function.Bijective (peelMap has hsum) := by
  constructor
  · rintro ⟨A, v⟩ ⟨B, w⟩ h
    have hAne : ∀ x : {x : ι // x ∉ A.1}, v.1 x ≠ a := by
      intro x hx
      exact has (hx ▸ fiberFun_mem
        {x : ι // x ∉ A.1} α (by
          have hAcard := (Finset.mem_powersetCard.mp A.2).2
          have hcomp : Fintype.card {x : ι // x ∉ A.1} =
              Fintype.card ι - κ a := by
            have heqf : (Finset.univ.filter (fun x : ι => x ∉ A.1)) = A.1ᶜ := by
              ext x
              simp [Finset.mem_compl]
            rw [Fintype.card_subtype, heqf, Finset.card_compl, hAcard]
          rw [hcomp]
          omega)
        v.1 v.2 x)
    have hBne : ∀ x : {x : ι // x ∉ B.1}, w.1 x ≠ a := by
      intro x hx
      exact has (hx ▸ fiberFun_mem
        {x : ι // x ∉ B.1} α (by
          have hBcard := (Finset.mem_powersetCard.mp B.2).2
          have hcomp : Fintype.card {x : ι // x ∉ B.1} =
              Fintype.card ι - κ a := by
            have heqf : (Finset.univ.filter (fun x : ι => x ∉ B.1)) = B.1ᶜ := by
              ext x
              simp [Finset.mem_compl]
            rw [Fintype.card_subtype, heqf, Finset.card_compl, hBcard]
          rw [hcomp]
          omega)
        w.1 w.2 x)
    have hfun : extendFun ι α a A.1 v.1 = extendFun ι α a B.1 w.1 :=
      congrArg Subtype.val h
    have hABval : A.1 = B.1 := by
      calc
        A.1 = Finset.univ.filter (fun j => extendFun ι α a A.1 v.1 j = a) :=
          (extendFun_fiber_a ι α hAne).symm
        _ = Finset.univ.filter (fun j => extendFun ι α a B.1 w.1 j = a) := by
          apply Finset.filter_congr
          intro j hj
          rw [hfun]
        _ = B.1 := extendFun_fiber_a ι α hBne
    have hAB : A = B := Subtype.ext hABval
    cases hAB
    have hvw : v = w := by
      apply Subtype.ext
      funext x
      calc
        v.1 x = extendFun ι α a A.1 v.1 x :=
          (extendFun_restrict ι α v.1 x).symm
        _ = extendFun ι α a A.1 w.1 x := congrFun hfun x
        _ = w.1 x := extendFun_restrict ι α w.1 x
    cases hvw
    rfl
  · intro u
    let A : Finset ι := Finset.univ.filter (fun j => u.val j = a)
    have hA : A ∈ (Finset.univ : Finset ι).powersetCard (κ a) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ _, u.property a (Finset.mem_insert_self a s)⟩
    let p : {v : FiberFun ι α (insert a s) κ //
        Finset.univ.filter (fun j => v.val j = a) = A} := ⟨u, by rfl⟩
    let v : FiberFun {x : ι // x ∉ A} α s κ := restrictFiber ι α has p
    refine ⟨⟨⟨A, hA⟩, v⟩, ?_⟩
    apply Subtype.ext
    funext j
    change extendFun ι α a A v.1 j = u.val j
    by_cases hj : j ∈ A
    · rw [extendFun_of_mem ι α hj]
      exact (Finset.mem_filter.mp hj).2.symm
    · rw [extendFun_of_not_mem ι α hj]
      change p.val.val j = u.val j
      rfl

set_option maxHeartbeats 1000000 in
/-- A sum over `FiberFun ι α (insert a s) κ` equals the double sum over the `a`-fibre `A` and
over `FiberFun` on the complement of `A`, by the bijection `peelMap`. -/
theorem sum_fiberFun_peel {ι α β : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (has : a ∉ s)
    {κ : α → ℕ} (hsum : κ a + ∑ i ∈ s, κ i = Fintype.card ι)
    (F : FiberFun ι α (insert a s) κ → β) :
    (∑ u : FiberFun ι α (insert a s) κ, F u) =
      ∑ A : peelSetType (α := α) (a := a) κ,
        ∑ v : FiberFun {x : ι // x ∉ A.1} α s κ,
          F (peelMap has hsum ⟨A, v⟩) := by
  symm
  calc
    (∑ A : peelSetType (α := α) (a := a) κ,
        ∑ v : FiberFun {x : ι // x ∉ A.1} α s κ,
          F (peelMap has hsum ⟨A, v⟩)) =
        ∑ p : (Σ A : peelSetType (α := α) (a := a) κ,
          FiberFun {x : ι // x ∉ A.1} α s κ),
          F (peelMap has hsum p) := by
      exact (Fintype.sum_sigma' (fun A
        (v : FiberFun {x : ι // x ∉ A.1} α s κ) =>
          F (peelMap has hsum ⟨A, v⟩))).symm
    _ = ∑ u : FiberFun ι α (insert a s) κ, F u :=
      Fintype.sum_bijective (peelMap has hsum) (peelMap_bijective has hsum)
        (fun p => F (peelMap has hsum p)) F (fun _ => rfl)

/-! ## The multinomial cardinality formula -/

/-- **The multinomial cardinality formula for `FiberFun`.** Proved by induction on the colour
set `s`, peeling off one colour at a time (mirroring `Nat.multinomial_insert`): the fibre over the
peeled colour `a` is some `A : Finset ι` of size `κ a`, chosen in `(Fintype.card ι).choose (κ a)`
ways, and the remaining function on the complement of `A` is counted by the induction hypothesis. -/
theorem card_fiberFun (α : Type) [Fintype α] [DecidableEq α] (s : Finset α) (κ : α → ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∑ i ∈ s, κ i = Fintype.card ι →
      Fintype.card (FiberFun ι α s κ) * ∏ i ∈ s, (κ i)! = (Fintype.card ι)! := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ _ hsum
    have hcard0 : Fintype.card ι = 0 := by simpa using hsum.symm
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have := hempty
    have htrivial : ∀ u : ι → α, ∀ i ∈ (∅ : Finset α),
        (Finset.univ.filter (fun j => u j = i)).card = κ i :=
      fun _ i hi => absurd hi (Finset.notMem_empty i)
    have hcard1 : Fintype.card (FiberFun ι α (∅ : Finset α) κ) = 1 := by
      have hequiv : FiberFun ι α (∅ : Finset α) κ ≃ (ι → α) := Equiv.subtypeUnivEquiv htrivial
      rw [Fintype.card_congr hequiv]
      exact Fintype.card_unique
    rw [hcard1, hcard0]
    simp
  | insert a s' has ih =>
    intro ι _ _ hsum
    have hsum2 : κ a + ∑ i ∈ s', κ i = Fintype.card ι := by
      rwa [Finset.sum_insert has] at hsum
    have hfinal2 : Fintype.card (FiberFun ι α (insert a s') κ)
        = ∑ A ∈ Finset.univ.powersetCard (κ a),
            Fintype.card (FiberFun {x : ι // x ∉ A} α s' κ) := by
      have hcardEq : Fintype.card (FiberFun ι α (insert a s') κ)
          = ∑ A ∈ Finset.univ.powersetCard (κ a),
              Fintype.card {v : FiberFun ι α (insert a s') κ //
                Finset.univ.filter (fun j => v.val j = a) = A} := by
        rw [← Finset.card_univ (α := FiberFun ι α (insert a s') κ)]
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun v : FiberFun ι α (insert a s') κ =>
            Finset.univ.filter (fun j => v.val j = a))
          (s := (Finset.univ : Finset (FiberFun ι α (insert a s') κ)))
          (t := Finset.univ.powersetCard (κ a))
          (fun v _ => by
            rw [Finset.mem_coe, Finset.mem_powersetCard]
            exact ⟨Finset.filter_subset _ _, v.property a (Finset.mem_insert_self a s')⟩)]
        exact Finset.sum_congr rfl (fun A _ => (Fintype.card_subtype _).symm)
      rw [hcardEq]
      refine Finset.sum_congr rfl (fun A hAmem => ?_)
      rw [Finset.mem_powersetCard] at hAmem
      obtain ⟨-, hAcard⟩ := hAmem
      have hcompl : Fintype.card {x : ι // x ∉ A} = Fintype.card ι - κ a := by
        have heqf : (Finset.univ.filter (fun x : ι => x ∉ A)) = Aᶜ := by
          ext x; simp [Finset.mem_compl]
        rw [Fintype.card_subtype, heqf, Finset.card_compl, hAcard]
      have hsumA : ∑ i ∈ s', κ i = Fintype.card {x : ι // x ∉ A} := by
        rw [hcompl]; omega
      apply Fintype.card_of_bijective (f := restrictFiber ι α has (A := A))
      constructor
      · intro p q hpq
        apply Subtype.ext
        apply Subtype.ext
        funext j
        by_cases hj : j ∈ A
        · have hpj : p.val.val j = a := by
            have hp := p.property
            rw [← hp] at hj
            simpa using hj
          have hqj : q.val.val j = a := by
            have hq := q.property
            rw [← hq] at hj
            simpa using hj
          rw [hpj, hqj]
        · exact congrFun (congrArg Subtype.val hpq) ⟨j, hj⟩
      · intro u'
        have hu'ne : ∀ x : {x : ι // x ∉ A}, u'.val x ≠ a := by
          intro x hx
          exact has (hx ▸ fiberFun_mem {x : ι // x ∉ A} α hsumA u'.val u'.property x)
        have hfib : ∀ i ∈ insert a s',
            (Finset.univ.filter (fun j : ι => extendFun ι α a A u'.val j = i)).card = κ i := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · rw [extendFun_fiber_a ι α hu'ne, hAcard]
          · exact extendFun_fiber_of_mem ι α has hu'ne u'.property hi'
        refine ⟨⟨⟨extendFun ι α a A u'.val, hfib⟩, extendFun_fiber_a ι α hu'ne⟩, ?_⟩
        apply Subtype.ext
        funext x
        exact extendFun_restrict ι α u'.val x
    calc Fintype.card (FiberFun ι α (insert a s') κ) * ∏ i ∈ insert a s', (κ i)!
        = Fintype.card (FiberFun ι α (insert a s') κ) * ((κ a)! * ∏ i ∈ s', (κ i)!) := by
          rw [Finset.prod_insert has]
      _ = ∑ A ∈ Finset.univ.powersetCard (κ a),
            Fintype.card (FiberFun {x : ι // x ∉ A} α s' κ) * ((κ a)! * ∏ i ∈ s', (κ i)!) := by
          rw [hfinal2, Finset.sum_mul]
      _ = ∑ _A ∈ Finset.univ.powersetCard (κ a), ((Fintype.card ι - κ a)! * (κ a)!) := by
          refine Finset.sum_congr rfl (fun A hAmem => ?_)
          rw [Finset.mem_powersetCard] at hAmem
          obtain ⟨-, hAcard⟩ := hAmem
          have hcompl : Fintype.card {x : ι // x ∉ A} = Fintype.card ι - κ a := by
            have heqf : (Finset.univ.filter (fun x : ι => x ∉ A)) = Aᶜ := by
              ext x; simp [Finset.mem_compl]
            rw [Fintype.card_subtype, heqf, Finset.card_compl, hAcard]
          have hIH := ih {x : ι // x ∉ A} (by rw [hcompl]; omega)
          have hreassoc : Fintype.card (FiberFun {x : ι // x ∉ A} α s' κ) * ((κ a)! * ∏ i ∈ s', (κ i)!)
              = (Fintype.card (FiberFun {x : ι // x ∉ A} α s' κ) * ∏ i ∈ s', (κ i)!) * (κ a)! := by ring
          rw [hreassoc, hIH, hcompl]
      _ = (Finset.univ.powersetCard (κ a)).card * ((Fintype.card ι - κ a)! * (κ a)!) := by
          rw [Finset.sum_const]
          ring
      _ = (Fintype.card ι).choose (κ a) * ((Fintype.card ι - κ a)! * (κ a)!) := by
          rw [Finset.card_powersetCard, Finset.card_univ]
      _ = (Fintype.card ι)! := by
          have hle : κ a ≤ Fintype.card ι := by omega
          have hreassoc2 : (Fintype.card ι).choose (κ a) * ((Fintype.card ι - κ a)! * (κ a)!)
              = (Fintype.card ι).choose (κ a) * (κ a)! * (Fintype.card ι - κ a)! := by ring
          rw [hreassoc2]
          exact Nat.choose_mul_factorial_mul_factorial hle

end ForMathlib
