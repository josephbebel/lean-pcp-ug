import Slice.SymmetricGroup.Hypercontractivity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Restriction amplification on `S_n`: from size `d` to size `2d`

Let `F : S_n → ℝ` have degree at most `d` (`permDegreeLE n d`) and let `n ≥ 4d`.  If every
conditional second moment `permCondSq F S T` with `|S| = |T| = d` is at most `ε`, then every
conditional second moment with `|S| = |T| ≤ 2d` is at most `2^{10d} ε`
(`permCondSq_le_of_pseudoRandomPerm_amplified`).  This extends the `ε`-pseudo-randomness of
`TR19-141` Definition 2.8 from restrictions of size `d` to restrictions of size up to `2d`.

The proof, for a restriction `π(S) = T` with `|S| = |T| = 2d`:

* Choose a buffer tuple `b` of `2d` coordinates disjoint from `S`.  For a mask
  `M ⊆ Fin (2d)`, `switchProduct S b M` is the product of the disjoint transpositions
  `(S i, b i)`, `i ∈ M`.
* As a function of the mask, `M ↦ F (π * switchProduct S b M)` has degree at most `d` on the
  Boolean cube (`permDegreeLE_switch_mem_maskDegreeLE`), so its average over the slice
  `|M| = t` is a polynomial of degree at most `d` in `t`
  (`maskSliceAverage_eq_polynomial_of_mem`).
* Lagrange interpolation at the nodes `t = d, ..., 2d` writes the value at `t = 0`, which is
  `F π`, as a combination of the slice averages with weights of total absolute value at most
  `8^d` (`sum_abs_sliceLagrangeWeight_le`); Cauchy–Schwarz gives the squared bound.
* On a slice with `t ≥ d`, the switched permutation satisfies a restriction of size
  `2d - t ≤ d` on the unswitched coordinates.  Averaging over buffers and over the fibre of
  `π(S) = T`, the switched permutations cover that smaller fibre with density at most `4^{2d}`
  (`mean_switch_sq_le_of_permCondSq`), and the size-`d` hypothesis applies after descending
  to smaller sizes (`permCondSq_le_of_pseudoRandomPerm`).

The constant is `(8^d)^2 · 2^{4d} = 2^{10d}`.
-/

namespace Slice.SymmetricGroup

open Finset
open Polynomial
open scoped BigOperators

noncomputable section

/-- The interpolation node `d + i` (as a real number) of the `i`-th slice, `i = 0, ..., d`. -/
def sliceNode (d : ℕ) (i : Fin (d + 1)) : ℝ := ((d + i.val : ℕ) : ℝ)

/-- The Lagrange weight of the node `d + i` for evaluation at `0`: the value at `0` of the
Lagrange basis polynomial of the nodes `d, ..., 2d` that is `1` at `d + i`. -/
def sliceLagrangeWeight (d : ℕ) (i : Fin (d + 1)) : ℝ :=
  (Lagrange.basis (Finset.univ : Finset (Fin (d + 1))) (sliceNode d) i).eval 0

/-- The product of the transpositions `(r i, b i)` over `i ∈ M`, taken in the order of
`M.toList`.  When `r` and `b` are injective with disjoint images the transpositions are disjoint,
and the product swaps `r i` with `b i` for each `i ∈ M` and fixes everything else. -/

def switchProduct {m n : ℕ} (r b : Fin m → Fin n) (M : Finset (Fin m)) :
    Equiv.Perm (Fin n) :=
  (M.toList.map (fun i => Equiv.swap (r i) (b i))).prod

theorem list_prod_swap_fix {m n : ℕ} (r b : Fin m → Fin n)
    (l : List (Fin m)) (x : Fin n)
    (hx : ∀ j ∈ l, x ≠ r j ∧ x ≠ b j) :
    (l.map (fun i => Equiv.swap (r i) (b i))).prod x = x := by
  induction l with
  | nil => simp
  | cons j l ih =>
      have hjx : x ≠ r j ∧ x ≠ b j := hx j (by simp)
      have hrest : ∀ q ∈ l, x ≠ r q ∧ x ≠ b q := by
        intro q hq
        exact hx q (by simp [hq])
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [ih hrest, Equiv.swap_apply_of_ne_of_ne hjx.1 hjx.2]

theorem list_prod_swap_apply_r {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j)
    (l : List (Fin m)) (hnd : l.Nodup) (i : Fin m) (hi : i ∈ l) :
    (l.map (fun j => Equiv.swap (r j) (b j))).prod (r i) = b i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons j l ih =>
      have hsplit : i = j ∨ i ∈ l := by
        simpa using hi
      by_cases hji : j = i
      · subst i
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hfix : ∀ q ∈ l, r j ≠ r q ∧ r j ≠ b q := by
          intro q hq
          constructor
          · intro h
            apply hjnot
            rw [hri h]
            exact hq
          · exact hcross j q
        have htail := list_prod_swap_fix r b l (r j) hfix
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, htail,
          Equiv.swap_apply_left]
      · have hil : i ∈ l := Or.resolve_left hsplit (fun h => hji h.symm)
        have htail := ih (List.nodup_cons.mp hnd).2 i hil
        have hfix : Equiv.swap (r j) (b j) (b i) = b i := by
          apply Equiv.swap_apply_of_ne_of_ne
          · exact (hcross j i).symm
          · intro h
            exact hji (hbi h.symm)
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, htail, hfix]

theorem list_prod_swap_apply_b {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j)
    (l : List (Fin m)) (hnd : l.Nodup) (i : Fin m) (hi : i ∈ l) :
    (l.map (fun j => Equiv.swap (r j) (b j))).prod (b i) = r i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons j l ih =>
      have hsplit : i = j ∨ i ∈ l := by
        simpa using hi
      by_cases hji : j = i
      · subst i
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hfix : ∀ q ∈ l, b j ≠ r q ∧ b j ≠ b q := by
          intro q hq
          constructor
          · exact (hcross q j).symm
          · intro h
            apply hjnot
            rw [hbi h]
            exact hq
        have htail := list_prod_swap_fix r b l (b j) hfix
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, htail,
          Equiv.swap_apply_right]
      · have hil : i ∈ l := Or.resolve_left hsplit (fun h => hji h.symm)
        have htail := ih (List.nodup_cons.mp hnd).2 i hil
        have hfix : Equiv.swap (r j) (b j) (r i) = r i := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h
            exact hji (hri h.symm)
          · exact hcross i j
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, htail, hfix]

theorem switchProduct_apply_of_mem {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) {M : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ M) :
    switchProduct r b M (r i) = b i := by
  unfold switchProduct
  exact list_prod_swap_apply_r r b hri hbi hcross M.toList
    (Finset.nodup_toList M) i (Finset.mem_toList.mpr hi)

theorem switchProduct_apply_of_mem_buffer {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) {M : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ M) :
    switchProduct r b M (b i) = r i := by
  unfold switchProduct
  exact list_prod_swap_apply_b r b hri hbi hcross M.toList
    (Finset.nodup_toList M) i (Finset.mem_toList.mpr hi)

theorem switchProduct_apply_of_not_in_support {m n : ℕ} (r b : Fin m → Fin n)
    {M : Finset (Fin m)} {x : Fin n}
    (hx : ∀ i ∈ M, x ≠ r i ∧ x ≠ b i) :
    switchProduct r b M x = x := by
  unfold switchProduct
  exact list_prod_swap_fix r b M.toList x (by
    intro i hi
    exact hx i (Finset.mem_toList.mp hi))

/-- `switchProduct r b M` is an involution when the transpositions are disjoint. -/
theorem switchProduct_apply_apply {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) {M : Finset (Fin m)} (x : Fin n) :
    switchProduct r b M (switchProduct r b M x) = x := by
  by_cases hr : ∃ i, i ∈ M ∧ x = r i
  · obtain ⟨i, hi, hxi⟩ := hr
    subst x
    rw [switchProduct_apply_of_mem r b hri hbi hcross hi,
      switchProduct_apply_of_mem_buffer r b hri hbi hcross hi]
  · by_cases hb : ∃ i, i ∈ M ∧ x = b i
    · obtain ⟨i, hi, hxi⟩ := hb
      subst x
      rw [switchProduct_apply_of_mem_buffer r b hri hbi hcross hi,
        switchProduct_apply_of_mem r b hri hbi hcross hi]
    · have hxfix : ∀ i ∈ M, x ≠ r i ∧ x ≠ b i := by
        intro i hi
        constructor
        · intro h
          exact hr ⟨i, hi, h⟩
        · intro h
          exact hb ⟨i, hi, h⟩
      rw [switchProduct_apply_of_not_in_support r b hxfix,
        switchProduct_apply_of_not_in_support r b hxfix]

theorem switchProduct_apply_row_of_not_mem {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hcross : ∀ i j, r i ≠ b j)
    {M : Finset (Fin m)} {i : Fin m} (hi : i ∉ M) :
    switchProduct r b M (r i) = r i := by
  apply switchProduct_apply_of_not_in_support
  intro j hj
  constructor
  · intro h
    apply hi
    rw [hri h]
    exact hj
  · exact hcross i j

theorem switchProduct_apply_buffer_of_not_mem {m n : ℕ} (r b : Fin m → Fin n)
    (hbi : Function.Injective b) (hcross : ∀ i j, r i ≠ b j)
    {M : Finset (Fin m)} {i : Fin m} (hi : i ∉ M) :
    switchProduct r b M (b i) = b i := by
  apply switchProduct_apply_of_not_in_support
  intro j hj
  constructor
  · exact (hcross j i).symm
  · intro h
    apply hi
    rw [hbi h]
    exact hj

/-- If `π (r i) = v i` for all `i`, then `π * switchProduct r b M` still sends `r i` to `v i`
for `i ∉ M`, and sends `b i` to `v i` for `i ∈ M`. -/
theorem switchProduct_transport {m n : ℕ} (r b v : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) (π : Equiv.Perm (Fin n))
    {M : Finset (Fin m)} (hπ : ∀ i, π (r i) = v i) :
    (∀ i, i ∉ M → (π * switchProduct r b M) (r i) = v i) ∧
      (∀ i, i ∈ M → (π * switchProduct r b M).symm (v i) = b i) := by
  constructor
  · intro i hi
    rw [Equiv.Perm.mul_apply, switchProduct_apply_row_of_not_mem r b hri hcross hi,
      hπ]
  · intro i hi
    apply (Equiv.symm_apply_eq (π * switchProduct r b M)).2
    rw [Equiv.Perm.mul_apply,
      switchProduct_apply_of_mem_buffer r b hri hbi hcross hi, hπ]

theorem card_outside_orderedTuple_head {t n : ℕ} (I : Finset (Fin n))
    (S : {S : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, S.1 a ∉ I}) :
    Fintype.card {i : Fin n // i ∉ Finset.univ.image S.1.1 ∧ i ∉ I} =
      n - (I.card + t) := by
  let A : Finset (Fin n) := Finset.univ.image S.1.1
  let U : Finset (Fin n) := A ∪ I
  have hA : A.card = t := by
    dsimp [A]
    simpa using
      (Finset.card_image_of_injective (Finset.univ : Finset (Fin t)) S.1.2)
  have hdisj : Disjoint A I := by
    rw [Finset.disjoint_left]
    intro x hxA hxI
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hxA
    exact S.2 a (hax ▸ hxI)
  have hU : U.card = t + I.card := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hdisj, hA]
  let eHead :
      {i : Fin n // i ∉ A ∧ i ∉ I} ≃
        {i : Fin n // ¬(i ∈ A ∨ i ∈ I)} :=
    { toFun := fun x => ⟨x.1, by simpa [not_or] using x.2⟩
      invFun := fun x => ⟨x.1, by simpa [not_or] using x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  let eUnion :
      {i : Fin n // i ∈ A ∨ i ∈ I} ≃ U :=
    { toFun := fun x => ⟨x.1, by
          dsimp [U]
          exact Finset.mem_union.mpr x.2⟩
      invFun := fun x => ⟨x.1, by
          dsimp [U] at x
          exact Finset.mem_union.mp x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hcomp :
      Fintype.card {i : Fin n // ¬(i ∈ A ∨ i ∈ I)} =
        n - Fintype.card {i : Fin n // i ∈ A ∨ i ∈ I} := by
    simpa using
      (Fintype.card_subtype_compl (fun i : Fin n => i ∈ A ∨ i ∈ I))
  have hunion :
      Fintype.card {i : Fin n // i ∈ A ∨ i ∈ I} = t + I.card := by
    calc
      Fintype.card {i : Fin n // i ∈ A ∨ i ∈ I} =
          Fintype.card U := Fintype.card_congr eUnion
      _ = U.card := Fintype.card_coe U
      _ = t + I.card := hU
  have hhead :
      Fintype.card {i : Fin n // i ∉ A ∧ i ∉ I} = n - (t + I.card) := by
    calc
      Fintype.card {i : Fin n // i ∉ A ∧ i ∉ I} =
          Fintype.card {i : Fin n // ¬(i ∈ A ∨ i ∈ I)} :=
        Fintype.card_congr eHead
      _ = n - Fintype.card {i : Fin n // i ∈ A ∨ i ∈ I} := hcomp
      _ = n - (t + I.card) := by rw [hunion]
  dsimp [A] at hhead
  omega

/-- The number of ordered `t`-tuples of distinct elements of `Fin n` avoiding a set `I` is the
falling factorial `(n - |I|)_t`. -/
theorem card_outside_orderedTuple {t n : ℕ} (I : Finset (Fin n)) :
    Fintype.card {P : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, P.1 a ∉ I} =
      (n - I.card).descFactorial t := by
  induction t with
  | zero =>
      let P0 : Slice.SymmetricGroup.OrderedTuple 0 n :=
        ⟨fun i => Fin.elim0 i, by
          intro a b h
          exact Fin.elim0 a⟩
      let x0 : {P : Slice.SymmetricGroup.OrderedTuple 0 n // ∀ a, P.1 a ∉ I} :=
        ⟨P0, by intro a; exact Fin.elim0 a⟩
      apply (Fintype.card_eq_one_iff).2
      refine ⟨x0, ?_⟩
      intro y
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
  | succ t ih =>
      rw [Fintype.card_congr (Slice.SymmetricGroup.orderedTupleOutsideConsEquiv I)]
      rw [Fintype.card_sigma]
      calc
        (∑ S : {S : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, S.1 a ∉ I},
            Fintype.card {i : Fin n // i ∉ Finset.univ.image S.1.1 ∧ i ∉ I}) =
            ∑ S : {S : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, S.1 a ∉ I},
              (n - (I.card + t)) := by
                apply Finset.sum_congr rfl
                intro S hS
                exact card_outside_orderedTuple_head I S
        _ = (Fintype.card {S : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, S.1 a ∉ I}) *
              (n - (I.card + t)) := by
                simp
        _ = (n - I.card).descFactorial t * ((n - I.card) - t) := by
                rw [ih]
                have hsub : n - (I.card + t) = (n - I.card) - t := by omega
                rw [hsub]
        _ = ((n - I.card) - t) * (n - I.card).descFactorial t := by
                exact Nat.mul_comm _ _
        _ = (n - I.card).descFactorial (t + 1) := by
                rw [Nat.descFactorial_succ]

/-- The permutations `π` with `π (S a) = T a` for all `a`: the conditioning fibre of
`permCondSq F S T`.  It is an `abbrev` so that the finite-sum lemmas see through the subtype. -/
abbrev permConstraintFiber {k n : ℕ} (S T : Slice.SymmetricGroup.OrderedTuple k n) :=
  {π : Equiv.Perm (Fin n) // ∀ a, π (S.1 a) = T.1 a}

/-- A constraint fibre `π(S) = T` with `|S| = |T| = k` has `(n - k)!` elements: a constrained
permutation is determined by an arbitrary bijection between the complements of the images of `S`
and `T`. -/
theorem card_permConstraintFiber {k n : ℕ} (S T : Slice.SymmetricGroup.OrderedTuple k n) :
    Fintype.card (permConstraintFiber S T) = Nat.factorial (n - k) := by
  classical
  let P : Fin k → Fin n := S.1
  let Q : Fin k → Fin n := T.1
  let s : Set (Fin n) := Set.range P
  let t : Set (Fin n) := Set.range Q
  let eP : Fin k ≃ s := Equiv.ofInjective P S.2
  let eQ : Fin k ≃ t := Equiv.ofInjective Q T.2
  let e₀ : s ≃ t := eP.symm.trans eQ
  let Fiber := {e : Equiv.Perm (Fin n) // ∀ x : s, e x = e₀ x}
  let UType := {ρ : Equiv.Perm (Fin n) // ∀ i : Fin k, ρ (P i) = Q i}
  let : Finite Fiber := by
    exact Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h
      exact Subtype.ext h)
  let : Fintype Fiber := Fintype.ofFinite _
  let : Fintype s := Fintype.ofFinite _
  let : Fintype t := Fintype.ofFinite _
  let : Fintype (sᶜ : Set (Fin n)) := Fintype.ofFinite _
  let : Fintype (tᶜ : Set (Fin n)) := Fintype.ofFinite _
  have hs : Fintype.card s = k := by
    have h := Fintype.card_congr eP
    simpa using h.symm
  have ht : Fintype.card t = k := by
    have h := Fintype.card_congr eQ
    simpa using h.symm
  have hsc' :
      Fintype.card {x : Fin n // ¬ x ∈ s} =
        Fintype.card (Fin n) - Fintype.card s :=
    Fintype.card_subtype_compl (fun x : Fin n => x ∈ s)
  have hsc : Fintype.card (sᶜ : Set (Fin n)) = n - k := by
    calc
      Fintype.card (sᶜ : Set (Fin n)) =
          Fintype.card {x : Fin n // ¬ x ∈ s} :=
        Fintype.card_congr (Set.equivOfEq (by ext x; rfl))
      _ = Fintype.card (Fin n) - Fintype.card s := hsc'
      _ = n - k := by rw [hs]; simp
  have he0 (i : Fin k) :
      e₀ (⟨P i, ⟨i, rfl⟩⟩ : s) = (⟨Q i, ⟨i, rfl⟩⟩ : t) := by
    change eQ (eP.symm (⟨P i, ⟨i, rfl⟩⟩ : s)) =
      (⟨Q i, ⟨i, rfl⟩⟩ : t)
    have hEP : (⟨P i, ⟨i, rfl⟩⟩ : s) = eP i := by
      rfl
    rw [hEP, eP.symm_apply_apply]
    rfl
  have hiff (ρ : Equiv.Perm (Fin n)) :
      (∀ i : Fin k, ρ (P i) = Q i) ↔
        (∀ x : s, ρ x = e₀ x) := by
    constructor
    · intro h x
      obtain ⟨i, hi⟩ := x.property
      have hx : x = (⟨P i, ⟨i, rfl⟩⟩ : s) := by
        apply Subtype.ext
        exact hi.symm
      rw [hx, he0]
      exact h i
    · intro h i
      have hx := h (⟨P i, ⟨i, rfl⟩⟩ : s)
      rw [he0] at hx
      exact hx
  let eU : UType ≃ Fiber :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun ρ => hiff ρ)
  have hFiber : Fintype.card Fiber = Nat.factorial (n - k) := by
    have eCompAll : Fiber ≃
        ((sᶜ : Set (Fin n)) ≃ (tᶜ : Set (Fin n))) := by
      dsimp [Fiber]
      exact Equiv.Set.compl e₀
    let eExt : Fiber := ⟨e₀.extendSubtype, by
      intro x
      exact Equiv.extendSubtype_apply_of_mem e₀ x x.property⟩
    let eComp : (sᶜ : Set (Fin n)) ≃ (tᶜ : Set (Fin n)) :=
      eCompAll eExt
    calc
      Fintype.card Fiber =
          Fintype.card ((sᶜ : Set (Fin n)) ≃ (tᶜ : Set (Fin n))) :=
        Fintype.card_congr eCompAll
      _ = Nat.factorial (Fintype.card (sᶜ : Set (Fin n))) := by
        exact Fintype.card_equiv eComp
      _ = Nat.factorial (n - k) := by rw [hsc]
  have hUType : Fintype.card UType = Nat.factorial (n - k) := by
    rw [Fintype.card_congr eU, hFiber]
  simpa [UType, P, Q, permConstraintFiber] using hUType

theorem card_constraintOutside {k n : ℕ} (T : Slice.SymmetricGroup.OrderedTuple k n) :
    Fintype.card {j : Fin n // j ∉ Finset.univ.image T.1} = n - k := by
  have himage :
      (Finset.univ.image T.1).card = k := by
    simpa using (Finset.card_image_of_injective
      (Finset.univ : Finset (Fin k)) T.2)
  have hcomp := Fintype.card_subtype_compl
    (fun j : Fin n => j ∈ Finset.univ.image T.1)
  have hcomp' :
      Fintype.card {j : Fin n // ¬ j ∈ Finset.univ.image T.1} =
        Fintype.card (Fin n) - (Finset.univ.image T.1).card := by
    simpa only [Fintype.card_coe] using hcomp
  calc
    Fintype.card {j : Fin n // j ∉ Finset.univ.image T.1} =
        Fintype.card (Fin n) - (Finset.univ.image T.1).card := hcomp'
    _ = n - k := by rw [Fintype.card_fin, himage]

/-- For a source coordinate `i` outside the image of `S`, the value `π i` of a permutation in
the fibre `π(S) = T` lies outside the image of `T`. -/
def constraintOutsideTarget {k n : ℕ} (S T : Slice.SymmetricGroup.OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) (π : permConstraintFiber S T) :
    {j : Fin n // j ∉ Finset.univ.image T.1} :=
  ⟨π.1 i.1, by
    intro h
    obtain ⟨a, ha⟩ := Finset.mem_image.mp h
    apply i.2
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by
      apply π.1.injective
      exact (π.2 a).trans ha.2⟩⟩

/-- For a fresh source coordinate `i`, the fibre `π(S) = T` is the disjoint union, over fresh
target coordinates `j`, of the fibres of the extended constraint `π(i, S) = (j, T)`. -/
def permConstraintExtensionEquiv {k n : ℕ} (S T : Slice.SymmetricGroup.OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) :
    permConstraintFiber S T ≃
      (Σ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
          (Slice.SymmetricGroup.orderedTupleCons T j)) := by
  let toFun : permConstraintFiber S T →
      (Σ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
          (Slice.SymmetricGroup.orderedTupleCons T j)) :=
    fun π =>
      ⟨constraintOutsideTarget S T i π, ⟨π.1, by
        intro a
        obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
        · rfl
        · exact π.2 a⟩⟩
  let invFun :
      (Σ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
          (Slice.SymmetricGroup.orderedTupleCons T j)) → permConstraintFiber S T :=
    fun x => ⟨x.2.1, by
      intro a
      have h := x.2.2 (Fin.succ a)
      exact h⟩
  let e :
      permConstraintFiber S T ≃
        (Σ j : {j : Fin n // j ∉ Finset.univ.image T.1},
          permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
            (Slice.SymmetricGroup.orderedTupleCons T j)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro π
        apply Subtype.ext
        rfl
      right_inv := by
        rintro ⟨j, ρ⟩
        dsimp [toFun, invFun]
        have hfirst : constraintOutsideTarget S T i
            ⟨ρ.1, by
              intro a
              have h := ρ.2 (Fin.succ a)
              exact h⟩ = j := by
          apply Subtype.ext
          have h := ρ.2 (0 : Fin (k + 1))
          simpa [constraintOutsideTarget, Slice.SymmetricGroup.orderedTupleCons] using h
        apply Sigma.ext hfirst
        have hPred :
            (fun σ : Equiv.Perm (Fin n) =>
              ∀ a, σ ((Slice.SymmetricGroup.orderedTupleCons S i).1 a) =
                ((Slice.SymmetricGroup.orderedTupleCons T
                  (constraintOutsideTarget S T i ⟨ρ.1, by
                    intro a
                    have h := ρ.2 (Fin.succ a)
                    exact h⟩)).1 a)) =
            (fun σ : Equiv.Perm (Fin n) =>
              ∀ a, σ ((Slice.SymmetricGroup.orderedTupleCons S i).1 a) =
                ((Slice.SymmetricGroup.orderedTupleCons T j).1 a)) := by
          exact congrArg
            (fun q : {j : Fin n // j ∉ Finset.univ.image T.1} =>
              fun σ : Equiv.Perm (Fin n) =>
                ∀ a, σ ((Slice.SymmetricGroup.orderedTupleCons S i).1 a) =
                  ((Slice.SymmetricGroup.orderedTupleCons T q).1 a)) hfirst
        apply (Subtype.heq_iff_coe_heq rfl (heq_of_eq hPred)).2
        exact heq_of_eq rfl }
  exact e

theorem sum_permConstraintFiber_extension {k n : ℕ}
    (S T : Slice.SymmetricGroup.OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1})
    (f : Equiv.Perm (Fin n) → ℝ) :
    (∑ π : permConstraintFiber S T, f π.1) =
      ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        ∑ ρ : permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
          (Slice.SymmetricGroup.orderedTupleCons T j), f ρ.1 := by
  calc
    (∑ π : permConstraintFiber S T, f π.1) =
        ∑ x : (Σ j : {j : Fin n // j ∉ Finset.univ.image T.1},
          permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
            (Slice.SymmetricGroup.orderedTupleCons T j)), f x.2.1 := by
      apply Fintype.sum_equiv (permConstraintExtensionEquiv S T i)
      intro π
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]

theorem permCondSq_eq_permConstraintFiber_avg {k n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (S T : Slice.SymmetricGroup.OrderedTuple k n) :
    Slice.SymmetricGroup.permCondSq F S T =
      (∑ π : permConstraintFiber S T, F π.1 ^ 2) /
        (Fintype.card (permConstraintFiber S T) : ℝ) := by
  let U : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, π (S.1 a) = T.1 a
  change (∑ π ∈ U, F π ^ 2) / (U.card : ℝ) =
    (∑ π : permConstraintFiber S T, F π.1 ^ 2) /
      (Fintype.card (permConstraintFiber S T) : ℝ)
  have hsum :
      (∑ π ∈ U, F π ^ 2) =
        ∑ π : permConstraintFiber S T, F π.1 ^ 2 := by
    apply Finset.sum_subtype U
    intro π
    simp [U]
  have hcard : U.card = Fintype.card (permConstraintFiber S T) := by
    symm
    exact Fintype.card_subtype _
  rw [hsum, hcard]

/-- If every conditional second moment of size `k + 1` is at most `ε`, so is every one of size
`k`.  Fix a fresh source coordinate; the fibre of size `k` splits over the target value of that
coordinate into fibres of size `k + 1` of equal cardinality. -/
theorem permCondSq_le_of_succ {k n : ℕ} {ε : ℝ}
    {F : Equiv.Perm (Fin n) → ℝ}
    (hkn : k + 1 ≤ n)
    (hpr : ∀ S T : Slice.SymmetricGroup.OrderedTuple (k + 1) n,
      Slice.SymmetricGroup.permCondSq F S T ≤ ε)
    (S T : Slice.SymmetricGroup.OrderedTuple k n) :
    Slice.SymmetricGroup.permCondSq F S T ≤ ε := by
  rw [permCondSq_eq_permConstraintFiber_avg]
  have hsource : ∃ x : Fin n, x ∉ Finset.univ.image S.1 := by
    by_contra h
    have hcover : ∀ x : Fin n, x ∈ Finset.univ.image S.1 := by
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.image S.1 := by
      intro x hx
      exact hcover x
    have hcard := Finset.card_le_card hsub
    have himage :
        (Finset.univ.image S.1).card = k := by
      simpa using (Finset.card_image_of_injective
        (Finset.univ : Finset (Fin k)) S.2)
    rw [Finset.card_univ, Fintype.card_fin, himage] at hcard
    omega
  obtain ⟨x, hx⟩ := hsource
  let i : {x : Fin n // x ∉ Finset.univ.image S.1} := ⟨x, hx⟩
  have hbound :
      ∀ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        (∑ ρ : permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
            (Slice.SymmetricGroup.orderedTupleCons T j), F ρ.1 ^ 2) ≤
          ε * (Fintype.card
            (permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
              (Slice.SymmetricGroup.orderedTupleCons T j)) : ℝ) := by
    intro j
    have hcond := hpr (Slice.SymmetricGroup.orderedTupleCons S i)
      (Slice.SymmetricGroup.orderedTupleCons T j)
    rw [permCondSq_eq_permConstraintFiber_avg] at hcond
    have hcardpos :
        0 < (Fintype.card
          (permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
            (Slice.SymmetricGroup.orderedTupleCons T j)) : ℝ) := by
      rw [card_permConstraintFiber]
      positivity
    exact (div_le_iff₀ hcardpos).mp hcond
  have hbase :
      (∑ π : permConstraintFiber S T, F π.1 ^ 2) ≤
        ε * (Fintype.card (permConstraintFiber S T) : ℝ) := by
    calc
      (∑ π : permConstraintFiber S T, F π.1 ^ 2) =
          ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
            ∑ ρ : permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
              (Slice.SymmetricGroup.orderedTupleCons T j), F ρ.1 ^ 2 :=
        sum_permConstraintFiber_extension S T i (fun π => F π ^ 2)
      _ ≤ ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
          ε * (Fintype.card
            (permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
              (Slice.SymmetricGroup.orderedTupleCons T j)) : ℝ) :=
        Finset.sum_le_sum (fun j _ => hbound j)
      _ = ε * (Fintype.card (permConstraintFiber S T) : ℝ) := by
        have hJ := card_constraintOutside T
        have hextcard (j : {j : Fin n // j ∉ Finset.univ.image T.1}) :
            Fintype.card
                (permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
                  (Slice.SymmetricGroup.orderedTupleCons T j)) =
              Nat.factorial (n - (k + 1)) :=
          card_permConstraintFiber _ _
        have hsub : n - k = n - (k + 1) + 1 := by omega
        calc
          (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
              ε * (Fintype.card
                (permConstraintFiber (Slice.SymmetricGroup.orderedTupleCons S i)
                  (Slice.SymmetricGroup.orderedTupleCons T j)) : ℝ)) =
              ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
                ε * (Nat.factorial (n - (k + 1)) : ℝ) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hextcard j]
          _ = ((n - k : ℕ) : ℝ) *
              (ε * (Nat.factorial (n - (k + 1)) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hJ]
          _ = ε * (Fintype.card (permConstraintFiber S T) : ℝ) := by
            rw [card_permConstraintFiber, hsub, Nat.factorial_succ]
            norm_num [Nat.cast_mul]
            ring
  have hcardpos :
      0 < (Fintype.card (permConstraintFiber S T) : ℝ) := by
    rw [card_permConstraintFiber]
    positivity
  exact (div_le_iff₀ hcardpos).mpr hbase

/-- `ε`-pseudo-randomness at size `d` bounds every conditional second moment of size `k ≤ d`
by `ε`. -/
theorem permCondSq_le_of_pseudoRandomPerm {k d n : ℕ} {ε : ℝ}
    {F : Equiv.Perm (Fin n) → ℝ}
    (hkd : k ≤ d) (hdn : d ≤ n)
    (hpr : Slice.SymmetricGroup.IsPseudoRandomPerm d ε F)
    (S T : Slice.SymmetricGroup.OrderedTuple k n) :
    Slice.SymmetricGroup.permCondSq F S T ≤ ε := by
  have descend : ∀ r : ℕ, r ≤ d →
      ∀ S T : Slice.SymmetricGroup.OrderedTuple r n,
        Slice.SymmetricGroup.permCondSq F S T ≤ ε := by
    intro r hr
    exact Nat.decreasingInduction
      (n := d)
      (motive := fun r _ => ∀ S T : Slice.SymmetricGroup.OrderedTuple r n,
        Slice.SymmetricGroup.permCondSq F S T ≤ ε)
      (fun r hr ih S T => by
        exact permCondSq_le_of_succ (by omega) ih S T)
      (by
        intro S T
        exact hpr S T)
      hr
  exact descend k hkd S T

/-- The complement `univ \ M` of a mask `M ⊆ Fin m`.  The definitions below enumerate `M` and
its complement, so that a tuple indexed by `Fin m` can be reordered as its entries on `M`
followed by its entries off `M`. -/

def maskComplement {m : ℕ} (M : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ \ M

theorem card_maskComplement {m : ℕ} (M : Finset (Fin m)) :
    (maskComplement M).card = m - M.card := by
  dsimp [maskComplement]
  rw [Finset.card_sdiff]
  simp

/-- An enumeration `Fin |M| ≃ M` of the mask `M`. -/
def maskSelectedEquiv {m : ℕ} (M : Finset (Fin m)) : Fin M.card ≃ M :=
  (Finset.equivFinOfCardEq (s := M) (n := M.card) rfl).symm

/-- An enumeration `Fin (m - |M|) ≃ univ \ M` of the complement of `M`. -/
def maskRetainedEquiv {m : ℕ} (M : Finset (Fin m)) :
    Fin (m - M.card) ≃ maskComplement M :=
  (Finset.equivFinOfCardEq (s := maskComplement M) (n := m - M.card)
    (card_maskComplement M)).symm

/-- The `i`-th position of `M` under `maskSelectedEquiv`, as an element of `Fin m`. -/
def maskSelected {m : ℕ} (M : Finset (Fin m)) : Fin M.card → Fin m :=
  fun i => (maskSelectedEquiv M i).1

/-- The `i`-th position outside `M` under `maskRetainedEquiv`, as an element of `Fin m`. -/
def maskRetained {m : ℕ} (M : Finset (Fin m)) :
    Fin (m - M.card) → Fin m :=
  fun i => (maskRetainedEquiv M i).1

theorem maskSelected_injective {m : ℕ} (M : Finset (Fin m)) :
    Function.Injective (maskSelected M) := by
  intro i j hij
  apply (maskSelectedEquiv M).injective
  apply Subtype.ext
  exact hij

theorem maskRetained_injective {m : ℕ} (M : Finset (Fin m)) :
    Function.Injective (maskRetained M) := by
  intro i j hij
  apply (maskRetainedEquiv M).injective
  apply Subtype.ext
  exact hij

theorem maskSelected_mem {m : ℕ} (M : Finset (Fin m)) (i : Fin M.card) :
    maskSelected M i ∈ M :=
  (maskSelectedEquiv M i).2

theorem maskRetained_not_mem {m : ℕ} (M : Finset (Fin m))
    (i : Fin (m - M.card)) : maskRetained M i ∉ M := by
  have hi := (maskRetainedEquiv M i).2
  exact (Finset.mem_sdiff.mp hi).2

theorem maskSelected_ne_maskRetained {m : ℕ} (M : Finset (Fin m))
    (i : Fin M.card) (j : Fin (m - M.card)) :
    maskSelected M i ≠ maskRetained M j := by
  intro h
  exact maskRetained_not_mem M j (h ▸ maskSelected_mem M i)

/-- The bijection `Fin (|M| + (m - |M|)) ≃ Fin m` listing the positions in `M` first and the
positions outside `M` after them. -/
def maskBlockEquiv {m : ℕ} (M : Finset (Fin m)) :
    Fin (M.card + (m - M.card)) ≃ Fin m := by
  let f : Fin (M.card + (m - M.card)) → Fin m :=
    fun x => Fin.addCases (maskSelected M) (maskRetained M) x
  have hf : Function.Injective f := by
    intro x
    refine Fin.addCases ?_ ?_ x
    · intro i y
      refine Fin.addCases ?_ ?_ y
      · intro j hxy
        have hxy' := hxy
        simp only [f, Fin.addCases_left] at hxy'
        exact congrArg (Fin.castAdd (m - M.card))
          ((maskSelected_injective M) hxy')
      · intro j hxy
        have hxy' := hxy
        simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy'
        exact False.elim (maskRetained_not_mem M j (hxy' ▸ maskSelected_mem M i))
    · intro i y
      refine Fin.addCases ?_ ?_ y
      · intro j hxy
        have hxy' := hxy
        simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy'
        exact False.elim (maskRetained_not_mem M i (hxy' ▸ maskSelected_mem M j))
      · intro j hxy
        have hxy' := hxy
        simp only [f, Fin.addCases_right] at hxy'
        exact congrArg (Fin.natAdd M.card)
          ((maskRetained_injective M) hxy')
  have hf_surj : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ M
    · let i : Fin M.card := (maskSelectedEquiv M).symm ⟨x, hx⟩
      refine ⟨Fin.castAdd (m - M.card) i, ?_⟩
      simp [f, maskSelected, i]
    · have hxN : x ∈ maskComplement M := by
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      let i : Fin (m - M.card) := (maskRetainedEquiv M).symm ⟨x, hxN⟩
      refine ⟨Fin.natAdd M.card i, ?_⟩
      simp [f, maskRetained, i]
  exact Equiv.ofBijective f ⟨hf, hf_surj⟩

theorem maskBlockEquiv_castAdd {m : ℕ} (M : Finset (Fin m))
    (i : Fin M.card) :
    maskBlockEquiv M (Fin.castAdd (m - M.card) i) = maskSelected M i := by
  change Fin.addCases (maskSelected M) (maskRetained M)
      (Fin.castAdd (m - M.card) i) = maskSelected M i
  exact Fin.addCases_left i

theorem maskBlockEquiv_natAdd {m : ℕ} (M : Finset (Fin m))
    (i : Fin (m - M.card)) :
    maskBlockEquiv M (Fin.natAdd M.card i) = maskRetained M i := by
  change Fin.addCases (maskSelected M) (maskRetained M)
      (Fin.natAdd M.card i) = maskRetained M i
  exact Fin.addCases_right i

/-- The switch product over a mask `M` equals the switch product over all of `Fin |M|` after
enumerating `M` by `maskSelected M`.  The proof is pointwise and uses only disjointness of the
transpositions, not the order of the enumeration. -/
theorem switchProduct_mask_reindex {m n : ℕ}
    (r b : Fin m → Fin n) (hri : Function.Injective r)
    (hbi : Function.Injective b) (hcross : ∀ i j, r i ≠ b j)
    (M : Finset (Fin m)) :
    switchProduct r b M =
      switchProduct (fun i => r (maskSelected M i))
        (fun i => b (maskSelected M i)) Finset.univ := by
  let rM : Fin M.card → Fin n := fun i => r (maskSelected M i)
  let bM : Fin M.card → Fin n := fun i => b (maskSelected M i)
  have hrM : Function.Injective rM := hri.comp (maskSelected_injective M)
  have hbM : Function.Injective bM := hbi.comp (maskSelected_injective M)
  have hcrossM : ∀ i j, rM i ≠ bM j := by
    intro i j h
    exact hcross (maskSelected M i) (maskSelected M j) h
  apply Equiv.ext
  intro x
  by_cases hr : ∃ i, i ∈ M ∧ x = r i
  · obtain ⟨i, hi, hxi⟩ := hr
    let j : Fin M.card := (maskSelectedEquiv M).symm ⟨i, hi⟩
    have hj : maskSelected M j = i := by
      exact congrArg Subtype.val ((maskSelectedEquiv M).apply_symm_apply ⟨i, hi⟩)
    subst x
    rw [switchProduct_apply_of_mem r b hri hbi hcross hi]
    have hri' : r i = (fun q => r (maskSelected M q)) j := by simp [hj]
    rw [hri']
    rw [switchProduct_apply_of_mem (fun q => r (maskSelected M q))
      (fun q => b (maskSelected M q)) hrM hbM hcrossM (M := Finset.univ)
      (Finset.mem_univ j)]
    simp [hj]
  · by_cases hb : ∃ i, i ∈ M ∧ x = b i
    · obtain ⟨i, hi, hxi⟩ := hb
      let j : Fin M.card := (maskSelectedEquiv M).symm ⟨i, hi⟩
      have hj : maskSelected M j = i := by
        exact congrArg Subtype.val ((maskSelectedEquiv M).apply_symm_apply ⟨i, hi⟩)
      subst x
      rw [switchProduct_apply_of_mem_buffer r b hri hbi hcross hi]
      have hbi' : b i = (fun q => b (maskSelected M q)) j := by simp [hj]
      rw [hbi']
      rw [switchProduct_apply_of_mem_buffer (fun q => r (maskSelected M q))
        (fun q => b (maskSelected M q)) hrM hbM hcrossM (M := Finset.univ)
        (Finset.mem_univ j)]
      simp [hj]
    · have hxfull : ∀ i ∈ M, x ≠ r i ∧ x ≠ b i := by
        intro i hi
        constructor
        · intro h
          exact hr ⟨i, hi, h⟩
        · intro h
          exact hb ⟨i, hi, h⟩
      have hxM : ∀ i : Fin M.card, x ≠ rM i ∧ x ≠ bM i := by
        intro i
        have hi := (maskSelectedEquiv M i).2
        exact ⟨fun h => (hxfull (maskSelected M i) hi).1 h,
          fun h => (hxfull (maskSelected M i) hi).2 h⟩
      rw [switchProduct_apply_of_not_in_support r b hxfull,
        switchProduct_apply_of_not_in_support rM bM (M := Finset.univ)
          (fun i _ => hxM i)]

/-- Reindexing an ordered tuple along an equivalence `Fin l ≃ Fin m`. -/
def orderedTuplePrecompEquiv {l m n : ℕ} (e : Fin l ≃ Fin m) :
    Slice.SymmetricGroup.OrderedTuple m n ≃ Slice.SymmetricGroup.OrderedTuple l n where
  toFun P := ⟨P.1 ∘ e, P.2.comp e.injective⟩
  invFun P := ⟨P.1 ∘ e.symm, P.2.comp e.symm.injective⟩
  left_inv P := by
    apply Subtype.ext
    funext i
    simp
  right_inv P := by
    apply Subtype.ext
    funext i
    simp

/-- An ordered `m`-tuple reordered by `maskBlockEquiv M`: its entries on `M` first, then the
others. -/
def maskBlockReindex {m n : ℕ} (M : Finset (Fin m))
    (P : Slice.SymmetricGroup.OrderedTuple m n) :
    Slice.SymmetricGroup.OrderedTuple (M.card + (m - M.card)) n :=
  orderedTuplePrecompEquiv (maskBlockEquiv M) P

/-- The entries of an ordered `m`-tuple at the positions in `M`, in the order of
`maskSelected M`. -/
def maskSelectedTuple {m n : ℕ} (M : Finset (Fin m))
    (P : Slice.SymmetricGroup.OrderedTuple m n) : Slice.SymmetricGroup.OrderedTuple M.card n :=
  ⟨fun i => (maskBlockReindex M P).1 (Fin.castAdd (m - M.card) i),
    (maskBlockReindex M P).2.comp (Fin.castAdd_injective M.card (m - M.card))⟩

/-- The entries of an ordered `m`-tuple at the positions outside `M`, in the order of
`maskRetained M`. -/
def maskRetainedTuple {m n : ℕ} (M : Finset (Fin m))
    (P : Slice.SymmetricGroup.OrderedTuple m n) :
    Slice.SymmetricGroup.OrderedTuple (m - M.card) n :=
  ⟨fun i => (maskBlockReindex M P).1 (Fin.natAdd M.card i),
    (maskBlockReindex M P).2.comp (Fin.natAdd_injective (m - M.card) M.card)⟩

theorem maskSelectedTuple_value {m n : ℕ} (M : Finset (Fin m))
    (P : Slice.SymmetricGroup.OrderedTuple m n) (i : Fin M.card) :
    (maskSelectedTuple M P).1 i = P.1 (maskSelected M i) := by
  change P.1 (maskBlockEquiv M (Fin.castAdd (m - M.card) i)) = _
  rw [maskBlockEquiv_castAdd]

theorem maskRetainedTuple_value {m n : ℕ} (M : Finset (Fin m))
    (P : Slice.SymmetricGroup.OrderedTuple m n) (i : Fin (m - M.card)) :
    (maskRetainedTuple M P).1 i = P.1 (maskRetained M i) := by
  change P.1 (maskBlockEquiv M (Fin.natAdd M.card i)) = _
  rw [maskBlockEquiv_natAdd]

/-- The permutations `π` with `π (s j) = v j` for all `j` and `π (r i) = w i` for all `i`: a
constraint fibre split into retained coordinates `s` and switched coordinates `r`. -/

abbrev splitPrefixFiber {k t n : ℕ} (s : Fin k → Fin n) (r : Fin t → Fin n)
    (v : Fin k → Fin n) (w : Fin t → Fin n) :=
  {π : Equiv.Perm (Fin n) //
    (∀ j, π (s j) = v j) ∧ (∀ i, π (r i) = w i)}

/-- The constraint fibre `π(S) = T` equals the split fibre with the coordinates of `S` and `T`
off the mask `M` retained and those on `M` switched. -/
def permConstraintMaskSplitEquiv {m n : ℕ} (M : Finset (Fin m))
    (S T : Slice.SymmetricGroup.OrderedTuple m n) :
    permConstraintFiber S T ≃
      splitPrefixFiber (maskRetainedTuple M S).1 (maskSelectedTuple M S).1
        (maskRetainedTuple M T).1 (maskSelectedTuple M T).1 := by
  let e := maskBlockEquiv M
  let s := maskRetainedTuple M S
  let r := maskSelectedTuple M S
  let v := maskRetainedTuple M T
  let w := maskSelectedTuple M T
  have hiff (π : Equiv.Perm (Fin n)) :
      (∀ a, π (S.1 a) = T.1 a) ↔
        ((∀ j, π (s.1 j) = v.1 j) ∧ (∀ i, π (r.1 i) = w.1 i)) := by
    constructor
    · intro h
      constructor
      · intro j
        have hj := h (e (Fin.natAdd M.card j))
        simpa [e, s, v, maskRetainedTuple_value, maskBlockEquiv_natAdd] using hj
      · intro i
        have hi := h (e (Fin.castAdd (m - M.card) i))
        simpa [e, r, w, maskSelectedTuple_value, maskBlockEquiv_castAdd] using hi
    · rintro ⟨hs, hr⟩ a
      obtain ⟨x, rfl⟩ := e.surjective a
      refine Fin.addCases ?_ ?_ x
      · intro i
        have hi := hr i
        simpa [e, r, w, maskSelectedTuple_value, maskBlockEquiv_castAdd] using hi
      · intro i
        have hi := hs i
        simpa [e, s, v, maskRetainedTuple_value, maskBlockEquiv_natAdd] using hi
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun π => hiff π)

/-- Ordered `t`-tuples of buffer coordinates in `Fin n` avoiding the set `I`. -/
abbrev splitBufferFiber {t n : ℕ} (I : Finset (Fin n)) :=
  {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ i, B.1 i ∉ I}

/-- Ordered `l`-tuples of buffer coordinates in `Fin n` avoiding the set `I`. -/

abbrev fullBufferFiber {l n : ℕ} (I : Finset (Fin n)) :=
  {C : Slice.SymmetricGroup.OrderedTuple l n // ∀ a, C.1 a ∉ I}

/-- Reordering a buffer tuple avoiding `I` by `maskBlockEquiv M`. -/
def fullBufferMaskReindexEquiv {m n : ℕ} (M : Finset (Fin m))
    (I : Finset (Fin n)) :
    fullBufferFiber (l := m) I ≃
      fullBufferFiber (l := M.card + (m - M.card)) I := by
  let e : Slice.SymmetricGroup.OrderedTuple m n ≃
      Slice.SymmetricGroup.OrderedTuple (M.card + (m - M.card)) n :=
    orderedTuplePrecompEquiv (n := n) (maskBlockEquiv M)
  have hiff (C : Slice.SymmetricGroup.OrderedTuple m n) :
      (∀ a, C.1 a ∉ I) ↔
        (∀ a, (e C).1 a ∉ I) := by
    constructor
    · intro h a
      exact h (maskBlockEquiv M a)
    · intro h a
      obtain ⟨b, rfl⟩ := (maskBlockEquiv M).surjective a
      exact h b
  exact Equiv.subtypeEquiv e (fun C => hiff C)

/-- The entries of a buffer tuple at the positions in `M`: the buffers used by the switches over
`M`. -/
def maskSelectedBuffer {m n : ℕ} (M : Finset (Fin m)) (I : Finset (Fin n))
    (C : fullBufferFiber (l := m) I) :
    {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I} :=
    ⟨⟨fun i => C.1.1 (maskSelected M i),
      C.1.2.comp (maskSelected_injective M)⟩,
    fun i => C.2 (maskSelected M i)⟩

theorem switchProduct_mask_reindex_tuples {m n : ℕ} (M : Finset (Fin m))
    (I : Finset (Fin n)) (S : Slice.SymmetricGroup.OrderedTuple m n)
    (C : fullBufferFiber (l := m) I)
    (hSI : ∀ i, S.1 i ∈ I) :
    switchProduct S.1 C.1.1 M =
      switchProduct (maskSelectedTuple M S).1
        (maskSelectedBuffer M I C).1.1 Finset.univ := by
  have hcross : ∀ i j, S.1 i ≠ C.1.1 j := by
    intro i j hij
    exact C.2 j (hij ▸ hSI i)
  rw [switchProduct_mask_reindex S.1 C.1.1 S.2 C.1.2 hcross M]
  congr 1
  · funext i
    exact (maskSelectedTuple_value M S i).symm

/-- Ordered `k`-tuples avoiding both `I` and the image of the buffer prefix `B`: the possible
tails of a buffer tuple with prefix `B`. -/
abbrev tailBufferFiber {k t n : ℕ} (I : Finset (Fin n))
    (B : Slice.SymmetricGroup.OrderedTuple t n) :=
  {U : Slice.SymmetricGroup.OrderedTuple k n //
    ∀ a, U.1 a ∉ I ∪ Finset.univ.image B.1}

/-- A buffer tuple of length `t + k` avoiding `I` is the same as its first `t` entries `B`
(avoiding `I`) together with its last `k` entries, which avoid both `I` and the image of `B`. -/
def splitFullBufferEquiv {k t n : ℕ} (I : Finset (Fin n)) :
    fullBufferFiber (l := t + k) I ≃
      (Σ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
        tailBufferFiber (k := k) I B.1) := by
  let toFun :
      fullBufferFiber (l := t + k) I →
        (Σ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
          tailBufferFiber (k := k) I B.1) :=
    fun C =>
      let B : Slice.SymmetricGroup.OrderedTuple t n :=
        ⟨fun i => C.1.1 (Fin.castAdd k i),
          C.1.2.comp (Fin.castAdd_injective t k)⟩
      let U : Slice.SymmetricGroup.OrderedTuple k n :=
        ⟨fun j => C.1.1 (Fin.natAdd t j),
          C.1.2.comp (Fin.natAdd_injective k t)⟩
      ⟨⟨B, by intro i; exact C.2 (Fin.castAdd k i)⟩,
        ⟨U, by
          intro j hj
          apply (Finset.mem_union.mp hj).elim
          · exact C.2 (Fin.natAdd t j)
          · intro hjB
            obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hjB
            have hEq' : B.1 i = C.1.1 (Fin.natAdd t j) := by
              simpa [B, U] using hEq
            have hidx : Fin.natAdd t j ≠ Fin.castAdd k i := by
              intro hidx
              have hval := congrArg Fin.val hidx
              simp [Fin.natAdd, Fin.castAdd] at hval
              omega
            apply hidx
            apply C.1.2
            calc
              C.1.1 (Fin.natAdd t j) = B.1 i := hEq'.symm
              _ = C.1.1 (Fin.castAdd k i) := by
                simp [B]⟩⟩
  let invFun :
      (Σ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
        tailBufferFiber (k := k) I B.1) →
        fullBufferFiber (l := t + k) I :=
    fun x =>
      let hBU : ∀ i j, x.1.1.1 i ≠ x.2.1.1 j := by
        intro i j hij
        have hmem : x.2.1.1 j ∈ Finset.univ.image x.1.1.1 :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij⟩
        exact x.2.2 j (Finset.mem_union.mpr (Or.inr hmem))
      ⟨Slice.SymmetricGroup.orderedTupleAppend x.1.1 x.2.1 hBU, by
        intro a
        refine Fin.addCases ?_ ?_ a
        · intro i
          simpa [Slice.SymmetricGroup.orderedTupleAppend] using x.1.2 i
        · intro j hI
          apply x.2.2 j
          exact Finset.mem_union.mpr (Or.inl (by
            simpa [Slice.SymmetricGroup.orderedTupleAppend] using hI))⟩
  let e :
      fullBufferFiber (l := t + k) I ≃
        (Σ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
          tailBufferFiber (k := k) I B.1) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro C
        dsimp [toFun, invFun]
        apply Subtype.ext
        apply Subtype.ext
        funext a
        refine Fin.addCases ?_ ?_ a
        · intro i
          simp [Slice.SymmetricGroup.orderedTupleAppend]
        · intro j
          simp [Slice.SymmetricGroup.orderedTupleAppend]
      right_inv := by
        rintro ⟨B, U⟩
        generalize hx : toFun (invFun ⟨B, U⟩) = x
        have hB : x.1 = B := by
          rw [← hx]
          apply Subtype.ext
          apply Subtype.ext
          dsimp [toFun, invFun, Slice.SymmetricGroup.orderedTupleAppend]
          funext i
          exact Fin.append_left _ _ _
        apply Sigma.ext hB
        have hRoundB :
            (toFun (invFun ⟨B, U⟩)).fst = B :=
          (Sigma.ext_iff.mp hx).1.trans hB
        have hPred :
            (fun W : Slice.SymmetricGroup.OrderedTuple k n =>
              ∀ a, W.1 a ∉ I ∪
                Finset.univ.image (toFun (invFun ⟨B, U⟩)).fst.1.1) =
              (fun W : Slice.SymmetricGroup.OrderedTuple k n =>
                ∀ a, W.1 a ∉ I ∪ Finset.univ.image B.1.1) := by
          exact congrArg
            (fun B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I} =>
              (fun W : Slice.SymmetricGroup.OrderedTuple k n =>
                ∀ a, W.1 a ∉ I ∪ Finset.univ.image B.1.1)) hRoundB
        have hRoundTail :
            (toFun (invFun ⟨B, U⟩)).snd ≍ U := by
          apply (Subtype.heq_iff_coe_heq rfl (heq_of_eq hPred)).2
          apply heq_of_eq
          apply Subtype.ext
          dsimp [toFun, invFun, Slice.SymmetricGroup.orderedTupleAppend]
          funext j
          exact Fin.append_right _ _ _
        exact (Sigma.ext_iff.mp hx).2.symm.trans hRoundTail }
  exact e

theorem card_tailBufferFiber {k t n : ℕ} (I : Finset (Fin n))
    (B : Slice.SymmetricGroup.OrderedTuple t n) (hB : ∀ i, B.1 i ∉ I) :
    Fintype.card {U : Slice.SymmetricGroup.OrderedTuple k n //
      ∀ a, U.1 a ∉ I ∪ Finset.univ.image B.1} =
      (n - (I.card + t)).descFactorial k := by
  classical
  let J : Finset (Fin n) := I ∪ Finset.univ.image B.1
  have hdisj : Disjoint I (Finset.univ.image B.1) := by
    rw [Finset.disjoint_left]
    intro x hxI hxB
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxB
    exact hB i (hix ▸ hxI)
  have hBcard : (Finset.univ.image B.1).card = t := by
    simpa using
      (Finset.card_image_of_injective (Finset.univ : Finset (Fin t)) B.2)
  have hJcard : J.card = I.card + t := by
    dsimp [J]
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
  change Fintype.card {U : Slice.SymmetricGroup.OrderedTuple k n // ∀ a, U.1 a ∉ J} =
    (n - (I.card + t)).descFactorial k
  rw [card_outside_orderedTuple J, hJcard]

set_option linter.style.haveILetI false in
/-- A sum over buffer tuples of length `t + k` of a function of the first `t` entries equals
`(n - (|I| + t))_k` times the sum over buffer tuples of length `t`: each prefix has the same number
of tails. -/
theorem sum_fullBuffer_prefix {k t n : ℕ} {M : Type} [AddCommMonoid M]
    (I : Finset (Fin n))
    (h : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ i, B.1 i ∉ I} → M) :
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple (t + k) n // ∀ a, C.1 a ∉ I},
      h ((splitFullBufferEquiv I C).1)) =
      (n - (I.card + t)).descFactorial k •
        ∑ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ i, B.1 i ∉ I}, h B := by
  classical
  letI : Fintype (fullBufferFiber (l := t + k) I) :=
    inferInstanceAs (Fintype {C : Slice.SymmetricGroup.OrderedTuple (t + k) n //
      ∀ a, C.1 a ∉ I})
  letI : (B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I}) →
      Fintype (tailBufferFiber (k := k) I B.1) :=
    fun B => inferInstanceAs (Fintype {U : Slice.SymmetricGroup.OrderedTuple k n //
      ∀ a, U.1 a ∉ I ∪ Finset.univ.image B.1.1})
  let e := splitFullBufferEquiv (k := k) (t := t) I
  calc
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple (t + k) n // ∀ a, C.1 a ∉ I},
        h ((splitFullBufferEquiv I C).1)) =
        ∑ x : (Σ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
          tailBufferFiber (k := k) I B.1), h x.1 := by
      apply Fintype.sum_equiv e
      intro C
      rfl
    _ = ∑ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
          ∑ U : tailBufferFiber (k := k) I B.1, h B := by
      rw [Fintype.sum_sigma]
    _ = ∑ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
          Fintype.card (tailBufferFiber (k := k) I B.1) • h B := by
      apply Finset.sum_congr rfl
      intro B hB'
      simp
    _ = ∑ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ a, B.1 a ∉ I},
          (n - (I.card + t)).descFactorial k • h B := by
      apply Finset.sum_congr rfl
      intro B hB'
      change Fintype.card {U : Slice.SymmetricGroup.OrderedTuple k n //
        ∀ a, U.1 a ∉ I ∪ Finset.univ.image B.1.1} • h B =
        (n - (I.card + t)).descFactorial k • h B
      rw [card_tailBufferFiber I B.1 B.2]
    _ = (n - (I.card + t)).descFactorial k •
          ∑ B : {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ i, B.1 i ∉ I}, h B := by
      rw [Finset.smul_sum]

theorem fullBufferMaskReindex_selected {m n : ℕ} (M : Finset (Fin m))
    (I : Finset (Fin n)) (C : fullBufferFiber (l := m) I) :
    (splitFullBufferEquiv I (fullBufferMaskReindexEquiv M I C)).1 =
      maskSelectedBuffer M I C := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  dsimp [fullBufferMaskReindexEquiv, orderedTuplePrecompEquiv]
  change (fullBufferMaskReindexEquiv M I C).1.1
      (Fin.castAdd (m - M.card) i) = C.1.1 (maskSelected M i)
  change C.1.1 (maskBlockEquiv M (Fin.castAdd (m - M.card) i)) = _
  rw [maskBlockEquiv_castAdd]

/-- The multiplicity statement `sum_fullBuffer_prefix` for the buffer entries on an arbitrary
mask `M`, not only on an initial block of coordinates. -/
theorem sum_fullBuffer_mask {m n : ℕ} {X : Type} [AddCommMonoid X]
    (M : Finset (Fin m)) (I : Finset (Fin n))
    (h : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I} → X) :
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n // ∀ a, C.1 a ∉ I},
      h (maskSelectedBuffer M I C)) =
        (n - (I.card + M.card)).descFactorial (m - M.card) •
        ∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I}, h B := by
  classical
  let : Fintype (fullBufferFiber (l := m) I) :=
    inferInstanceAs (Fintype {C : Slice.SymmetricGroup.OrderedTuple m n // ∀ a, C.1 a ∉ I})
  let : Fintype (fullBufferFiber (l := M.card + (m - M.card)) I) :=
    inferInstanceAs (Fintype {C : Slice.SymmetricGroup.OrderedTuple (M.card + (m - M.card)) n //
      ∀ a, C.1 a ∉ I})
  let e := fullBufferMaskReindexEquiv M I
  calc
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n // ∀ a, C.1 a ∉ I},
        h (maskSelectedBuffer M I C)) =
        ∑ C : {C : Slice.SymmetricGroup.OrderedTuple (M.card + (m - M.card)) n //
          ∀ a, C.1 a ∉ I}, h ((splitFullBufferEquiv I C).1) := by
      apply Fintype.sum_equiv e
      intro C
      rw [fullBufferMaskReindex_selected]
    _ = (n - (I.card + M.card)).descFactorial (m - M.card) •
          ∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I}, h B := by
      exact sum_fullBuffer_prefix (k := m - M.card) (t := M.card) I h

/-- The permutations `σ` with `σ (s j) = v j` for all `j` and `σ⁻¹ (w i) ∉ I` for all `i`: the
image of the switch map in `splitPushforwardEquiv`. -/
abbrev splitOutputFiber {k t n : ℕ} (s : Fin k → Fin n) (v : Fin k → Fin n)
    (w : Fin t → Fin n) (I : Finset (Fin n)) :=
  {σ : Equiv.Perm (Fin n) //
    (∀ j, σ (s j) = v j) ∧ (∀ i, σ.symm (w i) ∉ I)}

theorem sum_splitOutputFiber_le_permConstraintFiber {k t n : ℕ}
    (S T : Slice.SymmetricGroup.OrderedTuple k n) (w : Fin t → Fin n) (I : Finset (Fin n))
    (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ σ : {σ : Equiv.Perm (Fin n) //
      (∀ j, σ (S.1 j) = T.1 j) ∧ (∀ i, σ.symm (w i) ∉ I)}, F σ.1 ^ 2) ≤
      ∑ ρ : permConstraintFiber S T, F ρ.1 ^ 2 := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π => ∀ j, π (S.1 j) = T.1 j)
  let V : Finset (Equiv.Perm (Fin n)) :=
    U.filter (fun π => ∀ i, π.symm (w i) ∉ I)
  have hsumU :
      (∑ ρ : permConstraintFiber S T, F ρ.1 ^ 2) =
        ∑ π ∈ U, F π ^ 2 := by
    symm
    apply Finset.sum_subtype U
    intro π
    simp [U]
  have hsumV :
      (∑ σ : {σ : Equiv.Perm (Fin n) //
        (∀ j, σ (S.1 j) = T.1 j) ∧ (∀ i, σ.symm (w i) ∉ I)}, F σ.1 ^ 2) =
        ∑ π ∈ V, F π ^ 2 := by
    symm
    apply Finset.sum_subtype V
    intro π
    simp [V, U]
  have hsubset : V ⊆ U := by
    intro π hπ
    exact (Finset.mem_filter.mp hπ).1
  have hle : (∑ π ∈ V, F π ^ 2) ≤ ∑ π ∈ U, F π ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
      intro π hπ hnot
      positivity)
  calc
    (∑ σ : {σ : Equiv.Perm (Fin n) //
        (∀ j, σ (S.1 j) = T.1 j) ∧ (∀ i, σ.symm (w i) ∉ I)}, F σ.1 ^ 2) =
        ∑ π ∈ V, F π ^ 2 := hsumV
    _ ≤ ∑ π ∈ U, F π ^ 2 := hle
    _ = ∑ ρ : permConstraintFiber S T, F ρ.1 ^ 2 := hsumU.symm

/-- The switch map `(π, B) ↦ π * (switch of r with B)` is a bijection from pairs of a
permutation in the split fibre and a buffer tuple `B` avoiding `I` onto the output fibre
`splitOutputFiber s v w I`. -/
def splitPushforwardEquiv {k t n : ℕ}
    (s : Fin k → Fin n) (r : Fin t → Fin n)
    (v : Fin k → Fin n) (w : Fin t → Fin n) (I : Finset (Fin n))
    (hr : Function.Injective r)
    (hdisj : ∀ i j, r i ≠ s j)
    (hIs : ∀ j, s j ∈ I) (hIr : ∀ i, r i ∈ I)
    (hw : Function.Injective w) :
    splitPrefixFiber s r v w × splitBufferFiber (t := t) I ≃
      splitOutputFiber s v w I := by
  let forward :
      splitPrefixFiber s r v w × splitBufferFiber (t := t) I →
        splitOutputFiber s v w I :=
    fun x =>
      let π := x.1.1
      let B := x.2.1
      have hcross : ∀ i j, r i ≠ B.1 j := by
        intro i j hij
        exact x.2.2 j (hij ▸ hIr i)
      have hfix : ∀ j, switchProduct r B.1 univ (s j) = s j := by
        intro j
        apply switchProduct_apply_of_not_in_support
        intro i hi
        constructor
        · intro h
          exact hdisj i j h.symm
        · intro h
          exact x.2.2 i (h ▸ hIs j)
      ⟨π * switchProduct r B.1 univ,
        ⟨fun j => by
          rw [Equiv.Perm.mul_apply, hfix j]
          exact x.1.2.1 j,
          fun i => by
            have htransport := switchProduct_transport r B.1 w hr x.2.1.2 hcross
              (M := univ) π x.1.2.2
            rw [htransport.2 i (mem_univ i)]
            exact x.2.2 i⟩⟩
  have forward_injective : Function.Injective forward := by
    intro x y hxy
    rcases x with ⟨⟨π, hπ⟩, B⟩
    rcases y with ⟨⟨π', hπ'⟩, B'⟩
    have hcross : ∀ i j, r i ≠ B.1.1 j := by
      intro i j hij
      exact B.2 j (hij ▸ hIr i)
    have hcross' : ∀ i j, r i ≠ B'.1.1 j := by
      intro i j hij
      exact B'.2 j (hij ▸ hIr i)
    have hdouble :
        (π * switchProduct r B.1.1 univ) * switchProduct r B.1.1 univ = π := by
      apply Equiv.ext
      intro x
      simp only [Equiv.Perm.mul_apply]
      rw [switchProduct_apply_apply r B.1.1 hr B.1.2 hcross x]
    have hdouble' :
        (π' * switchProduct r B'.1.1 univ) * switchProduct r B'.1.1 univ = π' := by
      apply Equiv.ext
      intro x
      simp only [Equiv.Perm.mul_apply]
      rw [switchProduct_apply_apply r B'.1.1 hr B'.1.2 hcross' x]
    have hσ : π * switchProduct r B.1.1 univ = π' * switchProduct r B'.1.1 univ := by
      exact congrArg Subtype.val hxy
    have hB : B = B' := by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have htransport := switchProduct_transport r B.1.1 w hr B.1.2 hcross
        (M := univ) π hπ.2
      have htransport' := switchProduct_transport r B'.1.1 w hr B'.1.2 hcross'
        (M := univ) π' hπ'.2
      calc
        B.1.1 i = (π * switchProduct r B.1.1 univ).symm (w i) :=
          (htransport.2 i (mem_univ i)).symm
        _ = (π' * switchProduct r B'.1.1 univ).symm (w i) := by rw [hσ]
        _ = B'.1.1 i := htransport'.2 i (mem_univ i)
    have hπval : π = π' := by
      rw [← hdouble, hσ]
      rw [hB]
      exact hdouble'
    apply Prod.ext
    · exact Subtype.ext hπval
    · exact hB
  have forward_surjective : Function.Surjective forward := by
    intro σ
    let B : Slice.SymmetricGroup.OrderedTuple t n :=
      ⟨fun i => σ.1.symm (w i), σ.1.symm.injective.comp hw⟩
    have hBout : ∀ i, B.1 i ∉ I := by
      intro i
      exact σ.2.2 i
    have hcross : ∀ i j, r i ≠ B.1 j := by
      intro i j hij
      exact hBout j (hij ▸ hIr i)
    have hfix : ∀ j, switchProduct r B.1 univ (s j) = s j := by
      intro j
      apply switchProduct_apply_of_not_in_support
      intro i hi
      constructor
      · intro h
        exact hdisj i j h.symm
      · intro h
        exact hBout i (h ▸ hIs j)
    let π : Equiv.Perm (Fin n) := σ.1 * switchProduct r B.1 univ
    have hπ : (∀ j, π (s j) = v j) ∧ (∀ i, π (r i) = w i) := by
      constructor
      · intro j
        rw [Equiv.Perm.mul_apply, hfix j]
        exact σ.2.1 j
      · intro i
        rw [Equiv.Perm.mul_apply,
          switchProduct_apply_of_mem r B.1 hr B.2 hcross (mem_univ i)]
        dsimp [B]
        simp
    have hdouble : π * switchProduct r B.1 univ = σ.1 := by
      apply Equiv.ext
      intro x
      change ((σ.1 * switchProduct r B.1 univ) * switchProduct r B.1 univ) x = σ.1 x
      simp only [Equiv.Perm.mul_apply]
      rw [switchProduct_apply_apply r B.1 hr B.2 hcross x]
    refine ⟨⟨⟨π, hπ⟩, ⟨B, hBout⟩⟩, ?_⟩
    apply Subtype.ext
    exact hdouble
  exact Equiv.ofBijective forward ⟨forward_injective, forward_surjective⟩

theorem splitPushforwardEquiv_apply {k t n : ℕ}
    (s : Fin k → Fin n) (r : Fin t → Fin n)
    (v : Fin k → Fin n) (w : Fin t → Fin n) (I : Finset (Fin n))
    (hr : Function.Injective r)
    (hdisj : ∀ i j, r i ≠ s j)
    (hIs : ∀ j, s j ∈ I) (hIr : ∀ i, r i ∈ I)
    (hw : Function.Injective w)
    (x : splitPrefixFiber s r v w × splitBufferFiber (t := t) I) :
    (splitPushforwardEquiv s r v w I hr hdisj hIs hIr hw x).1 =
      x.1.1 * switchProduct r x.2.1.1 Finset.univ := by
  rfl

theorem card_splitOutputFiber {k t n : ℕ}
    (s : Fin k → Fin n) (r : Fin t → Fin n)
    (v : Fin k → Fin n) (w : Fin t → Fin n) (I : Finset (Fin n))
    (hr : Function.Injective r)
    (hdisj : ∀ i j, r i ≠ s j)
    (hIs : ∀ j, s j ∈ I) (hIr : ∀ i, r i ∈ I)
    (hw : Function.Injective w) :
    Nat.card (splitOutputFiber s v w I) =
      Nat.card (splitPrefixFiber s r v w) *
        (n - I.card).descFactorial t := by
  classical
  have hcard := Nat.card_congr
    (splitPushforwardEquiv s r v w I hr hdisj hIs hIr hw)
  rw [Nat.card_prod] at hcard
  have hbuffer :
      Nat.card (splitBufferFiber (t := t) I) =
        (n - I.card).descFactorial t := by
    change Nat.card {B : Slice.SymmetricGroup.OrderedTuple t n // ∀ i, B.1 i ∉ I} =
      (n - I.card).descFactorial t
    rw [Nat.card_eq_fintype_card]
    exact card_outside_orderedTuple I
  rw [hbuffer] at hcard
  exact hcard.symm

/-- Summing `F (π * switchProduct S C M)^2` over buffers `C` disjoint from `S` and over the
fibre `π(S) = T` is bounded by the multiplicity of buffer tails times `ε` times the size of the
fibre of the retained restriction (the coordinates of `S` and `T` off `M`), given that its
conditional second moment is at most `ε`. -/
theorem sum_switch_sq_le_of_permCondSq {m n : ℕ} {ε : ℝ}
    (M : Finset (Fin m)) (S T : Slice.SymmetricGroup.OrderedTuple m n)
    (F : Equiv.Perm (Fin n) → ℝ)
    (hcond : Slice.SymmetricGroup.permCondSq F (maskRetainedTuple M S)
      (maskRetainedTuple M T) ≤ ε) :
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n //
        ∀ a, C.1 a ∉ Finset.univ.image S.1},
      ∑ π : permConstraintFiber S T,
        F (π.1 * switchProduct S.1 C.1.1 M) ^ 2) ≤
      (n - (m + M.card)).descFactorial (m - M.card) *
        (ε * (Fintype.card
          (permConstraintFiber (maskRetainedTuple M S) (maskRetainedTuple M T)) : ℝ)) := by
  classical
  let I : Finset (Fin n) := Finset.univ.image S.1
  let s : Fin (m - M.card) → Fin n := (maskRetainedTuple M S).1
  let r : Fin M.card → Fin n := (maskSelectedTuple M S).1
  let v : Fin (m - M.card) → Fin n := (maskRetainedTuple M T).1
  let w : Fin M.card → Fin n := (maskSelectedTuple M T).1
  have hIcard : I.card = m := by
    dsimp [I]
    simpa using (Finset.card_image_of_injective
      (Finset.univ : Finset (Fin m)) S.2)
  have hSI : ∀ i, S.1 i ∈ I := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hIs : ∀ j, s j ∈ I := by
    intro j
    apply Finset.mem_image.mpr
    refine ⟨maskRetained M j, Finset.mem_univ _, ?_⟩
    simpa [s] using (maskRetainedTuple_value M S j).symm
  have hIr : ∀ i, r i ∈ I := by
    intro i
    apply Finset.mem_image.mpr
    refine ⟨maskSelected M i, Finset.mem_univ _, ?_⟩
    simpa [r] using (maskSelectedTuple_value M S i).symm
  have hdisj : ∀ i j, r i ≠ s j := by
    intro i j hij
    apply maskSelected_ne_maskRetained M i j
    apply S.2
    calc
      S.1 (maskSelected M i) = r i := by
        simpa [r] using (maskSelectedTuple_value M S i).symm
      _ = s j := hij
      _ = S.1 (maskRetained M j) := by
        simpa [s] using maskRetainedTuple_value M S j
  have hri : Function.Injective r := (maskSelectedTuple M S).2
  have hw : Function.Injective w := (maskSelectedTuple M T).2
  let hB : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I} → ℝ :=
    fun B => ∑ π : permConstraintFiber S T,
      F (π.1 * switchProduct r B.1.1 Finset.univ) ^ 2
  have hrewrite :
      (∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n //
          ∀ a, C.1 a ∉ Finset.univ.image S.1},
        ∑ π : permConstraintFiber S T,
          F (π.1 * switchProduct S.1 C.1.1 M) ^ 2) =
        ∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n //
          ∀ a, C.1 a ∉ Finset.univ.image S.1},
          hB (maskSelectedBuffer M I C) := by
    apply Finset.sum_congr rfl
    intro C hC
    apply Finset.sum_congr rfl
    intro π hπ
    dsimp [hB, s, r, I]
    rw [switchProduct_mask_reindex_tuples M I S C hSI]
  let : Fintype (splitPrefixFiber s r v w) :=
    inferInstanceAs (Fintype {π : Equiv.Perm (Fin n) //
      (∀ j, π (s j) = v j) ∧ (∀ i, π (r i) = w i)})
  let : Fintype (splitBufferFiber (t := M.card) I) :=
    inferInstanceAs (Fintype {B : Slice.SymmetricGroup.OrderedTuple M.card n //
      ∀ i, B.1 i ∉ I})
  let : Fintype (splitOutputFiber s v w I) :=
    inferInstanceAs (Fintype {σ : Equiv.Perm (Fin n) //
      (∀ j, σ (s j) = v j) ∧ (∀ i, σ.symm (w i) ∉ I)})
  have hBsplit :
      (∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I}, hB B) =
        ∑ σ : splitOutputFiber s v w I, F σ.1 ^ 2 := by
    calc
      (∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I}, hB B) =
          ∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I},
            ∑ ρ : splitPrefixFiber s r v w,
              F (ρ.1 * switchProduct r B.1.1 Finset.univ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro B hB'
        dsimp [hB]
        apply Fintype.sum_equiv (permConstraintMaskSplitEquiv M S T)
        intro π
        rfl
      _ = ∑ x : splitBufferFiber (t := M.card) I × splitPrefixFiber s r v w,
            F (x.2.1 * switchProduct r x.1.1.1 Finset.univ) ^ 2 := by
        symm
        exact Fintype.sum_prod_type
          (fun x : splitBufferFiber (t := M.card) I × splitPrefixFiber s r v w =>
            F (x.2.1 * switchProduct r x.1.1.1 Finset.univ) ^ 2)
      _ = ∑ x : splitPrefixFiber s r v w × splitBufferFiber (t := M.card) I,
            F (x.1.1 * switchProduct r x.2.1.1 Finset.univ) ^ 2 := by
        apply Fintype.sum_equiv (Equiv.prodComm _ _)
        intro x
        rfl
      _ = ∑ σ : splitOutputFiber s v w I, F σ.1 ^ 2 := by
        apply Fintype.sum_equiv
          (splitPushforwardEquiv s r v w I hri hdisj hIs hIr hw)
        intro x
        rw [splitPushforwardEquiv_apply]
  have houtle :
      (∑ σ : splitOutputFiber s v w I, F σ.1 ^ 2) ≤
        ∑ ρ : permConstraintFiber (maskRetainedTuple M S)
          (maskRetainedTuple M T), F ρ.1 ^ 2 := by
    exact sum_splitOutputFiber_le_permConstraintFiber
      (maskRetainedTuple M S) (maskRetainedTuple M T) w I F
  have hcond' := hcond
  rw [permCondSq_eq_permConstraintFiber_avg] at hcond'
  have hcardpos :
      0 < (Fintype.card
        (permConstraintFiber (maskRetainedTuple M S) (maskRetainedTuple M T)) : ℝ) := by
    rw [card_permConstraintFiber]
    positivity
  have hsumcond :
      (∑ ρ : permConstraintFiber (maskRetainedTuple M S)
          (maskRetainedTuple M T), F ρ.1 ^ 2) ≤
        ε * (Fintype.card
          (permConstraintFiber (maskRetainedTuple M S) (maskRetainedTuple M T)) : ℝ) :=
    (div_le_iff₀ hcardpos).mp hcond'
  have hBbound :
      (∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I}, hB B) ≤
        ε * (Fintype.card
          (permConstraintFiber (maskRetainedTuple M S) (maskRetainedTuple M T)) : ℝ) := by
    rw [hBsplit]
    exact houtle.trans hsumcond
  calc
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n //
        ∀ a, C.1 a ∉ Finset.univ.image S.1},
      ∑ π : permConstraintFiber S T,
        F (π.1 * switchProduct S.1 C.1.1 M) ^ 2) =
        ∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n //
          ∀ a, C.1 a ∉ Finset.univ.image S.1},
          hB (maskSelectedBuffer M I C) := hrewrite
    _ = (n - (I.card + M.card)).descFactorial (m - M.card) •
          ∑ B : {B : Slice.SymmetricGroup.OrderedTuple M.card n // ∀ i, B.1 i ∉ I}, hB B := by
      exact sum_fullBuffer_mask M I hB
    _ ≤ (n - (I.card + M.card)).descFactorial (m - M.card) *
          (ε * (Fintype.card
            (permConstraintFiber (maskRetainedTuple M S) (maskRetainedTuple M T)) : ℝ)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hBbound (by positivity)
    _ = (n - (m + M.card)).descFactorial (m - M.card) *
          (ε * (Fintype.card
            (permConstraintFiber (maskRetainedTuple M S) (maskRetainedTuple M T)) : ℝ)) := by
      rw [hIcard]

/-- For `t ≤ a`, `(a + t)_t ≤ 4^t · a_t`, via `(a + t)_t / a_t ≤ binom(2t, t) ≤ 4^t`.  This
bounds the density of the switched output fibre. -/
theorem descFactorial_density_le {a t : ℕ} (h : t ≤ a) :
    (a + t).descFactorial t ≤ 2 ^ (2 * t) * a.descFactorial t := by
  have hp : (a + t).descFactorial t * t.descFactorial t ≤
      (2 * t).descFactorial t * a.descFactorial t := by
    simp only [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    have hi' : i < t := Finset.mem_range.mp hi
    have h1 : a + t - i = (a - i) + t := by omega
    have h2 : 2 * t - i = (t - i) + t := by omega
    rw [h1, h2]
    have hsub : t - i ≤ a - i := Nat.sub_le_sub_right h i
    nlinarith
  rw [Nat.descFactorial_self,
    Nat.descFactorial_eq_factorial_mul_choose (2 * t) t] at hp
  have hc : (a + t).descFactorial t ≤ (2 * t).choose t * a.descFactorial t := by
    apply Nat.le_of_mul_le_mul_left (c := t.factorial) _ (Nat.factorial_pos t)
    calc
      _ = (a + t).descFactorial t * t.factorial := by ring
      _ ≤ _ := hp
      _ = _ := by ring
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

/-- For `2m ≤ n`, the average of `F (π * switchProduct S C M)^2` over buffers `C` disjoint from
`S` and over the fibre `π(S) = T` is at most `4^m ε`, where `ε` bounds the conditional second
moment of the retained restriction. -/
theorem mean_switch_sq_le_of_permCondSq {m n : ℕ} {ε : ℝ}
    (hmn : 2 * m ≤ n) (M : Finset (Fin m)) (S T : Slice.SymmetricGroup.OrderedTuple m n)
    (F : Equiv.Perm (Fin n) → ℝ)
    (hcond : Slice.SymmetricGroup.permCondSq F (maskRetainedTuple M S)
      (maskRetainedTuple M T) ≤ ε) :
    (∑ C : {C : Slice.SymmetricGroup.OrderedTuple m n //
        ∀ a, C.1 a ∉ Finset.univ.image S.1},
      ∑ π : permConstraintFiber S T,
        F (π.1 * switchProduct S.1 C.1.1 M) ^ 2) /
      ((Fintype.card {C : Slice.SymmetricGroup.OrderedTuple m n //
        ∀ a, C.1 a ∉ Finset.univ.image S.1} : ℝ) *
        Fintype.card (permConstraintFiber S T)) ≤ (2 : ℝ) ^ (2 * m) * ε := by
  classical
  have htm : M.card ≤ m := by
    have := Finset.card_le_card (Finset.subset_univ M)
    simpa using this
  have hma : m ≤ n - m := by omega
  have hta : M.card ≤ n - m := htm.trans hma
  have hIcard : (Finset.univ.image S.1).card = m := by
    rw [Finset.card_image_of_injective _ S.2]
    simp
  have hbuffers : Fintype.card {C : Slice.SymmetricGroup.OrderedTuple m n //
      ∀ a, C.1 a ∉ Finset.univ.image S.1} = (n - m).descFactorial m := by
    rw [card_outside_orderedTuple, hIcard]
  have hε : 0 ≤ ε := by
    apply le_trans _ hcond
    rw [permCondSq_eq_permConstraintFiber_avg]
    positivity
  have hsplit : (n - (m + M.card)).descFactorial (m - M.card) *
      (n - m).descFactorial M.card = (n - m).descFactorial m := by
    have := Nat.descFactorial_mul_descFactorial (n := n - m) htm
    simpa [Nat.sub_sub] using this
  have hfac : (n - m).factorial * (n - m + M.card).descFactorial M.card =
      (n - (m - M.card)).factorial := by
    have h := Nat.factorial_mul_descFactorial (n := n - m + M.card)
      (k := M.card) (by omega)
    have heq : n - (m - M.card) = n - m + M.card := by omega
    rw [heq]
    simpa using h
  have hcount : (n - (m + M.card)).descFactorial (m - M.card) *
      (n - (m - M.card)).factorial ≤
        2 ^ (2 * m) * ((n - m).descFactorial m * (n - m).factorial) := by
    rw [← hfac]
    calc
      _ = (n - (m + M.card)).descFactorial (m - M.card) *
          (n - m + M.card).descFactorial M.card * (n - m).factorial := by ring
      _ ≤ (n - (m + M.card)).descFactorial (m - M.card) *
          (2 ^ (2 * M.card) * (n - m).descFactorial M.card) *
          (n - m).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (descFactorial_density_le hta))
      _ = 2 ^ (2 * M.card) *
          ((n - m).descFactorial m * (n - m).factorial) := by
        rw [← hsplit]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hcountR : ((n - (m + M.card)).descFactorial (m - M.card) : ℝ) *
      (n - (m - M.card)).factorial ≤
        (2 : ℝ) ^ (2 * m) * ((n - m).descFactorial m * (n - m).factorial) := by
    exact_mod_cast hcount
  have hpos : 0 < ((n - m).descFactorial m : ℝ) * (n - m).factorial := by
    have hb : 0 < (n - m).descFactorial m := Nat.descFactorial_pos.mpr hma
    positivity
  rw [hbuffers, card_permConstraintFiber]
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ (n - (m + M.card)).descFactorial (m - M.card) *
        (ε * (Fintype.card (permConstraintFiber (maskRetainedTuple M S)
          (maskRetainedTuple M T)) : ℝ)) := sum_switch_sq_le_of_permCondSq M S T F hcond
    _ = ε * ((n - (m + M.card)).descFactorial (m - M.card) *
        (n - (m - M.card)).factorial) := by
      rw [card_permConstraintFiber]
      ring
    _ ≤ ε * ((2 : ℝ) ^ (2 * m) *
        ((n - m).descFactorial m * (n - m).factorial)) :=
      mul_le_mul_of_nonneg_left hcountR hε
    _ = _ := by ring

/-- The number of buffer tuples of length `t + k` avoiding `I` with a fixed prefix `B` is
`(n - (|I| + t))_k`. -/
theorem card_bufferExtensions {k t n : ℕ} (I : Finset (Fin n))
    (B : Slice.SymmetricGroup.OrderedTuple t n) (hB : ∀ i, B.1 i ∉ I) :
    Fintype.card
        {C : Slice.SymmetricGroup.OrderedTuple (t + k) n //
          (∀ a, C.1 a ∉ I) ∧
            (∀ i : Fin t, C.1 (Fin.castAdd k i) = B.1 i)} =
      (n - (I.card + t)).descFactorial k := by
  classical
  let J : Finset (Fin n) := I ∪ Finset.univ.image B.1
  have hdisj : Disjoint I (Finset.univ.image B.1) := by
    rw [Finset.disjoint_left]
    intro x hxI hxB
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxB
    exact hB i (hix ▸ hxI)
  have hBcard : (Finset.univ.image B.1).card = t := by
    simpa using
      (Finset.card_image_of_injective (Finset.univ : Finset (Fin t)) B.2)
  have hJcard : J.card = I.card + t := by
    dsimp [J]
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
  let e :
      {C : Slice.SymmetricGroup.OrderedTuple (t + k) n //
          (∀ a, C.1 a ∉ I) ∧
            (∀ i : Fin t, C.1 (Fin.castAdd k i) = B.1 i)} ≃
        {U : Slice.SymmetricGroup.OrderedTuple k n // ∀ a, U.1 a ∉ J} :=
    { toFun := fun C =>
        let U : Slice.SymmetricGroup.OrderedTuple k n :=
          ⟨fun j => C.1.1 (Fin.natAdd t j),
            C.1.2.comp (Fin.natAdd_injective k t)⟩
        ⟨U, by
          intro j hj
          apply (Finset.mem_union.mp hj).elim
          · exact C.2.1 (Fin.natAdd t j)
          · intro hjB
            obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hjB
            have hEq' : B.1 i = C.1.1 (Fin.natAdd t j) := by
              simpa [U] using hEq
            have hidx : Fin.natAdd t j ≠ Fin.castAdd k i := by
              intro hidx
              have hval := congrArg Fin.val hidx
              simp [Fin.natAdd, Fin.castAdd] at hval
              omega
            apply hidx
            apply C.1.2
            calc
              C.1.1 (Fin.natAdd t j) = B.1 i := hEq'.symm
              _ = C.1.1 (Fin.castAdd k i) := (C.2.2 i).symm⟩
      invFun := fun (U : {U : Slice.SymmetricGroup.OrderedTuple k n // ∀ a, U.1 a ∉ J}) =>
        let hBU : ∀ i j, B.1 i ≠ U.1.1 j := by
          intro i j hij
          have hmem : U.1.1 j ∈ Finset.univ.image B.1 :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij⟩
          exact U.2 j (Finset.mem_union.mpr (Or.inr hmem))
        let C : Slice.SymmetricGroup.OrderedTuple (t + k) n :=
          Slice.SymmetricGroup.orderedTupleAppend B U.1 hBU
        ⟨C, by
          constructor
          · intro a
            refine Fin.addCases ?_ ?_ a
            · intro i
              simpa [C, Slice.SymmetricGroup.orderedTupleAppend] using hB i
            · intro j hI
              apply U.2 j
              exact Finset.mem_union.mpr (Or.inl (by
                simpa [C, Slice.SymmetricGroup.orderedTupleAppend] using hI))
          · intro i
            simp [C, Slice.SymmetricGroup.orderedTupleAppend]⟩
      left_inv := by
        intro C
        apply Subtype.ext
        apply Subtype.ext
        funext a
        refine Fin.addCases ?_ ?_ a
        · intro i
          simp [Slice.SymmetricGroup.orderedTupleAppend]
          exact (C.2.2 i).symm
        · intro j
          simp [Slice.SymmetricGroup.orderedTupleAppend]
      right_inv := by
        intro U
        apply Subtype.ext
        apply Subtype.ext
        funext j
        simp [Slice.SymmetricGroup.orderedTupleAppend] }
  calc
    Fintype.card
        {C : Slice.SymmetricGroup.OrderedTuple (t + k) n //
          (∀ a, C.1 a ∉ I) ∧
            (∀ i : Fin t, C.1 (Fin.castAdd k i) = B.1 i)} =
        Fintype.card {U : Slice.SymmetricGroup.OrderedTuple k n // ∀ a, U.1 a ∉ J} :=
      Fintype.card_congr e
    _ = (n - J.card).descFactorial k := card_outside_orderedTuple J
    _ = (n - (I.card + t)).descFactorial k := by rw [hJcard]

/-- The indicator of containment of `U` in a Boolean mask `M`. -/
def maskMonomial {m : ℕ} (U M : Finset (Fin m)) : ℝ :=
  if U ⊆ M then 1 else 0

/-- The span of Boolean mask monomials of degree at most `d`. -/
def maskDegreeLE (m d : ℕ) : Submodule ℝ (Finset (Fin m) → ℝ) :=
  Submodule.span ℝ {f | ∃ U : Finset (Fin m), U.card ≤ d ∧ f = maskMonomial U}

/-- The polynomial `t ↦ t(t-1)⋯(t-r+1) / (r! · binom(m, r))`.  For `|U| = r` and `t ≤ m`, its value
at `t` is the average of `maskMonomial U` over the masks of size `t`. -/
def maskMonomialPolynomial (m r : ℕ) : ℝ[X] :=
  ((Nat.factorial r : ℝ) * Nat.choose m r)⁻¹ • descPochhammer ℝ r

theorem sum_maskMonomial_slice {m t : ℕ} (U : Finset (Fin m))
    (hU : U.card ≤ t) :
    ∑ M ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)), maskMonomial U M =
      (Nat.choose (m - U.card) (t - U.card) : ℝ) := by
  unfold maskMonomial
  rw [← Finset.sum_filter, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one]
  rw [Finset.card_filter_powersetCard_subset U Finset.univ t (by simp) hU]
  simp

theorem choose_slice_ratio {m t r : ℕ} (hr : r ≤ t) (ht : t ≤ m) :
    (Nat.choose (m - r) (t - r) : ℝ) / Nat.choose m t =
      (Nat.choose t r : ℝ) / Nat.choose m r := by
  have hmr : r ≤ m := hr.trans ht
  have hmt : (Nat.choose m t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero ht)
  have hmr' : (Nat.choose m r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hmr)
  field_simp [hmt, hmr']
  have hchoose := Nat.choose_mul (n := m) (k := t) (s := r) hr
  have hchooseR :
      (Nat.choose m t : ℝ) * Nat.choose t r =
        (Nat.choose m r : ℝ) * Nat.choose (m - r) (t - r) := by
    exact_mod_cast hchoose
  calc
    (Nat.choose (m - r) (t - r) : ℝ) * Nat.choose m r =
        (Nat.choose m r : ℝ) * Nat.choose (m - r) (t - r) := by ring
    _ = (Nat.choose m t : ℝ) * Nat.choose t r := hchooseR.symm

theorem maskMonomial_slice_eq_polynomial {m t r : ℕ} (hr : r ≤ t) (ht : t ≤ m) :
    ((Nat.choose (m - r) (t - r) : ℝ) / Nat.choose m t) =
      (maskMonomialPolynomial m r).eval (t : ℝ) := by
  rw [choose_slice_ratio hr ht]
  unfold maskMonomialPolynomial
  rw [Polynomial.eval_smul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  norm_num [Nat.cast_mul]
  have hfac : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  have hchoose : (Nat.choose m r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero (hr.trans ht))
  field_simp [hfac, hchoose]

theorem maskMonomialPolynomial_degree {m r d : ℕ} (hrd : r ≤ d) :
    (maskMonomialPolynomial m r).degree < (d + 1 : ℕ) := by
  calc
    (maskMonomialPolynomial m r).degree ≤ (descPochhammer ℝ r).degree :=
        Polynomial.degree_smul_le _ _
    _ ≤ (r : ℕ) := by
      apply Polynomial.degree_le_of_natDegree_le
      rw [descPochhammer_natDegree]
    _ < (d + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_of_le hrd)

theorem maskMonomial_mul {m : ℕ} (U V : Finset (Fin m)) :
    (fun M => maskMonomial U M * maskMonomial V M) = maskMonomial (U ∪ V) := by
  funext M
  by_cases hU : U ⊆ M <;> by_cases hV : V ⊆ M <;>
    simp [maskMonomial, hU, hV, Finset.union_subset_iff]

theorem maskMonomial_mul_mem {m a b : ℕ} (U : Finset (Fin m)) (hU : U.card ≤ a)
    {g : Finset (Fin m) → ℝ} (hg : g ∈ maskDegreeLE m b) :
    (fun M => maskMonomial U M * g M) ∈ maskDegreeLE m (a + b) := by
  induction hg using Submodule.span_induction with
  | mem G hG =>
      obtain ⟨V, hV, rfl⟩ := hG
      rw [show (fun M => maskMonomial U M * maskMonomial V M) =
        maskMonomial (U ∪ V) from maskMonomial_mul U V]
      exact Submodule.subset_span ⟨U ∪ V, by
        exact (Finset.card_union_le U V).trans (Nat.add_le_add hU hV), rfl⟩
  | zero =>
      have hz := (maskDegreeLE m (a + b)).zero_mem
      rw [show (fun M => maskMonomial U M * (0 : Finset (Fin m) → ℝ) M) =
        0 by funext M; simp]
      exact hz
  | add G H _ _ hG hH =>
      change (fun M => maskMonomial U M * (G M + H M)) ∈ maskDegreeLE m (a + b)
      have hpoint :
          (fun M => maskMonomial U M * (G M + H M)) =
            (fun M => maskMonomial U M * G M) +
              (fun M => maskMonomial U M * H M) := by
        funext M
        simp [mul_add]
      rw [hpoint]
      exact (maskDegreeLE m (a + b)).add_mem
        (show (fun M => maskMonomial U M * G M) ∈ maskDegreeLE m (a + b) from hG)
        (show (fun M => maskMonomial U M * H M) ∈ maskDegreeLE m (a + b) from hH)
  | smul c G _ hG =>
      change (fun M => maskMonomial U M * (c * G M)) ∈ maskDegreeLE m (a + b)
      have hpoint :
          (fun M => maskMonomial U M * (c * G M)) =
            c • (fun M => maskMonomial U M * G M) := by
        funext M
        change maskMonomial U M * (c * G M) = c * (maskMonomial U M * G M)
        ring
      rw [hpoint]
      exact (maskDegreeLE m (a + b)).smul_mem c hG

theorem maskDegreeLE_mul {m a b : ℕ} {f g : Finset (Fin m) → ℝ}
    (hf : f ∈ maskDegreeLE m a) (hg : g ∈ maskDegreeLE m b) :
    (fun M => f M * g M) ∈ maskDegreeLE m (a + b) := by
  induction hf using Submodule.span_induction with
  | mem F hF =>
      obtain ⟨U, hU, rfl⟩ := hF
      exact maskMonomial_mul_mem U hU hg
  | zero =>
      have hz := (maskDegreeLE m (a + b)).zero_mem
      rw [show (fun M => (0 : Finset (Fin m) → ℝ) M * g M) =
        0 by funext M; simp]
      exact hz
  | add F G _ _ hF hG =>
      change (fun M => (F M + G M) * g M) ∈ maskDegreeLE m (a + b)
      have hpoint :
          (fun M => (F M + G M) * g M) =
            (fun M => F M * g M) + (fun M => G M * g M) := by
        funext M
        simp [add_mul]
      rw [hpoint]
      exact (maskDegreeLE m (a + b)).add_mem hF hG
  | smul c F _ hF =>
      change (fun M => (c * F M) * g M) ∈ maskDegreeLE m (a + b)
      have hpoint :
          (fun M => (c * F M) * g M) = c • (fun M => F M * g M) := by
        funext M
        change (c * F M) * g M = c * (F M * g M)
        ring
      rw [hpoint]
      exact (maskDegreeLE m (a + b)).smul_mem c hF

theorem maskDegreeLE_mono {m a b : ℕ} (hab : a ≤ b) :
    maskDegreeLE m a ≤ maskDegreeLE m b := by
  apply Submodule.span_mono
  rintro f ⟨U, hU, rfl⟩
  exact ⟨U, hU.trans hab, rfl⟩

theorem maskConstant_mem {m : ℕ} (c : ℝ) :
    (fun _ : Finset (Fin m) => c) ∈ maskDegreeLE m 0 := by
  have h : maskMonomial (∅ : Finset (Fin m)) ∈ maskDegreeLE m 0 :=
    Submodule.subset_span ⟨∅, by simp, rfl⟩
  have hs := (maskDegreeLE m 0).smul_mem c h
  rw [show (fun _ : Finset (Fin m) => c) = c • maskMonomial ∅ by
    funext M
    simp [maskMonomial]]
  exact hs

theorem maskIfMem_mem {m : ℕ} (i : Fin m) (p0 p1 : Prop) [Decidable p0] [Decidable p1] :
    (fun M => if i ∈ M then (if p1 then 1 else 0) else (if p0 then 1 else 0)) ∈
      maskDegreeLE m 1 := by
  have hconst : (fun _ : Finset (Fin m) => (1 : ℝ)) ∈ maskDegreeLE m 1 :=
    maskDegreeLE_mono (Nat.zero_le 1) (maskConstant_mem (m := m) (c := 1))
  have hmono : (fun M => if i ∈ M then (1 : ℝ) else 0) ∈ maskDegreeLE m 1 := by
    rw [show (fun M => if i ∈ M then (1 : ℝ) else 0) =
      maskMonomial {i} by
      funext M
      simp [maskMonomial]]
    exact Submodule.subset_span ⟨{i}, by simp, rfl⟩
  have hzero : (fun _ : Finset (Fin m) => (0 : ℝ)) ∈ maskDegreeLE m 1 := by
    rw [show (fun _ : Finset (Fin m) => (0 : ℝ)) = 0 by funext M; simp]
    exact (maskDegreeLE m 1).zero_mem
  by_cases hp0 : p0 <;> by_cases hp1 : p1
  · simpa [hp0, hp1] using hconst
  · have hsub := (maskDegreeLE m 1).sub_mem hconst hmono
    convert hsub using 1
    funext M
    by_cases hi : i ∈ M <;> simp [hi, hp0, hp1]
  · simpa [hp0, hp1] using hmono
  · simpa [hp0, hp1] using hzero

theorem maskProduct_mem {m k : ℕ} (f : Fin k → Finset (Fin m) → ℝ)
    (hf : ∀ a, f a ∈ maskDegreeLE m 1) :
    (fun M => ∏ a : Fin k, f a M) ∈ maskDegreeLE m k := by
  induction k with
  | zero =>
      rw [show (fun M => ∏ a : Fin 0, f a M) = (fun _ => (1 : ℝ)) by
        funext M; simp]
      exact maskConstant_mem (m := m) (c := 1)
  | succ k ih =>
      have hpoint :
          (fun M => ∏ a : Fin (k + 1), f a M) =
            (fun M => f 0 M * ∏ a : Fin k, f a.succ M) := by
        funext M
        rw [Fin.prod_univ_succ]
      rw [hpoint]
      have htail := ih (fun a => f a.succ) (fun a => hf a.succ)
      have hmul := maskDegreeLE_mul (hf 0) htail
      simpa [Nat.add_comm] using hmul

/-- The Boolean literal `[i ∈ M]` (for `positive = true`) or `[i ∉ M]` (for `positive = false`) as
a function of the mask `M`. -/
def maskLiteral {m : ℕ} (i : Fin m) (positive : Bool) :
    Finset (Fin m) → ℝ :=
  match positive with
  | true => maskMonomial {i}
  | false => fun M => 1 - maskMonomial {i} M

/-- The conjunction over `i ∈ A` of the literals `maskLiteral i (req i)`: the indicator that `M`
agrees with the pattern `req` on `A`.  It has degree at most `|A|`. -/
def maskConjunction {m : ℕ} (A : Finset (Fin m)) (req : Fin m → Bool) :
    Finset (Fin m) → ℝ :=
  fun M => ∏ i ∈ A, maskLiteral i (req i) M

theorem maskLiteral_mem {m : ℕ} (i : Fin m) (positive : Bool) :
    maskLiteral i positive ∈ maskDegreeLE m 1 := by
  cases positive with
  | false =>
      have hconst : (fun _ : Finset (Fin m) => (1 : ℝ)) ∈ maskDegreeLE m 1 :=
        maskDegreeLE_mono (Nat.zero_le 1) (maskConstant_mem (m := m) (c := 1))
      have hmono : maskMonomial ({i} : Finset (Fin m)) ∈ maskDegreeLE m 1 :=
        Submodule.subset_span ⟨{i}, by simp, rfl⟩
      have hsub := (maskDegreeLE m 1).sub_mem hconst hmono
      change (fun M => 1 - maskMonomial {i} M) ∈ maskDegreeLE m 1
      exact hsub
  | true =>
      exact Submodule.subset_span ⟨{i}, by simp, rfl⟩

theorem maskConjunction_mem {m : ℕ} (A : Finset (Fin m)) (req : Fin m → Bool) :
    maskConjunction A req ∈ maskDegreeLE m A.card := by
  induction A using Finset.induction_on with
  | empty =>
      rw [show maskConjunction ∅ req = (fun _ => (1 : ℝ)) by
        funext M; simp [maskConjunction]]
      exact maskConstant_mem (m := m) (c := 1)
  | @insert i A hi ih =>
      have hA : (fun M => ∏ j ∈ A, maskLiteral j (req j) M) ∈
          maskDegreeLE m A.card := by
        change maskConjunction A req ∈ maskDegreeLE m A.card
        exact ih
      have hprod := maskDegreeLE_mul
        (maskLiteral_mem i (req i)) hA
      rw [show maskConjunction (insert i A) req =
        (fun M => maskLiteral i (req i) M *
          (∏ j ∈ A, maskLiteral j (req j) M)) by
          funext M
          simp [maskConjunction, hi]]
      rw [Finset.card_insert_of_notMem hi]
      simpa [Nat.add_comm] using hprod

theorem switchPointIndicator_mem_maskDegreeLE {m n : ℕ} (r b : Fin m → Fin n)
    (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) (π : Equiv.Perm (Fin n))
    (x y : Fin n) :
    (fun M : Finset (Fin m) =>
      if (π * switchProduct r b M) x = y then 1 else 0) ∈ maskDegreeLE m 1 := by
  classical
  by_cases hr : ∃ i, x = r i
  · obtain ⟨i, hi⟩ := hr
    have hpoint :
        (fun M : Finset (Fin m) =>
          if (π * switchProduct r b M) x = y then (1 : ℝ) else 0) =
          (fun M => if i ∈ M then
            (if π (b i) = y then (1 : ℝ) else 0)
          else (if π (r i) = y then (1 : ℝ) else 0)) := by
      funext M
      by_cases hM : i ∈ M
      · have harg : (π * switchProduct r b M) x = π (b i) := by
          rw [hi, Equiv.Perm.mul_apply,
            switchProduct_apply_of_mem r b hri hbi hcross hM]
        simp [hM, harg]
      · have harg : (π * switchProduct r b M) x = π (r i) := by
          rw [hi, Equiv.Perm.mul_apply,
            switchProduct_apply_row_of_not_mem r b hri hcross hM]
        simp [hM, harg]
    have hmem := maskIfMem_mem i (π (r i) = y) (π (b i) = y)
    convert hmem using 1
  · by_cases hb : ∃ i, x = b i
    · obtain ⟨i, hi⟩ := hb
      have hpoint :
          (fun M : Finset (Fin m) =>
            if (π * switchProduct r b M) x = y then (1 : ℝ) else 0) =
            (fun M => if i ∈ M then
              (if π (r i) = y then (1 : ℝ) else 0)
            else (if π (b i) = y then (1 : ℝ) else 0)) := by
        funext M
        by_cases hM : i ∈ M
        · have harg : (π * switchProduct r b M) x = π (r i) := by
            rw [hi, Equiv.Perm.mul_apply,
              switchProduct_apply_of_mem_buffer r b hri hbi hcross hM]
          simp [hM, harg]
        · have harg : (π * switchProduct r b M) x = π (b i) := by
            rw [hi, Equiv.Perm.mul_apply,
              switchProduct_apply_buffer_of_not_mem r b hbi hcross hM]
          simp [hM, harg]
      have hmem := maskIfMem_mem i (π (b i) = y) (π (r i) = y)
      convert hmem using 1

    · have hx : ∀ i, x ≠ r i ∧ x ≠ b i := by
        intro i
        constructor
        · intro h
          exact hr ⟨i, h⟩
        · intro h
          exact hb ⟨i, h⟩
      have hpoint :
          (fun M : Finset (Fin m) =>
            if (π * switchProduct r b M) x = y then (1 : ℝ) else 0) =
            (fun _ => if π x = y then (1 : ℝ) else 0) := by
        funext M
        have harg : (π * switchProduct r b M) x = π x := by
          rw [Equiv.Perm.mul_apply,
            switchProduct_apply_of_not_in_support r b (fun i hi => hx i)]
        simp [harg]
      have hmem : (fun _ : Finset (Fin m) => (if π x = y then (1 : ℝ) else 0)) ∈
          maskDegreeLE m 1 := by
        by_cases hp : π x = y
        · simpa [hp] using
            (maskDegreeLE_mono (Nat.zero_le 1) (maskConstant_mem (m := m) (c := 1)))
        · have hz : (fun _ : Finset (Fin m) => (0 : ℝ)) ∈ maskDegreeLE m 1 := by
            rw [show (fun _ : Finset (Fin m) => (0 : ℝ)) = 0 by funext M; simp]
            exact (maskDegreeLE m 1).zero_mem
          simpa [hp] using hz
      convert hmem using 1

theorem permMonomial_eq_factor_product {k n : ℕ}
    (S T : Slice.SymmetricGroup.OrderedTuple k n) (π : Equiv.Perm (Fin n)) :
    Slice.SymmetricGroup.permMonomial S T π =
      ∏ a : Fin k, if π (S.1 a) = T.1 a then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∀ a, π (S.1 a) = T.1 a
  · unfold Slice.SymmetricGroup.permMonomial
    rw [ite_eq_left h]
    symm
    apply Finset.prod_eq_one
    intro a ha
    rw [ite_eq_left (h a)]
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp h
    have hprod :
        (∏ a : Fin k, if π (S.1 a) = T.1 a then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
    unfold Slice.SymmetricGroup.permMonomial
    rw [ite_eq_right h, hprod]

theorem permMonomial_switch_mem_maskDegreeLE {m n k : ℕ}
    (r b : Fin m → Fin n) (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) (π : Equiv.Perm (Fin n))
    (S T : Slice.SymmetricGroup.OrderedTuple k n) :
    (fun M : Finset (Fin m) =>
      Slice.SymmetricGroup.permMonomial S T (π * switchProduct r b M)) ∈ maskDegreeLE m k := by
  have hfactor : ∀ a : Fin k,
      (fun M : Finset (Fin m) =>
        if (π * switchProduct r b M) (S.1 a) = T.1 a then (1 : ℝ) else 0) ∈
          maskDegreeLE m 1 := by
    intro a
    exact switchPointIndicator_mem_maskDegreeLE r b hri hbi hcross π (S.1 a) (T.1 a)
  have hprod := maskProduct_mem
    (fun a M => if (π * switchProduct r b M) (S.1 a) = T.1 a then (1 : ℝ) else 0)
    hfactor
  have hpoint :
      (fun M : Finset (Fin m) =>
        Slice.SymmetricGroup.permMonomial S T (π * switchProduct r b M)) =
        (fun M => ∏ a : Fin k,
          if (π * switchProduct r b M) (S.1 a) = T.1 a then (1 : ℝ) else 0) := by
    funext M
    exact permMonomial_eq_factor_product S T (π * switchProduct r b M)
  convert hprod using 1

/-- If `F` has degree at most `d` on `S_n`, then `M ↦ F (π * switchProduct r b M)` has degree at
most `d` on the Boolean cube of masks. -/
theorem permDegreeLE_switch_mem_maskDegreeLE {m n d : ℕ}
    {F : Equiv.Perm (Fin n) → ℝ} (hF : F ∈ Slice.SymmetricGroup.permDegreeLE n d)
    (r b : Fin m → Fin n) (hri : Function.Injective r) (hbi : Function.Injective b)
    (hcross : ∀ i j, r i ≠ b j) (π : Equiv.Perm (Fin n)) :
    (fun M : Finset (Fin m) => F (π * switchProduct r b M)) ∈ maskDegreeLE m d := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
      obtain ⟨k, hk, S, T, rfl⟩ := hG
      exact (maskDegreeLE_mono hk)
        (permMonomial_switch_mem_maskDegreeLE r b hri hbi hcross π S T)
  | zero =>
      have hz := (maskDegreeLE m d).zero_mem
      rw [show (fun M : Finset (Fin m) =>
        (0 : Equiv.Perm (Fin n) → ℝ) (π * switchProduct r b M)) = 0 by
        funext M; simp]
      exact hz
  | add G H _ _ hG hH =>
      change (fun M : Finset (Fin m) =>
        (G + H) (π * switchProduct r b M)) ∈ maskDegreeLE m d
      have hpoint :
          (fun M : Finset (Fin m) =>
            (G + H) (π * switchProduct r b M)) =
            (fun M => G (π * switchProduct r b M)) +
              (fun M => H (π * switchProduct r b M)) := by
        funext M
        simp
      rw [hpoint]
      exact (maskDegreeLE m d).add_mem hG hH
  | smul c G _ hG =>
      change (fun M : Finset (Fin m) =>
        (c • G) (π * switchProduct r b M)) ∈ maskDegreeLE m d
      have hpoint :
          (fun M : Finset (Fin m) =>
            (c • G) (π * switchProduct r b M)) =
            c • (fun M => G (π * switchProduct r b M)) := by
        funext M
        simp
      rw [hpoint]
      exact (maskDegreeLE m d).smul_mem c hG

theorem sum_maskMonomial_slice_of_lt {m t : ℕ} (U : Finset (Fin m))
    (hUt : ¬ U.card ≤ t) :
    ∑ M ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)), maskMonomial U M = 0 := by
  unfold maskMonomial
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.powersetCard t (Finset.univ : Finset (Fin m))).filter (fun M => U ⊆ M) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro M hM hUM
    have hcard : U.card ≤ M.card := Finset.card_le_card hUM
    have hcardMt : M.card = t := (Finset.mem_powersetCard.mp hM).2
    exact hUt (hcardMt ▸ hcard)
  rw [hfilter]
  simp

/-- The average of `f` over the masks `M ⊆ Fin m` of size `t`. -/
def maskSliceAverage (m t : ℕ) (f : Finset (Fin m) → ℝ) : ℝ :=
  (∑ M ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)), f M) /
    (Nat.choose m t : ℝ)

theorem maskSliceAverage_zero {m : ℕ} (f : Finset (Fin m) → ℝ) :
    maskSliceAverage m 0 f = f ∅ := by
  unfold maskSliceAverage
  simp

theorem switchProduct_empty {m n : ℕ} (r b : Fin m → Fin n) :
    switchProduct r b ∅ = 1 := by
  simp [switchProduct]

theorem maskMonomial_slice_average {m t : ℕ} (U : Finset (Fin m))
    (hU : U.card ≤ t) (ht : t ≤ m) :
    maskSliceAverage m t (maskMonomial U) =
      (maskMonomialPolynomial m U.card).eval (t : ℝ) := by
  unfold maskSliceAverage
  rw [sum_maskMonomial_slice U hU]
  exact maskMonomial_slice_eq_polynomial hU ht

theorem maskSliceAverage_add {m t : ℕ} (f g : Finset (Fin m) → ℝ) :
    maskSliceAverage m t (f + g) =
      maskSliceAverage m t f + maskSliceAverage m t g := by
  unfold maskSliceAverage
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib]
  ring

theorem maskSliceAverage_smul {m t : ℕ} (c : ℝ) (f : Finset (Fin m) → ℝ) :
    maskSliceAverage m t (c • f) = c * maskSliceAverage m t f := by
  unfold maskSliceAverage
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- For `f` of degree at most `d` on the Boolean cube, the slice average `t ↦ avg_{|M| = t} f` is
given on `0 ≤ t ≤ m` by a polynomial of degree at most `d`. -/
theorem maskSliceAverage_eq_polynomial_of_mem {m d : ℕ}
    {f : Finset (Fin m) → ℝ} (hf : f ∈ maskDegreeLE m d) :
    ∃ P : ℝ[X], P.degree < (d + 1 : ℕ) ∧
      ∀ t, t ≤ m → maskSliceAverage m t f = P.eval (t : ℝ) := by
  induction hf using Submodule.span_induction with
  | mem G hG =>
      obtain ⟨U, hU, rfl⟩ := hG
      refine ⟨maskMonomialPolynomial m U.card, maskMonomialPolynomial_degree hU, ?_⟩
      intro t ht
      by_cases hUt : U.card ≤ t
      · exact maskMonomial_slice_average U hUt ht
      · have hsum := sum_maskMonomial_slice_of_lt U hUt
        have hpoly : (maskMonomialPolynomial m U.card).eval (t : ℝ) = 0 := by
          unfold maskMonomialPolynomial
          rw [Polynomial.eval_smul,
            descPochhammer_eval_coe_nat_of_lt (Nat.lt_of_not_ge hUt)]
          simp
        unfold maskSliceAverage
        rw [hsum, hpoly]
        simp
  | zero =>
      refine ⟨0, by simp, ?_⟩
      intro t ht
      simp [maskSliceAverage]
  | add G H _ _ hG hH =>
      obtain ⟨P, hP, hG⟩ := hG
      obtain ⟨Q, hQ, hH⟩ := hH
      refine ⟨P + Q, (Polynomial.degree_add_le P Q).trans_lt (max_lt hP hQ), ?_⟩
      intro t ht
      rw [maskSliceAverage_add, hG t ht, hH t ht, Polynomial.eval_add]
  | smul c G _ hG =>
      obtain ⟨P, hP, hG⟩ := hG
      refine ⟨c • P, (Polynomial.degree_smul_le c P).trans_lt hP, ?_⟩
      intro t ht
      rw [maskSliceAverage_smul, hG t ht]
      simp

/-- The explicit product formula for the Lagrange weight of the consecutive nodes `d, ..., 2d`,
used to bound the weights.  The denominators `i - j` are nonzero because the product omits
`j = i`. -/

theorem sliceLagrangeWeight_eq_prod {d : ℕ} (i : Fin (d + 1)) :
    sliceLagrangeWeight d i =
      ∏ j ∈ (Finset.univ.erase i),
        (- (((d + j.val : ℕ) : ℝ) / ((i.val : ℝ) - (j.val : ℝ)))) := by
  unfold sliceLagrangeWeight Lagrange.basis
  rw [Polynomial.eval_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  apply Finset.prod_congr rfl
  intro j hj
  simp [sliceNode]
  field_simp
  ring

theorem real_prod_nat_add (n k : ℕ) :
    (n.ascFactorial k : ℝ) =
      ∏ j ∈ Finset.range k, (n + j : ℝ) := by
  rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  simp

theorem real_prod_nat_sub (i : ℕ) :
    ∏ j ∈ Finset.range i, ((i - j : ℕ) : ℝ) = (i.factorial : ℝ) := by
  calc
    (∏ j ∈ Finset.range i, ((i - j : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range i, (((i - 1 - j + 1 : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      congr 1
      omega
    _ = ∏ j ∈ Finset.range i, (((j + 1 : ℕ) : ℝ)) := by
      exact Finset.prod_range_reflect (fun j => (((j + 1 : ℕ) : ℝ))) i
    _ = (i.factorial : ℝ) := by
      rw [← Nat.cast_prod]
      simp

theorem prod_fin_erase_eq_prod_range_erase {d : ℕ} (i : Fin (d + 1)) (f : ℕ → ℝ) :
    (∏ j ∈ ((Finset.univ : Finset (Fin (d + 1))).erase i), f (j.val)) =
      ∏ j ∈ (Finset.range (d + 1)).erase i.val, f j := by
  apply Finset.prod_bij
  · intro j hj
    simp only [Finset.mem_erase] at hj
    exact Finset.mem_erase.mpr ⟨by
      intro h
      apply hj.1
      exact Fin.ext h, by exact Finset.mem_range.mpr j.isLt⟩
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro b hb
    have hb' := Finset.mem_erase.mp hb
    have hblt : b < d + 1 := Finset.mem_range.mp hb'.2
    refine ⟨⟨b, hblt⟩, ?_, rfl⟩
    exact Finset.mem_erase.mpr ⟨by
      intro h
      apply hb'.1
      exact congrArg Fin.val h, by simp⟩
  · intro j hj
    rfl

theorem prod_range_erase_split {d i : ℕ} (hi : i ≤ d) (f : ℕ → ℝ) :
    (∏ j ∈ (Finset.range (d + 1)).erase i, f j) =
      (∏ j ∈ Finset.range i, f j) *
        ∏ j ∈ Finset.Ico (i + 1) (d + 1), f j := by
  have hdecomp :
      (Finset.range (d + 1)).erase i =
        Finset.range i ∪ Finset.Ico (i + 1) (d + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisjoint : Disjoint (Finset.range i) (Finset.Ico (i + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj hji
    simp only [mem_range, mem_Ico] at hj hji
    omega
  rw [hdecomp, Finset.prod_union hdisjoint]

theorem sliceLagrangeWeight_abs_eq_split {d : ℕ} (i : Fin (d + 1)) :
    |sliceLagrangeWeight d i| =
      (∏ j ∈ Finset.range i.val,
        (((d + j : ℕ) : ℝ) / ((i.val - j : ℕ) : ℝ))) *
      ∏ j ∈ Finset.Ico (i.val + 1) (d + 1),
        (((d + j : ℕ) : ℝ) / ((j - i.val : ℕ) : ℝ)) := by
  rw [sliceLagrangeWeight_eq_prod]
  rw [Finset.abs_prod]
  rw [prod_fin_erase_eq_prod_range_erase i
    (fun j => |(- (((d + j : ℕ) : ℝ) / ((i.val : ℝ) - (j : ℝ))))|)]
  rw [prod_range_erase_split (Nat.le_of_lt_succ i.isLt)]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjle : j ≤ i.val := Nat.le_of_lt hj'
    have hltR : (j : ℝ) < (i.val : ℝ) := by exact_mod_cast hj'
    rw [abs_neg, abs_div, abs_of_nonneg (by positivity),
      abs_of_pos (sub_pos.mpr hltR)]
    rw [Nat.cast_sub hjle]
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hpos : 0 < j - i.val := Nat.sub_pos_of_lt hj'.1
    have hle : i.val ≤ j := by omega
    have hgtR : (i.val : ℝ) < (j : ℝ) := by exact_mod_cast hj'.1
    rw [abs_neg, abs_div, abs_sub_comm, abs_of_nonneg (by positivity),
      abs_of_pos (sub_pos.mpr hgtR)]
    rw [Nat.cast_sub hle]

theorem sliceLagrangeWeight_first_ratio (d i : ℕ) :
    ∏ j ∈ Finset.range i,
      (((d + j : ℕ) : ℝ) / ((i - j : ℕ) : ℝ)) =
      (d.ascFactorial i : ℝ) / (i.factorial : ℝ) := by
  rw [Finset.prod_div_distrib, real_prod_nat_add, real_prod_nat_sub]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp

theorem sliceLagrangeWeight_second_ratio {d i : ℕ} (hi : i ≤ d) :
    ∏ j ∈ Finset.Ico (i + 1) (d + 1),
      (((d + j : ℕ) : ℝ) / ((j - i : ℕ) : ℝ)) =
      ((d + i + 1).ascFactorial (d - i) : ℝ) /
        ((d - i).factorial : ℝ) := by
  have hlen : d + 1 - (i + 1) = d - i := by omega
  rw [Finset.prod_Ico_eq_prod_range, hlen, Finset.prod_div_distrib]
  have hnum :
      (∏ x ∈ Finset.range (d - i), ((d + (i + 1 + x) : ℕ) : ℝ)) =
        ∏ x ∈ Finset.range (d - i), ((d + i + 1 + x : ℕ) : ℝ) := by
    apply Finset.prod_congr rfl
    intro x hx
    congr 1
    omega
  have hden :
      (∏ x ∈ Finset.range (d - i), ((i + 1 + x - i : ℕ) : ℝ)) =
        (d - i).factorial := by
    calc
      (∏ x ∈ Finset.range (d - i), ((i + 1 + x - i : ℕ) : ℝ)) =
          ∏ x ∈ Finset.range (d - i), ((x + 1 : ℕ) : ℝ) := by
        apply Finset.prod_congr rfl
        intro x hx
        congr 1
        omega
      _ = (d - i).factorial := by
        rw [← Nat.cast_prod]
        simp
  have hprod :
      ((d + i + 1).ascFactorial (d - i) : ℝ) =
        ∏ x ∈ Finset.range (d - i), ((d + i + 1 + x : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  rw [hnum, hden, hprod]

theorem sliceLagrangeWeight_abs_eq_ratio {d : ℕ} (i : Fin (d + 1)) :
    |sliceLagrangeWeight d i| =
      (d.ascFactorial i.val : ℝ) / (i.val.factorial : ℝ) *
        ((d + i.val + 1).ascFactorial (d - i.val) : ℝ) /
          ((d - i.val).factorial : ℝ) := by
  rw [sliceLagrangeWeight_abs_eq_split i, sliceLagrangeWeight_first_ratio]
  rw [sliceLagrangeWeight_second_ratio (Nat.le_of_lt_succ i.isLt)]
  ring

theorem sliceLagrangeWeight_abs_eq_choose {d : ℕ} (hd : 0 < d) (i : Fin (d + 1)) :
    |sliceLagrangeWeight d i| =
      (d : ℝ) / (d + i.val) * (Nat.choose (2 * d) d : ℝ) *
        (Nat.choose d i.val : ℝ) := by
  rw [sliceLagrangeWeight_abs_eq_ratio i]
  have ht : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have hkey1 : (d - 1).factorial * d.ascFactorial i.val * (d + i.val) =
      (d + i.val).factorial := by
    have hfac := Nat.factorial_mul_ascFactorial (d - 1) i.val
    have hfac' : (d - 1).factorial * d.ascFactorial i.val =
        (d - 1 + i.val).factorial := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hfac
    rw [hfac']
    have hs := Nat.factorial_succ (d - 1 + i.val)
    have heq : d - 1 + i.val + 1 = d + i.val := by omega
    rw [← heq]
    simpa [Nat.mul_comm] using hs.symm
  have hfac2 := Nat.factorial_mul_ascFactorial (d + i.val) (d - i.val)
  have hfac2' :
      (d + i.val).factorial * (d + i.val + 1).ascFactorial (d - i.val) =
        (2 * d).factorial := by
    have hsum : d + i.val + (d - i.val) = 2 * d := by omega
    simpa [hsum] using hfac2
  have hleftNat :
      (d - 1).factorial * d.ascFactorial i.val *
          (d + i.val + 1).ascFactorial (d - i.val) * (d + i.val) =
        (2 * d).factorial := by
    calc
      (d - 1).factorial * d.ascFactorial i.val *
          (d + i.val + 1).ascFactorial (d - i.val) * (d + i.val) =
          ((d - 1).factorial * d.ascFactorial i.val * (d + i.val)) *
            (d + i.val + 1).ascFactorial (d - i.val) := by ring
      _ = (d + i.val).factorial *
          (d + i.val + 1).ascFactorial (d - i.val) := by rw [hkey1]
      _ = (2 * d).factorial := hfac2'
  have hrightNat :
      (d - 1).factorial *
          (i.val.factorial * (d - i.val).factorial * d *
            (2 * d).choose d * d.choose i.val) =
        (2 * d).factorial := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial ht
    have hc1' : d.choose i.val * i.val.factorial * (d - i.val).factorial =
        d.factorial := hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial
      (n := 2 * d) (k := d) (by omega)
    have hc2' : (2 * d).choose d * d.factorial * d.factorial = (2 * d).factorial := by
      have hsub : 2 * d - d = d := by omega
      simpa [hsub] using hc2
    have hfacd : (d - 1).factorial * d = d.factorial := by
      have hs := Nat.factorial_succ (d - 1)
      have heq : d - 1 + 1 = d := by omega
      rw [← heq]
      simpa [Nat.mul_comm] using hs.symm
    calc
      (d - 1).factorial *
          (i.val.factorial * (d - i.val).factorial * d *
            (2 * d).choose d * d.choose i.val) =
          (d - 1).factorial * d * (2 * d).choose d *
            (d.choose i.val * i.val.factorial * (d - i.val).factorial) := by ring
      _ = (d - 1).factorial * d * (2 * d).choose d * d.factorial := by
        rw [hc1']
      _ = d.factorial * (2 * d).choose d * d.factorial := by
        rw [hfacd]
      _ = (2 * d).factorial := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hc2'
  have hleftR :
      (d - 1).factorial * ((d.ascFactorial i.val : ℝ) *
          ((d + i.val + 1).ascFactorial (d - i.val) : ℝ) *
            (d + i.val : ℝ)) = ((2 * d).factorial : ℝ) := by
    convert congrArg (fun x : ℕ => (x : ℝ)) hleftNat using 1
    all_goals norm_num [Nat.cast_mul, Nat.cast_add]
    all_goals ring
  have hrightR :
      (d - 1).factorial *
          ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ) * (d : ℝ) *
            (Nat.choose (2 * d) d : ℝ) * (Nat.choose d i.val : ℝ)) =
        ((2 * d).factorial : ℝ) := by
    convert congrArg (fun x : ℕ => (x : ℝ)) hrightNat using 1
    all_goals norm_num [Nat.cast_mul, Nat.cast_add]
  have hmain :
      (d.ascFactorial i.val : ℝ) *
          ((d + i.val + 1).ascFactorial (d - i.val) : ℝ) *
            (d + i.val : ℝ) =
        (i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ) * (d : ℝ) *
          (Nat.choose (2 * d) d : ℝ) * (Nat.choose d i.val : ℝ) := by
    apply (mul_left_cancel₀ (by positivity : ((d - 1).factorial : ℝ) ≠ 0))
    calc
      (d - 1).factorial * ((d.ascFactorial i.val : ℝ) *
          ((d + i.val + 1).ascFactorial (d - i.val) : ℝ) *
            (d + i.val : ℝ)) = ((2 * d).factorial : ℝ) := hleftR
      _ = (d - 1).factorial *
          ((i.val.factorial : ℝ) * ((d - i.val).factorial : ℝ) * (d : ℝ) *
            (Nat.choose (2 * d) d : ℝ) * (Nat.choose d i.val : ℝ)) := hrightR.symm
  have hden1 : (i.val.factorial : ℝ) ≠ 0 := by positivity
  have hden2 : ((d - i.val).factorial : ℝ) ≠ 0 := by positivity
  have hden3 : ((d + i.val : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden1, hden2, hden3]
  exact hmain

/-- The Lagrange weights of the nodes `d, ..., 2d` for evaluation at `0` have total absolute
value at most `8^d`. -/
theorem sum_abs_sliceLagrangeWeight_le (d : ℕ) :
    ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| ≤ (8 : ℝ) ^ d := by
  by_cases hd : d = 0
  · subst d
    have hweight : ∀ i : Fin 1, sliceLagrangeWeight 0 i = 1 := by
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      have huniv : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
        ext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        simp
      unfold sliceLagrangeWeight Lagrange.basis
      rw [huniv]
      norm_num [sliceLagrangeWeight, Lagrange.basis, Lagrange.basisDivisor]
    simp [hweight]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hcentral : (Nat.choose (2 * d) d : ℝ) ≤ (4 : ℝ) ^ d := by
      have h := Nat.choose_le_two_pow (2 * d) d
      calc
        (Nat.choose (2 * d) d : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by exact_mod_cast h
        _ = (4 : ℝ) ^ d := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    have hsumchoose :
        ∑ i : Fin (d + 1), (Nat.choose d i.val : ℝ) = (2 : ℝ) ^ d := by
      rw [Finset.sum_fin_eq_sum_range]
      change (∑ i ∈ Finset.range (d + 1), if h : i < d + 1 then
        (Nat.choose d i : ℝ) else 0) = (2 : ℝ) ^ d
      have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sum_range_choose d)
      simp only [Nat.cast_sum] at h
      calc
        (∑ i ∈ Finset.range (d + 1), if h : i < d + 1 then
            (Nat.choose d i : ℝ) else 0) =
            ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [Finset.mem_range.mp hi]
        _ = (2 : ℝ) ^ d := by simpa [Nat.cast_pow] using h
    calc
      ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| ≤
          ∑ i : Fin (d + 1), (4 : ℝ) ^ d * (Nat.choose d i.val : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [sliceLagrangeWeight_abs_eq_choose hdpos i]
        have hden : 0 < (d + i.val : ℝ) := by positivity
        have hratio : (d : ℝ) / (d + i.val) ≤ 1 := by
          apply (div_le_iff₀ hden).2
          norm_num
        have hnonneg : 0 ≤ (Nat.choose (2 * d) d : ℝ) := by positivity
        have hchoose : 0 ≤ (Nat.choose d i.val : ℝ) := by positivity
        calc
          (d : ℝ) / (d + i.val) * (Nat.choose (2 * d) d : ℝ) *
              (Nat.choose d i.val : ℝ) ≤
              (Nat.choose (2 * d) d : ℝ) * (Nat.choose d i.val : ℝ) := by
            have hfirst :
                (d : ℝ) / (d + i.val) * (Nat.choose (2 * d) d : ℝ) ≤
                  (Nat.choose (2 * d) d : ℝ) := by
              calc
                (d : ℝ) / (d + i.val) * (Nat.choose (2 * d) d : ℝ) ≤
                    1 * (Nat.choose (2 * d) d : ℝ) :=
                  mul_le_mul_of_nonneg_right hratio hnonneg
                _ = (Nat.choose (2 * d) d : ℝ) := by ring
            exact mul_le_mul_of_nonneg_right hfirst hchoose
          _ ≤ (4 : ℝ) ^ d * (Nat.choose d i.val : ℝ) := by
            exact mul_le_mul_of_nonneg_right hcentral hchoose
      _ = (4 : ℝ) ^ d * ∑ i : Fin (d + 1), (Nat.choose d i.val : ℝ) := by
        rw [Finset.mul_sum]
      _ = (4 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [hsumchoose]
      _ = (8 : ℝ) ^ d := by
        rw [← mul_pow]
        norm_num

theorem sliceNode_injective (d : ℕ) :
    Set.InjOn (sliceNode d) (Set.univ : Set (Fin (d + 1))) := by
  intro i _ j _ hij
  apply Fin.ext
  have hcast : ((d + i.val : ℕ) : ℝ) = ((d + j.val : ℕ) : ℝ) := by
    simpa [sliceNode] using hij
  have hnat : d + i.val = d + j.val := by
    exact_mod_cast hcast
  omega

/-- Lagrange interpolation at the nodes `d, ..., 2d`: a polynomial of degree at most `d` has
`P(0) = ∑ᵢ sliceLagrangeWeight d i · P(d + i)`. -/
theorem polynomial_eval_zero_eq_slice_interpolation {d : ℕ} (P : ℝ[X])
    (hP : P.degree < d + 1) :
    P.eval 0 =
      ∑ i : Fin (d + 1),
        sliceLagrangeWeight d i * P.eval (sliceNode d i) := by
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (d + 1))))
    (v := sliceNode d) (f := P)
    (by simpa using sliceNode_injective d) (by simpa using hP)
  have hzero := congrArg (fun Q : ℝ[X] => Q.eval 0) hinterp
  rw [Lagrange.interpolate_apply] at hzero
  rw [Polynomial.eval_finsetSum] at hzero
  simp only [eval_mul, eval_C] at hzero
  simpa [sliceLagrangeWeight, mul_comm, mul_left_comm, mul_assoc] using hzero

/-- The interpolation identity for a sequence `q` that agrees with a polynomial of degree at most
`d` at `0` and at `d, ..., 2d`. -/
theorem slice_value_at_zero_eq_slice_interpolation {d : ℕ} (q : ℕ → ℝ)
    (P : ℝ[X]) (hP : P.degree < d + 1)
    (hq0 : q 0 = P.eval 0)
    (hqd : ∀ i : Fin (d + 1),
      q (d + i.val) = P.eval (sliceNode d i)) :
    q 0 =
      ∑ i : Fin (d + 1),
        sliceLagrangeWeight d i * q (d + i.val) := by
  rw [hq0, polynomial_eval_zero_eq_slice_interpolation P hP]
  exact Finset.sum_congr rfl (fun i _ => by rw [hqd])

/-- The squared interpolation bound
`q(0)^2 ≤ (∑ᵢ |wᵢ|) · ∑ᵢ |wᵢ| q(d + i)^2`, with `wᵢ = sliceLagrangeWeight d i`: weighted
Cauchy–Schwarz applied to the signed interpolation identity. -/

theorem slice_value_at_zero_sq_le_slice_interpolation {d : ℕ} (q : ℕ → ℝ)
    (P : ℝ[X]) (hP : P.degree < d + 1)
    (hq0 : q 0 = P.eval 0)
    (hqd : ∀ i : Fin (d + 1),
      q (d + i.val) = P.eval (sliceNode d i)) :
    q 0 ^ 2 ≤
      (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) *
        ∑ i : Fin (d + 1),
          |sliceLagrangeWeight d i| * q (d + i.val) ^ 2 := by
  have hinterp := slice_value_at_zero_eq_slice_interpolation q P hP hq0 hqd
  rw [hinterp]
  let s : Finset (Fin (d + 1)) := Finset.univ
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => sliceLagrangeWeight d i * q (d + i.val))
    (f := fun i => |sliceLagrangeWeight d i|)
    (g := fun i => |sliceLagrangeWeight d i| * q (d + i.val) ^ 2)
    (fun i hi => abs_nonneg _)
    (fun i hi => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun i hi => by
      calc
        (sliceLagrangeWeight d i * q (d + i.val)) ^ 2 =
            |sliceLagrangeWeight d i| ^ 2 * q (d + i.val) ^ 2 := by
              rw [mul_pow, sq_abs]
        _ ≤ |sliceLagrangeWeight d i| *
            (|sliceLagrangeWeight d i| * q (d + i.val) ^ 2) := by
              exact le_of_eq (by ring))
  simpa [s, mul_assoc] using hsq

/-- If the Lagrange weights have total absolute value at most `A` and each `q(d + i)^2` is at
most `B`, then `q(0)^2 ≤ A^2 B`. -/

theorem slice_value_at_zero_sq_le_of_slice_sq_le {d : ℕ} (q : ℕ → ℝ)
    (P : ℝ[X]) (hP : P.degree < d + 1)
    (hq0 : q 0 = P.eval 0)
    (hqd : ∀ i : Fin (d + 1), q (d + i.val) = P.eval (sliceNode d i))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hweight : (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) ≤ A)
    (hslice : ∀ i : Fin (d + 1), q (d + i.val) ^ 2 ≤ B) :
    q 0 ^ 2 ≤ A ^ 2 * B := by
  have hbase := slice_value_at_zero_sq_le_slice_interpolation q P hP hq0 hqd
  have hsumweight : 0 ≤ ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| := by
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hinner :
      (∑ i : Fin (d + 1), |sliceLagrangeWeight d i| * q (d + i.val) ^ 2) ≤
        A * B := by
    calc
      (∑ i : Fin (d + 1), |sliceLagrangeWeight d i| * q (d + i.val) ^ 2) ≤
          ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| * B := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hslice i) (abs_nonneg _)
      _ = (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) * B := by
        rw [Finset.sum_mul]
      _ ≤ A * B := mul_le_mul_of_nonneg_right hweight hB
  calc
    q 0 ^ 2 ≤
        (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) *
          ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| * q (d + i.val) ^ 2 := hbase
    _ ≤ (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) * (A * B) :=
      mul_le_mul_of_nonneg_left hinner hsumweight
    _ ≤ A * (A * B) :=
      mul_le_mul_of_nonneg_right hweight (mul_nonneg hA hB)
    _ = A ^ 2 * B := by ring

/-- For `F` of degree at most `d` on `S_n` and disjoint switches `r`, `b` of length `2d`: if the
squared slice averages of `M ↦ F (π * switchProduct r b M)` on the slices `d, ..., 2d` are at
most `B`, and the Lagrange weights have total absolute value at most `A`, then
`F(π)^2 ≤ A^2 B`. -/

theorem perm_switch_value_sq_le_of_slice_sq_le {n d : ℕ}
    {F : Equiv.Perm (Fin n) → ℝ} (hF : F ∈ Slice.SymmetricGroup.permDegreeLE n d)
    (r b : Fin (2 * d) → Fin n) (hri : Function.Injective r)
    (hbi : Function.Injective b) (hcross : ∀ i j, r i ≠ b j)
    (π : Equiv.Perm (Fin n)) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hweight : (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) ≤ A)
    (hslice : ∀ i : Fin (d + 1),
      maskSliceAverage (2 * d) (d + i.val)
          (fun M => F (π * switchProduct r b M)) ^ 2 ≤ B) :
    F π ^ 2 ≤ A ^ 2 * B := by
  let q : ℕ → ℝ := fun t =>
    maskSliceAverage (2 * d) t (fun M => F (π * switchProduct r b M))
  obtain ⟨P, hP, hq⟩ := maskSliceAverage_eq_polynomial_of_mem
    (permDegreeLE_switch_mem_maskDegreeLE hF r b hri hbi hcross π)
  have hq0 : q 0 = P.eval 0 := by
    simpa [q] using hq 0 (Nat.zero_le _)
  have hq0F : q 0 = F π := by
    dsimp [q]
    rw [maskSliceAverage_zero]
    simp [switchProduct_empty]
  have hqd : ∀ i : Fin (d + 1), q (d + i.val) = P.eval (sliceNode d i) := by
    intro i
    have hi := hq (d + i.val) (by omega : d + i.val ≤ 2 * d)
    simpa [q, sliceNode] using hi
  have hslice' : ∀ i : Fin (d + 1), q (d + i.val) ^ 2 ≤ B := by
    intro i
    exact hslice i
  have hbound := slice_value_at_zero_sq_le_of_slice_sq_le q P hP hq0 hqd A B hA hB
    hweight hslice'
  calc
    F π ^ 2 = q 0 ^ 2 := by rw [hq0F]
    _ ≤ A ^ 2 * B := hbound

/-- The weighted form of `perm_switch_value_sq_le_of_slice_sq_le`: `F(π)^2` is at most
`(∑ᵢ |wᵢ|) · ∑ᵢ |wᵢ| · (average of F (π * switchProduct r b M) over |M| = d + i)^2`.  This form
is used when the slice estimates hold only after averaging over a conditioning fibre. -/
theorem perm_switch_value_sq_le_of_slice_values {n d : ℕ}
    {F : Equiv.Perm (Fin n) → ℝ} (hF : F ∈ Slice.SymmetricGroup.permDegreeLE n d)
    (r b : Fin (2 * d) → Fin n) (hri : Function.Injective r)
    (hbi : Function.Injective b) (hcross : ∀ i j, r i ≠ b j)
    (π : Equiv.Perm (Fin n)) :
    F π ^ 2 ≤
      (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) *
        ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| *
          maskSliceAverage (2 * d) (d + i.val)
            (fun M => F (π * switchProduct r b M)) ^ 2 := by
  let q : ℕ → ℝ := fun t =>
    maskSliceAverage (2 * d) t (fun M => F (π * switchProduct r b M))
  obtain ⟨P, hP, hq⟩ := maskSliceAverage_eq_polynomial_of_mem
    (permDegreeLE_switch_mem_maskDegreeLE hF r b hri hbi hcross π)
  have hq0 : q 0 = P.eval 0 := by
    simpa [q] using hq 0 (Nat.zero_le _)
  have hq0F : q 0 = F π := by
    dsimp [q]
    rw [maskSliceAverage_zero]
    simp [switchProduct_empty]
  have hqd : ∀ i : Fin (d + 1), q (d + i.val) = P.eval (sliceNode d i) := by
    intro i
    have hi := hq (d + i.val) (by omega : d + i.val ≤ 2 * d)
    simpa [q, sliceNode] using hi
  have hbound := slice_value_at_zero_sq_le_slice_interpolation q P hP hq0 hqd
  calc
    F π ^ 2 = q 0 ^ 2 := by rw [hq0F]
    _ ≤ (∑ i : Fin (d + 1), |sliceLagrangeWeight d i|) *
        ∑ i : Fin (d + 1), |sliceLagrangeWeight d i| *
          maskSliceAverage (2 * d) (d + i.val)
            (fun M => F (π * switchProduct r b M)) ^ 2 := by
      simpa [q] using hbound

/-- Jensen's inequality for the average over masks of a fixed size `t ≤ m`:
`(avg f)^2 ≤ avg f^2`. -/
theorem maskSliceAverage_sq_le {m t : ℕ} (ht : t ≤ m)
    (f : Finset (Fin m) → ℝ) :
    maskSliceAverage m t f ^ 2 ≤ maskSliceAverage m t (fun M => f M ^ 2) := by
  have hc : 0 < (m.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (powersetCard t (univ : Finset (Fin m))) f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one,
    card_powersetCard, card_univ, Fintype.card_fin] at h
  unfold maskSliceAverage
  rw [div_pow]
  calc
    _ ≤ ((∑ M ∈ powersetCard t (univ : Finset (Fin m)), f M ^ 2) *
        (m.choose t : ℝ)) / (m.choose t : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp

/-- For `n ≥ 4d` and `F` of degree at most `d`, `ε`-pseudo-randomness at size `d` bounds every
conditional second moment of size `2d` by `2^{10d} ε`. -/
theorem permCondSq_le_two_mul_of_pseudoRandomPerm {d n : ℕ} {ε : ℝ}
    {F : Equiv.Perm (Fin n) → ℝ} (hn : 4 * d ≤ n)
    (hF : F ∈ Slice.SymmetricGroup.permDegreeLE n d)
    (hpr : Slice.SymmetricGroup.IsPseudoRandomPerm d ε F)
    (S T : Slice.SymmetricGroup.OrderedTuple (2 * d) n) :
    Slice.SymmetricGroup.permCondSq F S T ≤ (2 : ℝ) ^ (10 * d) * ε := by
  classical
  let C := {C : Slice.SymmetricGroup.OrderedTuple (2 * d) n //
    ∀ a, C.1 a ∉ Finset.univ.image S.1}
  let P := permConstraintFiber S T
  let N : ℝ := (Fintype.card C : ℝ) * Fintype.card P
  let G : C → P → Finset (Fin (2 * d)) → ℝ :=
    fun b π M => F (π.1 * switchProduct S.1 b.1.1 M)
  let w : Fin (d + 1) → ℝ := fun i => |sliceLagrangeWeight d i|
  let W : ℝ := ∑ i, w i
  have hCcard : Fintype.card C = (n - 2 * d).descFactorial (2 * d) := by
    dsimp [C]
    rw [card_outside_orderedTuple, Finset.card_image_of_injective _ S.2]
    simp
  have hCpos : 0 < (Fintype.card C : ℝ) := by
    rw [hCcard]
    exact_mod_cast Nat.descFactorial_pos.mpr (show 2 * d ≤ n - 2 * d by omega)
  have hPpos : 0 < (Fintype.card P : ℝ) := by
    dsimp [P]
    rw [card_permConstraintFiber]
    positivity
  have hNpos : 0 < N := mul_pos hCpos hPpos
  have hε : 0 ≤ ε := by
    let E : Slice.SymmetricGroup.OrderedTuple 0 n :=
      ⟨Fin.elim0, Function.injective_of_subsingleton _⟩
    have h := permCondSq_le_of_pseudoRandomPerm (k := 0)
      (by omega) (by omega) hpr E E
    apply le_trans _ h
    rw [permCondSq_eq_permConstraintFiber_avg]
    positivity
  have hmean (M : Finset (Fin (2 * d))) (hM : d ≤ M.card) :
      (∑ b : C, ∑ π : P, G b π M ^ 2) / N ≤ (2 : ℝ) ^ (4 * d) * ε := by
    have hcond := permCondSq_le_of_pseudoRandomPerm
      (k := 2 * d - M.card) (by omega) (by omega) hpr
      (maskRetainedTuple M S) (maskRetainedTuple M T)
    have h := mean_switch_sq_le_of_permCondSq (by omega) M S T F hcond
    rw [show 2 * (2 * d) = 4 * d by omega] at h
    exact h
  have hslice (i : Fin (d + 1)) :
      (∑ b : C, ∑ π : P,
        maskSliceAverage (2 * d) (d + i.val) (G b π) ^ 2) / N ≤
          (2 : ℝ) ^ (4 * d) * ε := by
    let s := powersetCard (d + i.val) (univ : Finset (Fin (2 * d)))
    have ht : d + i.val ≤ 2 * d := by omega
    have hc : 0 < ((2 * d).choose (d + i.val) : ℝ) := by
      exact_mod_cast Nat.choose_pos ht
    calc
      _ ≤ (∑ b : C, ∑ π : P,
          maskSliceAverage (2 * d) (d + i.val) (fun M => G b π M ^ 2)) / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        apply Finset.sum_le_sum
        intro b hb
        apply Finset.sum_le_sum
        intro π hπ
        exact maskSliceAverage_sq_le ht (G b π)
      _ = (∑ M ∈ s, (∑ b : C, ∑ π : P, G b π M ^ 2) / N) /
          ((2 * d).choose (d + i.val) : ℝ) := by
        simp only [maskSliceAverage, div_eq_mul_inv, Finset.sum_mul]
        calc
          _ = ∑ b : C, ∑ M ∈ s, ∑ π : P,
              G b π M ^ 2 * ((2 * d).choose (d + i.val) : ℝ)⁻¹ * N⁻¹ := by
            apply Finset.sum_congr rfl
            intro b hb
            exact Finset.sum_comm
          _ = ∑ M ∈ s, ∑ b : C, ∑ π : P,
              G b π M ^ 2 * ((2 * d).choose (d + i.val) : ℝ)⁻¹ * N⁻¹ :=
            Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro M hM
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro π hπ
            ring
      _ ≤ (∑ M ∈ s, (2 : ℝ) ^ (4 * d) * ε) /
          ((2 * d).choose (d + i.val) : ℝ) := by
        apply div_le_div_of_nonneg_right _ hc.le
        apply Finset.sum_le_sum
        intro M hM
        have hcard : M.card = d + i.val := (Finset.mem_powersetCard.mp hM).2
        exact hmean M (by omega)
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, s, card_powersetCard, card_univ,
          Fintype.card_fin]
        field_simp
  have hpoint (b : C) (π : P) :
      F π.1 ^ 2 ≤ W * ∑ i, w i *
        maskSliceAverage (2 * d) (d + i.val) (G b π) ^ 2 := by
    apply perm_switch_value_sq_le_of_slice_values hF S.1 b.1.1 S.2 b.1.2
    intro i j hij
    exact b.2 j (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hij⟩)
  have hsource : (∑ b : C, ∑ π : P, F π.1 ^ 2) / N =
      Slice.SymmetricGroup.permCondSq F S T := by
    rw [permCondSq_eq_permConstraintFiber_avg]
    simp only [sum_const, nsmul_eq_mul, N]
    dsimp [P]
    field_simp
  have hw (i : Fin (d + 1)) : 0 ≤ w i := abs_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  have hWle : W ≤ (8 : ℝ) ^ d := sum_abs_sliceLagrangeWeight_le d
  calc
    Slice.SymmetricGroup.permCondSq F S T = (∑ b : C, ∑ π : P, F π.1 ^ 2) / N := hsource.symm
    _ ≤ (∑ b : C, ∑ π : P, W * ∑ i, w i *
        maskSliceAverage (2 * d) (d + i.val) (G b π) ^ 2) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun π _ => hpoint b π))
    _ = W * ∑ i, w i * ((∑ b : C, ∑ π : P,
        maskSliceAverage (2 * d) (d + i.val) (G b π) ^ 2) / N) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := (univ : Finset P))
        (t := (univ : Finset (Fin (d + 1))))]
      rw [Finset.sum_comm (s := (univ : Finset C))
        (t := (univ : Finset (Fin (d + 1))))]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro π hπ
      ring
    _ ≤ W * ∑ i, w i * ((2 : ℝ) ^ (4 * d) * ε) := by
      apply mul_le_mul_of_nonneg_left _ hW
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hslice i) (hw i))
    _ = W ^ 2 * ((2 : ℝ) ^ (4 * d) * ε) := by
      rw [← Finset.sum_mul]
      change W * (W * _) = _
      ring
    _ ≤ ((8 : ℝ) ^ d) ^ 2 * ((2 : ℝ) ^ (4 * d) * ε) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hWle 2)
        (mul_nonneg (by positivity) hε)
    _ = (2 : ℝ) ^ (10 * d) * ε := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega

/-- **Restriction amplification.** For `n ≥ 4d` and `F` of degree at most `d` that is
`ε`-pseudo-random at size `d`, every conditional second moment `permCondSq F S T` with
`|S| = |T| = k ≤ 2d` is at most `2^{10d} ε`. -/
theorem permCondSq_le_of_pseudoRandomPerm_amplified {k d n : ℕ} {ε : ℝ}
    {F : Equiv.Perm (Fin n) → ℝ} (hk : k ≤ 2 * d) (hn : 4 * d ≤ n)
    (hF : F ∈ Slice.SymmetricGroup.permDegreeLE n d)
    (hpr : Slice.SymmetricGroup.IsPseudoRandomPerm d ε F)
    (S T : Slice.SymmetricGroup.OrderedTuple k n) :
    Slice.SymmetricGroup.permCondSq F S T ≤ (2 : ℝ) ^ (10 * d) * ε := by
  have htwo : Slice.SymmetricGroup.IsPseudoRandomPerm (2 * d) ((2 : ℝ) ^ (10 * d) * ε) F := by
    intro R V
    exact permCondSq_le_two_mul_of_pseudoRandomPerm hn hF hpr R V
  exact permCondSq_le_of_pseudoRandomPerm hk (by omega) htwo S T

end
end Slice.SymmetricGroup
