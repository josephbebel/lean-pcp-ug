import Boolean.FiniteGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Abel

/-!
# Folding cleanup: an approximately folded labeling is close to an exactly folded one

Setting:

- `G` and `V` are finite additive commutative groups,
- `h : V →+ G` is an injective homomorphism; write `H := range h`,
- a function `F : G → V` is *exactly folded* if `F(x + h r) = F(x) + r` for all `x, r`.

If `F` satisfies the folding equation `F(x + h r) = F(x) + r` with probability `1 - η` over uniform
`x, r`, then the function `cleaned F`, which on each coset of `H` takes the most frequent value of
`s ↦ F(repr q + h s) - s` and extends it by folding, is exactly folded and disagrees with `F` with
probability at most `η` (`foldCleanup`).  The proof decomposes `G ≃ (G ⧸ H) × V` and compares, on
each coset, the folding acceptance probability with the mass of the mode.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

section

variable {G V : Type*}
variable [AddCommGroup G] [Fintype G]
variable [AddCommGroup V] [Fintype V] [DecidableEq V]

variable (h : V →+ G)

/-- The folding subgroup `H = range(h)`. -/
def foldingSubgroup (h : V →+ G) : AddSubgroup G := h.range

/-- A function is *exactly folded* (w.r.t. `h`) if translating by `h r` adds `r` to the value. -/
def ExactlyFolded (F : G → V) : Prop :=
  ∀ x r, F (x + h r) = F x + r

/-- The approximate folding *agreement probability*:
`Pr_{x,r}[F(x + h r) = F(x) + r]`. -/
noncomputable def foldingAgreement (F : G → V) : ℝ :=
  Probability.avg fun xr : G × V =>
    if F (xr.1 + h xr.2) = F xr.1 + xr.2 then (1 : ℝ) else 0

/-- Disagreement probability `Pr_x[F⋆(x) ≠ F(x)]`. -/
noncomputable def disagreeProb (Fstar F : G → V) : ℝ :=
  Probability.avg fun x : G => if Fstar x = F x then (0 : ℝ) else 1

/-- Agreement probability `Pr_x[F⋆(x) = F(x)]`. -/
noncomputable def agreeProb (Fstar F : G → V) : ℝ :=
  Probability.avg fun x : G => if Fstar x = F x then (1 : ℝ) else 0

omit [AddCommGroup V] [Fintype V] in
lemma disagreeProb_eq_one_sub_agreeProb (Fstar F : G → V) :
    disagreeProb (G := G) (V := V) Fstar F = 1 - agreeProb (G := G) (V := V) Fstar F := by
  classical
  unfold disagreeProb agreeProb Probability.avg
  have hN0 : (Fintype.card G : ℝ) ≠ 0 := by
    have hcard : Fintype.card G ≠ 0 := Fintype.card_ne_zero (α := G)
    intro h0
    exact hcard (Nat.cast_eq_zero.mp h0)
  let ind : G → ℝ := fun x => if Fstar x = F x then (1 : ℝ) else 0
  have hsum :
      (Finset.univ.sum fun x : G => if Fstar x = F x then (0 : ℝ) else 1)
        =
      Finset.univ.sum fun x : G => (1 : ℝ) - ind x := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    by_cases h : Fstar x = F x <;> simp [ind, h]
  -- Turn the sum of complements into a complement of sums.
  have hsum_sub :
      (Finset.univ.sum fun x : G => (1 : ℝ) - ind x)
        =
      (Finset.univ.sum fun _x : G => (1 : ℝ)) - Finset.univ.sum ind := by
    simpa [sub_eq_add_neg, ind] using
      (Finset.sum_sub_distrib (s := (Finset.univ : Finset G))
        (f := fun _x : G => (1 : ℝ)) (g := ind))
  rw [hsum, hsum_sub]
  rw [sub_div]
  have hconst :
      (Finset.univ.sum fun _x : G => (1 : ℝ)) / (Fintype.card G : ℝ) = 1 := by
    simp [Finset.sum_const, hN0]
  rw [hconst]

namespace FoldingCleanup

open Finset

variable {h}

/-- Count how often `a` takes the value `v`. -/
def countValue (a : V → V) (v : V) : ℕ :=
  ∑ t : V, if a t = v then 1 else 0

omit [AddCommGroup V] in
lemma countValue_le_card (a : V → V) (v : V) :
    countValue a v ≤ Fintype.card V := by
  classical
  -- Count is bounded by the total number of inputs.
  unfold countValue
  have hle : ∀ t : V, (if a t = v then 1 else 0) ≤ (1 : ℕ) := by
    intro t
    by_cases ht : a t = v
    · simp [ht]
    · simp [ht]
  calc
    (∑ t : V, if a t = v then 1 else 0)
        ≤ ∑ _t : V, (1 : ℕ) := by
            classical
            simpa using
              (Finset.sum_le_sum (s := (Finset.univ : Finset V)) (f := fun t => if a t = v then 1 else 0)
                (g := fun _t => (1 : ℕ)) (fun t _ => hle t))
    _ = Fintype.card V := by
            simp only [sum_const, card_univ, smul_eq_mul, mul_one]

/-- A (noncomputable) choice of a mode of `a`, i.e. a value achieving the maximal count. -/
noncomputable def mode (a : V → V) : V :=
  Classical.choose <|
    Finset.exists_mem_eq_sup (s := (Finset.univ : Finset V)) (h := Finset.univ_nonempty)
      (f := countValue a)

lemma mode_mem_univ (a : V → V) :
    mode (V := V) a ∈ (Finset.univ : Finset V) :=
  (Classical.choose_spec <|
      Finset.exists_mem_eq_sup (s := (Finset.univ : Finset V)) (h := Finset.univ_nonempty)
        (f := countValue a)).1

lemma countValue_mode_eq_sup (a : V → V) :
    countValue a (mode (V := V) a) = (Finset.univ : Finset V).sup (countValue a) :=
by
  have hspec :=
    (Classical.choose_spec <|
        Finset.exists_mem_eq_sup (s := (Finset.univ : Finset V)) (h := Finset.univ_nonempty)
          (f := countValue a))
  simpa [mode] using hspec.2.symm

lemma countValue_le_countValue_mode (a : V → V) (v : V) :
    countValue a v ≤ countValue a (mode (V := V) a) := by
  classical
  have hv : v ∈ (Finset.univ : Finset V) := by simp
  have : countValue a v ≤ (Finset.univ : Finset V).sup (countValue a) :=
    Finset.le_sup (s := (Finset.univ : Finset V)) (f := countValue a) hv
  simpa [countValue_mode_eq_sup (V := V) (a := a)] using this

/-- Representative for a coset in `G ⧸ range(h)`. -/
noncomputable def repr (q : G ⧸ foldingSubgroup (h := h)) : G :=
  Quotient.out q

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma mk_repr (q : G ⧸ foldingSubgroup (h := h)) :
    (QuotientAddGroup.mk (repr (h := h) q) : G ⧸ foldingSubgroup (h := h)) = q := by
  simp only [repr, Quotient.out_eq]

/-- Choose a preimage in `V` of an element known to lie in `range(h)`. -/
noncomputable def preimageOfMemRange (g : G) (hg : g ∈ foldingSubgroup (h := h)) : V :=
  Classical.choose hg

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma preimageOfMemRange_spec (g : G) (hg : g ∈ foldingSubgroup (h := h)) :
    h (preimageOfMemRange (h := h) g hg) = g :=
  Classical.choose_spec hg

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma preimageOfMemRange_eq_of_mem (hinj : Function.Injective h)
    (g : G) (hg₁ hg₂ : g ∈ foldingSubgroup (h := h)) :
    preimageOfMemRange (h := h) g hg₁ = preimageOfMemRange (h := h) g hg₂ := by
  apply hinj
  simp only [preimageOfMemRange_spec]

/-- The coordinate of `x` in its coset: the unique `s : V` such that
`x = repr(mk x) + h s`. -/
noncomputable def coord (x : G) : V := by
  classical
  let H : AddSubgroup G := foldingSubgroup (h := h)
  let q : G ⧸ H := QuotientAddGroup.mk x
  let x0 : G := repr (h := h) q
  have hx0 : (QuotientAddGroup.mk x0 : G ⧸ H) = q := mk_repr (h := h) q
  have hx : (QuotientAddGroup.mk x : G ⧸ H) = (QuotientAddGroup.mk x0 : G ⧸ H) := by
    simpa [q] using hx0.symm
  have hx_mem : x - x0 ∈ H := (QuotientAddGroup.eq_iff_sub_mem (N := H)).1 hx
  exact preimageOfMemRange (h := h) (x - x0) hx_mem

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma h_coord (x : G) :
    h (coord (h := h) x) =
      x - repr (h := h) (QuotientAddGroup.mk x : G ⧸ foldingSubgroup (h := h)) := by
  classical
  simp [coord, preimageOfMemRange_spec, foldingSubgroup, repr]

/-- The base value on the coset `q`: a most frequent value of `s ↦ F (repr q + h s) - s`. -/
noncomputable def cosetBase (F : G → V) (q : G ⧸ foldingSubgroup (h := h)) : V :=
  mode (V := V) fun s : V => F (repr (h := h) q + h s) - s

/-- The exactly folded function obtained from `F`: `x ↦ cosetBase F q + coord x`, where `q` is the
coset of `x`. -/
noncomputable def cleaned (F : G → V) : G → V :=
  fun x =>
    let q : G ⧸ foldingSubgroup (h := h) := QuotientAddGroup.mk x
    cosetBase (h := h) F q + coord (h := h) x

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma coord_eq_of_h (hinj : Function.Injective h) (x : G) (s : V)
    (hs : h s =
      x - repr (h := h) (QuotientAddGroup.mk x : G ⧸ foldingSubgroup (h := h))) :
    coord (h := h) x = s := by
  apply hinj
  rw [h_coord (h := h) x]
  simp only [hs]

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma mk_add_hr (x : G) (r : V) :
    (QuotientAddGroup.mk (x + h r) : G ⧸ foldingSubgroup (h := h)) =
      QuotientAddGroup.mk x := by
  classical
  let H : AddSubgroup G := foldingSubgroup (h := h)
  apply (QuotientAddGroup.eq_iff_sub_mem (N := H)).2
  -- `(x + h r) - x = h r ∈ range(h)`.
  have : (x + h r) - x = h r := by
    abel
  refine ?_
  refine ?_
  simp [H, foldingSubgroup, this]

omit [Fintype G] [Fintype V] [DecidableEq V] in
  lemma coord_add (hinj : Function.Injective h) (x : G) (r : V) :
      coord (h := h) (x + h r) = coord (h := h) x + r := by
    classical
    -- Compare `h` images and use injectivity.
    apply hinj
    have hx : (QuotientAddGroup.mk (x + h r) : G ⧸ foldingSubgroup (h := h)) =
        QuotientAddGroup.mk x := mk_add_hr (h := h) x r
    -- `repr` is equal on equal cosets.
    have hre :
        repr (h := h) (QuotientAddGroup.mk (x + h r) : G ⧸ foldingSubgroup (h := h)) =
          repr (h := h) (QuotientAddGroup.mk x : G ⧸ foldingSubgroup (h := h)) := by
      simp [hx]
    have h1 := h_coord (h := h) (x + h r)
    have h2 := h_coord (h := h) x
    rw [hre] at h1
    calc
      h (coord (h := h) (x + h r))
          = (x + h r) -
              repr (h := h) (QuotientAddGroup.mk x : G ⧸ foldingSubgroup (h := h)) := by
              simpa using h1
      _ = (x - repr (h := h) (QuotientAddGroup.mk x : G ⧸ foldingSubgroup (h := h))) + h r := by
              abel
      _ = h (coord (h := h) x) + h r := by
              simp [h2]
      _ = h (coord (h := h) x + r) := by
              simp [map_add]

  omit [Fintype G] in
  /-- The cleaned function is exactly folded. -/
  lemma cleaned_exactlyFolded (hinj : Function.Injective h) (F : G → V) :
      ExactlyFolded (h := h) (cleaned (h := h) F) := by
    intro x r
    classical
    unfold cleaned
    -- Same coset, same base.
    have hxq :
        (QuotientAddGroup.mk (x + h r) : G ⧸ foldingSubgroup (h := h)) =
          QuotientAddGroup.mk x := mk_add_hr (h := h) x r
    simp [hxq, coord_add (h := h) (hinj := hinj) x r, add_assoc]

  /-! ### Quantitative cleanup bound -/

  local notation "H" => foldingSubgroup (h := h)
  local notation "Q" => G ⧸ H
  local instance : Fintype Q := Fintype.ofFinite Q

  /-- The canonical decomposition equivalence `Q × V ≃ G`, using `repr` and `coord`. -/
  noncomputable def decompEquiv (hinj : Function.Injective h) : (Q × V) ≃ G where
    toFun qs := repr (h := h) qs.1 + h qs.2
    invFun x := (QuotientAddGroup.mk x, coord (h := h) x)
    left_inv qs := by
      classical
      rcases qs with ⟨q, s⟩
      -- First component.
      have hq :
          (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) = q := by
        -- `mk (repr q + h s) = mk (repr q) = q`.
        have : (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) =
            QuotientAddGroup.mk (repr (h := h) q) :=
          mk_add_hr (h := h) (x := repr (h := h) q) (r := s)
        simp [this, mk_repr (h := h) q]
      -- Second component.
      have hs :
          coord (h := h) (repr (h := h) q + h s) = s := by
        apply hinj
        have hcoord := h_coord (h := h) (x := repr (h := h) q + h s)
        have hre :
            repr (h := h) (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) = repr (h := h) q := by
          simp [hq]
        rw [hre] at hcoord
        -- Now `h(coord) = (repr q + h s) - repr q = h s`.
        have : (repr (h := h) q + h s) - repr (h := h) q = h s := by
          abel
        simpa [this] using hcoord
      ext
      · exact hq
      · exact hs
    right_inv x := by
      classical
      -- `repr(mk x) + h(coord x) = x` by the defining equation for `coord`.
      have hcoord := h_coord (h := h) (x := x)
      have : repr (h := h) (QuotientAddGroup.mk x : Q) + h (coord (h := h) x) = x := by
        rw [hcoord]
        abel
      simpa using this

  omit [Fintype G] [Fintype V] [DecidableEq V] in
  @[simp] lemma decompEquiv_apply (hinj : Function.Injective h) (qs : Q × V) :
      decompEquiv (h := h) hinj qs = repr (h := h) qs.1 + h qs.2 := rfl

  /-- Averaging over a product type factorizes. -/
  lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
      Probability.avg f = Probability.avg (fun a : α => Probability.avg (fun b : β => f (a, b))) := by
    classical
    unfold Probability.avg
    simp only [Fintype.card_prod]
    rw [Fintype.sum_prod_type]
    have hsumDiv :
        (∑ a : α, (∑ b : β, f (a, b)) / (Fintype.card β : ℝ))
          =
        (∑ a : α, ∑ b : β, f (a, b)) / (Fintype.card β : ℝ) := by
      simpa using
        (Finset.sum_div (s := (Finset.univ : Finset α))
            (f := fun a : α => (∑ b : β, f (a, b))) (a := (Fintype.card β : ℝ))).symm
    rw [hsumDiv]
    simp [div_div]
    rw [mul_comm (↑(Fintype.card β) : ℝ) (↑(Fintype.card α) : ℝ)]

  /-- Reindexing `Probability.avg` along an equivalence. -/
  lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
      Probability.avg f = Probability.avg (fun a : α => f (e a)) := by
    classical
    unfold Probability.avg
    have hsum : (∑ x : β, f x) = ∑ a : α, f (e a) := by
      simpa using (Equiv.sum_comp e (g := f)).symm
    have hcard : (Fintype.card β : ℝ) = (Fintype.card α : ℝ) := by
      have : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) := by
        simpa using congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr e)
      simpa using this.symm
    simp [hsum, hcard]

  /-- The coset function `a(s) = F(x0 + h s) - s`. -/
  noncomputable def aOnCoset (F : G → V) (q : Q) : V → V :=
    fun s => F (repr (h := h) q + h s) - s

  omit [Fintype G] in
  /-- On a fixed coset, acceptance of the folding equation is at most the mode mass. -/
  lemma coset_agreeProb_le_modeProb (F : G → V) (q : Q) :
      (Probability.avg fun sr : V × V =>
          if aOnCoset (h := h) F q (sr.1 + sr.2) = aOnCoset (h := h) F q sr.1 then (1 : ℝ) else 0)
        ≤
      (Probability.avg fun s : V =>
          if aOnCoset (h := h) F q s = cosetBase (h := h) F q then (1 : ℝ) else 0) := by
    classical
    let a : V → V := aOnCoset (h := h) F q
    let b : V := cosetBase (h := h) F q
    unfold Probability.avg
    -- The pair count is at most `|V|` times the mode count.
    have hsum :
        (∑ sr : V × V,
            if a (sr.1 + sr.2) = a sr.1 then (1 : ℝ) else 0)
          ≤ (Fintype.card V : ℝ) *
            ∑ s : V, if a s = b then (1 : ℝ) else 0 := by
      -- Rewrite the pair sum as an iterated sum.
      have :
          (∑ sr : V × V,
              if a (sr.1 + sr.2) = a sr.1 then (1 : ℝ) else 0)
            =
          ∑ s : V, ∑ r : V, if a (s + r) = a s then (1 : ℝ) else 0 := by
        simpa using (Fintype.sum_prod_type (fun sr : V × V =>
          if a (sr.1 + sr.2) = a sr.1 then (1 : ℝ) else 0))
      rw [this]
      -- Bound each inner sum by the mode count.
      have hinner (s : V) :
          (∑ r : V, if a (s + r) = a s then (1 : ℝ) else 0)
            ≤ ∑ r : V, if a r = b then (1 : ℝ) else 0 := by
        -- Reindex by `r ↦ s + r`.
        have hreindex :
            (∑ r : V, if a (s + r) = a s then (1 : ℝ) else 0)
              =
            ∑ t : V, if a t = a s then (1 : ℝ) else 0 := by
          have :=
            Fintype.sum_equiv (Equiv.addLeft s)
              (fun r : V => if a (s + r) = a s then (1 : ℝ) else 0)
              (fun t : V => if a t = a s then (1 : ℝ) else 0)
              (fun r => by
                simp
                rfl)
          simpa using this
        rw [hreindex]
        -- Compare counts using maximality of `b`.
        have hb : b = mode (V := V) a := by
          rfl
        have hcount : countValue (V := V) a (a s) ≤ countValue (V := V) a b := by
          simpa [hb] using countValue_le_countValue_mode (V := V) (a := a) (v := a s)
        have :
            (∑ t : V, if a t = a s then (1 : ℝ) else 0)
              ≤ ∑ t : V, if a t = b then (1 : ℝ) else 0 := by
          have : (countValue (V := V) a (a s) : ℝ) ≤ (countValue (V := V) a b : ℝ) := by
            exact (Nat.cast_le (α := ℝ)).2 hcount
          simpa [countValue] using this
        simpa using this
      calc
        (∑ s : V, ∑ r : V, if a (s + r) = a s then (1 : ℝ) else 0)
            ≤ ∑ s : V, (∑ r : V, if a r = b then (1 : ℝ) else 0) := by
                classical
                simpa using
                  (Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun s _ => hinner s))
        _ = (Fintype.card V : ℝ) * ∑ r : V, if a r = b then (1 : ℝ) else 0 := by
                simp
    -- divide by `|V × V| = |V|²`
    have hcard_prod : (Fintype.card (V × V) : ℝ) = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
      simp [Fintype.card_prod]
    have hN0 : (Fintype.card V : ℝ) ≠ 0 := by
      have hcard : Fintype.card V ≠ 0 := Fintype.card_ne_zero (α := V)
      intro h0
      exact hcard (Nat.cast_eq_zero.mp h0)
    have :
        (∑ sr : V × V,
            if a (sr.1 + sr.2) = a sr.1 then (1 : ℝ) else 0) / (Fintype.card (V × V) : ℝ)
          ≤ (∑ s : V, if a s = b then (1 : ℝ) else 0) / (Fintype.card V : ℝ) := by
      have hden : 0 ≤ (Fintype.card (V × V) : ℝ) := by
        exact Nat.cast_nonneg _
      have hdiv :
          (∑ sr : V × V,
              if a (sr.1 + sr.2) = a sr.1 then (1 : ℝ) else 0) / (Fintype.card (V × V) : ℝ)
            ≤ ((Fintype.card V : ℝ) * ∑ s : V, if a s = b then (1 : ℝ) else 0)
              / (Fintype.card (V × V) : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hden
      have hrewrite :
          ((Fintype.card V : ℝ) * ∑ s : V, if a s = b then (1 : ℝ) else 0) /
              (Fintype.card (V × V) : ℝ)
            =
          (∑ s : V, if a s = b then (1 : ℝ) else 0) / (Fintype.card V : ℝ) := by
        rw [hcard_prod]
        simp [mul_div_mul_left, hN0]
      calc
        (∑ sr : V × V, if a (sr.1 + sr.2) = a sr.1 then (1 : ℝ) else 0) /
              (Fintype.card (V × V) : ℝ)
            ≤ ((Fintype.card V : ℝ) * ∑ s : V, if a s = b then (1 : ℝ) else 0) /
                (Fintype.card (V × V) : ℝ) := hdiv
        _ = (∑ s : V, if a s = b then (1 : ℝ) else 0) / (Fintype.card V : ℝ) := hrewrite
    exact this

  /-! ### Fold-cleanup bound -/

  /-- If `f ≤ g` pointwise, then `Probability.avg f ≤ Probability.avg g`. -/
  lemma avg_le_avg {α : Type*} [Fintype α] (f g : α → ℝ) (hfg : ∀ a, f a ≤ g a) :
      Probability.avg f ≤ Probability.avg g := by
    classical
    unfold Probability.avg
    have hsum : (Finset.univ.sum f) ≤ Finset.univ.sum g := by
      refine Finset.sum_le_sum ?_
      intro a _ha
      exact hfg a
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

  /-- Per-coset agreement in the folding equation, written in terms of `aOnCoset`. -/
  noncomputable def cosetAgreeProb (F : G → V) (q : Q) : ℝ :=
    Probability.avg fun sr : V × V =>
      if aOnCoset (h := h) F q (sr.1 + sr.2) = aOnCoset (h := h) F q sr.1 then (1 : ℝ) else 0

  /-- Per-coset agreement with the cleaned (exactly folded) function. -/
  noncomputable def cosetModeProb (F : G → V) (q : Q) : ℝ :=
    Probability.avg fun s : V =>
      if aOnCoset (h := h) F q s = cosetBase (h := h) F q then (1 : ℝ) else 0

  omit [Fintype G] in
  lemma cosetAgreeProb_le_cosetModeProb (F : G → V) (q : Q) :
      cosetAgreeProb (h := h) F q ≤ cosetModeProb (h := h) F q :=
    coset_agreeProb_le_modeProb (h := h) (F := F) (q := q)

  omit [Fintype G] [Fintype V] [DecidableEq V] in
  lemma mk_repr_add (q : Q) (s : V) :
      (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) = q := by
    have hq :
        (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) =
          QuotientAddGroup.mk (repr (h := h) q) :=
      mk_add_hr (h := h) (x := repr (h := h) q) (r := s)
    simp [hq, mk_repr (h := h) q]

  omit [Fintype G] [Fintype V] [DecidableEq V] in
  lemma coord_repr_add (hinj : Function.Injective h) (q : Q) (s : V) :
      coord (h := h) (repr (h := h) q + h s) = s := by
    apply hinj
    have hcoord := h_coord (h := h) (x := repr (h := h) q + h s)
    have hq : (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) = q := mk_repr_add (h := h) q s
    have hre :
        repr (h := h) (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) = repr (h := h) q := by
      simp [hq]
    rw [hre] at hcoord
    have : (repr (h := h) q + h s) - repr (h := h) q = h s := by
      abel
    simp [this] at hcoord
    exact hcoord

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma aOnCoset_eq_iff (F : G → V) (q : Q) (s r : V) :
    aOnCoset (h := h) F q (s + r) = aOnCoset (h := h) F q s
      ↔ F (repr (h := h) q + h (s + r)) = F (repr (h := h) q + h s) + r := by
      classical
    constructor
    · intro hEq
      have hEq' := congrArg (fun t : V => t + (s + r)) hEq
      have hL :
          aOnCoset (h := h) F q (s + r) + (s + r) = F (repr (h := h) q + h (s + r)) := by
        unfold aOnCoset
        abel
      have hR :
          aOnCoset (h := h) F q s + (s + r) = F (repr (h := h) q + h s) + r := by
        unfold aOnCoset
        abel
      calc
        F (repr (h := h) q + h (s + r))
            = aOnCoset (h := h) F q (s + r) + (s + r) := by
                symm
                exact hL
        _ = aOnCoset (h := h) F q s + (s + r) := by
                simpa using hEq'
        _ = F (repr (h := h) q + h s) + r := hR
    · intro hEq
      have hEq' := congrArg (fun t : V => t - (s + r)) hEq
      have hL :
          F (repr (h := h) q + h (s + r)) - (s + r) = aOnCoset (h := h) F q (s + r) := by
        unfold aOnCoset
        simp
      have hR :
          (F (repr (h := h) q + h s) + r) - (s + r) = aOnCoset (h := h) F q s := by
        unfold aOnCoset
        abel
      calc
        aOnCoset (h := h) F q (s + r)
            = F (repr (h := h) q + h (s + r)) - (s + r) := by
                symm
                exact hL
        _ = (F (repr (h := h) q + h s) + r) - (s + r) := by
                simpa using hEq'
          _ = aOnCoset (h := h) F q s := hR

omit [Fintype G] [Fintype V] [DecidableEq V] in
lemma foldingEq_iff_aOnCosetEq (F : G → V) (q : Q) (s r : V) :
    (F ((repr (h := h) q + h s) + h r) = F (repr (h := h) q + h s) + r)
      ↔ aOnCoset (h := h) F q (s + r) = aOnCoset (h := h) F q s := by
      -- the `G`-form of the folding equation is the `aOnCoset` form
      have hx : (repr (h := h) q + h s) + h r = repr (h := h) q + h (s + r) := by
        simp [map_add]
        abel
      constructor
      · intro hEq
        have hEq' : F (repr (h := h) q + h (s + r)) = F (repr (h := h) q + h s) + r := by
          simpa [hx] using hEq
        exact (aOnCoset_eq_iff (h := h) (F := F) (q := q) (s := s) (r := r)).2 hEq'
      · intro hEq
        have hEq' :
            F (repr (h := h) q + h (s + r)) = F (repr (h := h) q + h s) + r :=
          (aOnCoset_eq_iff (h := h) (F := F) (q := q) (s := s) (r := r)).1 hEq
        simpa [hx] using hEq'

    lemma foldingAgreement_eq_avg_cosetAgreeProb (hinj : Function.Injective h) (F : G → V) :
        foldingAgreement (h := h) F = Probability.avg (fun q : Q => cosetAgreeProb (h := h) F q) := by
      classical
    -- Reindex `G × V` as `((Q × V) × V)` using `decompEquiv`.
    let g : G × V → ℝ :=
      fun xr =>
        if F (xr.1 + h xr.2) = F xr.1 + xr.2 then (1 : ℝ) else 0
    have hg : foldingAgreement (h := h) F = Probability.avg g := by
      simp [foldingAgreement, g]
    rw [hg]
    let e : ((Q × V) × V) ≃ (G × V) :=
      Equiv.prodCongr (decompEquiv (h := h) hinj) (Equiv.refl V)
    -- Pull back along the equivalence, then factor averages.
    rw [avg_equiv (e := e) (f := g)]
    -- First separate the last `V` coordinate.
    have h₁ :
        Probability.avg (fun y : (Q × V) × V => g (e y))
          =
        Probability.avg (fun qs : Q × V => Probability.avg (fun r : V => g (e (qs, r)))) := by
      simpa using (avg_prod (f := fun y : (Q × V) × V => g (e y)))
    rw [h₁]
    -- Then separate `Q × V` into `Q` and `V`.
    have h₂ :
        Probability.avg (fun qs : Q × V => Probability.avg (fun r : V => g (e (qs, r))))
          =
        Probability.avg (fun q : Q =>
          Probability.avg (fun s : V =>
            Probability.avg (fun r : V => g (e ((q, s), r))))) := by
      simpa using (avg_prod (f := fun qs : Q × V => Probability.avg (fun r : V => g (e (qs, r)))))
    rw [h₂]
      refine congrArg (fun t => Probability.avg t) ?_
      funext q
      have :
        (Probability.avg fun s : V =>
          Probability.avg fun r : V =>
            g (e ((q, s), r)))
            =
          cosetAgreeProb (h := h) F q := by
        -- Rewrite the nested average as an average over `V × V`.
        have hprod :
            Probability.avg (fun sr : V × V => g (e ((q, sr.1), sr.2)))
              =
            Probability.avg (fun s : V => Probability.avg (fun r : V => g (e ((q, s), r)))) := by
          simpa using (avg_prod (f := fun sr : V × V => g (e ((q, sr.1), sr.2))))
        -- Convert `g (e ...)` into the `aOnCoset`-form indicator.
        have hrewrite :
            (fun sr : V × V => g (e ((q, sr.1), sr.2)))
              =
            (fun sr : V × V =>
              if aOnCoset (h := h) F q (sr.1 + sr.2) = aOnCoset (h := h) F q sr.1 then (1 : ℝ) else 0) := by
          funext sr
          have hiff :
              (F ((repr (h := h) q + h sr.1) + h sr.2) = F (repr (h := h) q + h sr.1) + sr.2)
                ↔
              (aOnCoset (h := h) F q (sr.1 + sr.2) = aOnCoset (h := h) F q sr.1) := by
            simpa using
              (foldingEq_iff_aOnCosetEq (h := h) (F := F) (q := q) (s := sr.1) (r := sr.2))
          by_cases hfold :
              F ((repr (h := h) q + h sr.1) + h sr.2) = F (repr (h := h) q + h sr.1) + sr.2
          · have ha :
                aOnCoset (h := h) F q (sr.1 + sr.2) = aOnCoset (h := h) F q sr.1 :=
              (hiff.mp hfold)
            simp [g, e, decompEquiv_apply, hfold, ha]
          · have ha :
                aOnCoset (h := h) F q (sr.1 + sr.2) ≠ aOnCoset (h := h) F q sr.1 := by
              intro ha'
              exact hfold (hiff.mpr ha')
            simp [g, e, decompEquiv_apply, hfold, ha]
        unfold cosetAgreeProb
        rw [← hprod]
        exact congrArg Probability.avg hrewrite
      exact this

  lemma agreeProb_cleaned_eq_avg_cosetModeProb (hinj : Function.Injective h) (F : G → V) :
      agreeProb (cleaned (h := h) F) F = Probability.avg (fun q : Q => cosetModeProb (h := h) F q) := by
    classical
    -- Reindex `G` as `Q × V` using `decompEquiv`.
    let g : G → ℝ :=
      fun x => if cleaned (h := h) F x = F x then (1 : ℝ) else 0
    have hg : agreeProb (cleaned (h := h) F) F = Probability.avg g := by
      simp [agreeProb, g]
    rw [hg]
    let e : (Q × V) ≃ G := decompEquiv (h := h) hinj
    rw [avg_equiv (e := e) (f := g)]
    -- Separate `Q × V` into `Q` and `V`.
    have h₁ :
        Probability.avg (fun qs : Q × V => g (e qs))
          =
        Probability.avg (fun q : Q => Probability.avg (fun s : V => g (e (q, s)))) := by
      simpa using (avg_prod (f := fun qs : Q × V => g (e qs)))
    rw [h₁]
    -- Simplify the integrand on each coset and package as `cosetModeProb`.
    refine congrArg (fun t => Probability.avg t) ?_
    funext q
    have :
        (Probability.avg fun s : V => g (e (q, s)))
          =
        cosetModeProb (h := h) F q := by
      have hfun :
          (fun s : V => g (e (q, s)))
            =
          (fun s : V =>
            if aOnCoset (h := h) F q s = cosetBase (h := h) F q then (1 : ℝ) else 0) := by
        funext s
        have hmk : (QuotientAddGroup.mk (repr (h := h) q + h s) : Q) = q := mk_repr_add (h := h) q s
        have hcoord : coord (h := h) (repr (h := h) q + h s) = s :=
          coord_repr_add (h := h) (hinj := hinj) q s
        have hclean :
            cleaned (h := h) F (repr (h := h) q + h s) = cosetBase (h := h) F q + s := by
          unfold cleaned
          simp [hmk, hcoord]
        have hiff :
            cleaned (h := h) F (repr (h := h) q + h s) = F (repr (h := h) q + h s)
              ↔ aOnCoset (h := h) F q s = cosetBase (h := h) F q := by
          constructor
          · intro hEq
            have hEq' : cosetBase (h := h) F q + s = F (repr (h := h) q + h s) := by
              simpa [hclean] using hEq
            have hsub := congrArg (fun t : V => t - s) hEq'
            have : F (repr (h := h) q + h s) - s = cosetBase (h := h) F q := by
              simpa using hsub.symm
            simpa [aOnCoset] using this
          · intro hEq
            have hEq' : F (repr (h := h) q + h s) - s = cosetBase (h := h) F q := by
              simpa [aOnCoset] using hEq
            have hadd := congrArg (fun t : V => t + s) hEq'
            have : cosetBase (h := h) F q + s = F (repr (h := h) q + h s) := by
              simpa using hadd.symm
            simpa [hclean] using this
        by_cases hEq : cleaned (h := h) F (repr (h := h) q + h s) = F (repr (h := h) q + h s)
        · have ha : aOnCoset (h := h) F q s = cosetBase (h := h) F q := (hiff.mp hEq)
          simp [g, e, hEq, ha]
        · have ha : aOnCoset (h := h) F q s ≠ cosetBase (h := h) F q := by
            intro ha'
            exact hEq (hiff.mpr ha')
          simp [g, e, hEq, ha]
      have := congrArg Probability.avg hfun
      simpa [cosetModeProb] using this
    exact this

  /-- The cleaned function agrees with `F` at least as often as `F` satisfies the folding
  equation. -/
  theorem foldingAgreement_le_agreeProb_cleaned (hinj : Function.Injective h) (F : G → V) :
      foldingAgreement (h := h) F ≤ agreeProb (cleaned (h := h) F) F := by
    -- Reduce to a pointwise inequality on cosets.
    rw [foldingAgreement_eq_avg_cosetAgreeProb (h := h) (hinj := hinj) (F := F)]
    rw [agreeProb_cleaned_eq_avg_cosetModeProb (h := h) (hinj := hinj) (F := F)]
    refine avg_le_avg (f := fun q : Q => cosetAgreeProb (h := h) F q)
      (g := fun q : Q => cosetModeProb (h := h) F q) ?_
    intro q
    exact cosetAgreeProb_le_cosetModeProb (h := h) (F := F) q

  /-- Quantitative fold-cleanup: the cleaned function disagrees with `F` on at most
  `1 - foldingAgreement`. -/
  theorem disagreeProb_cleaned_le_one_sub_foldingAgreement (hinj : Function.Injective h) (F : G → V) :
      disagreeProb (cleaned (h := h) F) F ≤ 1 - foldingAgreement (h := h) F := by
    have hle : foldingAgreement (h := h) F ≤ agreeProb (cleaned (h := h) F) F :=
      foldingAgreement_le_agreeProb_cleaned (h := h) (hinj := hinj) (F := F)
    have hsub : 1 - agreeProb (cleaned (h := h) F) F ≤ 1 - foldingAgreement (h := h) F :=
      sub_le_sub_left hle 1
    simpa [disagreeProb_eq_one_sub_agreeProb] using hsub

  /-- Fold-cleanup lemma: if the folding equation holds with probability `≥ 1 - η`, then the cleaned
  (exactly folded) function disagrees with `F` on probability `≤ η`. -/
  theorem foldCleanup (hinj : Function.Injective h) (F : G → V) (η : ℝ)
      (hη : 1 - η ≤ foldingAgreement (h := h) F) :
      ∃ Fstar : G → V, ExactlyFolded (h := h) Fstar ∧ disagreeProb Fstar F ≤ η := by
    refine ⟨cleaned (h := h) F, cleaned_exactlyFolded (h := h) (hinj := hinj) (F := F), ?_⟩
    have hdis :
        disagreeProb (cleaned (h := h) F) F ≤ 1 - foldingAgreement (h := h) F :=
      disagreeProb_cleaned_le_one_sub_foldingAgreement (h := h) (hinj := hinj) (F := F)
    have hone :
        1 - foldingAgreement (h := h) F ≤ η := by
      have := sub_le_sub_left hη 1
      simpa [sub_sub, sub_self] using this
    exact le_trans hdis hone

end FoldingCleanup

end

end

end
end UniqueGames
