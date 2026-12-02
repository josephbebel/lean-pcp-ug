import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Probability.Average.Basic
import Slice.FKN.Multinomial

/-!
# The multislice: basic definitions

Reference: Yuval Filmus, *FKN theorem for the multislice, with applications*.

This file formalizes the multislice `U_κ` (§1, Preliminaries) and two of the three equivalent
notions of a "degree one" function from §2: the polynomial definition (Definition 2.2) and the
junta definition (Definition 2.4), together with their equivalence (Lemma 2.5) and the normal form
of Lemma 2.6. The spectral definition (Definition 2.1), which needs an isotypic decomposition of
the `S_n`-permutation module, is in `Slice.FKN.DegreeOne`.

## Main definitions

* `Multislice n c κ` — the multislice `U_κ`, functions `Fin n → Fin c` with `κ i` points of
  colour `i` for every `i`.
* `IsBalanced` — the `ρ`-balanced condition `κ i ≥ ρ n`.
* `permAction`, `transposeCoords` — the `S_n` action on the multislice by relabelling
  coordinates, and the two-coordinate swap `u ↦ u^{(j1 j2)}` used throughout §3–4.
* `coordIndicator j i` — the Boolean coordinate variable `x_{ji} = 1[u_j = i]`.
* `IsPolyDegreeOne`, `IsDictator`, `IsJuntaDegreeOne` — Definition 2.2, the dictator notion
  preceding Definition 2.4, and Definition 2.4 itself.

## Main results

* `Multislice.card` — the multinomial cardinality formula, obtained from the general fibre
  cardinality theorem `Slice.FKN.card_fiberFun`.
* `isJuntaDegreeOne_of_isPolyDegreeOne` / `isPolyDegreeOne_of_isJuntaDegreeOne` — the two
  directions of Lemma 2.5 (the converse via the closure lemmas `IsPolyDegreeOne.add`/`.smul`
  and `isPolyDegreeOne_sum`, which say that `IsPolyDegreeOne` is a submodule).
* `degreeOne_normalForm` — Lemma 2.6, by double-centering and the paper's swap argument,
  assuming `∑ i, κ i = n` and `0 < κ i` for every colour `i`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

/-! ## The multislice -/

/-- **The multislice `U_κ`.**

Given `n` points and `c` colours with target colour-class sizes `κ : Fin c → ℕ`, `Multislice n c κ`
is the type of colourings `u : Fin n → Fin c` such that exactly `κ i` points receive colour `i`,
for every colour `i`. Taking `c = 2` recovers the Johnson slice (`Slice`); taking `c = n`
with all `κ i = 1` recovers the symmetric group `S_n`.

Note that the sizes `κ i` need not be assumed to sum to `n`: if `∑ i, κ i ≠ n` the colour-class
constraints are jointly unsatisfiable (the fibres of `u` partition `Fin n`), so `Multislice n c κ`
is simply empty. -/
@[reducible] def Multislice (n c : ℕ) (κ : Fin c → ℕ) : Type :=
  {u : Fin n → Fin c // ∀ i : Fin c, (Finset.univ.filter (fun j => u j = i)).card = κ i}

namespace Multislice

variable {n c : ℕ} {κ : Fin c → ℕ}

instance instFintype : Fintype (Multislice n c κ) := by
  classical
  infer_instance

instance instDecidableEq : DecidableEq (Multislice n c κ) := by
  classical
  infer_instance

/-- **Multinomial cardinality of the multislice.** `|U_κ| = n! / ∏ᵢ (κ i)!`, stated in the
cross-multiplied form `|U_κ| · ∏ᵢ (κ i)! = n!` to avoid natural-number division. -/
theorem card (κsum : ∑ i, κ i = n) :
    Fintype.card (Multislice n c κ) * ∏ i, Nat.factorial (κ i) = Nat.factorial n := by
  classical
  -- `Multislice n c κ` is equivalent to `Slice.FKN.FiberFun (Fin n) (Fin c) Finset.univ κ`, whose
  -- constraint is the bounded quantifier `∀ i ∈ Finset.univ, …`; `card_fiberFun` gives the
  -- multinomial cardinality of that type.
  have hequiv : Multislice n c κ ≃ Slice.FKN.FiberFun (Fin n) (Fin c) Finset.univ κ :=
    Equiv.subtypeEquivRight (fun u =>
      ⟨fun h i _ => h i, fun h i => h i (Finset.mem_univ i)⟩)
  have hsum' : ∑ i ∈ (Finset.univ : Finset (Fin c)), κ i = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact κsum
  have hcard := Slice.FKN.card_fiberFun (Fin c) Finset.univ κ (Fin n) hsum'
  rw [Fintype.card_fin] at hcard
  rw [Fintype.card_congr hequiv]
  exact hcard

/-- A multislice whose prescribed fibre sizes sum to the domain size is nonempty. -/
theorem nonempty (κsum : ∑ i, κ i = n) : Nonempty (Multislice n c κ) := by
  rw [← Fintype.card_pos_iff]
  have hcard := card (κ := κ) κsum
  have hfactorial : 0 < Nat.factorial n := Nat.factorial_pos n
  have hproduct : 0 < Fintype.card (Multislice n c κ) * ∏ i, Nat.factorial (κ i) := by
    rw [hcard]
    exact hfactorial
  apply Nat.pos_of_ne_zero
  intro hzero
  simp [hzero] at hproduct

end Multislice

/-- The multislice is `ρ`-balanced if every colour class has size at least `ρ n`. -/
def IsBalanced (n c : ℕ) (κ : Fin c → ℕ) (ρ : ℝ) : Prop :=
  ∀ i : Fin c, ρ * (n : ℝ) ≤ (κ i : ℝ)

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The uniform-measure volume `vol(A) = |A| / |U_κ|` of a subset of the multislice. -/
def vol (A : Finset (Multislice n c κ)) : ℝ :=
  (A.card : ℝ) / (Fintype.card (Multislice n c κ) : ℝ)

/-- The squared distance from a real number to a finite set of reals (e.g. `dist(f, {0,1})`),
following the convention `distToSet x ∅ = 0`. -/
def distToSet (x : ℝ) (S : Finset ℝ) : ℝ := by
  classical
  exact if h : S.Nonempty then S.inf' h (fun y => |x - y|) else 0

/-- A function on the multislice is Boolean if it is `{0,1}`-valued. -/
def IsBooleanFun (f : Multislice n c κ → ℝ) : Prop := ∀ u, f u = 0 ∨ f u = 1

/-! ### The `S_n` action and the transposition-swap operation -/

/-- The action of a permutation `σ` of `Fin n` on the multislice, by relabelling coordinates:
`(u^σ)(j) = u(σ(j))`. This is well-defined because `σ` only permutes *which* point sees which
colour, so every colour class keeps the same size. -/
def permAction (σ : Equiv.Perm (Fin n)) (u : Multislice n c κ) : Multislice n c κ :=
  ⟨u.val ∘ σ, by
    classical
    intro i
    have himg : (Finset.univ.filter (fun j => (u.val ∘ σ) j = i))
        = (Finset.univ.filter (fun j => u.val j = i)).image σ.symm := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Function.comp]
      constructor
      · intro h
        exact ⟨σ j, h, by simp⟩
      · rintro ⟨k, hk, rfl⟩
        simpa using hk
    rw [himg, Finset.card_image_of_injective _ σ.symm.injective]
    exact u.property i⟩

@[simp] lemma permAction_one (u : Multislice n c κ) :
    permAction (1 : Equiv.Perm (Fin n)) u = u := by
  apply Subtype.ext
  funext j
  simp [permAction]

/-- **The transposition swap `u^{(j1 j2)}`** (§3): swap the colours seen at coordinates `j1` and
`j2`. This is the basic move underlying pairwise influence and expansion. -/
def transposeCoords (j1 j2 : Fin n) (u : Multislice n c κ) : Multislice n c κ :=
  permAction (Equiv.swap j1 j2) u

@[simp] lemma transposeCoords_self (j : Fin n) (u : Multislice n c κ) :
    transposeCoords j j u = u := by
  show permAction (Equiv.swap j j) u = u
  rw [Equiv.swap_self]
  exact permAction_one u

lemma transposeCoords_transposeCoords (j1 j2 : Fin n) (u : Multislice n c κ) :
    transposeCoords j1 j2 (transposeCoords j1 j2 u) = u := by
  apply Subtype.ext
  funext j
  simp [transposeCoords, permAction, Function.comp]

/-- Every colour with positive prescribed multiplicity occurs in every multislice point. -/
theorem exists_coord_of_pos (u : Multislice n c κ) (i : Fin c) (hi : 0 < κ i) :
    ∃ j : Fin n, u.val j = i := by
  have hcard : 0 < (Finset.univ.filter (fun j => u.val j = i)).card := by
    rw [u.property i]
    exact hi
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- With positive colour multiplicities, any two distinct coordinates can be prescribed two
distinct colours. This is the witness used in the swap argument for the normal form. -/
theorem exists_with_two_colours (hκsum : ∑ i, κ i = n) (hκpos : ∀ i, 0 < κ i)
    {j1 j2 : Fin n} (hj : j1 ≠ j2) {i1 i2 : Fin c} (hi : i1 ≠ i2) :
    ∃ u : Multislice n c κ, u.val j1 = i1 ∧ u.val j2 = i2 := by
  classical
  let u0 : Multislice n c κ := Classical.choice (Multislice.nonempty hκsum)
  obtain ⟨k1, hk1⟩ := exists_coord_of_pos u0 i1 (hκpos i1)
  let u1 := transposeCoords j1 k1 u0
  have hu1j1 : u1.val j1 = i1 := by
    simp [u1, transposeCoords, permAction, hk1, Equiv.swap_apply_left]
  obtain ⟨k2, hk2⟩ := exists_coord_of_pos u1 i2 (hκpos i2)
  have hk2j1 : k2 ≠ j1 := by
    intro heq
    subst k2
    exact hi (hu1j1.symm.trans hk2)
  let u2 := transposeCoords j2 k2 u1
  refine ⟨u2, ?_, ?_⟩
  · simp [u2, transposeCoords, permAction,
      Equiv.swap_apply_of_ne_of_ne hj (Ne.symm hk2j1), hu1j1]
  · simp [u2, transposeCoords, permAction, Equiv.swap_apply_left, hk2]

/-! ## Coordinate indicators, polynomial and junta degree one -/

/-- **The Boolean coordinate variable `x_{ji}`**: `1` if coordinate `j` has colour `i`, else `0`. -/
def coordIndicator (j : Fin n) (i : Fin c) (u : Multislice n c κ) : ℝ :=
  if u.val j = i then 1 else 0

@[simp] lemma sum_coordIndicator_colour (j : Fin n) (u : Multislice n c κ) :
    ∑ i : Fin c, coordIndicator j i u = 1 := by
  classical
  unfold coordIndicator
  simp

/-- **The defining colour-class-size identity**, restated as a sum of indicators:
`∑_j x_{ji} = κ_i`. -/
@[simp] lemma sum_coordIndicator_coord (i : Fin c) (u : Multislice n c κ) :
    ∑ j : Fin n, coordIndicator j i u = (κ i : ℝ) := by
  classical
  have h : (Finset.univ.filter (fun j => u.val j = i)).card = κ i := u.property i
  unfold coordIndicator
  rw [Finset.sum_boole]
  exact_mod_cast h

/-- A coefficient sum against all colour indicators at one coordinate evaluates the coefficient
at the colour carried by that coordinate. -/
@[simp] theorem sum_coeff_mul_coordIndicator (a : Fin c → ℝ) (j : Fin n)
    (u : Multislice n c κ) :
    ∑ i, a i * coordIndicator j i u = a (u.val j) := by
  simp [coordIndicator]

/-- Swapping two coordinates changes a degree-one coefficient evaluation by the corresponding
rectangular coefficient difference. -/
theorem coeffEval_sub_transpose (a : Fin n → Fin c → ℝ) (u : Multislice n c κ)
    {j1 j2 : Fin n} (hj : j1 ≠ j2) :
    (∑ j, a j (u.val j)) - ∑ j, a j ((transposeCoords j1 j2 u).val j) =
      a j1 (u.val j1) - a j1 (u.val j2) - a j2 (u.val j1) + a j2 (u.val j2) := by
  classical
  let rest : Finset (Fin n) := (Finset.univ.erase j1).erase j2
  have hj2mem : j2 ∈ Finset.univ.erase j1 :=
    Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j2⟩
  have hsplit (φ : Fin n → ℝ) :
      ∑ j, φ j = φ j1 + φ j2 + ∑ j ∈ rest, φ j := by
    dsimp [rest]
    rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ j1),
      ← Finset.add_sum_erase (Finset.univ.erase j1) φ hj2mem]
    ring
  have hrest :
      (∑ j ∈ rest, a j ((transposeCoords j1 j2 u).val j)) =
        ∑ j ∈ rest, a j (u.val j) := by
    apply Finset.sum_congr rfl
    intro j hjrest
    have hjne2 : j ≠ j2 := Finset.ne_of_mem_erase hjrest
    have hjmem1 : j ∈ Finset.univ.erase j1 := (Finset.mem_erase.mp hjrest).2
    have hjne1 : j ≠ j1 := Finset.ne_of_mem_erase hjmem1
    simp [transposeCoords, permAction, Equiv.swap_apply_of_ne_of_ne hjne1 hjne2]
  rw [hsplit (fun j => a j (u.val j)),
    hsplit (fun j => a j ((transposeCoords j1 j2 u).val j)), hrest]
  simp [transposeCoords, permAction, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- **Polynomial degree one** (Definition 2.2): `f` is an affine function of the coordinate
variables `x_{ji}`. -/
def IsPolyDegreeOne (f : Multislice n c κ → ℝ) : Prop :=
  ∃ (c0 : ℝ) (a : Fin n → Fin c → ℝ),
    f = fun u => c0 + ∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u

/-- **A dictator**: a function of at most one coordinate. Constant functions are included
explicitly, matching the paper's convention ("a dictator... also includes constant functions"). -/
def IsDictator (f : Multislice n c κ → ℝ) : Prop :=
  (∃ v : ℝ, f = fun _ => v) ∨ ∃ (j : Fin n) (h : Fin c → ℝ), f = fun u => h (u.val j)

/-- **Junta degree one** (Definition 2.4): `f` is a finite linear combination of dictators,
indexed by an arbitrary finite index type. -/
def IsJuntaDegreeOne (f : Multislice n c κ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (g : ι → Multislice n c κ → ℝ),
    (∀ t, IsDictator (g t)) ∧ f = fun u => ∑ t : ι, a t * g t u

/-- **Lemma 2.5, forward direction.** Every degree-one polynomial is a linear combination of the
`1 + n·c` dictators `1` and `x_{ji}` (`j ∈ [n]`, `i ∈ [c]`). -/
theorem isJuntaDegreeOne_of_isPolyDegreeOne {f : Multislice n c κ → ℝ}
    (hf : IsPolyDegreeOne f) : IsJuntaDegreeOne f := by
  classical
  obtain ⟨c0, a, rfl⟩ := hf
  refine ⟨Option (Fin n × Fin c), inferInstance,
    (fun t => match t with | none => c0 | some p => a p.1 p.2),
    (fun t => match t with | none => (fun _ => (1 : ℝ)) | some p => coordIndicator p.1 p.2),
    ?_, ?_⟩
  · rintro (_ | p)
    · exact Or.inl ⟨1, rfl⟩
    · refine Or.inr ⟨p.1, fun i' => if i' = p.2 then 1 else 0, ?_⟩
      funext u
      simp [coordIndicator]
  · funext u
    simp [Fintype.sum_option, Fintype.sum_prod_type]

/-- `IsPolyDegreeOne` contains the constants. -/
theorem isPolyDegreeOne_const (v : ℝ) :
    IsPolyDegreeOne (fun _ : Multislice n c κ => v) :=
  ⟨v, fun _ _ => 0, by funext u; simp⟩

/-- `IsPolyDegreeOne` is closed under addition. -/
theorem IsPolyDegreeOne.add {f g : Multislice n c κ → ℝ}
    (hf : IsPolyDegreeOne f) (hg : IsPolyDegreeOne g) :
    IsPolyDegreeOne (fun u => f u + g u) := by
  obtain ⟨c0, a, rfl⟩ := hf
  obtain ⟨d0, b, rfl⟩ := hg
  refine ⟨c0 + d0, fun j i => a j i + b j i, ?_⟩
  funext u
  have hsum : ∑ j : Fin n, ∑ i : Fin c, (a j i + b j i) * coordIndicator j i u
      = (∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u)
        + (∑ j : Fin n, ∑ i : Fin c, b j i * coordIndicator j i u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  show c0 + ∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u
      + (d0 + ∑ j : Fin n, ∑ i : Fin c, b j i * coordIndicator j i u)
      = c0 + d0 + ∑ j : Fin n, ∑ i : Fin c, (a j i + b j i) * coordIndicator j i u
  rw [hsum]; ring

/-- `IsPolyDegreeOne` is closed under scaling. -/
theorem IsPolyDegreeOne.smul (r : ℝ) {f : Multislice n c κ → ℝ} (hf : IsPolyDegreeOne f) :
    IsPolyDegreeOne (fun u => r * f u) := by
  obtain ⟨c0, a, rfl⟩ := hf
  refine ⟨r * c0, fun j i => r * a j i, ?_⟩
  funext u
  have hsum : r * ∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u
      = ∑ j : Fin n, ∑ i : Fin c, (r * a j i) * coordIndicator j i u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  show r * (c0 + ∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u)
      = r * c0 + ∑ j : Fin n, ∑ i : Fin c, (r * a j i) * coordIndicator j i u
  rw [← hsum]; ring

/-- `IsPolyDegreeOne` is closed under finite linear combinations. -/
theorem isPolyDegreeOne_sum {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (g : ι → Multislice n c κ → ℝ) (hg : ∀ t ∈ s, IsPolyDegreeOne (g t)) :
    IsPolyDegreeOne (fun u => ∑ t ∈ s, a t * g t u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyDegreeOne_const (0 : ℝ)
  | insert x s hx ih =>
      have hgx : IsPolyDegreeOne (g x) := hg x (Finset.mem_insert_self x s)
      have hrest : IsPolyDegreeOne (fun u => ∑ t ∈ s, a t * g t u) :=
        ih (fun t ht => hg t (Finset.mem_insert_of_mem ht))
      have hterm : IsPolyDegreeOne (fun u => a x * g x u) := hgx.smul (a x)
      have hsum := hterm.add hrest
      simpa [Finset.sum_insert hx] using hsum

/-- A single-coordinate dictator `u ↦ h(u_j)` is poly-degree-one: `h(u_j) = ∑_i h(i) x_{ji}`. -/
theorem isPolyDegreeOne_dictator (j : Fin n) (h : Fin c → ℝ) :
    IsPolyDegreeOne (fun u : Multislice n c κ => h (u.val j)) := by
  classical
  refine ⟨0, fun j' i => if j' = j then h i else 0, ?_⟩
  funext u
  show h (u.val j) = 0 +
      ∑ j' : Fin n, ∑ i : Fin c, (if j' = j then h i else 0) * coordIndicator j' i u
  rw [zero_add,
    Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
      (fun h' => absurd (Finset.mem_univ j) h')]
  simp [coordIndicator, mul_ite]

/-- **Lemma 2.5, converse direction.** A linear combination of (arbitrarily many,
arbitrarily placed) dictators has polynomial degree one: each dictator is itself poly-degree-one
(a constant, or `h(u_j) = ∑_i h(i) x_{ji}`), and `IsPolyDegreeOne` is closed under the finite
linear combination witnessing `IsJuntaDegreeOne`. -/
theorem isPolyDegreeOne_of_isJuntaDegreeOne {f : Multislice n c κ → ℝ}
    (hf : IsJuntaDegreeOne f) : IsPolyDegreeOne f := by
  classical
  obtain ⟨ι, _, a, g, hg, rfl⟩ := hf
  have hgpoly : ∀ t ∈ (Finset.univ : Finset ι), IsPolyDegreeOne (g t) := by
    intro t _
    rcases hg t with ⟨v, hv⟩ | ⟨j, h, hj⟩
    · rw [hv]; exact isPolyDegreeOne_const v
    · rw [hj]; exact isPolyDegreeOne_dictator j h
  exact isPolyDegreeOne_sum Finset.univ a g hgpoly

/-- **Lemma 2.5.** A function on the multislice has polynomial degree one iff it has junta
degree one. -/
theorem isPolyDegreeOne_iff_isJuntaDegreeOne {f : Multislice n c κ → ℝ} :
    IsPolyDegreeOne f ↔ IsJuntaDegreeOne f :=
  ⟨isJuntaDegreeOne_of_isPolyDegreeOne, isPolyDegreeOne_of_isJuntaDegreeOne⟩

/-- Following the paper (end of §2.3), a function on the multislice has **degree one** if it
satisfies any (equivalently, by `isPolyDegreeOne_iff_isJuntaDegreeOne`, all) of the equivalent
definitions. We take the polynomial definition as canonical. -/
def IsDegreeOne (f : Multislice n c κ → ℝ) : Prop := IsPolyDegreeOne f

/-- A **Boolean dictator**: a dictator taking only the values `0` and `1`. -/
def IsBooleanDictator (g : Multislice n c κ → ℝ) : Prop := IsDictator g ∧ IsBooleanFun g

/-! ## The normal form for degree-one functions -/

/-- The existence half of Lemma 2.6: double-centering any coefficient matrix gives row- and
column-zero coefficients without changing the represented function on the multislice. -/
theorem degreeOne_normalForm_exists (f : Multislice n c κ → ℝ) (hf : IsDegreeOne f)
    (hκsum : ∑ i, κ i = n) (hκpos : ∀ i, 0 < κ i) :
    ∃ p : ℝ × (Fin n → Fin c → ℝ),
      (∀ j, ∑ i, p.2 j i = 0) ∧ (∀ i, ∑ j, p.2 j i = 0) ∧
      f = fun u => p.1 + ∑ j : Fin n, ∑ i : Fin c, p.2 j i * coordIndicator j i u := by
  classical
  obtain ⟨c0, a, hfa⟩ := hf
  by_cases hc0 : c = 0
  · subst c
    have hn0 : n = 0 := by simpa using hκsum.symm
    subst n
    refine ⟨(c0, fun j => Fin.elim0 j), ?_, ?_, ?_⟩
    · exact fun j => Fin.elim0 j
    · exact fun i => Fin.elim0 i
    · rw [hfa]
      funext u
      simp
  · have hc : 0 < c := Nat.pos_of_ne_zero hc0
    let i0 : Fin c := ⟨0, hc⟩
    have hi0le : κ i0 ≤ ∑ i, κ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    have hsumpos : 0 < ∑ i, κ i := lt_of_lt_of_le (hκpos i0) hi0le
    have hn : 0 < n := by simpa [hκsum] using hsumpos
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    let rowMean : Fin n → ℝ := fun j => (∑ i, a j i) / (c : ℝ)
    let colMean : Fin c → ℝ := fun i => (∑ j, a j i) / (n : ℝ)
    let grandMean : ℝ := (∑ j, ∑ i, a j i) / ((n : ℝ) * (c : ℝ))
    let b : Fin n → Fin c → ℝ := fun j i =>
      a j i - rowMean j - colMean i + grandMean
    let c1 : ℝ := c0 + ∑ j, rowMean j + ∑ i, colMean i * (κ i : ℝ)
      - (n : ℝ) * grandMean
    refine ⟨(c1, b), ?_, ?_, ?_⟩
    · intro j
      have hcolsum : ∑ i, colMean i =
          (∑ j' : Fin n, ∑ i' : Fin c, a j' i') / (n : ℝ) := by
        dsimp [colMean]
        rw [← Finset.sum_div, Finset.sum_comm]
      dsimp [b, rowMean, colMean, grandMean]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hcolsum]
      field_simp [hcR, hnR]
      ring
    · intro i
      have hrowsum : ∑ j, rowMean j =
          (∑ j' : Fin n, ∑ i' : Fin c, a j' i') / (c : ℝ) := by
        dsimp [rowMean]
        rw [← Finset.sum_div]
      dsimp [b, rowMean, colMean, grandMean]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrowsum]
      field_simp [hcR, hnR]
      ring
    · rw [hfa]
      funext u
      have hrow :
          (∑ j : Fin n, ∑ i : Fin c, rowMean j * coordIndicator j i u)
            = ∑ j, rowMean j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, sum_coordIndicator_colour]
        ring
      have hcol :
          (∑ j : Fin n, ∑ i : Fin c, colMean i * coordIndicator j i u)
            = ∑ i, colMean i * (κ i : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, sum_coordIndicator_coord]
      have hgrand :
          (∑ j : Fin n, ∑ i : Fin c, grandMean * coordIndicator j i u)
            = (n : ℝ) * grandMean := by
        calc
          (∑ j : Fin n, ∑ i : Fin c, grandMean * coordIndicator j i u)
              = ∑ _j : Fin n, grandMean := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum, sum_coordIndicator_colour, mul_one]
          _ = (n : ℝ) * grandMean := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcentered :
          (∑ j : Fin n, ∑ i : Fin c, b j i * coordIndicator j i u)
            = (∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u)
              - ∑ j, rowMean j - ∑ i, colMean i * (κ i : ℝ)
              + (n : ℝ) * grandMean := by
        dsimp [b]
        conv_lhs =>
          enter [2, j, 2, i]
          rw [show (a j i - rowMean j - colMean i + grandMean) * coordIndicator j i u
              = a j i * coordIndicator j i u
                - rowMean j * coordIndicator j i u
                - colMean i * coordIndicator j i u
                + grandMean * coordIndicator j i u by ring]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hrow, hcol, hgrand]
      dsimp [c1]
      rw [hcentered]
      ring

/-- **Lemma 2.6 (normal form).** If `∑ i, κ i = n` and every `κ i` is positive, every degree-one
function on the multislice has a *unique* representation `f = c + ∑_j ∑_i c_{ji} x_{ji}` in which
the coefficients satisfy the two zero-sum side conditions `∑_i c_{ji} = 0` for every `j`, and
`∑_j c_{ji} = 0` for every `i`. -/
theorem degreeOne_normalForm (f : Multislice n c κ → ℝ) (hf : IsDegreeOne f)
    (hκsum : ∑ i, κ i = n) (hκpos : ∀ i, 0 < κ i) :
    ∃! p : ℝ × (Fin n → Fin c → ℝ),
      (∀ j, ∑ i, p.2 j i = 0) ∧ (∀ i, ∑ j, p.2 j i = 0) ∧
      f = fun u => p.1 + ∑ j : Fin n, ∑ i : Fin c, p.2 j i * coordIndicator j i u := by
  -- Existence is the double-centering construction in `degreeOne_normalForm_exists`.
  -- Uniqueness uses swaps of two colours at two coordinates. Positivity of every `κ i`
  -- and `∑ i, κ i = n` ensure that the required witness points lie in the multislice.
  -- Without positivity, uniqueness can fail: for `n = 2`, `κ = ![2, 0, 0]`, the rows
  -- `(1, -1, 0)` and `(-1, 1, 0)` give nonzero, doubly centered coefficients representing zero.
  classical
  obtain ⟨p, hp⟩ := degreeOne_normalForm_exists f hf hκsum hκpos
  refine ⟨p, hp, ?_⟩
  rintro q hq
  let d : Fin n → Fin c → ℝ := fun j i => q.2 j i - p.2 j i
  have hdrow (j : Fin n) : ∑ i, d j i = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, hq.1 j, hp.1 j, sub_self]
  have hdcol (i : Fin c) : ∑ j, d j i = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, hq.2.1 i, hp.2.1 i, sub_self]
  have hvalue (u : Multislice n c κ) :
      ∑ j, d j (u.val j) = p.1 - q.1 := by
    have heq := congrFun (hq.2.2.symm.trans hp.2.2) u
    simp only [sum_coeff_mul_coordIndicator] at heq
    dsimp [d]
    rw [Finset.sum_sub_distrib]
    linarith
  have hrect (j1 j2 : Fin n) (i1 i2 : Fin c) :
      d j1 i1 - d j1 i2 - d j2 i1 + d j2 i2 = 0 := by
    by_cases hj : j1 = j2
    · subst j2
      ring
    by_cases hi : i1 = i2
    · subst i2
      ring
    obtain ⟨u, hu1, hu2⟩ := exists_with_two_colours hκsum hκpos hj hi
    have hswap := coeffEval_sub_transpose d u hj
    have hzero :
        (∑ j, d j (u.val j)) -
            ∑ j, d j ((transposeCoords j1 j2 u).val j) = 0 := by
      rw [hvalue u, hvalue (transposeCoords j1 j2 u)]
      ring
    rw [hswap] at hzero
    simpa [hu1, hu2] using hzero
  have hcoeff : q.2 = p.2 := by
    funext j i
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hc : 0 < c := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hsame (i2 : Fin c) : d j i = d j i2 := by
      have hsum :
          ∑ j2 : Fin n, (d j i - d j i2 - d j2 i + d j2 i2) = 0 := by
        apply Finset.sum_eq_zero
        intro j2 _
        exact hrect j j2 i i2
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [hdcol i, hdcol i2] at hsum
      have hmul : (n : ℝ) * (d j i - d j i2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnR)
    have hrow := hdrow j
    have hsumconst : (∑ i2, d j i2) = ∑ _i2 : Fin c, d j i := by
      apply Finset.sum_congr rfl
      intro i2 _
      exact (hsame i2).symm
    rw [hsumconst] at hrow
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrow
    have hdji : d j i = 0 := (mul_eq_zero.mp hrow).resolve_left hcR
    exact sub_eq_zero.mp (by simpa [d] using hdji)
  have hconst : q.1 = p.1 := by
    let u : Multislice n c κ := Classical.choice (Multislice.nonempty hκsum)
    have heq := congrFun (hq.2.2.symm.trans hp.2.2) u
    rw [hcoeff] at heq
    linarith
  exact Prod.ext hconst hcoeff

end Slice.FKN
