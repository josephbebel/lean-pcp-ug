import PCP.Dinur.LongCode.Tester
import Mathlib

/-!
# Folding by construction for the §7 long-code gadget

This file builds the folding-by-construction map from the folding paragraph of §7 of Dinur,
*The PCP theorem by gap amplification*: a map turning an *arbitrary* Boolean assignment `b` on
long-code positions into a word `foldedOf ψ b` that is always `Folded ψ`
(folded over true and over `ψ`), provided the local constraint `ψ` is
satisfiable (`∃ x, ψ x = true`).

## The construction

A `(true, ψ)`-folded word `A` is determined by its values on canonical
representatives, with a sign tracking true-folding.  Concretely, write
`g f := andPsi ψ f` (the `ψ`-supported part of `f`) and
`pc g := psiCompl ψ g = andPsi ψ (negInput g) = ψ ∧ ¬g`.  Then:

* `g` is invariant under `ψ`-folding (`andPsi` is idempotent in the `ψ` slot);
* `g (negInput f) = pc (g f)` (true-folding swaps `g ↔ pc g`).

So the unordered pair `{g f, pc (g f)}` is a true-fold pair that is invariant
under both folding operations.  Picking a canonical representative `rep` of the
pair (via a fixed injective `key : LongCodeInput s → ℕ` from `Fintype.equivFin`)
and a sign `sgn` recording which element of the pair `g f` is, we set
`foldedOf ψ b f := xor (sgn ψ f) (b (rep ψ f))`.  Then `rep` is invariant under both
folding operations and `sgn` flips under true-folding and is invariant under
`ψ`-folding, which gives `Folded ψ (foldedOf ψ b)` (`foldedOf_folded`).

When `ψ` is satisfiable the pairing `g ↔ pc g` is fixed-point-free on
`ψ`-supported functions, so `key (g f) ≠ key (pc (g f))` always, and the sign
`sgn` strictly flips under true-folding.  (For `ψ = ⊥` no folded word exists at
all, so the hypothesis `∃ x, ψ x = true` is necessary.)  Finally, `foldedOf ψ b` agrees with
`b` on canonical representatives (`foldedOf_eq_of_rep`).
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

variable {s : ℕ}

/-! ### Pointwise Bool identities for `andPsi` and `negInput` -/

/-- `andPsi` is idempotent in the `ψ` slot: `ψ ∧ (ψ ∧ f) = ψ ∧ f`. -/
theorem andPsi_idem (ψ f : LongCodeInput s) :
    andPsi ψ (andPsi ψ f) = andPsi ψ f := by
  funext x
  simp only [andPsi]
  cases ψ x <;> cases f x <;> rfl

/-- The `ψ`-complement of `g`: `pc ψ g := ψ ∧ ¬g`. -/
def psiCompl (ψ g : LongCodeInput s) : LongCodeInput s :=
  andPsi ψ (negInput g)

/-- True-folding swaps `g ↔ pc g` after taking the `ψ`-supported part:
`andPsi ψ (negInput f) = psiCompl ψ (andPsi ψ f)`, i.e.
`ψ ∧ ¬f = ψ ∧ ¬(ψ ∧ f)` pointwise. -/
theorem andPsi_negInput (ψ f : LongCodeInput s) :
    andPsi ψ (negInput f) = psiCompl ψ (andPsi ψ f) := by
  funext x
  simp only [psiCompl, andPsi, negInput]
  cases ψ x <;> cases f x <;> rfl

/-- `psiCompl ψ g` is always `ψ`-supported: `ψ ∧ (ψ ∧ ¬g) = ψ ∧ ¬g`. -/
theorem andPsi_psiCompl (ψ g : LongCodeInput s) :
    andPsi ψ (psiCompl ψ g) = psiCompl ψ g := by
  funext x
  simp only [psiCompl, andPsi, negInput]
  cases ψ x <;> cases g x <;> rfl

/-- On `ψ`-supported functions the `ψ`-complement is an involution:
if `andPsi ψ g = g` then `psiCompl ψ (psiCompl ψ g) = g`
(`ψ ∧ ¬(ψ ∧ ¬g) = ψ ∧ g = g` when `g ≤ ψ`). -/
theorem psiCompl_psiCompl {ψ g : LongCodeInput s} (hg : andPsi ψ g = g) :
    psiCompl ψ (psiCompl ψ g) = g := by
  funext x
  have hgx : (g x && ψ x) = g x := congrFun hg x
  simp only [psiCompl, andPsi, negInput]
  revert hgx
  cases hψ : ψ x <;> cases hgₓ : g x <;> simp

/-! ### The canonical key, representative, and sign -/

open Classical in
/-- A fixed injective encoding of long-code inputs into `ℕ`, used to pick a
canonical representative of each true-fold pair. -/
noncomputable def key (g : LongCodeInput s) : ℕ :=
  (Fintype.equivFin (LongCodeInput s) g).val

theorem key_injective : Function.Injective (key (s := s)) := by
  intro a b h
  have : Fintype.equivFin (LongCodeInput s) a = Fintype.equivFin (LongCodeInput s) b :=
    Fin.ext h
  exact (Fintype.equivFin (LongCodeInput s)).injective this

theorem key_eq_iff {a b : LongCodeInput s} : key a = key b ↔ a = b :=
  ⟨fun h => key_injective h, fun h => by rw [h]⟩

open Classical in
/-- The canonical representative of the true-fold pair of `f` (within the
`ψ`-supported functions): the `key`-smaller of `g := ψ ∧ f` and `pc g`. -/
noncomputable def rep (ψ f : LongCodeInput s) : LongCodeInput s :=
  let g := andPsi ψ f
  if key g ≤ key (psiCompl ψ g) then g else psiCompl ψ g

open Classical in
/-- The sign of `f`: `false` if `g := ψ ∧ f` is the canonical representative,
`true` if `pc g` is. -/
noncomputable def sgn (ψ f : LongCodeInput s) : Bool :=
  let g := andPsi ψ f
  if key g ≤ key (psiCompl ψ g) then false else true

open Classical in
/-- **Folding by construction.**  Turn an arbitrary raw assignment `b`
(`b : LongCodeWord s`, an arbitrary Boolean value at each long-code position)
into a word that is always folded over true and over `ψ` (for satisfiable `ψ`). -/
noncomputable def foldedOf (ψ : LongCodeInput s) (b : LongCodeWord s) :
    LongCodeWord s :=
  fun f => xor (sgn ψ f) (b (rep ψ f))

/-! ### Fixed-point-freeness of the pairing for satisfiable `ψ` -/

/-- If `g` is `ψ`-supported and equals its own `ψ`-complement, then `ψ = ⊥`.
(`g = ψ ∧ ¬g` forces `g = ⊥`, and then `pc ⊥ = ψ`, so `g = pc g` needs `ψ = ⊥`.) -/
theorem psi_eq_bot_of_eq_psiCompl {ψ g : LongCodeInput s}
    (hg : andPsi ψ g = g) (h : g = psiCompl ψ g) :
    ∀ x, ψ x = false := by
  intro x
  have hgx : (g x && ψ x) = g x := congrFun hg x
  have hx : g x = ((!(g x)) && ψ x) := congrFun h x
  -- combine the two pointwise equations
  revert hgx hx
  cases hψ : ψ x <;> cases hgₓ : g x <;> simp

/-- For satisfiable `ψ` the pairing `g ↔ pc g` is fixed-point-free on
`ψ`-supported functions: `g ≠ pc g`. -/
theorem ne_psiCompl_of_psi {ψ g : LongCodeInput s} (hψ : ∃ x, ψ x = true)
    (hg : andPsi ψ g = g) : g ≠ psiCompl ψ g := by
  intro h
  obtain ⟨x, hx⟩ := hψ
  have := psi_eq_bot_of_eq_psiCompl hg h x
  rw [hx] at this
  exact Bool.noConfusion this

/-- Therefore the keys differ: `key (ψ ∧ f) ≠ key (pc (ψ ∧ f))` for satisfiable `ψ`. -/
theorem key_ne_of_psi {ψ : LongCodeInput s} (hψ : ∃ x, ψ x = true)
    (f : LongCodeInput s) :
    key (andPsi ψ f) ≠ key (psiCompl ψ (andPsi ψ f)) := by
  intro h
  exact ne_psiCompl_of_psi hψ (andPsi_idem ψ f) (key_eq_iff.mp h)

/-! ### Behaviour of `rep`/`sgn` under the two folding operations -/

open Classical in
/-- Under `ψ`-folding, `g := ψ ∧ f` is unchanged (idempotence), so `rep` is
invariant. -/
theorem rep_andPsi (ψ f : LongCodeInput s) :
    rep ψ (andPsi ψ f) = rep ψ f := by
  simp only [rep, andPsi_idem]

open Classical in
/-- Under `ψ`-folding the sign is unchanged. -/
theorem sgn_andPsi (ψ f : LongCodeInput s) :
    sgn ψ (andPsi ψ f) = sgn ψ f := by
  simp only [sgn, andPsi_idem]

open Classical in
/-- Under true-folding (`negInput`), `rep` is invariant: the roles of `g` and
`pc g` swap but the unordered pair, hence the `key`-smaller element, is the same.
Requires satisfiability so the keys are distinct. -/
theorem rep_negInput {ψ : LongCodeInput s} (hψ : ∃ x, ψ x = true)
    (f : LongCodeInput s) :
    rep ψ (negInput f) = rep ψ f := by
  have hgsupp : andPsi ψ (andPsi ψ f) = andPsi ψ f := andPsi_idem ψ f
  have hswap : andPsi ψ (negInput f) = psiCompl ψ (andPsi ψ f) := andPsi_negInput ψ f
  have hpcpc : psiCompl ψ (psiCompl ψ (andPsi ψ f)) = andPsi ψ f :=
    psiCompl_psiCompl hgsupp
  have hkne : key (andPsi ψ f) ≠ key (psiCompl ψ (andPsi ψ f)) := key_ne_of_psi hψ f
  -- expand both `rep`s
  show (if key (andPsi ψ (negInput f)) ≤ key (psiCompl ψ (andPsi ψ (negInput f)))
        then andPsi ψ (negInput f) else psiCompl ψ (andPsi ψ (negInput f)))
      = (if key (andPsi ψ f) ≤ key (psiCompl ψ (andPsi ψ f))
        then andPsi ψ f else psiCompl ψ (andPsi ψ f))
  rw [hswap, hpcpc]
  by_cases hle : key (andPsi ψ f) ≤ key (psiCompl ψ (andPsi ψ f))
  · have hgt : ¬ key (psiCompl ψ (andPsi ψ f)) ≤ key (andPsi ψ f) := by
      intro hge
      exact hkne (le_antisymm hle hge)
    simp [hle, hgt]
  · have hge : key (psiCompl ψ (andPsi ψ f)) ≤ key (andPsi ψ f) := le_of_not_ge hle
    simp [hle, hge]

open Classical in
/-- Under true-folding the sign **flips**.  Requires satisfiability so the keys
are distinct. -/
theorem sgn_negInput {ψ : LongCodeInput s} (hψ : ∃ x, ψ x = true)
    (f : LongCodeInput s) :
    sgn ψ (negInput f) = ! sgn ψ f := by
  have hswap : andPsi ψ (negInput f) = psiCompl ψ (andPsi ψ f) := andPsi_negInput ψ f
  have hpcpc : psiCompl ψ (psiCompl ψ (andPsi ψ f)) = andPsi ψ f :=
    psiCompl_psiCompl (andPsi_idem ψ f)
  have hkne : key (andPsi ψ f) ≠ key (psiCompl ψ (andPsi ψ f)) := key_ne_of_psi hψ f
  show (if key (andPsi ψ (negInput f)) ≤ key (psiCompl ψ (andPsi ψ (negInput f)))
        then false else true)
      = ! (if key (andPsi ψ f) ≤ key (psiCompl ψ (andPsi ψ f)) then false else true)
  rw [hswap, hpcpc]
  by_cases hle : key (andPsi ψ f) ≤ key (psiCompl ψ (andPsi ψ f))
  · have hgt : ¬ key (psiCompl ψ (andPsi ψ f)) ≤ key (andPsi ψ f) := by
      intro hge
      exact hkne (le_antisymm hle hge)
    simp [hle, hgt]
  · have hge : key (psiCompl ψ (andPsi ψ f)) ≤ key (andPsi ψ f) := le_of_not_ge hle
    simp [hle, hge]

/-! ### The folding properties -/

/-- `foldedOf ψ b` is folded over `ψ`: `A f = A (ψ ∧ f)`. -/
theorem foldedOf_foldedPsi (ψ : LongCodeInput s) (b : LongCodeWord s) :
    FoldedPsi ψ (foldedOf ψ b) := by
  intro f
  simp only [foldedOf, sgn_andPsi, rep_andPsi]

/-- `foldedOf ψ b` is folded over true: `A (¬f) = ¬ A f`. -/
theorem foldedOf_foldedTrue {ψ : LongCodeInput s} (hψ : ∃ x, ψ x = true)
    (b : LongCodeWord s) :
    FoldedTrue (foldedOf ψ b) := by
  intro f
  simp only [foldedOf, sgn_negInput hψ, rep_negInput hψ]
  cases sgn ψ f <;> cases b (rep ψ f) <;> rfl

/-- **Folding by construction is folded.**  For every satisfiable local constraint `ψ`
(`∃ x, ψ x = true`) and every raw assignment `b`, the constructed word
`foldedOf ψ b` is `Folded ψ` (folded over true and over `ψ`). -/
theorem foldedOf_folded {ψ : LongCodeInput s} (hψ : ∃ x, ψ x = true)
    (b : LongCodeWord s) :
    Folded ψ (foldedOf ψ b) :=
  ⟨foldedOf_foldedTrue hψ b, foldedOf_foldedPsi ψ b⟩

/-! ### Faithfulness on canonical representatives

`foldedOf ψ b` agrees with the raw assignment `b` on every *canonical
representative* `f` — a `ψ`-supported input that is the `key`-smaller element of
its own true-fold pair (`sgn ψ f = false`, equivalently `rep ψ f = f`).  This
makes `foldedOf` a faithful "fill in the forced values" operation: it never
distorts `b` where folding leaves `b` free. -/

open Classical in
/-- On a canonical representative (`sgn ψ f = false` and `rep ψ f = f`),
`foldedOf ψ b` returns `b f` unchanged. -/
theorem foldedOf_eq_of_rep {ψ : LongCodeInput s} (b : LongCodeWord s)
    {f : LongCodeInput s} (hsgn : sgn ψ f = false) (hrep : rep ψ f = f) :
    foldedOf ψ b f = b f := by
  simp only [foldedOf, hsgn, hrep, Bool.false_xor]

/-- A `ψ`-supported input `g` that is the `key`-minimal element of its true-fold
pair is a canonical representative: `sgn ψ g = false` and `rep ψ g = g`. -/
theorem sgn_eq_false_rep_eq {ψ g : LongCodeInput s} (hg : andPsi ψ g = g)
    (hmin : key g ≤ key (psiCompl ψ g)) :
    sgn ψ g = false ∧ rep ψ g = g := by
  refine ⟨?_, ?_⟩
  · show (if key (andPsi ψ g) ≤ key (psiCompl ψ (andPsi ψ g)) then false else true)
        = false
    rw [hg]; simp [hmin]
  · show (if key (andPsi ψ g) ≤ key (psiCompl ψ (andPsi ψ g))
          then andPsi ψ g else psiCompl ψ (andPsi ψ g)) = g
    rw [hg]; simp [hmin]

end LongCode
end
end PCP.Dinur
