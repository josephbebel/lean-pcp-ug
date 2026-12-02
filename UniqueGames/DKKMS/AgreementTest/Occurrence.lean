import UniqueGames.DKKMS.AgreementTest.Assignment

/-!
# Occurrence, maximal pairs, and invariant assignments

This file contains the definitions of Sections 3.4–3.5 of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, on which the list-decoding bounds and
the main lemmas are stated.

* A **pair** `(g, W)` is a subspace `W ⊆ X` together with a linear function on it.
* `(g,W)` **`τ`-occurs** in `F` when `F[L] = g|_L` for at least a `τ_i` fraction of the
  `ℓ`-spaces `L ⊆ W`, where `i = codim W`; the `Q`-relative version (Definition (Q - List),
  §3.5) also conditions on `Q ⊆ L`. Both are the same average over a zoom window, with `Q = ⊥`
  recovering the absolute notion.
* A pair is **maximal** when it occurs and no strictly larger `W'` carrying an extension of `g`
  also occurs; `M^τ(F)` and `M_Q^τ(F)` are the sets of maximal pairs (Definition (List of maximal
  pairs), §3.4, and Definition (Q - List), §3.5).
* `F` is **`(H,h)`-invariant** (Definition (Invariant assignment), §3.5) when its values on each
  class `L + H` all come from restricting a single function on `L + H` respecting `(H,h)`.

The one substantive lemma is that every occurring pair extends to a maximal one
(`exists_maximal_extension`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Pairs -/

/-- A pair `(g, W)`: a subspace together with a linear function on it. The lists of maximal
pairs of §3.4–3.5 consist of these. -/
structure Pair (V : Type u) [AddCommGroup V] [Module F2 V] where
  /-- The subspace. -/
  W : Submodule F2 V
  /-- The linear function on it. -/
  g : LocalFun W

/-- `p'` extends `p`: its subspace is larger and its function restricts to `p`'s. -/
def Extends (p p' : Pair V) : Prop :=
  ∃ h : p.W ≤ p'.W, resLE h p'.g = p.g

/-- `p'` strictly extends `p`. -/
def StrictlyExtends (p p' : Pair V) : Prop :=
  p.W < p'.W ∧ Extends p p'

theorem Extends.refl (p : Pair V) : Extends p p :=
  ⟨le_refl _, resLE_rfl _⟩

theorem Extends.trans {p p' p'' : Pair V} (h₁ : Extends p p') (h₂ : Extends p' p'') :
    Extends p p'' := by
  obtain ⟨hle₁, hg₁⟩ := h₁
  obtain ⟨hle₂, hg₂⟩ := h₂
  refine ⟨hle₁.trans hle₂, ?_⟩
  rw [← resLE_trans hle₁ hle₂, hg₂, hg₁]

/-! ## Occurrence -/

variable [Finite V] {ell : ℕ}

open Boolean Grassmann
open Classical in
/-- The `{0,1}`-indicator that the table agrees with `g` on `L`, i.e. that `F[L] = g|_L`.  It is
`0` unless `L ⊆ W`, which is automatic inside the zoom windows below. -/
def agreesWith (F : Assignment ell V) (p : Pair V) (L : GrVertex ell V) : ℝ :=
  if h : (L : Submodule F2 V) ≤ p.W then (if F L = resLE h p.g then (1 : ℝ) else 0) else 0

/-- The agreement rate of `F` with the pair `p` inside the zoom window `Zoom[Q, p.W]`. With
`Q = ⊥` this is the paper's `Pr_{L ∈ Gr(W,ℓ)}[F[L] = g|_L]`; for general `Q` it is the
conditional probability `Pr_{Q ⊆ L ⊆ W}[F[L] = g|_L]` of Definition (Q - List). -/
def agrWith (F : Assignment ell V) (Q : Submodule F2 V) (p : Pair V) : ℝ :=
  Probability.avgOn (zoom ell Q p.W) (agreesWith F p)

/-- **`τ`-occurrence relative to a zoom-in `Q`** (Definition (Q - List), §3.5):
`τ_{codim W} ≤ agrWith F Q p`. -/
def OccursQ (F : Assignment ell V) (τ : ℕ → ℝ) (Q : Submodule F2 V) (p : Pair V) : Prop :=
  τ (submoduleCodim p.W) ≤ agrWith F Q p

/-- **`τ`-occurrence** (§3.4), the case `Q = ⊥` of `OccursQ`. -/
def Occurs (F : Assignment ell V) (τ : ℕ → ℝ) (p : Pair V) : Prop :=
  OccursQ F τ (⊥ : Submodule F2 V) p

/-! ## Maximal pairs and the `M`-lists -/

/-- A pair is maximal for `F` and `τ` relative to `Q` when it occurs and no strict extension
does. -/
def MaximalQ (F : Assignment ell V) (τ : ℕ → ℝ) (Q : Submodule F2 V) (p : Pair V) : Prop :=
  OccursQ F τ Q p ∧ ∀ p', StrictlyExtends p p' → ¬ OccursQ F τ Q p'

/-- **Definition (Q - List)**, §3.5: the `Q`-list `M_Q^τ(F)` of maximal pairs relative to `Q`. -/
def QList (F : Assignment ell V) (τ : ℕ → ℝ) (Q : Submodule F2 V) : Set (Pair V) :=
  {p | MaximalQ F τ Q p}

/-- **Definition (List of maximal pairs)**, §3.4: the list `M^τ(F)`, the case `Q = ⊥`. -/
def MList (F : Assignment ell V) (τ : ℕ → ℝ) : Set (Pair V) :=
  QList F τ (⊥ : Submodule F2 V)

/-! ## Occurrence upgrades to maximal occurrence -/

variable [Module.Finite F2 V]

/-- Any occurring pair is extended by a maximal one.  The induction is on the codimension of
`W`, which strictly drops along a strict extension. -/
theorem exists_maximal_extension (F : Assignment ell V) (τ : ℕ → ℝ) (Q : Submodule F2 V)
    (p : Pair V) (hp : OccursQ F τ Q p) :
    ∃ p', Extends p p' ∧ MaximalQ F τ Q p' := by
  classical
  -- strong induction on the codimension of `p.W`
  generalize hn : Module.finrank F2 V - Module.finrank F2 p.W = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hmax : ∀ p', StrictlyExtends p p' → ¬ OccursQ F τ Q p'
    · exact ⟨p, Extends.refl p, hp, hmax⟩
    · push Not at hmax
      obtain ⟨p', hlt, hocc⟩ := hmax
      have hrank : Module.finrank F2 p.W < Module.finrank F2 p'.W :=
        Submodule.finrank_lt_finrank_of_lt hlt.1
      have hle : Module.finrank F2 p'.W ≤ Module.finrank F2 V := Submodule.finrank_le _
      obtain ⟨p'', hext, hmaxp⟩ :=
        ih (Module.finrank F2 V - Module.finrank F2 p'.W) (by omega) p' hocc rfl
      exact ⟨p'', hlt.2.trans hext, hmaxp⟩

/-! ## Invariant assignments -/

/-- **Definition (Invariant assignment)**, §3.5. `F` is `(H,h)`-invariant when, for every class
`K = L + H` with `L ∩ H = {0}`, a single linear function on `K` respecting `(H,h)` computes
`F` on every `L'` with `L' + H = K`. -/
def IsInvariant (F : Assignment ell V) (sc : SideCondition V) : Prop :=
  ∀ L : GrVertex ell V, (L : Submodule F2 V) ⊓ sc.H = ⊥ →
    ∃ f : LocalFun ((L : Submodule F2 V) ⊔ sc.H),
      resLE (le_sup_right : sc.H ≤ (L : Submodule F2 V) ⊔ sc.H) f = sc.h ∧
      ∀ (L' : GrVertex ell V)
        (hL' : (L' : Submodule F2 V) ⊔ sc.H = (L : Submodule F2 V) ⊔ sc.H),
        F L' = resLE (hL' ▸ (le_sup_left : (L' : Submodule F2 V) ≤
          (L' : Submodule F2 V) ⊔ sc.H)) f

omit [Finite V] [Module.Finite F2 V] in
/-- The table of a global linear function respecting a side condition is invariant for it. -/
theorem isInvariant_globalAssignment (g : V →ₗ[F2] F2) (sc : SideCondition V)
    (hg : globalRes g sc.H = sc.h) :
    IsInvariant (globalAssignment (ell := ell) g) sc := by
  intro L _
  refine ⟨globalRes g ((L : Submodule F2 V) ⊔ sc.H), by rw [resLE_globalRes, hg], ?_⟩
  intro L' hL'
  rw [resLE_globalRes]
  rfl

end UniqueGames.DKKMS
