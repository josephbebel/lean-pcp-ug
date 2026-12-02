import UniqueGames.DKKMS.Reduction.Weight
import Grassmann.Graph.ZoomWindow

/-!
# DKKMS Section 4.2: the edge distribution

The edge distribution of Dinur–Khot–Kindler–Minzer–Safra, *Towards a proof of the 2-to-1 Games
Conjecture?*, §4.2:

> 1. Choose a `k`-tuple `U ∈ 𝒰` uniformly at random and then construct `V` by, independently for
>    each `i`, keeping the equation `e_i` with probability `1-β` or a variable of it with
>    probability `β`.
> 2. Choose a random `L' ∈ Gr(X_V, ℓ-1)` and a random `L ∈ Gr(X_U, ℓ)` such that `L' ⊂ L`.
> 3. Output `(U,L), (V,L')`.

Stage 1's `β`-biased half is the weighted average `wexp` against `restrictionWeight`, from
`UniqueGames.DKKMS.Reduction.Weight`.  Stages 2 and 3 are uniform, and both range over zoom
windows (`Grassmann.Graph.ZoomWindow`): `Gr(X_V, ℓ-1)` is `Zoom[⊥, X_V]` and the `L`s containing a
given `L'` are `Zoom[L', X_U]`.  So the composite is a `wexp` over restrictions wrapping two
`Probability.avgOn`s.

This file also records `finrank_coordSpace`: `dim X_V = |V|`, which together with
`k ≤ |V| ≤ 3k` (`le_card_restrictVars`, `card_restrictVars_le`) makes the zoom windows nonempty for
`ℓ - 1 ≤ k`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

/-! ## The dimension of a coordinate subspace -/

/-- `X_V` is the space of functions on `V`, extended by zero. -/
def coordSpaceEquiv (V : Finset ι) : coordSpace (ι := ι) V ≃ₗ[F2] (V → F2) where
  toFun f := fun i => (f : Space ι) i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun i => if h : i ∈ V then g ⟨i, h⟩ else 0, by
    intro i hi
    exact dite_eq_right hi⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp only
    by_cases h : i ∈ V
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact ((mem_coordSpace.1 f.2) i h).symm
  right_inv g := by
    funext i
    exact dite_eq_left i.2

omit [Fintype ι] [DecidableEq E] in
/-- **`dim X_V = |V|`.** -/
theorem finrank_coordSpace (V : Finset ι) :
    Module.finrank F2 (coordSpace (ι := ι) V) = V.card := by
  rw [LinearEquiv.finrank_eq (coordSpaceEquiv V), Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-! ## The distribution -/

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Grassmann Boolean
open Classical in
/-- The two uniform stages: given a tuple `U` and the variable set `V` it restricts to, average
over `L' ∈ Gr(X_V, ℓ-1)` and then over the `L ∈ Gr(X_U, ℓ)` containing `L'`. -/
def subspaceExp (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (V : Finset ι)
    (f : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) : ℝ :=
  Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (coordSpace V)) fun Lp =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 (Space ι)) (inst.varSpace U)) fun L => f L Lp

/-- **The edge distribution rooted at a fixed tuple `U`.**  The `β`-biased choice of the variable
set, followed by the two uniform subspace choices. -/
def edgeExp (inst : ThreeLin ι E) (β : ℝ) (ell : ℕ) (U : Finset E)
    (f : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ) : ℝ :=
  wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
    subspaceExp inst ell U (restrictVars inst U (toRestriction U p)) f

/-! ## Basic properties -/

/-- Monotonicity of a uniform average over a finite set. -/
theorem avgOn_le_avgOn {α : Type*} [DecidableEq α] (s : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : Probability.avgOn s f ≤ Probability.avgOn s g := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, dite_eq_left hc]
  · rw [dite_eq_right hc, dite_eq_right hc]
    have hpos : (0 : ℝ) < (s.card : ℝ) := by
      have : 0 < s.card := Nat.pos_of_ne_zero hc
      exact_mod_cast this
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) hpos.le

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem subspaceExp_nonneg (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) (V : Finset ι)
    {f : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ}
    (hf : ∀ L Lp, 0 ≤ f L Lp) : 0 ≤ subspaceExp inst ell U V f := by
  classical
  refine Probability.avgOn_nonneg_of_nonneg _ _ ?_
  intro Lp _
  exact Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => hf L Lp

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem edgeExp_nonneg {inst : ThreeLin ι E} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (ell : ℕ)
    (U : Finset E) {f : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ}
    (hf : ∀ L Lp, 0 ≤ f L Lp) : 0 ≤ edgeExp inst β ell U f :=
  (isProbWeight_restrictionWeight h0 h1 U).wexp_nonneg fun _ _ =>
    subspaceExp_nonneg inst ell U _ hf

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Monotonicity in the integrand, inherited from both stages. -/
theorem edgeExp_le_edgeExp {inst : ThreeLin ι E} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (ell : ℕ)
    (U : Finset E) {f g : GrVertex ell (Space ι) → GrVertex (ell - 1) (Space ι) → ℝ}
    (hfg : ∀ L Lp, f L Lp ≤ g L Lp) :
    edgeExp inst β ell U f ≤ edgeExp inst β ell U g := by
  classical
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le_wexp ?_
  intro p _
  refine avgOn_le_avgOn _ ?_
  intro Lp _
  exact avgOn_le_avgOn _ fun L _ => hfg L Lp

end ThreeLin

end UniqueGames.DKKMS
