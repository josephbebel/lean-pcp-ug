import Grassmann.EKL.Switching.FibreCount

/-!
# The switching count

The counting step after the switching proposition of Ellis–Kindler–Lifshitz, *An analogue of
Bonami's lemma for functions on spaces of linear maps* (EKL): a sum of a nonnegative function `G`
over triples `(V₂, W₂, X)`, evaluated at the map `Y : S → V ⧸ R` that each triple induces, is at
most `q^{3d(i+j+k)} ∑_Y G Y` when `dim R + codim S + k ≤ d` (`switching_aggregate_weighted_sum_le`).
The triples are grouped by `Y` through an explicit equivalence with the sigma type of the fibres
`switchingFibre`, whose sizes are bounded by `switchingFibre_card_le`; no property of `G` beyond
nonnegativity is used.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance switchingAggregateFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance switchingAggregateFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance switchingAggregateFintypeSubmoduleV : Fintype (Submodule K V) :=
  Fintype.ofFinite _
local instance switchingAggregateFintypeSubmoduleW : Fintype (Submodule K W) :=
  Fintype.ofFinite _
local instance switchingAggregateFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance switchingAggregateFiniteSubmodule : Finite (Q : Submodule K W) :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance switchingAggregateFiniteHom (E F : Type*) [AddCommGroup E]
    [Module K E] [Finite E] [AddCommGroup F] [Module K F] [Finite F] :
    Finite (E →ₗ[K] F) :=
  Finite.of_injective (fun f : E →ₗ[K] F => (f : E → F)) DFunLike.coe_injective
local instance switchingAggregateFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) := inferInstance
local instance switchingAggregateFiniteY (R : Submodule K V) (S : Submodule K W) :
    Finite (S →ₗ[K] (V ⧸ R)) := inferInstance
local instance switchingAggregateFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance switchingAggregateFintypeY (R : Submodule K V) (S : Submodule K W) :
    Fintype (S →ₗ[K] (V ⧸ R)) := Fintype.ofFinite _

/-- The triples `(V₂, W₂, X)` with `V₂ ≤ R` of dimension `i`, `S ≤ W₂` of codimension `j`, and
`X : W₂ → V ⧸ V₂` of rank `k` whose image meets `R ⧸ V₂` trivially and whose kernel together with
`S` spans `W₂`: the fibres `switchingFibre R S Y i j k` without the condition on `Y`. -/
def switchingSourceIndex (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ) : Type _ :=
  Σ P : {P : Submodule K V // P ≤ R ∧ Module.finrank K P = i},
    Σ Q : {Q : Submodule K W // S ≤ Q ∧ Module.finrank K (W ⧸ Q) = j},
      {X : Q.1 →ₗ[K] (V ⧸ P.1) //
        Module.finrank K (LinearMap.range X) = k ∧
        LinearMap.range X ⊓ R.map P.1.mkQ = ⊥ ∧
        S.comap Q.1.subtype ⊔ LinearMap.ker X = ⊤}

local instance switchingAggregateFiniteFibre (R : Submodule K V) (S : Submodule K W)
    (Y : S →ₗ[K] (V ⧸ R)) (i j k : ℕ) :
    Finite (switchingFibre R S Y i j k) := by
  dsimp [switchingFibre]
  infer_instance
local instance switchingAggregateFintypeFibre (R : Submodule K V) (S : Submodule K W)
    (Y : S →ₗ[K] (V ⧸ R)) (i j k : ℕ) :
    Fintype (switchingFibre R S Y i j k) := by
  dsimp [switchingFibre]
  infer_instance
local instance switchingAggregateFintypeSource (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ) : Fintype (switchingSourceIndex R S i j k) := by
  dsimp [switchingSourceIndex]
  infer_instance

/-- The map `S → V ⧸ R` induced by a triple `(V₂, W₂, X)`: `X` restricted to `S` and composed with
`V ⧸ V₂ → V ⧸ R`. -/
def switchingSourceComposite (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ)
    (z : switchingSourceIndex R S i j k) : S →ₗ[K] (V ⧸ R) :=
  (Submodule.factor z.1.2.1).comp
    (z.2.2.1.comp (Submodule.inclusion z.2.1.2.1))

/-- Grouping the triples by their induced map: `switchingSourceIndex` is equivalent to the sigma
type of the fibres `switchingFibre R S Y` over `Y : S → V ⧸ R`. -/
def switchingSourceToTarget (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ) : switchingSourceIndex R S i j k ≃
      Σ Y : S →ₗ[K] (V ⧸ R), switchingFibre R S Y i j k := by
  let forward : switchingSourceIndex R S i j k →
      Σ Y : S →ₗ[K] (V ⧸ R), switchingFibre R S Y i j k := fun z =>
    ⟨switchingSourceComposite R S i j k z,
      z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1,
      z.2.2.2.2.2, rfl⟩
  let backward : (Σ Y : S →ₗ[K] (V ⧸ R), switchingFibre R S Y i j k) →
      switchingSourceIndex R S i j k := fun z =>
    ⟨z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1,
      z.2.2.2.2.2.1, z.2.2.2.2.2.2.1⟩
  have hleft : Function.LeftInverse backward forward := by
    intro z
    rcases z with ⟨P, ⟨Q, ⟨X, hX⟩⟩⟩
    rfl
  have hright : Function.RightInverse backward forward := by
    intro z
    rcases z with ⟨Y, ⟨P, ⟨Q, ⟨X, hrank, hdisj, hsup, hY⟩⟩⟩⟩
    cases hY
    rfl
  exact Equiv.ofBijective forward ⟨hleft.injective, by
    intro z
    exact ⟨backward z, hright z⟩⟩

/-- For nonnegative `G` and `dim R + codim S + k ≤ d`, the sum of `G` over the induced maps of all
triples in `switchingSourceIndex R S i j k` is at most `q^{3d(i+j+k)} ∑_Y G Y`. -/
theorem switching_aggregate_weighted_sum_le
    (R : Submodule K V) (S : Submodule K W) (i j k d : ℕ)
    (hsize : Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d)
    (G : (S →ₗ[K] (V ⧸ R)) → ℝ)
    (hG : ∀ Y, 0 ≤ G Y) :
    (∑ z : switchingSourceIndex R S i j k,
      G (switchingSourceComposite R S i j k z)) ≤
      (Nat.card K : ℝ) ^ (3 * d * (i + j + k)) *
        ∑ Y : S →ₗ[K] (V ⧸ R), G Y := by
  classical
  let e := switchingSourceToTarget R S i j k
  have hgroup :
      (∑ z : switchingSourceIndex R S i j k,
        G (switchingSourceComposite R S i j k z)) =
        ∑ z : (Σ Y : S →ₗ[K] (V ⧸ R), switchingFibre R S Y i j k), G z.1 := by
    exact Fintype.sum_equiv e (fun z => G (switchingSourceComposite R S i j k z))
      (fun z => G z.1) (by
        intro z
        dsimp [e, switchingSourceToTarget]
        rfl)
  rw [hgroup, Fintype.sum_sigma]
  calc
    (∑ Y : S →ₗ[K] (V ⧸ R),
      ∑ x : switchingFibre R S Y i j k, G Y) ≤
        ∑ Y : S →ₗ[K] (V ⧸ R),
          (Nat.card K : ℝ) ^ (3 * d * (i + j + k)) * G Y := by
      apply Finset.sum_le_sum
      intro Y hY
      have hcard := switchingFibre_card_le R S Y i j k d hsize
      have hcard' : (Fintype.card (switchingFibre R S Y i j k) : ℝ) ≤
          (Nat.card K : ℝ) ^ (3 * d * (i + j + k)) := by
        rw [Nat.card_eq_fintype_card] at hcard
        exact_mod_cast hcard
      calc
        ∑ x : switchingFibre R S Y i j k, G Y =
            (Fintype.card (switchingFibre R S Y i j k) : ℝ) * G Y := by
          simp
        _ ≤ (Nat.card K : ℝ) ^ (3 * d * (i + j + k)) * G Y := by
          exact mul_le_mul_of_nonneg_right hcard' (hG Y)
    _ = (Nat.card K : ℝ) ^ (3 * d * (i + j + k)) *
        ∑ Y : S →ₗ[K] (V ⧸ R), G Y := by
      rw [Finset.mul_sum]

end Grassmann.EKL
