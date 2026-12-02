import UniqueGames.ConstantRegime.Pinning.Near1.Params
import UniqueGames.ConstantRegime.Pinning.Near1.TriangularConstraints
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: reducing `Near1PinningParams` to a local triangular cover statement

Local tail-forcing hypotheses turn a near-`1` lazy mixed-walk eigenvalue into triangular range
constraints. A separate cover hypothesis turns those constraints into membership in a finite
union of dictator subspaces. This file:

1. packages a **uniform** tail forcing family (one `ε0` depending only on `d`),
2. defines the *triangular constraints* predicate relative to that family,
3. states a **triangular cover** hypothesis, and
4. derives `Near1PinningParams` from that cover hypothesis and the stated numerical threshold
   condition on `τ` relative to `ε0`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

/-! ## Uniform tail forcing families -/

structure TailForcingFamily (d : ℕ) where
  /-- Bias threshold (depends only on `d`). -/
  ε0 : ℝ
  hε0 : 0 < ε0
  /-- For each dimension list `dims`, a forcing submodule `T dims ≤ Tensor dims`. -/
  T : (dims : List ℕ) → Submodule F2 (Tensor dims)
  /-- High pure-bias forces membership in `T dims`. -/
  mem_of_high_bias :
    ∀ (dims : List ℕ) (s : Tensor dims), pureBias dims s ≥ 1 - ε0 → s ∈ T dims

namespace TailForcingFamily

def params {d : ℕ} (F : TailForcingFamily d) (dims : List ℕ) : TailForcingParams dims :=
  { ε0 := F.ε0
    T := F.T dims
    hε0 := F.hε0
    mem_of_high_bias := F.mem_of_high_bias dims }

@[simp] lemma params_ε0 {d : ℕ} (F : TailForcingFamily d) (dims : List ℕ) :
    (F.params dims).ε0 = F.ε0 := rfl

@[simp] lemma params_T {d : ℕ} (F : TailForcingFamily d) (dims : List ℕ) :
    (F.params dims).T = F.T dims := rfl

end TailForcingFamily

/-! ## Triangular constraints and triangular cover hypotheses -/

section

variable {d : ℕ} (F : TailForcingFamily d)

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)
local notation "dInst" => (tailDims.length + 1)

-- Local instances (avoid `abbrev`-related typeclass friction).
local instance instAddCommGroupG1_TriCover : AddCommGroup G1 :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeG1_TriCover : Fintype G1 :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqG1_TriCover : DecidableEq G1 :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleG1_TriCover : Module F2 G1 :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local notation "V1T" => Vec n1

abbrev GoodPrefixFamily := ∀ {tailDims : List ℕ}, (k : ℕ) → Set (Tensor (tailDims.take (k + 1)))

/-!
`TriangularConstraints F r` is the bundle of conclusions we can already derive from a near-`1`
lazy eigenvalue at `r`, assuming tail forcing via `F`.
-/
def TriangularConstraints (r : G1) : Prop :=
  LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ F.T tailDims ∧
    ∀ k : ℕ, k ∈ Finset.range (dInst - 2) →
      ∃ p : Tensor (tailDims.take (k + 1)),
        LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) (k + 2) r p)
          ≤
        F.T (tailDims.drop (k + 1))

structure TriangularConstraintsSupported (GoodPrefix : GoodPrefixFamily) (r : G1) : Prop where
  hP :
    LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ F.T tailDims
  hC :
    ∀ k : ℕ, k ∈ Finset.range (dInst - 2) →
      ∃ p : Tensor (tailDims.take (k + 1)),
        p ∈ GoodPrefix (tailDims := tailDims) k ∧
          LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) (k + 2) r p)
            ≤
          F.T (tailDims.drop (k + 1))

theorem TriangularConstraintsSupported.toTriangularConstraints
    {GoodPrefix : GoodPrefixFamily} {r : G1}
    (h : TriangularConstraintsSupported (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r) :
    TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r := by
  refine ⟨h.hP, ?_⟩
  intro k hk
  rcases h.hC k hk with ⟨p, _hpGood, hp⟩
  exact ⟨p, hp⟩

/-!
`TriangularCoverParams F τ K` is the cover hypothesis:

> every frequency with mixed eigenvalue at least `1 - τ` satisfying the triangular constraints
> lies in one of `K` dictator subspaces.
-/
def TriangularCoverParams (τ : ℝ) (K : ℕ) : Prop :=
  0 < τ ∧ τ < 1 ∧
    ∀ {n1 : ℕ} {tailDims : List ℕ}, tailDims.length + 1 = d →
      ∃ ys : Fin K → W tailDims,
        ∀ r : G n1 tailDims,
          mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
            TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
              r ∈ ⋃ t : Fin K, (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set (G n1 tailDims))

def TriangularCoverParamsSupported (GoodPrefix : GoodPrefixFamily) (τ : ℝ) (K : ℕ) : Prop :=
  0 < τ ∧ τ < 1 ∧
    ∀ {n1 : ℕ} {tailDims : List ℕ}, tailDims.length + 1 = d →
      ∃ ys : Fin K → W tailDims,
        ∀ r : G n1 tailDims,
          mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
            TriangularConstraintsSupported
              (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r →
              r ∈ ⋃ t : Fin K, (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set (G n1 tailDims))

def TriangularCoverParamsDimDep (τ : ℝ) (K : List ℕ → ℕ) : Prop :=
  0 < τ ∧ τ < 1 ∧
    ∀ {n1 : ℕ} {tailDims : List ℕ}, tailDims.length + 1 = d →
      ∃ ys : Fin (K tailDims) → W tailDims,
        ∀ r : G n1 tailDims,
          mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
            TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
              r ∈ ⋃ t : Fin (K tailDims),
                (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set (G n1 tailDims))

def TriangularCoverParamsSupportedDimDep
    (GoodPrefix : GoodPrefixFamily) (τ : ℝ) (K : List ℕ → ℕ) : Prop :=
  0 < τ ∧ τ < 1 ∧
    ∀ {n1 : ℕ} {tailDims : List ℕ}, tailDims.length + 1 = d →
      ∃ ys : Fin (K tailDims) → W tailDims,
        ∀ r : G n1 tailDims,
          mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
            TriangularConstraintsSupported
              (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r →
              r ∈ ⋃ t : Fin (K tailDims),
                (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set (G n1 tailDims))

theorem TriangularCoverParamsSupported.toTriangularCoverParams
    {GoodPrefix : GoodPrefixFamily} {τ : ℝ} {K : ℕ}
    (h :
      TriangularCoverParamsSupported (F := F) GoodPrefix (τ := τ) K)
    (hUpgrade :
      ∀ {n1 : ℕ} {tailDims : List ℕ} (r : G n1 tailDims),
        mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
          TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
            TriangularConstraintsSupported
              (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r) :
    TriangularCoverParams (F := F) (τ := τ) K := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro n1 tailDims hlen
  rcases h.2.2 (n1 := n1) (tailDims := tailDims) hlen with ⟨ys, hys⟩
  refine ⟨ys, ?_⟩
  intro r hr hTri
  exact hys r hr (hUpgrade r hr hTri)

theorem TriangularCoverParamsSupportedDimDep.toTriangularCoverParamsDimDep
    {GoodPrefix : GoodPrefixFamily} {τ : ℝ} {K : List ℕ → ℕ}
    (h :
      TriangularCoverParamsSupportedDimDep (F := F) GoodPrefix (τ := τ) K)
    (hUpgrade :
      ∀ {n1 : ℕ} {tailDims : List ℕ} (r : G n1 tailDims),
        mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
          TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
            TriangularConstraintsSupported
              (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r) :
    TriangularCoverParamsDimDep (F := F) (τ := τ) K := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro n1 tailDims hlen
  rcases h.2.2 (n1 := n1) (tailDims := tailDims) hlen with ⟨ys, hys⟩
  refine ⟨ys, ?_⟩
  intro r hr hTri
  exact hys r hr (hUpgrade r hr hTri)

/-! ## A reduction theorem: `TriangularCoverParams` implies `Near1PinningParams` -/

lemma mixedEigenvalue_eq_muEigenvalueMix (r : G1) :
    mixedEigenvalue (n1 := n1) (tailDims := tailDims) r
      =
    muEigenvalueMix (n1 := n1) (tailDims := tailDims) r := by
  classical
  -- Both are `cayleyEigenvalue` against `mu`, using the same dot-product pairing.
  simp [mixedEigenvalue, muEigenvalueMix, eigenMix, BpairMix, cayleyEigenvalue, chi]

theorem near1PinningParams_of_triangularCover
    {τ : ℝ} {K : ℕ} (hd2 : 2 ≤ d) (hd3 : 3 ≤ d)
    (hCover : TriangularCoverParams (F := F) (τ := τ) K)
    (hτsmall : ∀ {tailDims : List ℕ}, tailDims.length + 1 = d →
      ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < F.ε0 / 4) :
    Near1PinningParams d τ K := by
  classical
  refine ⟨hCover.1, hCover.2.1, ?_⟩
  intro n1 tailDims hlen
  rcases hCover.2.2 (n1 := n1) (tailDims := tailDims) hlen with ⟨ys, hys⟩
  refine ⟨ys, ?_⟩
  intro r hr
  have hτglobal : ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < F.ε0 / 4 :=
    hτsmall (tailDims := tailDims) hlen
  -- Use the triangular constraints from `Near1PinningTriangularConstraints`.
  have hd2' : 2 ≤ tailDims.length + 1 := by simpa [hlen] using hd2
  have hd3' : 3 ≤ tailDims.length + 1 := by simpa [hlen] using hd3
  have hμ : muEigenvalueMix (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ := by
    -- Rewrite the mixed eigenvalue into the `muEigenvalueMix` form.
    have hEq := mixedEigenvalue_eq_muEigenvalueMix (n1 := n1) (tailDims := tailDims) r
    simpa [hEq] using hr
  -- `contractHeadLinear` range constraint.
  have hP :
      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := tailDims) r) ≤ (F.T tailDims) := by
    have hτ' :
        ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < (F.params tailDims).ε0 / 2 := by
      -- `ε0/4 < ε0/2`.
      have hε : 0 < F.ε0 := F.hε0
      have hlt : F.ε0 / 4 < F.ε0 / 2 := by
        simpa using
          (div_lt_div_of_pos_left (a := F.ε0) (b := (4 : ℝ)) (c := (2 : ℝ))
            hε (show (0 : ℝ) < (2 : ℝ) by norm_num) (show (2 : ℝ) < (4 : ℝ) by norm_num))
      have : ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < F.ε0 / 2 :=
        lt_of_lt_of_le hτglobal (le_of_lt hlt)
      simpa [TailForcingFamily.params_ε0] using this
    -- Apply the packaged theorem.
    simpa [TailForcingFamily.params_T] using
      (range_contractHeadLinear_le_of_muEigenvalue_ge (n1 := n1) (tailDims := tailDims)
        (params := F.params tailDims) (τ := τ) hd2' hτ' r hμ)
  -- `C_j` slice constraints (existential prefix).
  have hC :
      ∀ k : ℕ, k ∈ Finset.range (tailDims.length + 1 - 2) →
        ∃ p : Tensor (tailDims.take (k + 1)),
          LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := tailDims) (k + 2) r p) ≤
            F.T (tailDims.drop (k + 1)) := by
    intro k hk
    have hτk :
        ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < (F.params (tailDims.drop (k + 1))).ε0 / 4 := by
      -- Uniform: the family uses the same `ε0`.
      simpa [TailForcingFamily.params_ε0] using hτglobal
    have hk' : k ∈ Finset.range ((tailDims.length + 1) - 2) := hk
    -- Apply the existential-prefix lemma.
    have hexists :=
      exists_prefix_range_cjSliceLinear_le_of_muEigenvalue_ge (n1 := n1) (tailDims := tailDims)
        (k := k) hk' (params := F.params (tailDims.drop (k + 1))) (τ := τ) hd3' hτk r hμ
    rcases hexists with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    simpa [TailForcingFamily.params_T] using hp
  -- Bundle constraints and invoke the triangular cover hypothesis.
  have hTri : TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r := ⟨hP, hC⟩
  -- Finally, `hys` yields the desired cover.
  exact hys r hr hTri

theorem near1PinningParams_of_triangularCoverSupported
    {GoodPrefix : GoodPrefixFamily} {τ : ℝ} {K : ℕ} (hd2 : 2 ≤ d) (hd3 : 3 ≤ d)
    (hCover : TriangularCoverParamsSupported (F := F) GoodPrefix (τ := τ) K)
    (hUpgrade :
      ∀ {n1 : ℕ} {tailDims : List ℕ} (r : G n1 tailDims),
        mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
          TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
            TriangularConstraintsSupported
              (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r)
    (hτsmall : ∀ {tailDims : List ℕ}, tailDims.length + 1 = d →
      ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < F.ε0 / 4) :
    Near1PinningParams d τ K := by
  exact near1PinningParams_of_triangularCover (F := F) hd2 hd3
    (TriangularCoverParamsSupported.toTriangularCoverParams (F := F) hCover hUpgrade) hτsmall

end

end

end UniqueGames.ConstantRegime
