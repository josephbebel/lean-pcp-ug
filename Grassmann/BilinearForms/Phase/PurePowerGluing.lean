import Grassmann.HGraph.PseudorandomRestriction

/-!
# Pure-power gluing

The simultaneous pure-power gluing lemma (Lemma 7.3 of "Boolean Degree-One Functions on Binary
Bilinear Forms Graphs", Lemma 5.3 of the stability paper) over `F₂`: if every member of a family
of `k`-linear forms restricts, on each small subspace `W`, to zero or to the pure power
`λ_W^{⊗k}` of one common local functional, then the family is zero or consists of multiples
`c_j v^{⊗k}` of one global pure power (`purePowerGluing`). A single form is first shown to be a
pure power from its local behaviour (`exists_purePower_of_local`); two different global roots
are then ruled out on a two-dimensional subspace on which they restrict to distinct nonzero
functionals (`exists_twoDimensional_witness_subspace`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section


open Boolean

/-- The `k`-linear pure power `φ^{⊗k} : (x_1, …, x_k) ↦ ∏ φ(x_i)` of a linear functional. -/
def linearPurePower
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (k : ℕ) (φ : V →ₗ[F2] F2) :
    (Fin k → V) →ₘₗ[F2] F2 :=
  (MultilinearMap.mkPiAlgebra F2 (Fin k) F2).compLinearMap (fun _ ↦ φ)

@[simp]
theorem linearPurePower_apply
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (k : ℕ) (φ : V →ₗ[F2] F2) (x : Fin k → V) :
    linearPurePower k φ x = ∏ i, φ (x i) := by
  simp [linearPurePower, MultilinearMap.mkPiAlgebra_apply]

/-- A positive binary pure power recovers its functional on the diagonal. -/
theorem linearPurePower_diagonal
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (φ : V →ₗ[F2] F2) (x : V) :
    linearPurePower k φ (fun _ ↦ x) = φ x := by
  rw [linearPurePower_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rcases f2_eq_zero_or_one (φ x) with hzero | hone
  · simp [hzero, Nat.ne_of_gt hk]
  · simp [hone]

/-- Positive pure powers of binary linear functionals are equal only when their roots are equal. -/
theorem linearPurePower_injective
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) :
    Function.Injective (linearPurePower (V := V) k) := by
  intro φ ψ hpowers
  ext x
  have hdiag := MultilinearMap.congr_fun hpowers (fun _ ↦ x)
  rw [linearPurePower_diagonal hk, linearPurePower_diagonal hk] at hdiag
  exact hdiag

@[simp]
theorem linearPurePower_zero
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) :
    linearPurePower (V := V) k 0 = 0 := by
  ext xs
  simp [linearPurePower_apply, Nat.ne_of_gt hk]

theorem linearPurePower_ne_zero
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (φ : V →ₗ[F2] F2) :
    linearPurePower k φ ≠ 0 ↔ φ ≠ 0 := by
  constructor
  · intro hp hφ
    subst φ
    exact hp (linearPurePower_zero hk)
  · intro hφ hp
    apply hφ
    apply linearPurePower_injective hk
    rw [hp, linearPurePower_zero hk]

/-- Restriction of a `k`-linear form on `V` to a linear subspace `W`. -/
def restrictMultilinear
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (T : (Fin k → V) →ₘₗ[F2] F2)
    (W : Submodule F2 V) : (Fin k → W) →ₘₗ[F2] F2 :=
  T.compLinearMap (fun _ ↦ W.subtype)

@[simp]
theorem restrictMultilinear_linearPurePower
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (φ : V →ₗ[F2] F2) (W : Submodule F2 V) :
    restrictMultilinear (linearPurePower k φ) W =
      linearPurePower k (φ.comp W.subtype) := by
  ext xs
  simp [restrictMultilinear, linearPurePower_apply]

/-- For `k > 0`, a `k`-linear form whose restriction to every subspace of dimension at most
`max k 2` is zero or a pure power is globally a pure power `v^{⊗k}` (with `v = 0` for the zero
form). -/
theorem exists_purePower_of_local
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k)
    (T : (Fin k → V) →ₘₗ[F2] F2)
    (hlocal : ∀ W : Submodule F2 V, Module.finrank F2 W ≤ max k 2 →
      ∃ localRoot : W →ₗ[F2] F2,
        restrictMultilinear T W = 0 ∨
          restrictMultilinear T W = linearPurePower k localRoot) :
    ∃ v : V →ₗ[F2] F2, T = linearPurePower k v := by
  classical
  let diagonal : V → F2 := fun x ↦ T (fun _ ↦ x)
  have hdiagonal_add (x y : V) : diagonal (x + y) = diagonal x + diagonal y := by
    let pair : Fin 2 → V := ![x, y]
    let W : Submodule F2 V := Submodule.span F2 (Set.range pair)
    let : Fintype (Set.range pair) := Set.Finite.fintype (Set.finite_range pair)
    have hWdim : Module.finrank F2 W ≤ max k 2 := by
      refine (finrank_span_le_card (R := F2) (M := V) (Set.range pair)).trans ?_
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le pair).trans (by simp)
    obtain ⟨localRoot, hzero | hpure⟩ := hlocal W hWdim
    · have hxW : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
      have hyW : y ∈ W := Submodule.subset_span ⟨1, rfl⟩
      let xW : W := ⟨x, hxW⟩
      let yW : W := ⟨y, hyW⟩
      have hxy := MultilinearMap.congr_fun hzero (fun _ ↦ xW + yW)
      have hx := MultilinearMap.congr_fun hzero (fun _ ↦ xW)
      have hy := MultilinearMap.congr_fun hzero (fun _ ↦ yW)
      simp [restrictMultilinear, xW, yW] at hxy hx hy
      change T (fun _ ↦ x + y) = T (fun _ ↦ x) + T (fun _ ↦ y)
      rw [hxy, hx, hy, add_zero]
    · have hxW : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
      have hyW : y ∈ W := Submodule.subset_span ⟨1, rfl⟩
      let xW : W := ⟨x, hxW⟩
      let yW : W := ⟨y, hyW⟩
      have hxy := MultilinearMap.congr_fun hpure (fun _ ↦ xW + yW)
      have hx := MultilinearMap.congr_fun hpure (fun _ ↦ xW)
      have hy := MultilinearMap.congr_fun hpure (fun _ ↦ yW)
      rw [linearPurePower_diagonal hk] at hxy hx hy
      change diagonal (x + y) = localRoot (xW + yW) at hxy
      change diagonal x = localRoot xW at hx
      change diagonal y = localRoot yW at hy
      rw [hxy, hx, hy, map_add]
  have hdiagonal_zero : diagonal 0 = 0 := by
    have h := hdiagonal_add 0 0
    rw [zero_add] at h
    have hcancel : diagonal 0 + 0 = diagonal 0 + diagonal 0 := by
      simpa using h
    exact (add_left_cancel hcancel).symm
  let v : V →ₗ[F2] F2 :=
    { toFun := diagonal
      map_add' := hdiagonal_add
      map_smul' := by
        intro c x
        rcases f2_eq_zero_or_one c with hzero | hone
        · simp [hzero, hdiagonal_zero]
        · simp [hone] }
  refine ⟨v, ?_⟩
  ext xs
  let W : Submodule F2 V := Submodule.span F2 (Set.range xs)
  let : Fintype (Set.range xs) := Set.Finite.fintype (Set.finite_range xs)
  have hWdim : Module.finrank F2 W ≤ max k 2 := by
    refine (finrank_span_le_card (R := F2) (M := V) (Set.range xs)).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le xs).trans (by simp)
  obtain ⟨localRoot, hzero | hpure⟩ := hlocal W hWdim
  · have hxsW (i : Fin k) : xs i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    let xsW : Fin k → W := fun i ↦ ⟨xs i, hxsW i⟩
    have hT := MultilinearMap.congr_fun hzero xsW
    simp [restrictMultilinear, xsW] at hT
    rw [hT, linearPurePower_apply]
    have hvzero (i : Fin k) : v (xs i) = 0 := by
      have hdiag := MultilinearMap.congr_fun hzero (fun _ ↦ xsW i)
      simp [restrictMultilinear, xsW] at hdiag
      exact hdiag
    simp [hvzero, Nat.ne_of_gt hk]
  · have hxsW (i : Fin k) : xs i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    let xsW : Fin k → W := fun i ↦ ⟨xs i, hxsW i⟩
    have hT := MultilinearMap.congr_fun hpure xsW
    rw [linearPurePower_apply] at hT
    change T xs = ∏ i, localRoot (xsW i) at hT
    rw [hT, linearPurePower_apply]
    apply Finset.prod_congr rfl
    intro i hi
    have hdiag := MultilinearMap.congr_fun hpure (fun _ ↦ xsW i)
    rw [linearPurePower_diagonal hk] at hdiag
    change diagonal (xs i) = localRoot (xsW i) at hdiag
    change localRoot (xsW i) = diagonal (xs i)
    exact hdiag.symm

/-- For distinct nonzero functionals `φ, ψ` over `F₂` there are vectors `r, s` with
`φ r = 1`, `ψ r = 0`, `φ s = 0`, `ψ s = 1`. -/
theorem exists_dualVectors_linearMap_of_ne
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (φ ψ : V →ₗ[F2] F2) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    ∃ r s : V, φ r = 1 ∧ ψ r = 0 ∧ φ s = 0 ∧ ψ s = 1 := by
  have hkerφ : ¬LinearMap.ker ψ ≤ LinearMap.ker φ := by
    intro hker
    rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le hψ hker with hzero | heq
    · exact hφ hzero
    · exact hne heq
  have hkerψ : ¬LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro hker
    rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le hφ hker with hzero | heq
    · exact hψ hzero
    · exact hne heq.symm
  rcases Set.not_subset.mp hkerφ with ⟨r, hrψ, hrφ⟩
  rcases Set.not_subset.mp hkerψ with ⟨s, hsφ, hsψ⟩
  have hrOne : φ r = 1 := by
    rcases f2_eq_zero_or_one (φ r) with hzero | hone
    · exact False.elim (hrφ hzero)
    · exact hone
  have hsOne : ψ s = 1 := by
    rcases f2_eq_zero_or_one (ψ s) with hzero | hone
    · exact False.elim (hsψ hzero)
    · exact hone
  exact ⟨r, s, hrOne, hrψ, hsφ, hsOne⟩

/-- For distinct nonzero functionals `φ, ψ` over `F₂` there are vectors `x, y` with
`φ x = ψ x = 1`, `φ y = 1` and `ψ y = 0`. -/
theorem exists_common_one_and_separator
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (φ ψ : V →ₗ[F2] F2) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    ∃ x y : V, φ x = 1 ∧ ψ x = 1 ∧ φ y = 1 ∧ ψ y = 0 := by
  obtain ⟨r, s, hφr, hψr, hφs, hψs⟩ :=
    exists_dualVectors_linearMap_of_ne φ ψ hφ hψ hne
  refine ⟨r + s, r, ?_, ?_, hφr, hψr⟩
  · rw [map_add, hφr, hφs, add_zero]
  · rw [map_add, hψr, hψs, zero_add]

/-- Distinct nonzero functionals `φ, ψ` over `F₂` have a two-dimensional subspace `W` on which
the restrictions are both nonzero and still distinct. -/
theorem exists_twoDimensional_witness_subspace
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (φ ψ : V →ₗ[F2] F2) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    ∃ W : Submodule F2 V, Module.finrank F2 W = 2 ∧
      (φ.comp W.subtype ≠ 0) ∧ (ψ.comp W.subtype ≠ 0) ∧
      φ.comp W.subtype ≠ ψ.comp W.subtype := by
  obtain ⟨x, y, hφx, hψx, hφy, hψy⟩ :=
    exists_common_one_and_separator φ ψ hφ hψ hne
  let pair : Fin 2 → V := ![x, y]
  let W : Submodule F2 V := Submodule.span F2 (Set.range pair)
  have hxW : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hyW : y ∈ W := Submodule.subset_span ⟨1, rfl⟩
  let xW : W := ⟨x, hxW⟩
  let yW : W := ⟨y, hyW⟩
  have hindependent : LinearIndependent F2 ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have hφsum := congrArg φ hg
      simp [hφx, hφy] at hφsum
      have hψsum := congrArg ψ hg
      simp [hψx, hψy] at hψsum
      simpa using hψsum
    · have hφsum := congrArg φ hg
      simp [hφx, hφy] at hφsum
      have hψsum := congrArg ψ hg
      simp [hψx, hψy] at hψsum
      rw [hψsum] at hφsum
      simpa using hφsum
  have hfinrank : Module.finrank F2 W = 2 := by
    dsimp [W, pair]
    rw [finrank_span_eq_card hindependent]
    simp
  refine ⟨W, hfinrank, ?_, ?_, ?_⟩
  · intro hzero
    have := LinearMap.congr_fun hzero xW
    simp [xW, hφx] at this
  · intro hzero
    have := LinearMap.congr_fun hzero xW
    simp [xW, hψx] at this
  · intro heq
    have := LinearMap.congr_fun heq yW
    simp [yW, hφy, hψy] at this

/-- On such a two-dimensional subspace, the restrictions of distinct nonzero functionals have
distinct pure powers of any positive order `k`. -/
theorem exists_twoDimensional_purePower_witness
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k)
    (φ ψ : V →ₗ[F2] F2) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    ∃ W : Submodule F2 V, Module.finrank F2 W = 2 ∧
      (φ.comp W.subtype ≠ 0) ∧ (ψ.comp W.subtype ≠ 0) ∧
      linearPurePower k (φ.comp W.subtype) ≠ linearPurePower k (ψ.comp W.subtype) := by
  obtain ⟨W, hWdim, hφW, hψW, hneW⟩ :=
    exists_twoDimensional_witness_subspace φ ψ hφ hψ hne
  refine ⟨W, hWdim, hφW, hψW, ?_⟩
  exact fun hpowers ↦ hneW (linearPurePower_injective hk hpowers)

/-- Simultaneous pure-power gluing. Let `k > 0` and let `(T_j)` be a family of `k`-linear forms
such that on every subspace `W` of dimension at most `max k 2` there is one functional `λ_W`
with each `T_j|_W` equal to `0` or `λ_W^{⊗k}`. Then either every `T_j` is zero, or there is a
nonzero `v` with each `T_j` equal to `0` or `v^{⊗k}`, and some `T_j` nonzero. -/
theorem simultaneous_purePower_gluing
    {V J : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k)
    (T : J → ((Fin k → V) →ₘₗ[F2] F2))
    (hlocal : ∀ W : Submodule F2 V, Module.finrank F2 W ≤ max k 2 →
      ∃ localRoot : W →ₗ[F2] F2, ∀ j,
        restrictMultilinear (T j) W = 0 ∨
          restrictMultilinear (T j) W = linearPurePower k localRoot) :
    (∀ j, T j = 0) ∨
      ∃ v : V →ₗ[F2] F2, v ≠ 0 ∧
        (∀ j, T j = 0 ∨ T j = linearPurePower k v) ∧ ∃ j, T j ≠ 0 := by
  classical
  have hrootExists (j : J) : ∃ root : V →ₗ[F2] F2, T j = linearPurePower k root := by
    apply exists_purePower_of_local hk (T j)
    intro W hWdim
    obtain ⟨localRoot, hclasses⟩ := hlocal W hWdim
    exact ⟨localRoot, hclasses j⟩
  choose root hroot using hrootExists
  by_cases hall : ∀ j, T j = 0
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    let v := root j₀
    have hv : v ≠ 0 := by
      intro hzero
      have hrootZero : root j₀ = 0 := by
        simpa [v] using hzero
      apply hj₀
      rw [hroot j₀, hrootZero, linearPurePower_zero hk]
    refine ⟨v, hv, ?_, j₀, hj₀⟩
    intro j
    by_cases hj : T j = 0
    · exact Or.inl hj
    · right
      have hrootj : root j ≠ 0 := by
        intro hzero
        apply hj
        rw [hroot j, hzero, linearPurePower_zero hk]
      have hrootEq : root j = v := by
        by_contra hne
        have hvne : v ≠ root j := fun heq ↦ hne heq.symm
        obtain ⟨W, hWdim, hvW, hrootjW, hneW⟩ :=
          exists_twoDimensional_witness_subspace v (root j) hv hrootj hvne
        have hWsmall : Module.finrank F2 W ≤ max k 2 := by
          rw [hWdim]
          exact Nat.le_max_right k 2
        obtain ⟨localRoot, hclasses⟩ := hlocal W hWsmall
        have hTj₀W : restrictMultilinear (T j₀) W =
            linearPurePower k (v.comp W.subtype) := by
          rw [hroot j₀]
          rfl
        have hTjW : restrictMultilinear (T j) W =
            linearPurePower k ((root j).comp W.subtype) := by
          rw [hroot j]
          rfl
        have hvLocal : v.comp W.subtype = localRoot := by
          rcases hclasses j₀ with hzero | hpure
          · exfalso
            apply (linearPurePower_ne_zero hk (v.comp W.subtype)).2 hvW
            exact hTj₀W.symm.trans hzero
          · apply linearPurePower_injective hk
            exact hTj₀W.symm.trans hpure
        have hrootjLocal : (root j).comp W.subtype = localRoot := by
          rcases hclasses j with hzero | hpure
          · exfalso
            apply (linearPurePower_ne_zero hk ((root j).comp W.subtype)).2 hrootjW
            exact hTjW.symm.trans hzero
          · apply linearPurePower_injective hk
            exact hTjW.symm.trans hpure
        exact hneW (hvLocal.trans hrootjLocal.symm)
      rw [hroot j, hrootEq]

/-- **Lemma 7.3** (simultaneous pure-power gluing), coefficient form: under the hypotheses of
`simultaneous_purePower_gluing`, either every `T_j` is zero or `T_j = c_j v^{⊗k}` for a nonzero
`v` and bits `c_j`, not all zero. The paper uses subspaces of dimension at most `p - 1` with
`k ≤ p - 1`; here the local hypothesis is required on subspaces of dimension at most
`max k 2`. -/
theorem purePowerGluing
    {V J : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k)
    (T : J → ((Fin k → V) →ₘₗ[F2] F2))
    (hlocal : ∀ W : Submodule F2 V, Module.finrank F2 W ≤ max k 2 →
      ∃ localRoot : W →ₗ[F2] F2, ∀ j,
        restrictMultilinear (T j) W = 0 ∨
          restrictMultilinear (T j) W = linearPurePower k localRoot) :
    (∀ j, T j = 0) ∨
      ∃ v : V →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : J → F2,
        (∀ j, T j = c j • linearPurePower k v) ∧ ∃ j, c j ≠ 0 := by
  classical
  rcases simultaneous_purePower_gluing hk T hlocal with
    hall | ⟨v, hv, hclasses, hactive⟩
  · exact Or.inl hall
  · right
    let c : J → F2 := fun j ↦ if T j = 0 then 0 else 1
    refine ⟨v, hv, c, ?_, ?_⟩
    · intro j
      rcases hclasses j with hzero | hpure
      · simp [c, hzero]
      · simp [c, hpure, (linearPurePower_ne_zero hk v).2 hv]
    · obtain ⟨j, hj⟩ := hactive
      exact ⟨j, by simp [c, hj]⟩

end
end Grassmann.BilinearForms
