import PCP.BGHSV04.Structured.Embedding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Interpolation from `H^m` to `F^m` (§6.2)

The interpolation step of §6.2 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*: every function on a product grid `H^m ⊆ F^m` is the restriction of a polynomial of
individual degree at most `|H| - 1`. The polynomial is built by tensoring the one-variable
Lagrange basis over the `m` coordinates. The generic construction `tensorInterpolate` keeps the
finite node set and its injectivity hypothesis explicit; `structuredInterpolation` specializes it
to the nodes spanned by the first `h` basis vectors of `F` over `𝔽₂`.
-/

namespace PCP.BGHSV04
section

open scoped BigOperators

noncomputable section

/-- The Lagrange basis polynomial in the variable `X i` for the node `nodes u`:
`∏_{v ≠ u} (X i - nodes v) / (nodes u - nodes v)`. It is `1` at `nodes u` and `0` at every other
node when `nodes` is injective (`mvLagrangeBasis_eval`). -/
def mvLagrangeBasis {F : Type*} [Field F] {σ ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : σ) (nodes : ι → F) (u : ι) : MvPolynomial σ F :=
  ∏ v ∈ Finset.univ.erase u,
    (MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
      (MvPolynomial.X i - MvPolynomial.C (nodes v))

theorem mvLagrangeBasis_eval {F : Type*} [Field F] {σ ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : σ) (nodes : ι → F) (u : ι)
    (hinj : Set.InjOn nodes (Set.univ : Set ι)) (x : σ → F) (v : ι)
    (hx : x i = nodes v) :
    MvPolynomial.aeval x (mvLagrangeBasis i nodes u) = if u = v then 1 else 0 := by
  classical
  by_cases huv : u = v
  · subst v
    rw [mvLagrangeBasis, MvPolynomial.aeval_prod]
    simp only []
    apply Finset.prod_eq_one
    intro w hw
    have hneq : nodes u - nodes w ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      have huw : u = w := hinj (show u ∈ (Set.univ : Set ι) by simp)
        (show w ∈ (Set.univ : Set ι) by simp) heq
      exact (Finset.mem_erase.mp hw).1 huw.symm
    simp [map_mul, map_sub, hx, hneq]
  · have hv : v ∈ Finset.univ.erase u := by simp [Ne.symm huv]
    rw [mvLagrangeBasis, MvPolynomial.aeval_prod]
    simp only [ite_eq_right huv]
    apply Finset.prod_eq_zero hv
    simp [map_mul, map_sub, hx]

theorem degree_mvLagrangeBasis {F : Type*} [Field F] {σ ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : σ) (nodes : ι → F) (u : ι) :
    MvPolynomial.degreeOf i (mvLagrangeBasis i nodes u) ≤ Fintype.card ι - 1 := by
  classical
  have hterm : ∀ v : ι,
      MvPolynomial.degreeOf i
          ((MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
            (MvPolynomial.X i - MvPolynomial.C (nodes v))) ≤ 1 := by
    intro v
    calc
      _ ≤ MvPolynomial.degreeOf i
          (MvPolynomial.X i - MvPolynomial.C (nodes v)) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ ≤ 1 := by
        calc
          _ ≤ max (MvPolynomial.degreeOf i (MvPolynomial.X i))
              (MvPolynomial.degreeOf i (-MvPolynomial.C (nodes v))) := by
            simpa only [sub_eq_add_neg] using
              (MvPolynomial.degreeOf_add_le i (MvPolynomial.X i)
                (-MvPolynomial.C (nodes v)))
          _ = 1 := by
            rw [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_neg,
              MvPolynomial.degreeOf_C]
            simp
  calc
    _ ≤ ∑ v ∈ Finset.univ.erase u,
        MvPolynomial.degreeOf i
          ((MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
            (MvPolynomial.X i - MvPolynomial.C (nodes v))) :=
      MvPolynomial.degreeOf_prod_le i (Finset.univ.erase u) _
    _ ≤ ∑ _v ∈ Finset.univ.erase u, 1 := by
      gcongr
      exact hterm _
    _ = Fintype.card ι - 1 := by simp

theorem degree_mvLagrangeBasis_of_ne {F : Type*} [Field F] {σ ι : Type*} [Fintype ι]
    [DecidableEq ι] (i k : σ) (nodes : ι → F) (u : ι) (hik : i ≠ k) :
    MvPolynomial.degreeOf i (mvLagrangeBasis k nodes u) = 0 := by
  classical
  have hterm : ∀ v : ι,
      MvPolynomial.degreeOf i
          ((MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
            (MvPolynomial.X k - MvPolynomial.C (nodes v))) ≤ 0 := by
    intro v
    calc
      _ ≤ MvPolynomial.degreeOf i
          (MvPolynomial.X k - MvPolynomial.C (nodes v)) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ ≤ 0 := by
        calc
          _ ≤ max (MvPolynomial.degreeOf i (MvPolynomial.X k))
              (MvPolynomial.degreeOf i (-MvPolynomial.C (nodes v))) := by
            simpa only [sub_eq_add_neg] using
              (MvPolynomial.degreeOf_add_le i (MvPolynomial.X k)
                (-MvPolynomial.C (nodes v)))
          _ = 0 := by
            rw [MvPolynomial.degreeOf_X_of_ne hik]
            rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_C]
            simp
  have hle : MvPolynomial.degreeOf i (mvLagrangeBasis k nodes u) ≤ 0 := by
    rw [mvLagrangeBasis]
    calc
      _ ≤ ∑ v ∈ Finset.univ.erase u,
          MvPolynomial.degreeOf i
            ((MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
              (MvPolynomial.X k - MvPolynomial.C (nodes v))) :=
        MvPolynomial.degreeOf_prod_le i (Finset.univ.erase u) _
      _ ≤ ∑ _v ∈ Finset.univ.erase u, 0 := by
        gcongr
        exact hterm _
      _ = 0 := by simp
  exact Nat.eq_zero_of_le_zero hle

/-- The tensor-product interpolant of `r : (Fin m → ι) → F` on the grid `nodes^m`:
`∑_u r u · ∏_i L_{u i}(X i)`, with `L` the one-variable Lagrange basis `mvLagrangeBasis`. -/
def tensorInterpolate {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (nodes : ι → F) (r : (Fin m → ι) → F) :
    MvPolynomial (Fin m) F :=
  ∑ u : Fin m → ι, MvPolynomial.C (r u) * ∏ i : Fin m, mvLagrangeBasis i nodes (u i)

/-- For injective `nodes`, the interpolant agrees with `r` at every grid point. -/
theorem eval_tensorInterpolate {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (nodes : ι → F)
    (hinj : Set.InjOn nodes (Set.univ : Set ι)) (r : (Fin m → ι) → F)
    (u : Fin m → ι) :
    MvPolynomial.aeval (fun i => nodes (u i)) (tensorInterpolate nodes r) = r u := by
  classical
  have hprod (w : Fin m → ι) :
      MvPolynomial.aeval (fun i => nodes (u i))
          (∏ i : Fin m, mvLagrangeBasis i nodes (w i)) = if w = u then 1 else 0 := by
    by_cases hwu : w = u
    · subst w
      rw [MvPolynomial.aeval_prod]
      simp only []
      apply Finset.prod_eq_one
      intro j hj
      simpa using (mvLagrangeBasis_eval j nodes (u j) hinj
        (fun i => nodes (u i)) (u j) rfl)
    · obtain ⟨i, hi⟩ := not_forall.mp (fun h => hwu (funext h))
      rw [MvPolynomial.aeval_prod]
      simp only [ite_eq_right hwu]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [mvLagrangeBasis_eval _ nodes (w i) hinj _ (u i), hi]
  rw [tensorInterpolate, map_sum]
  simp only [map_mul, MvPolynomial.aeval_C]
  rw [Finset.sum_eq_single u]
  · simp [hprod]
  · intro w hw hne
    simp [hprod, hne]
  · simp

/-- The interpolant has degree at most `|ι| - 1` in each variable. -/
theorem degree_tensorInterpolate {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (nodes : ι → F) (r : (Fin m → ι) → F) (i : Fin m) :
    MvPolynomial.degreeOf i (tensorInterpolate nodes r) ≤ Fintype.card ι - 1 := by
  classical
  have hterm (u : Fin m → ι) :
      MvPolynomial.degreeOf i
          (MvPolynomial.C (r u) * ∏ k : Fin m, mvLagrangeBasis k nodes (u k)) ≤
        Fintype.card ι - 1 := by
    calc
      _ ≤ MvPolynomial.degreeOf i (∏ k : Fin m, mvLagrangeBasis k nodes (u k)) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ ≤ ∑ k : Fin m, MvPolynomial.degreeOf i (mvLagrangeBasis k nodes (u k)) := by
        simpa using MvPolynomial.degreeOf_prod_le i Finset.univ _
      _ ≤ ∑ k : Fin m, if i = k then Fintype.card ι - 1 else 0 := by
        gcongr with k
        by_cases hik : i = k
        · simp [hik, degree_mvLagrangeBasis]
        · simp [hik, degree_mvLagrangeBasis_of_ne i k nodes (u k) hik]
      _ = Fintype.card ι - 1 := by simp
  rw [tensorInterpolate]
  calc
    _ ≤ (Finset.univ : Finset (Fin m → ι)).sup fun u =>
        MvPolynomial.degreeOf i
          (MvPolynomial.C (r u) * ∏ k : Fin m, mvLagrangeBasis k nodes (u k)) := by
      simpa using MvPolynomial.degreeOf_sum_le i Finset.univ _
    _ ≤ Fintype.card ι - 1 := by
      exact Finset.sup_le fun u hu => hterm u

theorem totalDegree_mvLagrangeBasis {F : Type*} [Field F] {σ ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : σ) (nodes : ι → F) (u : ι) :
    MvPolynomial.totalDegree (mvLagrangeBasis i nodes u) ≤ Fintype.card ι - 1 := by
  classical
  have hterm : ∀ v : ι,
      MvPolynomial.totalDegree
          ((MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
            (MvPolynomial.X i - MvPolynomial.C (nodes v))) ≤ 1 := by
    intro v
    calc
      _ ≤ MvPolynomial.totalDegree
          (MvPolynomial.X i - MvPolynomial.C (nodes v)) := by
        calc
          _ ≤ MvPolynomial.totalDegree (MvPolynomial.C ((nodes u - nodes v)⁻¹)) +
              MvPolynomial.totalDegree
                (MvPolynomial.X i - MvPolynomial.C (nodes v)) :=
            MvPolynomial.totalDegree_mul _ _
          _ = MvPolynomial.totalDegree
              (MvPolynomial.X i - MvPolynomial.C (nodes v)) := by simp
      _ ≤ 1 := by
        calc
          _ ≤ max (MvPolynomial.totalDegree (MvPolynomial.X i))
              (MvPolynomial.totalDegree (MvPolynomial.C (nodes v))) :=
            MvPolynomial.totalDegree_sub _ _
          _ = 1 := by simp
  calc
    _ ≤ ∑ v ∈ Finset.univ.erase u,
        MvPolynomial.totalDegree
          ((MvPolynomial.C ((nodes u - nodes v)⁻¹) : MvPolynomial σ F) *
            (MvPolynomial.X i - MvPolynomial.C (nodes v))) :=
      MvPolynomial.totalDegree_finsetProd (Finset.univ.erase u) _
    _ ≤ ∑ _v ∈ Finset.univ.erase u, 1 := by
      gcongr
      exact hterm _
    _ = Fintype.card ι - 1 := by simp

theorem totalDegree_tensorInterpolate {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (nodes : ι → F) (r : (Fin m → ι) → F) :
    MvPolynomial.totalDegree (tensorInterpolate nodes r) ≤
      m * (Fintype.card ι - 1) := by
  classical
  have hterm (u : Fin m → ι) :
      MvPolynomial.totalDegree
          (MvPolynomial.C (r u) * ∏ k : Fin m, mvLagrangeBasis k nodes (u k)) ≤
        m * (Fintype.card ι - 1) := by
    calc
      _ ≤ MvPolynomial.totalDegree (∏ k : Fin m, mvLagrangeBasis k nodes (u k)) := by
        calc
          _ ≤ MvPolynomial.totalDegree (MvPolynomial.C (r u)) +
              MvPolynomial.totalDegree (∏ k : Fin m, mvLagrangeBasis k nodes (u k)) :=
            MvPolynomial.totalDegree_mul _ _
          _ = MvPolynomial.totalDegree (∏ k : Fin m, mvLagrangeBasis k nodes (u k)) := by simp
      _ ≤ ∑ k : Fin m, MvPolynomial.totalDegree (mvLagrangeBasis k nodes (u k)) := by
        simpa using MvPolynomial.totalDegree_finsetProd Finset.univ _
      _ ≤ ∑ _k : Fin m, (Fintype.card ι - 1) := by
        gcongr
        exact totalDegree_mvLagrangeBasis _ _ _
      _ = m * (Fintype.card ι - 1) := by simp
  rw [tensorInterpolate]
  exact MvPolynomial.totalDegree_finsetSum_le (fun u hu => hterm u)

/-- The field element `∑_j u j • b j` spanned by the first `h` vectors of an `𝔽₂`-basis `b` of
`F`; these `2^h` elements form the node set `H` of the interpolation. -/
def structuredBinaryBlockNode {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (u : Fin h → ZMod 2) : F :=
  ∑ j : Fin h, (u j) • b ⟨j.1, Nat.lt_of_lt_of_le j.2 hh⟩

theorem structuredBinaryBlockNode_injective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f) :
    Function.Injective (structuredBinaryBlockNode b hh) := by
  intro u v huv
  funext j
  have hrepr := congrArg b.repr huv
  have hcoord := congrArg (fun q => q ⟨j.1, Nat.lt_of_lt_of_le j.2 hh⟩) hrepr
  have hcoef (w : Fin h → ZMod 2) :
      b.repr (structuredBinaryBlockNode b hh w)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 hh⟩ = w j := by
    classical
    simp only [structuredBinaryBlockNode, map_sum, map_smul, Module.Basis.repr_self,
      Finset.sum_apply']
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' hj' hne
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with hEq
      · exfalso
        exact hne (Fin.ext (congrArg (fun x : Fin f => x.val) hEq).symm)
      · simp
    · simp
  rw [hcoef u, hcoef v] at hcoord
  exact hcoord

theorem structuredBinaryBlockNode_card :
    Fintype.card (Fin h → ZMod 2) = 2 ^ h := by
  simp [ZMod.card]

theorem structuredBinaryBlockEmbedding_blocked
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (u : Fin m → (Fin h → ZMod 2)) :
    structuredBinaryBlockEmbedding b hh
        (fun k => u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      fun i => structuredBinaryBlockNode b hh (u i) := by
  funext i
  simp [structuredBinaryBlockEmbedding, structuredBinaryBlockNode]

/-- The interpolating polynomial over `F^m` of a function `r` on `H^m`, where `H` is the image of
`structuredBinaryBlockNode b hh`. -/
def structuredInterpolation
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (r : (Fin m → (Fin h → ZMod 2)) → F) : MvPolynomial (Fin m) F :=
  tensorInterpolate (structuredBinaryBlockNode b hh) r

/-- `structuredInterpolation b hh r` restricts to `r` on `H^m`. -/
theorem eval_structuredInterpolation
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (r : (Fin m → (Fin h → ZMod 2)) → F) (u : Fin m → (Fin h → ZMod 2)) :
    MvPolynomial.aeval (fun i => structuredBinaryBlockNode b hh (u i))
        (structuredInterpolation b hh r) = r u := by
  apply eval_tensorInterpolate
  intro u hu v hv huv
  exact structuredBinaryBlockNode_injective b hh huv

theorem degree_structuredInterpolation
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (r : (Fin m → (Fin h → ZMod 2)) → F) (i : Fin m) :
    MvPolynomial.degreeOf i (structuredInterpolation b hh r) ≤
      Fintype.card (Fin h → ZMod 2) - 1 := by
  exact degree_tensorInterpolate (structuredBinaryBlockNode b hh) r i

theorem degree_structuredInterpolation_le_card
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (r : (Fin m → (Fin h → ZMod 2)) → F) (i : Fin m) :
    MvPolynomial.degreeOf i (structuredInterpolation b hh r) ≤
      Fintype.card (Fin h → ZMod 2) := by
  exact (degree_structuredInterpolation b hh r i).trans (Nat.sub_le _ _)

theorem totalDegree_structuredInterpolation
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (r : (Fin m → (Fin h → ZMod 2)) → F) :
    MvPolynomial.totalDegree (structuredInterpolation b hh r) ≤
      m * (Fintype.card (Fin h → ZMod 2) - 1) := by
  exact totalDegree_tensorInterpolate (structuredBinaryBlockNode b hh) r

theorem totalDegree_structuredInterpolation_le_card
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (r : (Fin m → (Fin h → ZMod 2)) → F) :
    MvPolynomial.totalDegree (structuredInterpolation b hh r) ≤
      m * Fintype.card (Fin h → ZMod 2) := by
  calc
    _ ≤ m * (Fintype.card (Fin h → ZMod 2) - 1) :=
      totalDegree_structuredInterpolation b hh r
    _ ≤ m * Fintype.card (Fin h → ZMod 2) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)

end

end
end PCP.BGHSV04
