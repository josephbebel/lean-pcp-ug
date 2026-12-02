import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels

/-!
# Diagonalization of `S_n`-equivariant operators

The `L²`-comparability argument of Filmus, Kindler, Mossel and Wimmer (FKMW), *Invariance
principle on the slice* (CCC 2016), Corollary 4.4, rests on a representation-theoretic
statement: every `S_n`-equivariant operator on functions on the slice is a linear combination of
the degree projections `degreeProj s`
(`SnCommutant.exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant`), so its quadratic form is
`∑_s c_s ‖degreeProj s f‖²` (`SnCommutant.l2Inner_degreeProjOp_sum_smul_eq`). The file also
contains the standardization maps relating the biased cube and the Gaussian measure `𝒢_p`
(namespace `Normalization`), and the equivariance of the harmonic extension under coordinate
permutations (`harmonicExtension_permAct`).
-/

open Finset

namespace Slice
open Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! ### Diagonalization of `S_n`-equivariant operators

The proof has three steps:
1. The space of `S_n`-equivariant operators has dimension `maxDeg n r + 1`, with basis the
   distance-class operators `op (distKernel r s)`.
2. The degree projections `degreeProj s` are `S_n`-equivariant and linearly independent, and
   there are `maxDeg n r + 1` of them.
3. Therefore every `S_n`-equivariant operator is a linear combination of the `degreeProj s`.
-/

namespace SnCommutant

open scoped BigOperators

open Slice.Fourier Slice Slice.SliceKernel

variable {n r : ℕ} [DecidableEq (Fin n)]

local notation "EndSlice" => (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)

/-- The `ℝ`-submodule of `S_n`-equivariant endomorphisms of the space of functions on the
slice. -/
def snEquivariantSubmodule (n r : ℕ) [DecidableEq (Fin n)] :
    Submodule ℝ ((Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) where
  carrier := { A | SliceKernel.IsSnEquivariant (n := n) (r := r) A }
  zero_mem' := by
    -- Convert membership in `{A | ...}` to the predicate.
    change SliceKernel.IsSnEquivariant (n := n) (r := r)
      (0 : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ))
    intro σ f
    simp
  add_mem' := by
    intro A B hA hB
    -- Convert membership hypotheses into the predicate form.
    have hA' : SliceKernel.IsSnEquivariant (n := n) (r := r) A := by simpa using hA
    have hB' : SliceKernel.IsSnEquivariant (n := n) (r := r) B := by simpa using hB
    change SliceKernel.IsSnEquivariant (n := n) (r := r) (A + B)
    intro σ f
    calc
      permActLinear (n := n) (r := r) σ ((A + B) f)
          = permActLinear (n := n) (r := r) σ (A f) +
              permActLinear (n := n) (r := r) σ (B f) := by
                simp
      _ = A (permActLinear (n := n) (r := r) σ f) + B (permActLinear (n := n) (r := r) σ f) := by
            rw [hA' σ f, hB' σ f]
      _ = (A + B) (permActLinear (n := n) (r := r) σ f) := by simp
  smul_mem' := by
    intro a A hA
    have hA' : SliceKernel.IsSnEquivariant (n := n) (r := r) A := by simpa using hA
    change SliceKernel.IsSnEquivariant (n := n) (r := r) (a • A)
    intro σ f
    calc
      permActLinear (n := n) (r := r) σ ((a • A) f)
          = a • permActLinear (n := n) (r := r) σ (A f) := by
                simp
      _ = (a • A) (permActLinear (n := n) (r := r) σ f) := by
            simp [hA' σ f]

lemma mem_snEquivariantSubmodule_iff (A : EndSlice) :
    A ∈ snEquivariantSubmodule (n := n) (r := r) ↔
      SliceKernel.IsSnEquivariant (n := n) (r := r) A :=
  Iff.rfl

lemma snEquivariant_op (k : ℕ → ℝ) :
    op (n := n) (r := r) k ∈ snEquivariantSubmodule (n := n) (r := r) := by
  intro σ f
  simpa using (permAct_op (n := n) (r := r) (σ := σ) (k := k) f)

/-- `markovOpLinear` is `S_n`-equivariant. -/
lemma snEquivariant_markovOpLinear :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (@markovOpLinear n r _) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance-mismatch).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  intro σ f
  ext S
  -- Reduce `permActLinear` to the plain `permAct` action.
  rw [permActLinear_apply]
  change
      _root_.Slice.permAct (m := n) (k := r) σ (markovOp f) S =
        markovOp (_root_.Slice.permAct (m := n) (k := r) σ f) S
  -- This is exactly `markovOp_equivariant` (evaluated at `S`) with the sides swapped.
  exact congrArg (fun g : Slice n r → ℝ => g S) (markovOp_equivariant (m := n) (k := r) σ f).symm

omit [DecidableEq (Fin n)] in
lemma snEquivariant_one : SliceKernel.IsSnEquivariant (n := n) (r := r) (1 : EndSlice) := by
  intro σ f
  rfl

omit [DecidableEq (Fin n)] in
lemma snEquivariant_add {A B : EndSlice}
    (hA : SliceKernel.IsSnEquivariant (n := n) (r := r) A)
    (hB : SliceKernel.IsSnEquivariant (n := n) (r := r) B) :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (A + B) := by
  intro σ f
  calc
    permActLinear (n := n) (r := r) σ ((A + B) f)
        = permActLinear (n := n) (r := r) σ (A f) +
            permActLinear (n := n) (r := r) σ (B f) := by simp
    _ = A (permActLinear (n := n) (r := r) σ f) + B (permActLinear (n := n) (r := r) σ f) := by
          rw [hA σ f, hB σ f]
    _ = (A + B) (permActLinear (n := n) (r := r) σ f) := by simp

omit [DecidableEq (Fin n)] in
lemma snEquivariant_smul (a : ℝ) {A : EndSlice}
    (hA : SliceKernel.IsSnEquivariant (n := n) (r := r) A) :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (a • A) := by
  intro σ f
  simp [hA σ f]

omit [DecidableEq (Fin n)] in
lemma snEquivariant_mul {A B : EndSlice}
    (hA : SliceKernel.IsSnEquivariant (n := n) (r := r) A)
    (hB : SliceKernel.IsSnEquivariant (n := n) (r := r) B) :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (A * B) := by
  intro σ f
  -- Multiplication in `Module.End` is composition.
  simp [hA σ (B f), hB σ f]

omit [DecidableEq (Fin n)] in
lemma snEquivariant_pow {A : EndSlice} (hA : SliceKernel.IsSnEquivariant (n := n) (r := r) A) (m : ℕ) :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (A ^ m) := by
  induction m with
  | zero =>
    simpa using snEquivariant_one (n := n) (r := r)
  | succ m ih =>
    simpa [pow_succ] using snEquivariant_mul (n := n) (r := r) ih hA

omit [DecidableEq (Fin n)] in
/-- Polynomial functional calculus preserves `S_n`-equivariance. -/
lemma snEquivariant_aeval {A : EndSlice} (hA : SliceKernel.IsSnEquivariant (n := n) (r := r) A)
    (p : Polynomial ℝ) :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (Polynomial.aeval A p) := by
  classical
  -- It suffices to handle addition and monomials.
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    simpa [map_add] using snEquivariant_add (n := n) (r := r) hp hq
  · intro m a
    have hC :
        SliceKernel.IsSnEquivariant (n := n) (r := r)
          (algebraMap ℝ ((Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) a) := by
      -- `algebraMap` is scalar multiplication by `a`.
      simpa [Algebra.algebraMap_eq_smul_one] using
        (snEquivariant_smul (n := n) (r := r) a (snEquivariant_one (n := n) (r := r)))
    have hPow : SliceKernel.IsSnEquivariant (n := n) (r := r) (A ^ m) :=
      snEquivariant_pow (n := n) (r := r) hA m
    -- `aeval` of a monomial is `algebraMap a * A^m`.
    simpa [Polynomial.aeval_monomial] using snEquivariant_mul (n := n) (r := r) hC hPow

/-- The degree projection `degreeProj d` as a linear endomorphism:
`aeval (lagrangeProj n r d)` applied to the Markov operator `markovOpLinear`. -/
noncomputable def degreeProjOp (d : ℕ) : EndSlice :=
  Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r d)

@[simp] lemma degreeProjOp_apply (d : ℕ) (f : Slice n r → ℝ) :
    degreeProjOp (n := n) (r := r) d f = degreeProj (m := n) (k := r) d f := by
  rfl

lemma snEquivariant_degreeProjOp (d : ℕ) :
    SliceKernel.IsSnEquivariant (n := n) (r := r) (degreeProjOp (n := n) (r := r) d) := by
  have hP : SliceKernel.IsSnEquivariant (n := n) (r := r) (@markovOpLinear n r _) :=
    snEquivariant_markovOpLinear (n := n) (r := r)
  simpa [degreeProjOp] using snEquivariant_aeval (n := n) (r := r) hP (lagrangeProj n r d)

/-- For `r ≤ n`, the `S_n`-equivariant operators are exactly the span of the distance-class
operators `op (distKernel r s)`, `s ≤ maxDeg n r`. -/
lemma snEquivariantSubmodule_eq_span_op_distKernel (hrn : r ≤ n) :
    snEquivariantSubmodule (n := n) (r := r) =
      Submodule.span ℝ
        (Set.range fun s : Fin (maxDeg n r + 1) =>
          op (n := n) (r := r) (SliceKernel.distKernel r s.1)) := by
  classical
  -- Non-emptiness of the slice for `exists_k_eq_op_of_isSnEquivariant`.
  have : Nonempty (Slice n r) := by
    have hcard : 0 < Fintype.card (Slice n r) := card_slice_pos hrn
    exact Fintype.card_pos_iff.mp hcard
  apply le_antisymm
  · -- Any equivariant operator is `op k`, hence a linear combination of `op(distKernel r s)`.
    intro A hA
    have hA' : SliceKernel.IsSnEquivariant (n := n) (r := r) A :=
      (mem_snEquivariantSubmodule_iff (n := n) (r := r) A).1 hA
    rcases exists_k_eq_op_of_isSnEquivariant (n := n) (r := r) A hA' with ⟨k, rfl⟩
    -- Expand `op k` in the distance-kernel family.
    have hop :
        op (n := n) (r := r) k =
          ∑ s ∈ Finset.range (maxDeg n r + 1),
            (k (r - s)) • op (n := n) (r := r) (SliceKernel.distKernel r s) :=
      SliceKernel.op_eq_sum_distKernel (n := n) (r := r) k
    rw [hop]
    refine Submodule.sum_mem
        (p := Submodule.span ℝ
          (Set.range fun s : Fin (maxDeg n r + 1) =>
            op (n := n) (r := r) (SliceKernel.distKernel r s.1))) ?_
    intro s hs
    have hs' : s < maxDeg n r + 1 := Finset.mem_range.1 hs
    -- Each basis operator is in the span, hence so is any scalar multiple.
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨s, hs'⟩, rfl⟩
  · -- `span(distKernel)` is contained in the equivariant submodule.
    refine (Submodule.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    exact snEquivariant_op (n := n) (r := r) (k := SliceKernel.distKernel r s.1)

/-- For `r ≤ n`, the space of `S_n`-equivariant operators on the slice has dimension
`maxDeg n r + 1`. -/
lemma finrank_snEquivariantSubmodule (hrn : r ≤ n) :
    Module.finrank ℝ (snEquivariantSubmodule (n := n) (r := r)) = maxDeg n r + 1 := by
  classical
  -- The distance-class operators form a basis.
  let v : Fin (maxDeg n r + 1) → ((Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) :=
    fun s => op (n := n) (r := r) (SliceKernel.distKernel r s.1)
  have hv : LinearIndependent ℝ v :=
    SliceKernel.linearIndependent_op_distKernel (n := n) (r := r) (hrn := hrn)
  have hspan :
      snEquivariantSubmodule (n := n) (r := r) = Submodule.span ℝ (Set.range v) :=
    snEquivariantSubmodule_eq_span_op_distKernel (n := n) (r := r) (hrn := hrn)
  -- `finrank(span(range v)) = card(Fin (maxDeg+1))`.
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = maxDeg n r + 1 := by
    simpa [v] using (finrank_span_eq_card (R := ℝ) (b := v) hv)
  have hfinrank :
      Module.finrank ℝ ↥(snEquivariantSubmodule (n := n) (r := r)) =
        Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v)) := by
    simpa using
      congrArg
        (fun W : Submodule ℝ ((Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) =>
          Module.finrank ℝ ↥W) hspan
  have hfin' : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v)) = maxDeg n r + 1 := by
    simpa using hfin
  exact hfinrank.trans hfin'

/-- For `f` in the eigenspace `Edeg n r e`, `degreeProjOp s f` is `f` if `s = e` and `0`
otherwise. -/
lemma degreeProjOp_apply_of_mem_Edeg (hr : 0 < r) (hrn : r < n) (s e : ℕ)
    (hs : s ≤ maxDeg n r) (he : e ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r e) :
    degreeProjOp (n := n) (r := r) s f = (if s = e then f else 0) := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    by_cases hse : s = e <;> simp [degreeProjOp, hse]
  · -- `f` is a nonzero eigenvector for `markovOpLinear` with eigenvalue `λ_e`.
    have hf_mem :
        f ∈ Module.End.eigenspace (@markovOpLinear n r _) (lambdaDeg n r e) := by
      simpa [_root_.Slice.Fourier.Edeg] using hf
    have hHas :
        Module.End.HasEigenvector (@markovOpLinear n r _) (lambdaDeg n r e) f := ⟨hf_mem, hf0⟩
    have h :=
      Module.End.aeval_apply_of_hasEigenvector (f := @markovOpLinear n r _)
        (p := lagrangeProj n r s) hHas
    have h_eval :
        Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = if s = e then 1 else 0 :=
      lagrangeProj_eval n r s e hr hrn hs he
    -- Rewrite the scalar action and split on `s = e`.
    by_cases hse : s = e
    · subst hse
      -- evaluation is `1`
      simp [h_eval] at h
      simpa [h_eval]
    · -- evaluation is `0`
      simp [h_eval, hse] at h
      simpa [degreeProjOp, h_eval, hse] using h

/-- For `0 < r < n`, the degree projections `degreeProjOp s`, `s ≤ maxDeg n r`, are linearly
independent. -/
lemma linearIndependent_degreeProjOp (hr : 0 < r) (hrn : r < n) :
    LinearIndependent ℝ (fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance mismatch in
  -- `Edeg_nontrivial_spectral`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  rw [linearIndependent_iff']
  intro s c hc i hi
  -- Pick a nonzero eigenvector in `Edeg i`.
  have hi_le : i.1 ≤ maxDeg n r := Nat.le_of_lt_succ i.2
  have hne_bot :
      Slice.Fourier.Edeg n r i.1 ≠ ⊥ :=
    Edeg_nontrivial_spectral (m := n) (k := r) (d := i.1) hr hrn (by simpa [maxDeg] using hi_le)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, hvE, hv0⟩
  have h0 := congrArg (fun A : EndSlice => A v) hc
  -- Isolate the `i`-th term using the Kronecker identity on `v`.
  have hsum :
      (∑ x ∈ s, c x • degreeProjOp (n := n) (r := r) x.1 v) = c i • v := by
    have hsingle :
        (∑ x ∈ s, c x • degreeProjOp (n := n) (r := r) x.1 v) =
          c i • degreeProjOp (n := n) (r := r) i.1 v := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro x hx hxne
        have hxne' : x.1 ≠ i.1 := by
          intro hxi
          apply hxne
          exact Fin.ext hxi
        have hx0 :
            degreeProjOp (n := n) (r := r) x.1 v = 0 := by
          have hx_le : x.1 ≤ maxDeg n r := Nat.le_of_lt_succ x.2
          have hproj :=
            degreeProjOp_apply_of_mem_Edeg (n := n) (r := r) hr hrn (s := x.1) (e := i.1)
              (hs := hx_le) (he := hi_le) (f := v) hvE
          -- `s ≠ e`, so the result is `0`.
          simp [hproj, hxne']
        simp [hx0]
      · intro hi_not
        exact False.elim (hi_not hi)
    have hi_eval :
        degreeProjOp (n := n) (r := r) i.1 v = v := by
      have hproj :=
        degreeProjOp_apply_of_mem_Edeg (n := n) (r := r) hr hrn (s := i.1) (e := i.1)
          (hs := hi_le) (he := hi_le) (f := v) hvE
      simp [hproj]
    simpa [hi_eval] using hsingle
  have hcv : c i • v = 0 := by
    have h0' :
        (∑ x ∈ s, c x • degreeProj (m := n) (k := r) x.1 v) = 0 := by
      simpa [Finset.sum_apply, LinearMap.smul_apply] using h0
    have hsum' :
        (∑ x ∈ s, c x • degreeProj (m := n) (k := r) x.1 v) = c i • v := by
      simpa using hsum
    simpa [hsum'] using h0'
  -- `v ≠ 0` implies `c i = 0`.
  exact (smul_eq_zero.1 hcv).resolve_right hv0

/-- For `0 < r < n`, the `S_n`-equivariant operators are exactly the span of the degree
projections `degreeProjOp s`, `s ≤ maxDeg n r`. Both spaces have dimension `maxDeg n r + 1`. -/
lemma snEquivariantSubmodule_eq_span_degreeProjOp (hr : 0 < r) (hrn : r < n) :
    snEquivariantSubmodule (n := n) (r := r) =
      Submodule.span ℝ
        (Set.range fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to avoid instance mismatch in coercions like
  -- `↥(snEquivariantSubmodule n r)`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hrn_le : r ≤ n := le_of_lt hrn
  -- The RHS is contained in the equivariant submodule.
  have hle :
      Submodule.span ℝ (Set.range fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1) ≤
        snEquivariantSubmodule (n := n) (r := r) := by
    refine (Submodule.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    -- `degreeProjOp s` is polynomial in `markovOpLinear`.
    have hP : SliceKernel.IsSnEquivariant (n := n) (r := r) (@markovOpLinear n r _) :=
      snEquivariant_markovOpLinear (n := n) (r := r)
    -- `degreeProjOp s = aeval(markovOpLinear)(lagrangeProj s)`.
    have : SliceKernel.IsSnEquivariant (n := n) (r := r) (degreeProjOp (n := n) (r := r) s.1) := by
      simpa [degreeProjOp] using snEquivariant_aeval (n := n) (r := r) hP (lagrangeProj n r s.1)
    exact this
  -- Compare dimensions: both sides have finrank `maxDeg+1`.
  have hfinR :
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1)) =
        maxDeg n r + 1 := by
    have hli := linearIndependent_degreeProjOp (n := n) (r := r) hr hrn
    simpa using (finrank_span_eq_card (R := ℝ)
      (b := fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1) hli)
  have hfinL : Module.finrank ℝ (snEquivariantSubmodule (n := n) (r := r)) = maxDeg n r + 1 :=
    finrank_snEquivariantSubmodule (n := n) (r := r) (hrn := hrn_le)
  -- `eq_of_le_of_finrank_eq` in the finite-dimensional ambient space. The instance is stated
  -- as `Module.Finite` (which `FiniteDimensional` abbreviates) to avoid elaboration problems
  -- on submodule carriers.
  have : Module.Finite ℝ ↥(snEquivariantSubmodule (n := n) (r := r)) := by infer_instance
  exact (Submodule.eq_of_le_of_finrank_eq hle (by simpa [hfinL] using hfinR)).symm

/-- For `0 < r < n`, every `S_n`-equivariant operator `A` on functions on the slice is a linear
combination `A = ∑_{s ≤ maxDeg n r} c_s · degreeProjOp s` of the degree projections. -/
lemma exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant (hr : 0 < r) (hrn : r < n)
    (A : EndSlice) (hA : SliceKernel.IsSnEquivariant (n := n) (r := r) A) :
    ∃ c : Fin (maxDeg n r + 1) → ℝ,
      A = ∑ s : Fin (maxDeg n r + 1), (c s) • degreeProjOp (n := n) (r := r) s.1 := by
  classical
  have hspan := snEquivariantSubmodule_eq_span_degreeProjOp (n := n) (r := r) hr hrn
  have hmem : A ∈ Submodule.span ℝ
      (Set.range fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1) := by
    -- Membership in the LHS submodule, rewritten using `hspan`.
    have : A ∈ snEquivariantSubmodule (n := n) (r := r) := hA
    simpa [hspan] using this
  rcases
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)
      (v := fun s : Fin (maxDeg n r + 1) => degreeProjOp (n := n) (r := r) s.1)
      (x := A)).1 hmem with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  simp [hc]

/-- If `A = ∑_s c_s P_s` with `P_s = degreeProj s`, then `⟪φ, Aφ⟫ = ∑_s c_s ‖P_s φ‖²`, by
orthogonality of the degree projections. -/
lemma l2Inner_degreeProjOp_sum_smul_eq (hr : 0 < r) (hrn : r < n) (φ : Slice n r → ℝ)
    (c : ℕ → ℝ) :
    l2Inner (n := n) (m := r) φ
        (fun S =>
          ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * (degreeProj s φ S)) =
      ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * l2NormSq (n := n) (m := r) (degreeProj s φ) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance mismatch in
  -- `l2Inner_degreeProj_orthog`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hs_le_maxDeg : ∀ {s : ℕ}, s ∈ Finset.range (maxDeg n r + 1) → s ≤ maxDeg n r := by
    intro s hs
    have hs' : s < maxDeg n r + 1 := Finset.mem_range.1 hs
    exact Nat.le_of_lt_succ hs'
  -- Decompose `φ` into its degree projections.
  have hcomplete : φ = fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s φ S := by
    simpa using (_root_.Slice.Fourier.degreeProj_complete (n := n) (m := r) hr hrn φ)
  -- Expand the left slot using completeness, then expand the right slot and collapse by orthogonality.
  conv_lhs =>
    arg 1
    rw [hcomplete]
  -- Reduce each summand by expanding the right slot and using orthogonality of degree projections.
  have hdiag : ∀ t ∈ Finset.range (maxDeg n r + 1),
      l2Inner (n := n) (m := r) (degreeProj t φ)
          (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * (degreeProj s φ S)) =
        (c t) * l2NormSq (n := n) (m := r) (degreeProj t φ) := by
    intro t ht
    -- Expand the right slot as an `fs`-sum.
    rw [_root_.Slice.Fourier.l2Inner_sum_right (n := n) (r := r)
      (f := degreeProj t φ) (gs := Finset.range (maxDeg n r + 1))
      (g := fun s => fun S => (c s) * degreeProj s φ S)]
    -- Pull out the scalar `c s` from each term.
    simp [_root_.Slice.Fourier.l2Inner_smul_right]
    have ht' : t ≤ maxDeg n r := hs_le_maxDeg ht
    -- The sum over `s` collapses to the single term `s = t`.
    refine (Finset.sum_eq_single t ?_ ?_).trans ?_
    · intro s hs hst
      have hs' : s ≤ maxDeg n r := hs_le_maxDeg hs
      have hortho :
          l2Inner (n := n) (m := r) (degreeProj t φ) (degreeProj s φ) = 0 := by
        exact l2Inner_degreeProj_orthog (n := n) (r := r) hr hrn t s (Ne.symm hst) ht' hs' φ φ
      simp [hortho]
    · intro ht_not
      exact False.elim (ht_not ht)
    · simp [l2NormSq]
  -- Linearity in the left slot, followed by termwise diagonalization.
  calc
    l2Inner (n := n) (m := r)
        (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s φ S)
        (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * (degreeProj s φ S)) =
      ∑ t ∈ Finset.range (maxDeg n r + 1),
        l2Inner (n := n) (m := r) (degreeProj t φ)
          (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * (degreeProj s φ S)) := by
        simpa using
          (_root_.Slice.Fourier.l2Inner_sum_left (n := n) (r := r)
            (g := fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * (degreeProj s φ S))
            (fs := Finset.range (maxDeg n r + 1))
            (f := fun s => degreeProj s φ))
    _ = ∑ t ∈ Finset.range (maxDeg n r + 1), (c t) * l2NormSq (n := n) (m := r) (degreeProj t φ) := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        exact hdiag t ht

end SnCommutant

namespace Normalization

open scoped BigOperators

/-- The standard deviation `σ = √(p(1-p))` of a `p`-biased bit. -/
noncomputable def sigma (p : ℝ) : ℝ := Real.sqrt (p * (1 - p))

/-- A bit `b ∈ {0,1}` standardized under the `p`-biased measure: `(b - p)/σ`, which has mean `0`
and variance `1`. -/
noncomputable def stdBit (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / sigma p

/-- The coordinatewise standardization `(x_i - p)/σ` of a cube point `x ∈ {0,1}^n`. -/
noncomputable def stdCube (n : ℕ) (p : ℝ) (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => stdBit p (x i)

/-- The affine map `z ↦ p + σ z`, sending standard Gaussian inputs to inputs of the FKMW Gaussian
measure `𝒢_p`, and inverting `stdCube` on cube points. -/
noncomputable def unstdGauss (n : ℕ) (p : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => p + sigma p * z i

lemma sigma_pos {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) : 0 < sigma p := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  exact Real.sqrt_pos.mpr (mul_pos hp_pos hp1_pos)

lemma sigma_ne_zero {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) : sigma p ≠ 0 :=
  ne_of_gt (sigma_pos (p := p) hp_pos hp_lt_one)

lemma sigma_sq {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    (sigma p) ^ 2 = p * (1 - p) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hnonneg : 0 ≤ p * (1 - p) := le_of_lt (mul_pos hp_pos hp1_pos)
  simpa [sigma, pow_two] using (Real.sq_sqrt hnonneg)

lemma unstdGauss_stdBit (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (b : Bool) :
    p + sigma p * stdBit p b = (if b then (1 : ℝ) else 0) := by
  have hs : sigma p ≠ 0 := sigma_ne_zero (p := p) hp_pos hp_lt_one
  cases b with
  | false =>
      -- `p + σ * ((0 - p)/σ) = 0`
      simp [stdBit, sigma] at *
      field_simp [hs]
      ring
  | true =>
      -- `p + σ * ((1 - p)/σ) = 1`
      simp [stdBit, sigma] at *
      field_simp [hs]
      ring

lemma unstdGauss_stdCube_apply (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (x : Fin n → Bool) (i : Fin n) :
    unstdGauss n p (stdCube n p x) i = (if x i then (1 : ℝ) else 0) := by
  simp [unstdGauss, stdCube, unstdGauss_stdBit (p := p) hp_pos hp_lt_one]

end Normalization

/-- For `0 < p < 1`, the harmonic extension evaluated at `unstdGauss (stdCube x)` is its value at
the `0/1` point `x`. -/
lemma harmonicExtension_unstdGauss_stdCube {n r : ℕ} (f : Slice n r → ℝ) (p : ℝ)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (x : Fin n → Bool) :
    harmonicExtension f (Normalization.unstdGauss n p (Normalization.stdCube n p x)) =
      harmonicExtension f (fun i => if x i then (1 : ℝ) else 0) := by
  have hx :
      Normalization.unstdGauss n p (Normalization.stdCube n p x) =
        (fun i => if x i then (1 : ℝ) else 0) := by
    funext i
    simpa using (Normalization.unstdGauss_stdCube_apply (n := n) (p := p) hp_pos hp_lt_one x i)
  simp [hx]

/-! ### Equivariance of harmonic extension under coordinate permutations -/

lemma Function.update_comp_perm {n : ℕ} [DecidableEq (Fin n)] (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (i : Fin n)
    (t : ℝ) :
    (fun j => Function.update x i t (σ j)) =
      Function.update (fun j => x (σ j)) (σ⁻¹ i) t := by
  classical
  funext j
  by_cases hj : j = σ⁻¹ i
  · have hσ : σ j = i := by simp [hj]
    -- Both sides update the same coordinate.
    subst hj
    simp [Function.update]
  · have hσ : σ j ≠ i := by
      intro hσ
      apply hj
      apply σ.injective
      simp [hσ]
    -- Use `update_of_ne` on both sides.
    have hL : Function.update x i t (σ j) = x (σ j) := by
      simpa using (Function.update_of_ne (α := Fin n) (β := fun _ => ℝ) (a := σ j) (a' := i) hσ t x)
    have hR : Function.update (fun j => x (σ j)) (σ⁻¹ i) t j = x (σ j) := by
      simpa using
        (Function.update_of_ne (α := Fin n) (β := fun _ => ℝ) (a := j) (a' := σ⁻¹ i) hj t (fun j => x (σ j)))
    exact hL.trans hR.symm

/-- For `r ≤ n`, the harmonic extension commutes with coordinate permutations: the harmonic
extension of `permAct σ f` is `x ↦ harmonicExtension f (x ∘ σ)`. -/
lemma harmonicExtension_permAct {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (σ : Equiv.Perm (Fin n)) (f : Slice n r → ℝ) :
    harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f) =
      fun x => harmonicExtension f (fun i => x (σ i)) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance mismatch in `simp`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- Prove the RHS is a harmonic extension of the permuted slice function, then use uniqueness.
  have hperm :
      IsHarmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f)
        (fun x => harmonicExtension f (fun i => x (σ i))) := by
    refine
      { agree_on_slice := ?_
        multilinear := ?_
        harmonic := ?_
        degree_le := ?_ }
    · intro S
      -- Reduce to the indicator vector for `permOnSlice σ⁻¹ S`.
      have hind :
          (fun i => if σ i ∈ S.1 then (1 : ℝ) else 0) =
            fun i => if i ∈ (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ S).1 then (1 : ℝ) else 0 := by
        -- `indicatorVec (σ⁻¹ • S)` is `indicatorVec S ∘ σ`.
        have := indicatorVec_permOnSlice (n := n) (r := r) (σ := σ⁻¹) S
        simp
      -- Apply the slice agreement of `harmonicExtension`.
      rw [hind]
      simpa [_root_.Slice.permAct] using
        (harmonicExtension_slice_eq (n := n) (r := r) (f := f)
          (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ S))
    · intro i x t
      -- Move `update` through the permutation.
      have hupdate :
          (fun j => Function.update x i t (σ j)) =
            Function.update (fun j => x (σ j)) (σ⁻¹ i) t :=
        Function.update_comp_perm (σ := σ) (x := x) i t
      have hupdate0 :
          (fun j => Function.update x i 0 (σ j)) =
            Function.update (fun j => x (σ j)) (σ⁻¹ i) 0 :=
        Function.update_comp_perm (σ := σ) (x := x) i 0
      have hupdate1 :
          (fun j => Function.update x i 1 (σ j)) =
            Function.update (fun j => x (σ j)) (σ⁻¹ i) 1 :=
        Function.update_comp_perm (σ := σ) (x := x) i 1
      -- Multilinearity of `harmonicExtension f` in coordinate `σ⁻¹ i`.
      rw [hupdate, hupdate0, hupdate1]
      simpa using
        (harmonicExtension_multilinear' (n := n) (r := r) f (σ⁻¹ i) (fun j => x (σ j)) t)
    · intro x
      -- Reindex the harmonicity sum through the permutation.
      set y : Fin n → ℝ := fun i => x (σ i)
      have hterm (i : Fin n) :
          harmonicExtension f (fun j => Function.update x i 1 (σ j)) -
              harmonicExtension f (fun j => Function.update x i 0 (σ j)) =
            harmonicExtension f (Function.update y (σ⁻¹ i) 1) -
              harmonicExtension f (Function.update y (σ⁻¹ i) 0) := by
        have h1 :
            (fun j => Function.update x i 1 (σ j)) =
              Function.update y (σ⁻¹ i) 1 := by
          simpa [y] using (Function.update_comp_perm (σ := σ) (x := x) i 1)
        have h0 :
            (fun j => Function.update x i 0 (σ j)) =
              Function.update y (σ⁻¹ i) 0 := by
          simpa [y] using (Function.update_comp_perm (σ := σ) (x := x) i 0)
        simp [h1, h0]
      have hsum :
          (∑ i : Fin n,
                (harmonicExtension f (Function.update y (σ⁻¹ i) 1) -
                  harmonicExtension f (Function.update y (σ⁻¹ i) 0))) =
            ∑ j : Fin n,
              (harmonicExtension f (Function.update y j 1) -
                harmonicExtension f (Function.update y j 0)) := by
        -- Use reindexing by the permutation `σ⁻¹`.
        simpa using
          (Equiv.sum_comp (σ⁻¹)
            (fun j : Fin n =>
              harmonicExtension f (Function.update y j 1) -
                harmonicExtension f (Function.update y j 0)))
      calc
        (∑ i : Fin n,
              (harmonicExtension f (fun j => Function.update x i 1 (σ j)) -
                harmonicExtension f (fun j => Function.update x i 0 (σ j))))
            = ∑ i : Fin n,
                (harmonicExtension f (Function.update y (σ⁻¹ i) 1) -
                  harmonicExtension f (Function.update y (σ⁻¹ i) 0)) := by
                classical
                refine Finset.sum_congr rfl ?_
                intro i _
                simp [hterm i]
        _ = ∑ j : Fin n,
              (harmonicExtension f (Function.update y j 1) -
                harmonicExtension f (Function.update y j 0)) := hsum
        _ = 0 := by
              simpa [y] using (harmonicExtension_harmonic (n := n) (r := r) f y)
    · -- Degree bound: permuting variables preserves degree.
      rcases (harmonicExtension_spec (n := n) (r := r) f).degree_le with ⟨p, hpdeg, hpeval⟩
      refine ⟨MultilinearPoly.permute σ p, ?_, ?_⟩
      · exact MultilinearPoly.hasDegreeAtMost_permute (n := n) (d := min r (n - r)) σ p hpdeg
      · intro x
        -- Evaluate the permuted polynomial and rewrite by `eval_permute`.
        simp [MultilinearPoly.eval_permute, hpeval]
  -- Uniqueness of harmonic extension.
  exact
    harmonicExtension_unique (n := n) (r := r) hrn (_root_.Slice.permAct (m := n) (k := r) σ f)
      (harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f))
      (fun x => harmonicExtension f (fun i => x (σ i)))
      (harmonicExtension_spec (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f))
      hperm

/-- For `r ≤ n`, `E_{𝒢_p}[f̃ · g̃]` is unchanged when the same coordinate permutation `σ` is
applied to both `f` and `g` (`f̃` the harmonic extension). -/
lemma gaussianMeanP_harmonicExtension_mul_permAct_eq {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (p : ℝ) (σ : Equiv.Perm (Fin n))
    (f g : Slice n r → ℝ) :
    gaussianMeanP n p (fun x =>
        harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f) x *
          harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ g) x) =
      gaussianMeanP n p (fun x => harmonicExtension f x * harmonicExtension g x) := by
  -- Push the permutation through `harmonicExtension`, then use permutation-invariance of `gaussianMeanP`.
  have hf :
      harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f) =
        fun x => harmonicExtension f (fun i => x (σ i)) :=
    harmonicExtension_permAct (n := n) (r := r) hrn σ f
  have hg :
      harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ g) =
        fun x => harmonicExtension g (fun i => x (σ i)) :=
    harmonicExtension_permAct (n := n) (r := r) hrn σ g
  have hperm :=
    gaussianMeanP_comp_perm (n := n) (p := p) (σ := σ)
      (f := fun x : Fin n → ℝ => harmonicExtension f x * harmonicExtension g x)
  simpa [hf, hg] using hperm
