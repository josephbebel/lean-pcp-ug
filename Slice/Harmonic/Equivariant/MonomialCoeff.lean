import Slice.Harmonic.Polynomial.Uniqueness
import Slice.Harmonic.Equivariant.Diagonalization
import Slice.Harmonic.Polynomial.Dimension
import Slice.Harmonic.Polynomial.PermuteRestrict
import ForMathlib.LinearAlgebra.TraceIsProj
import Boolean.Polynomial.Permute
import Slice.YoungBasis.Basic
import Mathlib.LinearAlgebra.Trace
open Finset

/-!
# Monomial invariance: the top coefficient of a harmonic projection

This file proves the algebraic input to Lemma 5.1 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice* (CCC 2016), used in `character_invariance_bound`:
for a degree-`d` monomial `m`, the coefficient of `m` in its harmonic projection
is `(choose n d - choose n (d-1)) / choose n d = (n-2d+1)/(n-d+1)`.

The proof is a trace and symmetry argument on the pure-degree-`d` coefficient space, parallel to
`Slice.Harmonic.Equivariant.MonomialTrace` (but for multilinear polynomials):
- trace(projection) = dimension(image),
- symmetry to show all diagonal entries are equal.
-/

namespace Slice

open BigOperators Real
open scoped BigOperators

namespace MultilinearPoly
open Boolean Boolean.MultilinearPoly

noncomputable section

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-! ## A pure-degree truncation operator -/

/-- The degree-`d` homogeneous part of a multilinear polynomial: keep the coefficients of the
monomials `x_S` with `|S| = d` and set all others to zero. -/
noncomputable def pureDegreePart (n d : ℕ) : MultilinearPoly n →ₗ[ℝ] MultilinearPoly n where
  toFun p := ⟨fun S => if S.card = d then p.coeff S else 0⟩
  map_add' p q := by
    ext S
    by_cases hS : S.card = d <;> simp [hS]
  map_smul' a p := by
    ext S
    by_cases hS : S.card = d <;> simp [hS]

@[simp] lemma pureDegreePart_coeff (n d : ℕ) (p : MultilinearPoly n) (S : Finset (Fin n)) :
    (pureDegreePart n d p).coeff S = if S.card = d then p.coeff S else 0 := rfl

lemma pureDegreePart_mem_pureDegreeSubmodule (n d : ℕ) (p : MultilinearPoly n) :
    pureDegreePart n d p ∈ pureDegreeSubmodule n d := by
  intro S hS
  simp [pureDegreePart, hS]

lemma pureDegreePart_eq_self_of_mem_pureDegreeSubmodule (n d : ℕ) (p : MultilinearPoly n)
    (hp : p ∈ pureDegreeSubmodule n d) :
    pureDegreePart n d p = p := by
  ext S
  by_cases hS : S.card = d
  · simp [pureDegreePart, hS]
  · have : p.coeff S = 0 := hp S hS
    simp [pureDegreePart, hS, this]

lemma hasDegreeAtMost_of_mem_pureDegreeSubmodule (n d : ℕ) (p : MultilinearPoly n)
    (hp : p ∈ pureDegreeSubmodule n d) :
    p.hasDegreeAtMost d := by
  intro S hS
  have hne : S.card ≠ d := by omega
  exact hp S hne

/-! ## Permutation compatibility for `toMultilinearPoly` -/

lemma indicatorVec_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (fun i : Fin n => indicatorVec T (σ i)) = indicatorVec (T.image σ.symm) := by
  classical
  ext i
  by_cases hi : σ i ∈ T
  · have : i ∈ T.image σ.symm := by
      refine Finset.mem_image.mpr ?_
      refine ⟨σ i, hi, by simp⟩
    simp [indicatorVec, hi, this]
  · have : i ∉ T.image σ.symm := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hjT, hj⟩
      have : j = σ i := by simpa using congrArg σ hj
      exact hi (this ▸ hjT)
    simp [indicatorVec, hi, this]

lemma toMultilinearPoly_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    toMultilinearPoly (n := n) (fun x => F (fun i => x (σ i))) =
      MultilinearPoly.permute σ (toMultilinearPoly (n := n) F) := by
  classical
  ext U
  -- Expand the coefficient definition, then reindex the powerset by `T ↦ T.image σ.symm`.
  simp only [toMultilinearPoly_coeff, MultilinearPoly.coeff_permute]
  have hcomp :
      ∀ T : Finset (Fin n),
        F (fun i => indicatorVec T (σ i)) = F (indicatorVec (T.image σ.symm)) := by
    intro T
    simp [indicatorVec_comp_perm (σ := σ) (T := T)]
  simp_rw [hcomp]
  have hcardU : (U.image σ.symm).card = U.card := by
    simpa using card_image_perm (σ := σ.symm) (S := U)
  refine Finset.sum_bij (fun T _ => T.image σ.symm) ?_ ?_ ?_ ?_
  · intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have himg : T.image σ.symm ⊆ U.image σ.symm := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
      exact Finset.mem_image.mpr ⟨y, hTU hyT, rfl⟩
    exact Finset.mem_powerset.mpr himg
  · intro T₁ hT₁ T₂ hT₂ hEq
    -- Injective on `U.powerset`.
    have hEq' : (T₁.image σ.symm).image σ = (T₂.image σ.symm).image σ := by
      simp [hEq]
    have h1 : (T₁.image σ.symm).image σ = T₁ := by
      simp [Finset.image_image]
    have h2 : (T₂.image σ.symm).image σ = T₂ := by
      simp [Finset.image_image]
    simpa [h1, h2] using hEq'
  · intro T hT
    -- Surjectivity: given `T ⊆ U.image σ.symm`, take preimage by `σ`.
    refine ⟨T.image σ, ?_, ?_⟩
    · -- `T.image σ ∈ U.powerset`
      have hTU : T ⊆ U.image σ.symm := Finset.mem_powerset.mp hT
      have hpre : T.image σ ⊆ U := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
        have hyUimg : y ∈ U.image σ.symm := hTU hyT
        rcases Finset.mem_image.mp hyUimg with ⟨u, huU, hu⟩
        have hu' : u = σ y := by
          have := congrArg σ hu
          simpa using this
        simpa [hu'] using huU
      exact Finset.mem_powerset.mpr hpre
    · -- `(T.image σ).image σ.symm = T`
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        simpa using hz
      · intro hx
        refine Finset.mem_image.mpr ?_
        refine ⟨σ x, ?_, by simp⟩
        refine Finset.mem_image.mpr ?_
        refine ⟨x, hx, by simp⟩
  · intro T hT
    -- Show the summand is preserved by the reindexing map.
    have hcardT : (T.image σ.symm).card = T.card := by
      simpa using card_image_perm (σ := σ.symm) (S := T)
    have hpow :
        (-1 : ℝ) ^ (U.card - T.card) = (-1 : ℝ) ^ ((U.image σ.symm).card - (T.image σ.symm).card) := by
      simp [hcardU, hcardT]
    simp [hpow, hcardU, hcardT]

lemma pureDegreePart_permute (n d : ℕ) (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    pureDegreePart n d (MultilinearPoly.permute σ p) =
      MultilinearPoly.permute σ (pureDegreePart n d p) := by
  classical
  ext S
  have hcard : (S.image σ.symm).card = S.card := by
    simpa using card_image_perm (σ := σ.symm) (S := S)
  by_cases hS : S.card = d
  · have hS' : (S.image σ.symm).card = d := by simpa [hcard] using hS
    simp [pureDegreePart, hS, hS']
  · have hS' : (S.image σ.symm).card ≠ d := by simpa [hcard] using hS
    simp [pureDegreePart, hS, hS']

/-! ## The “top-degree harmonic projection” endomorphism -/

/-- Restrict a multilinear polynomial to the slice `Slice n r`, take the harmonic extension of the
restriction, and keep its degree-`d` homogeneous part. -/
noncomputable def topDegreeHarmonicProj (n r d : ℕ) (hrn : r ≤ n) :
    MultilinearPoly n →ₗ[ℝ] MultilinearPoly n :=
  (pureDegreePart n d).comp
    ((toMultilinearPolyLinearMap n).comp
      ((harmonicExtensionLinearMap (n := n) (r := r) hrn).comp
        (restrictSlice (n := n) (r := r))))

lemma topDegreeHarmonicProj_apply (n r d : ℕ) (hrn : r ≤ n) (p : MultilinearPoly n) :
    topDegreeHarmonicProj n r d hrn p =
      pureDegreePart n d
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r)
          (restrictSlice (n := n) (r := r) p))) := by
  rfl

lemma topDegreeHarmonicProj_permute (n r d : ℕ) (hrn : r ≤ n)
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    topDegreeHarmonicProj n r d hrn (MultilinearPoly.permute σ p) =
      MultilinearPoly.permute σ (topDegreeHarmonicProj n r d hrn p) := by
  classical
  -- Push the permutation through each stage: restrictSlice, harmonicExtension,
  -- toMultilinearPoly, truncation.
  have h_restrict :
      restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ p) =
        permAct (m := n) (k := r) σ (restrictSlice (n := n) (r := r) p) := by
    simpa using
      (restrictSlice_permute (n := n) (r := r) (σ := σ) (p := p))
  have h_hext :
      harmonicExtension (n := n) (r := r)
          (permAct (m := n) (k := r) σ (restrictSlice (n := n) (r := r) p)) =
        fun x => harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p)
          (fun i => x (σ i)) := by
    simpa using
      (harmonicExtension_permAct (n := n) (r := r) (hrn := hrn) (σ := σ)
        (f := restrictSlice (n := n) (r := r) p))
  have h_to :
      toMultilinearPoly (n := n)
          (fun x =>
            harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p)
              (fun i => x (σ i))) =
        MultilinearPoly.permute σ
          (toMultilinearPoly (n := n)
            (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p))) := by
    simpa using
      (toMultilinearPoly_comp_perm (n := n) (σ := σ)
        (F := harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p)))
  simp [topDegreeHarmonicProj_apply, h_restrict, h_hext, h_to, pureDegreePart_permute]

/-! ## Coefficient-space conjugation for trace/diagonal computations -/

/-- The `d`-subsets of `Fin n`, which index the coordinates of `pureDegreeSubmodule n d`. -/
abbrev DegreeIndex (n d : ℕ) : Type := {S : Finset (Fin n) // S.card = d}

/-- A homogeneous degree-`d` multilinear polynomial is determined by its coefficients on the
`d`-subsets: the linear equivalence `pureDegreeSubmodule n d ≃ (DegreeIndex n d → ℝ)`. -/
noncomputable def pureDegreeCoeffEquiv (n d : ℕ) :
    pureDegreeSubmodule n d ≃ₗ[ℝ] (DegreeIndex n d → ℝ) := by
  classical
  -- This is the same equivalence used in `finrank_pureDegreeSubmodule`.
  refine
    LinearEquiv.ofBijective
      { toFun := fun p S => p.1.coeff S.1
        map_add' := by intro p q; rfl
        map_smul' := by intro a p; rfl } ?_
  -- Bijectivity: inverse reconstructs coefficients on the `d`-layer and zeros elsewhere.
  constructor
  · intro p q hpq
    apply Subtype.ext
    ext S
    by_cases hS : S.card = d
    · have := congrArg (fun f => f ⟨S, hS⟩) hpq
      simpa using this
    · -- Off-degree coefficients are zero in `pureDegreeSubmodule`.
      have hp0 : p.1.coeff S = 0 := p.2 S hS
      have hq0 : q.1.coeff S = 0 := q.2 S hS
      simp [hp0, hq0]
  · intro f
    let p : MultilinearPoly n :=
      ⟨fun S => if hS : S.card = d then f ⟨S, hS⟩ else 0⟩
    have hp : p ∈ pureDegreeSubmodule n d := by
      intro S hS
      simp [p, hS]
    refine ⟨⟨p, hp⟩, ?_⟩
    funext S
    simp [p, S.2]

@[simp] lemma pureDegreeCoeffEquiv_apply (n d : ℕ) (p : pureDegreeSubmodule n d)
    (S : DegreeIndex n d) :
    pureDegreeCoeffEquiv (n := n) (d := d) p S = p.1.coeff S.1 := rfl

/-! ## A generic trace formula for coordinate function spaces -/

lemma trace_eq_sum_single_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    LinearMap.trace ℝ (ι → ℝ) A = ∑ i : ι, A (Pi.single i (1 : ℝ)) i := by
  classical
  -- Use the coordinate basis `Pi.basisFun`, whose vectors are exactly `Pi.single _ 1`.
  calc
    LinearMap.trace ℝ (ι → ℝ) A
        = (LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) A).trace := by
            simpa using (LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι) A)
    _ = ∑ i : ι, (LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) A) i i := by
          rfl
    _ = ∑ i : ι, A (Pi.single i (1 : ℝ)) i := by
          refine Fintype.sum_congr
            (fun i : ι =>
              (LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) A) i i)
            (fun i : ι => A (Pi.single i (1 : ℝ)) i) ?_
          intro i
          have hsingle : (fun j : ι => if j = i then (1 : ℝ) else 0) = Pi.single i (1 : ℝ) := by
            funext j
            by_cases hj : j = i <;> simp [hj]
          simp

lemma harmonicOp_pureDegreePart_eq_zero {n d : ℕ} [DecidableEq (Fin n)]
    (hdpos : 0 < d) (p : MultilinearPoly n) (hp : harmonicOp (n := n) p = 0) :
    harmonicOp (n := n) (pureDegreePart n d p) = 0 := by
  -- Align `DecidableEq` instances so `insert`-expressions match definitional equalities in simp.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hinst
  ext T
  by_cases hTd : T.card = d - 1
  · -- For `|T| = d-1`, `harmonicOp` only depends on degree-d coefficients.
    have hd1 : 1 ≤ d := Nat.succ_le_iff.2 hdpos
    have hTcard : T.card + 1 = d := by
      calc
        T.card + 1 = (d - 1) + 1 := by simp [hTd]
        _ = d := Nat.sub_add_cancel hd1
    have hcoeff :
        (harmonicOp (n := n) (pureDegreePart n d p)).coeff T =
          (harmonicOp (n := n) p).coeff T := by
      simp only [harmonicOp_coeff, pureDegreePart_coeff]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ T
      · simp [hi]
      · have hcard : (insert i T).card = d := by
          simp [Finset.card_insert_of_notMem hi, hTcard]
        -- Truncation keeps the `d`-card coefficient.
        simp [hi, hcard]
    simpa [hcoeff, coeff_zero] using congrArg (fun q => q.coeff T) hp
  · -- Otherwise, truncation kills all coefficients needed by `harmonicOp`.
    have hkill : ∀ i : Fin n, i ∉ T → (insert i T).card ≠ d := by
      intro i hi
      have hins : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hi
      intro hEq
      have hTcard : T.card + 1 = d := by simpa [hins] using hEq
      have : T.card = d - 1 := Nat.eq_sub_of_add_eq hTcard
      exact hTd this
    simp only [harmonicOp_coeff, pureDegreePart_coeff]
    refine Finset.sum_eq_zero ?_
    intro i _
    by_cases hi : i ∈ T
    · simp [hi]
    · have hcard : (insert i T).card ≠ d := hkill i hi
      have hcard' : T.card + 1 ≠ d := by
        simpa [Finset.card_insert_of_notMem hi] using hcard
      simp [hi, Finset.card_insert_of_notMem hi, hcard']

lemma permute_basisPoly {n : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    MultilinearPoly.permute σ (basisPoly (n := n) S) = basisPoly (n := n) (S.image σ) := by
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance mismatch in
  -- `Finset.image`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  ext T
  by_cases hEq : T = S.image σ
  · subst hEq
    have hpre : (S.image σ).image σ.symm = S := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨y, hyT, rfl⟩
        rcases Finset.mem_image.mp hyT with ⟨z, hzS, rfl⟩
        simpa using hzS
      · intro hx
        refine Finset.mem_image.mpr ?_
        refine ⟨σ x, ?_, by simp⟩
        exact Finset.mem_image.mpr ⟨x, hx, by simp⟩
    simp [MultilinearPoly.coeff_permute, basisPoly]
    exact hpre
  · have hpre : ¬T.image σ.symm = S := by
      intro hTS
      have himg : (T.image σ.symm).image σ = S.image σ := by
        simpa using congrArg (fun U => U.image σ) hTS
      have hL : (T.image σ.symm).image σ = T := by
        simp [Finset.image_image]
      have : T = S.image σ := by
        simpa [hL] using himg
      exact hEq this
    simp [MultilinearPoly.coeff_permute, basisPoly, hEq]
    exact hpre

/-! ## Main result: coefficient of a monomial in its harmonic projection -/

/-- Monomial invariance, top coefficient (the input to Lemma 5.1): for `|S| = d` with `0 < d`,
`2d ≤ n` and `d ≤ min r (n - r)`, the coefficient of `x_S` in the harmonic extension of the
restriction of `x_S` to `Slice n r` is `(choose n d - choose n (d-1)) / choose n d`. -/
lemma basisPoly_harmonicProjection_coeff_self_eq_choose_ratio
    {n r d : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hdpos : 0 < d) (hdn : 2 * d ≤ n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    let q :=
      toMultilinearPoly (n := n)
        (harmonicExtension (n := n) (r := r)
          (restrictSlice (n := n) (r := r) (basisPoly (n := n) S)))
    q.coeff S = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
  classical
  intro q
  -- Fix the `AddCommGroup`/`Module` structure on the carrier of `pureDegreeSubmodule n d` once,
  -- before defining `Ppd`/`Hpd`, to avoid definitional-equality issues in later instance search.
  let module_MPoly' : Module ℝ (MultilinearPoly n) := by infer_instance
  let instAddPure : AddCommGroup (pureDegreeSubmodule n d) :=
    Submodule.addCommGroup (module_M := module_MPoly') (pureDegreeSubmodule n d)
  let instModPure : Module ℝ (pureDegreeSubmodule n d) :=
    Submodule.module (module_M := module_MPoly') (pureDegreeSubmodule n d)
  let : AddCommGroup (pureDegreeSubmodule n d) := instAddPure
  let : Module ℝ (pureDegreeSubmodule n d) := instModPure
  let topProj : MultilinearPoly n →ₗ[ℝ] MultilinearPoly n :=
    topDegreeHarmonicProj n r d hrn
  let Ppd : pureDegreeSubmodule n d →ₗ[ℝ] pureDegreeSubmodule n d :=
    LinearMap.codRestrict (pureDegreeSubmodule n d)
    (topProj.comp (pureDegreeSubmodule n d).subtype)
      (by
        intro p
        exact pureDegreePart_mem_pureDegreeSubmodule (n := n) (d := d)
          (toMultilinearPoly (n := n)
            (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p.1))))
  -- The target submodule inside `pureDegreeSubmodule n d` is `harmonicSubmodule` via `comap`.
  let Hpd : Submodule ℝ (pureDegreeSubmodule n d) :=
    (harmonicSubmodule n).comap (pureDegreeSubmodule n d).subtype
  have hproj : LinearMap.IsProj Hpd Ppd := by
    refine LinearMap.IsProj.mk ?_ ?_
    · intro p
      -- Range is harmonic: harmonicity survives truncation of top degree.
      have hharm_full :
          toMultilinearPoly (n := n)
              (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p.1))
            ∈ harmonicSubmodule n := by
        simpa using
          (harmonicExtension_mem_harmonicSubmodule (n := n) (r := r)
            (f := restrictSlice (n := n) (r := r) p.1))
      have hharm0 :
          harmonicOp (n := n)
              (toMultilinearPoly (n := n)
                (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p.1))) = 0 := by
        simpa [harmonicSubmodule, LinearMap.mem_ker] using hharm_full
      have hharm_trunc :
          harmonicOp (n := n)
              (pureDegreePart n d
                (toMultilinearPoly (n := n)
                  (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p.1)))) = 0 := by
        exact harmonicOp_pureDegreePart_eq_zero (n := n) (d := d) hdpos _ hharm0
      show Ppd p ∈ Hpd
      have hPpd : (Ppd p).1 = topProj p.1 := by
        rfl
      have :
          topProj p.1 =
            pureDegreePart n d
              (toMultilinearPoly (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p.1))) := by
        simp [topProj, topDegreeHarmonicProj_apply]
      have htop : harmonicOp (topProj p.1) = 0 := by
        simpa [← this] using hharm_trunc
      have : harmonicOp ((Ppd p).1) = 0 := by
        simp [hPpd, htop]
      simpa [Hpd, harmonicSubmodule, LinearMap.mem_ker] using this
    · intro p hp
      -- Fixes the harmonic submodule.
      have hp_harm : harmonicOp (n := n) p.1 = 0 := by
        have : p.1 ∈ harmonicSubmodule n := hp
        simpa [harmonicSubmodule, LinearMap.mem_ker] using this
      have hd_min : d ≤ min r (n - r) := by
        exact le_min hd hd'
      have hp_deg0 : p.1.hasDegreeAtMost d :=
        hasDegreeAtMost_of_mem_pureDegreeSubmodule (n := n) (d := d) p.1 p.2
      have hp_deg : p.1.hasDegreeAtMost (min r (n - r)) :=
        MultilinearPoly.hasDegreeAtMost_mono (n := n) (p := p.1) hd_min hp_deg0
      -- Harmonic extension recovers `p.eval` from its slice restriction.
      have hext :
          harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) p.1) = p.1.eval := by
        simpa using
          (harmonicExtension_restrictSlice_eq_eval (n := n) (r := r) hrn p.1 hp_harm hp_deg)
      apply Subtype.ext
      have :
          topProj p.1 = p.1 := by
        calc
          topProj p.1 =
              pureDegreePart n d
                (toMultilinearPoly (harmonicExtension (restrictSlice (n := n) (r := r) p.1))) := by
            simp [topProj, topDegreeHarmonicProj_apply]
          _ =
              pureDegreePart n d
                (toMultilinearPoly (p.1.eval)) := by
            rw [hext]
          _ = pureDegreePart n d p.1 := by
            simp [toMultilinearPoly_eval_eq (n := n) (p := p.1)]
          _ = p.1 := by
            simp [pureDegreePart_eq_self_of_mem_pureDegreeSubmodule (n := n) (d := d) (p := p.1) p.2]
      exact this
  -- Compute the trace of `Ppd` via the projection formula.
  have htrace :
      LinearMap.trace ℝ (pureDegreeSubmodule n d) Ppd =
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
      have htrace' :
          LinearMap.trace ℝ (pureDegreeSubmodule n d) Ppd = (Module.finrank ℝ Hpd : ℝ) := by
        classical
        -- Make the ambient space finite-dimensional by identifying it with the coefficient space.
        -- Going via `FiniteDimensional` avoids building `Module.Finite` instances for
        -- `Hpd`/`Ppd.ker` by hand.
        let ι : Type := DegreeIndex n d
        let e : pureDegreeSubmodule n d ≃ₗ[ℝ] (ι → ℝ) := pureDegreeCoeffEquiv (n := n) (d := d)
        -- Typeclass inference on the submodule carriers can get stuck on definitional unfolding,
        -- so the ambient instances are passed explicitly.
        let fd :
            @FiniteDimensional ℝ ↥(pureDegreeSubmodule n d)
              (inferInstance : DivisionRing ℝ) instAddPure instModPure :=
          (set_option backward.isDefEq.respectTransparency false in
            @ForMathlib.finiteDimensional_of_linearEquiv_pi ℝ ↥(pureDegreeSubmodule n d) ι
              (inferInstance : Field ℝ) instAddPure instModPure (by infer_instance) e)
        simpa using
          (@ForMathlib.LinearMap.IsProj.trace_eq_finrank_of_finiteDimensional ℝ ↥(pureDegreeSubmodule n d)
            (inferInstance : Field ℝ) instAddPure instModPure fd (p := Hpd) (f := Ppd) hproj)
      have hmap :
          Hpd.map (pureDegreeSubmodule n d).subtype = harmonicSubmodule n ⊓ pureDegreeSubmodule n d := by
        simp [Hpd, Submodule.map_comap_subtype, inf_comm]
      have hfinrank :
          Module.finrank ℝ Hpd =
            Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) := by
        have hfinrank_map :
            Module.finrank ℝ Hpd =
              Module.finrank ℝ ↥(Hpd.map (pureDegreeSubmodule n d).subtype) :=
          (Submodule.finrank_map_subtype_eq (pureDegreeSubmodule n d) Hpd).symm
        have hmap_fin :
            Module.finrank ℝ ↥(Hpd.map (pureDegreeSubmodule n d).subtype) =
              Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) := by
          simpa [hmap] using
            congrArg (fun (K : Submodule ℝ (MultilinearPoly n)) => Module.finrank ℝ ↥K) hmap
        exact hfinrank_map.trans hmap_fin
      have hd1 : 1 ≤ d := Nat.succ_le_iff.2 hdpos
      have hdim :
          Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) =
            Nat.choose n d - Nat.choose n (d - 1) := by
        simpa using
          (MultilinearPoly.finrank_harmonic_pureDegree (n := n) (d := d) hd1 hdn)
      have hfinrankR :
          (Module.finrank ℝ Hpd : ℝ) =
            (Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) : ℝ) :=
        congrArg (fun t => (t : ℝ)) (by simp [hfinrank])
      have htrace_eq :
          LinearMap.trace ℝ (pureDegreeSubmodule n d) Ppd =
            (Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) : ℝ) := by
        calc
          LinearMap.trace ℝ (pureDegreeSubmodule n d) Ppd = (Module.finrank ℝ Hpd : ℝ) := htrace'
          _ = (Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) : ℝ) := hfinrankR
      have hdn_mul : d * 2 ≤ n := by
        simpa [Nat.mul_comm] using hdn
      have hd_le_div :
          d ≤ n / 2 := (Nat.le_div_iff_mul_le (k := 2) (x := d) (y := n) (by decide)).2 hdn_mul
      have hd_half : (d - 1) < n / 2 := (lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hdpos)) hd_le_div)
      have hchoose_mono :
          n.choose (d - 1) ≤ n.choose d := by
        have :
            n.choose (d - 1) ≤
              n.choose ((d - 1) + 1) :=
          Nat.choose_le_succ_of_lt_half_left (r := d - 1) (n := n) hd_half
        simpa [Nat.sub_add_cancel (Nat.succ_le_iff.2 hdpos)] using this
      have hcast_sub :
          ((Nat.choose n d - Nat.choose n (d - 1) : ℕ) : ℝ) =
            (Nat.choose n d : ℝ) - (Nat.choose n (d - 1) : ℝ) :=
        Nat.cast_sub (R := ℝ) hchoose_mono
      have htrace_nat :
          (Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) : ℝ) =
            (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
        have hfin :
            (Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) : ℝ) =
              ((Nat.choose n d - Nat.choose n (d - 1) : ℕ) : ℝ) := by
          simp [hdim]
        simpa [hcast_sub] using hfin
      simpa [htrace_nat] using htrace_eq

  -- Make the `Module` instance on `pureDegreeSubmodule` available for the remaining `trace`
  -- lemmas.
  let module_MPoly' : Module ℝ (MultilinearPoly n) := by infer_instance
  let instAddPure : AddCommGroup (pureDegreeSubmodule n d) :=
    Submodule.addCommGroup (module_M := module_MPoly') (pureDegreeSubmodule n d)
  let instModPure : Module ℝ (pureDegreeSubmodule n d) :=
    Submodule.module (module_M := module_MPoly') (pureDegreeSubmodule n d)
  let : AddCommGroup (pureDegreeSubmodule n d) := instAddPure
  let : Module ℝ (pureDegreeSubmodule n d) := instModPure

  -- Convert trace to a diagonal entry by conjugating to coefficient coordinates.
  let ι : Type := DegreeIndex n d
  let e : pureDegreeSubmodule n d ≃ₗ[ℝ] (ι → ℝ) := pureDegreeCoeffEquiv (n := n) (d := d)
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := e.conj Ppd
  have htraceA : LinearMap.trace ℝ (ι → ℝ) A = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
    have hconj :
        LinearMap.trace ℝ (ι → ℝ) A = LinearMap.trace ℝ (pureDegreeSubmodule n d) Ppd := by
      dsimp [A]
      exact
        (@LinearMap.trace_conj' ℝ (by infer_instance) (pureDegreeSubmodule n d) instAddPure instModPure (ι → ℝ)
          (by infer_instance) (by infer_instance) Ppd e)
    simpa [hconj] using htrace

  let diagPoly : ι → ℝ := fun T => (topProj (basisPoly (n := n) T.1)).coeff T.1

  have hdiag_eq (T : ι) :
      A (Pi.single T (1 : ℝ)) T = diagPoly T := by
    have hbpmem : basisPoly (n := n) T.1 ∈ pureDegreeSubmodule n d := by
      intro U hU
      by_cases hEq : U = T.1
      · subst hEq
        exfalso
        exact hU (by simp [T.2])
      · simp [basisPoly, hEq]
    let bp : pureDegreeSubmodule n d := ⟨basisPoly (n := n) T.1, hbpmem⟩
    have hebp : e bp = Pi.single T (1 : ℝ) := by
      funext U
      have hcoeff : e bp U = (basisPoly (n := n) T.1).coeff U.1 := by
        rfl
      by_cases hUT : U = T
      · subst hUT
        simp [hcoeff, Pi.single, basisPoly_coeff_self]
      · have hUT' : U.1 ≠ T.1 := by
          intro hU1
          exact hUT (Subtype.ext (by simpa using hU1))
        simp [hcoeff, Pi.single, basisPoly_coeff_ne, hUT, hUT']
    have hbpeq : e.symm (Pi.single T (1 : ℝ)) = bp := by
      calc
        e.symm (Pi.single T (1 : ℝ)) = e.symm (e bp) := by simp [hebp]
        _ = bp := by simp
    have hPpd : (Ppd bp).1 = topProj (basisPoly (n := n) T.1) := by
      rfl
    have hcoef : e (Ppd bp) T = (topProj (basisPoly (n := n) T.1)).coeff T.1 := by
      change (Ppd bp).1.coeff T.1 = (topProj (basisPoly (n := n) T.1)).coeff T.1
      simp [hPpd]
    calc
      A (Pi.single T (1 : ℝ)) T
          = e (Ppd (e.symm (Pi.single T (1 : ℝ)))) T := by
            simp [A, LinearEquiv.conj_apply]
      _ = e (Ppd bp) T := by simp [hbpeq]
      _ = (topProj (basisPoly (n := n) T.1)).coeff T.1 := hcoef
      _ = diagPoly T := rfl

  have hdiag_const : ∀ T : ι, diagPoly T = diagPoly ⟨S, hS⟩ := by
    intro T
    have hcard : S.card = T.1.card := by simp [hS, T.2]
    rcases SliceKernel.exists_perm_image_eq_of_card_eq (α := Fin n) S T.1 hcard with ⟨σ, hσ⟩
    have hcomm :=
      topDegreeHarmonicProj_permute (n := n) (r := r) (d := d) (hrn := hrn) (σ := σ)
        (p := basisPoly (n := n) S)
    have hb : MultilinearPoly.permute σ (basisPoly (n := n) S) = basisPoly (n := n) (S.image σ) :=
      permute_basisPoly (n := n) (σ := σ) S
    have htop :
        topProj (basisPoly (n := n) (S.image σ)) =
          MultilinearPoly.permute σ (topProj (basisPoly (n := n) S)) := by
      simpa [topProj, hb] using hcomm
    have himage : (S.image σ).image σ.symm = S := by
      simp [Finset.image_image]
    have hdiag_eq' :
        (topProj (basisPoly (n := n) (S.image σ))).coeff (S.image σ) =
          (topProj (basisPoly (n := n) S)).coeff S := by
      calc
        (topProj (basisPoly (n := n) (S.image σ))).coeff (S.image σ)
            = (MultilinearPoly.permute σ (topProj (basisPoly (n := n) S))).coeff (S.image σ) := by
              rw [htop]
        _ = (topProj (basisPoly (n := n) S)).coeff ((S.image σ).image σ.symm) := by
          have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
            exact Subsingleton.elim _ _
          cases hinst
          simp [MultilinearPoly.coeff_permute]
        _ = (topProj (basisPoly (n := n) S)).coeff S := by
          rw [himage]
    have hdiagS :
        diagPoly ⟨S.image σ, by
            simpa [hS] using (MultilinearPoly.card_image_perm (σ := σ) S)⟩ = diagPoly ⟨S, hS⟩ := by
      simpa [diagPoly] using hdiag_eq'
    have hσ' : S.image σ = T.1 := hσ
    have hval : (⟨S.image σ, by
          simpa [hS] using (MultilinearPoly.card_image_perm (σ := σ) S)⟩ : ι) = T := by
      apply Subtype.ext
      simp [hσ']
    cases hval
    simpa using hdiagS

  have htrace_sum : LinearMap.trace ℝ (ι → ℝ) A = ∑ T : ι, diagPoly T := by
    classical
    have h := trace_eq_sum_single_diag (A := A)
    simpa [hdiag_eq] using h

  have hdiag_sum :
      (∑ T : ι, diagPoly T) = (Fintype.card ι : ℝ) * diagPoly ⟨S, hS⟩ := by
    classical
    have h' : (∑ T : ι, diagPoly T) = ∑ _T : ι, diagPoly ⟨S, hS⟩ := by
      refine Fintype.sum_congr (fun T => diagPoly T) (fun T => diagPoly ⟨S, hS⟩) ?_
      intro T
      exact hdiag_const T
    simp [h', nsmul_eq_mul]

  have hdiag_val :
      diagPoly ⟨S, hS⟩ = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
    have hne : (Nat.choose n d : ℝ) ≠ 0 := by
      have hn : d ≤ n := by omega
      have : 0 < Nat.choose n d := Nat.choose_pos hn
      exact_mod_cast (ne_of_gt this)
    have hcardι : (Fintype.card ι : ℝ) = (Nat.choose n d : ℝ) := by
      simp [ι, DegreeIndex]
    have hne' : (Fintype.card ι : ℝ) ≠ 0 := by simpa [hcardι] using hne
    have :
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ) =
          (Fintype.card ι : ℝ) * diagPoly ⟨S, hS⟩ := by
      calc
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ)
            = LinearMap.trace ℝ (ι → ℝ) A := by simp [htraceA]
        _ = ∑ T : ι, diagPoly T := by simp [htrace_sum]
        _ = (Fintype.card ι : ℝ) * diagPoly ⟨S, hS⟩ := hdiag_sum
    have hmul :
        diagPoly ⟨S, hS⟩ * (Fintype.card ι : ℝ) =
          (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using this.symm
    have hdiv :
        diagPoly ⟨S, hS⟩ =
          (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Fintype.card ι : ℝ) :=
      (eq_div_iff hne').2 hmul
    simpa [hcardι] using hdiv

  have hqcoeff : diagPoly ⟨S, hS⟩ = q.coeff S := by
    have : (topProj (basisPoly (n := n) S)).coeff S = q.coeff S := by
      simp [topProj, topDegreeHarmonicProj_apply, pureDegreePart_coeff, hS, q]
    simpa [diagPoly] using this

  simpa [hqcoeff] using hdiag_val

end

end MultilinearPoly

end Slice
