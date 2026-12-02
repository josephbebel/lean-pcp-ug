import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Order.Support

/-!
# Compactly supported `C¹` test functions and vector fields

This file defines the test functions `C1cScalar` and test vector fields `C1cField` (compactly
supported `C¹` maps on `ℝⁿ`) used for Gaussian BV functions and sets of finite perimeter, with
their `ℝ`-module structures, the sup bound `supAbs`, and the embedding `scalarToField` of scalar
tests as coordinate vector fields `φ eᵢ`.
-/

namespace Gaussian

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-!
## Compactly supported `C¹` scalar test functions
-/

/-- A compactly supported `C¹` function `ℝⁿ → ℝ`, used as a scalar test function. -/
structure C1cScalar (n : ℕ) where
  toFun : (Fin n → ℝ) → ℝ
  contDiff : ContDiff ℝ 1 toFun
  hasCompactSupport : HasCompactSupport toFun

namespace C1cScalar

instance : CoeFun (C1cScalar n) (fun _ => (Fin n → ℝ) → ℝ) := ⟨C1cScalar.toFun⟩

@[ext] lemma ext {f g : C1cScalar n} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf hc =>
    cases g with
    | mk g hg gc =>
      have hfg : f = g := funext h
      subst hfg
      have : hf = hg := Subsingleton.elim _ _
      subst this
      have : hc = gc := Subsingleton.elim _ _
      subst this
      rfl

instance : Zero (C1cScalar n) where
  zero :=
    { toFun := 0
      contDiff := by exact contDiff_const
      hasCompactSupport := by
        simpa using (HasCompactSupport.zero : HasCompactSupport (0 : (Fin n → ℝ) → ℝ)) }

instance : Add (C1cScalar n) where
  add f g :=
    { toFun := f.toFun + g.toFun
      contDiff := f.contDiff.add g.contDiff
      hasCompactSupport := HasCompactSupport.add f.hasCompactSupport g.hasCompactSupport }

instance : Neg (C1cScalar n) where
  neg f :=
    { toFun := -f.toFun
      contDiff := f.contDiff.neg
      hasCompactSupport := f.hasCompactSupport.neg }

instance : Sub (C1cScalar n) where
  sub f g := f + (-g)

instance : SMul ℝ (C1cScalar n) where
  smul c f :=
    { toFun := c • f.toFun
      contDiff := (contDiff_const.smul f.contDiff)
      hasCompactSupport := by
        -- Compact support is preserved under constant scalar multiplication.
        refine f.hasCompactSupport.comp_left (g := fun y : ℝ => c • y) ?_
        simp }

@[simp] lemma zero_apply (x : Fin n → ℝ) : (0 : C1cScalar n) x = 0 := rfl

@[simp] lemma add_apply (f g : C1cScalar n) (x : Fin n → ℝ) : (f + g) x = f x + g x := rfl

@[simp] lemma neg_apply (f : C1cScalar n) (x : Fin n → ℝ) : (-f) x = -f x := rfl

@[simp] lemma smul_apply (c : ℝ) (f : C1cScalar n) (x : Fin n → ℝ) : (c • f) x = c • f x := rfl

/-!
## A canonical sup bound for `|φ|`

This is used to scale arbitrary test functions to satisfy a `|φ| ≤ 1` hypothesis.
-/

/-- The (real) supremum of the range of `x ↦ |φ x|`. -/
noncomputable def supAbs (φ : C1cScalar n) : ℝ :=
  sSup (Set.range fun x : Fin n → ℝ => |φ x|)

lemma bddAbove_range_abs (φ : C1cScalar n) :
    BddAbove (Set.range fun x : Fin n → ℝ => |φ x|) := by
  -- Range is compact since `|φ|` is continuous and has compact support.
  have hcont : Continuous fun x : Fin n → ℝ => |φ x| :=
    (continuous_abs : Continuous fun t : ℝ => |t|).comp φ.contDiff.continuous
  have hcomp : HasCompactSupport fun x : Fin n → ℝ => |φ x| :=
    (C1cScalar.hasCompactSupport φ).abs
  have hIsCompact : IsCompact (Set.range fun x : Fin n → ℝ => |φ x|) :=
    hcomp.isCompact_range hcont
  exact hIsCompact.bddAbove

lemma abs_le_supAbs (φ : C1cScalar n) (x : Fin n → ℝ) : |φ x| ≤ supAbs φ := by
  have hbdd : BddAbove (Set.range fun x : Fin n → ℝ => |φ x|) := bddAbove_range_abs (n := n) φ
  exact le_csSup hbdd ⟨x, rfl⟩

lemma supAbs_nonneg (φ : C1cScalar n) : 0 ≤ supAbs φ := by
  have h0 : |φ (0 : Fin n → ℝ)| ≤ supAbs (n := n) φ := by
    simpa using abs_le_supAbs (n := n) φ (0 : Fin n → ℝ)
  exact le_trans (abs_nonneg _) h0

instance : AddCommGroup (C1cScalar n) where
  add := (· + ·)
  add_assoc a b c := by ext x; simp [add_assoc]
  zero := 0
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  nsmul_zero a := by rfl
  nsmul_succ m a := by rfl
  neg := Neg.neg
  sub := (· - ·)
  zsmul := zsmulRec
  sub_eq_add_neg a b := by rfl
  zsmul_zero' a := by rfl
  zsmul_succ' m a := by rfl
  zsmul_neg' m a := by rfl
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]

instance : Module ℝ (C1cScalar n) where
  smul := (· • ·)
  one_smul a := by ext x; simp
  mul_smul r s a := by ext x; simp [mul_assoc]
  smul_zero r := by ext x; simp
  smul_add r a b := by ext x; simp [mul_add]
  add_smul r s a := by ext x; simp [add_mul]
  zero_smul a := by ext x; simp

end C1cScalar

/-!
## Compactly supported `C¹` vector fields
-/

/-- A compactly supported `C¹` vector field `ℝⁿ → ℝⁿ`, used as a test vector field. -/
structure C1cField (n : ℕ) where
  toFun : (Fin n → ℝ) → (Fin n → ℝ)
  contDiff : ContDiff ℝ 1 toFun
  hasCompactSupport : HasCompactSupport toFun

namespace C1cField

instance : CoeFun (C1cField n) (fun _ => (Fin n → ℝ) → (Fin n → ℝ)) := ⟨C1cField.toFun⟩

@[ext] lemma ext {f g : C1cField n} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf hc =>
    cases g with
    | mk g hg gc =>
      have hfg : f = g := funext h
      subst hfg
      have : hf = hg := Subsingleton.elim _ _
      subst this
      have : hc = gc := Subsingleton.elim _ _
      subst this
      rfl

instance : Zero (C1cField n) where
  zero :=
    { toFun := 0
      contDiff := by exact contDiff_const
      hasCompactSupport := by
        simpa using (HasCompactSupport.zero : HasCompactSupport (0 : (Fin n → ℝ) → Fin n → ℝ)) }

instance : Add (C1cField n) where
  add f g :=
    { toFun := f.toFun + g.toFun
      contDiff := f.contDiff.add g.contDiff
      hasCompactSupport := HasCompactSupport.add f.hasCompactSupport g.hasCompactSupport }

instance : Neg (C1cField n) where
  neg f :=
    { toFun := -f.toFun
      contDiff := f.contDiff.neg
      hasCompactSupport := f.hasCompactSupport.neg }

instance : Sub (C1cField n) where
  sub f g := f + (-g)

instance : SMul ℝ (C1cField n) where
  smul c f :=
    { toFun := c • f.toFun
      contDiff := (contDiff_const.smul f.contDiff)
      hasCompactSupport := by
        refine f.hasCompactSupport.comp_left (g := fun y : Fin n → ℝ => c • y) ?_
        simp }

@[simp] lemma zero_apply (x : Fin n → ℝ) : (0 : C1cField n) x = 0 := rfl

@[simp] lemma add_apply (f g : C1cField n) (x : Fin n → ℝ) : (f + g) x = f x + g x := rfl

@[simp] lemma neg_apply (f : C1cField n) (x : Fin n → ℝ) : (-f) x = -f x := rfl

@[simp] lemma smul_apply (c : ℝ) (f : C1cField n) (x : Fin n → ℝ) : (c • f) x = c • f x := rfl

instance : AddCommGroup (C1cField n) where
  add := (· + ·)
  add_assoc a b c := by ext x; simp [add_assoc]
  zero := 0
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  nsmul_zero a := by rfl
  nsmul_succ m a := by rfl
  neg := Neg.neg
  sub := (· - ·)
  zsmul := zsmulRec
  sub_eq_add_neg a b := by rfl
  zsmul_zero' a := by rfl
  zsmul_succ' m a := by rfl
  zsmul_neg' m a := by rfl
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]

instance : Module ℝ (C1cField n) where
  smul := (· • ·)
  one_smul a := by ext x; simp
  mul_smul r s a := by ext x j; simp [mul_assoc]
  smul_zero r := by ext x; simp
  smul_add r a b := by ext x j; simp [mul_add]
  add_smul r s a := by ext x j; simp [add_mul]
  zero_smul a := by ext x; simp

end C1cField

/-!
## Embedding scalar tests into vector fields

Given a scalar test function `φ` and an index `i`, we form the vector field `φ eᵢ`.
-/

/-- The coordinate vector field `φ eᵢ`: its `i`-th component is `φ` and all others are `0`. -/
def scalarToField (i : Fin n) (φ : C1cScalar n) : C1cField n where
  toFun := fun x j => if j = i then φ x else 0
  contDiff := by
    -- Each coordinate is a `C¹` function; piecewise-if on a finite discrete index is fine.
    classical
    -- Prove `ContDiff` coordinatewise using `contDiff_pi`.
    refine (contDiff_pi.2 ?_)
    intro j
    by_cases hj : j = i
    · subst hj
      simpa using (φ.contDiff)
    · simpa [hj]
        using (contDiff_const : ContDiff ℝ 1 fun _ : (Fin n → ℝ) => (0 : ℝ))
  hasCompactSupport := by
    classical
    -- `support (φ·eᵢ) ⊆ support φ`.
    refine (φ.hasCompactSupport.mono ?_)
    intro x hxField
    -- If `φ x = 0`, then the whole vector field vanishes at `x`.
    have hxField_ne : (fun j : Fin n => if j = i then φ x else 0) ≠ 0 :=
      (Function.mem_support.1 hxField)
    have hφ_ne : φ x ≠ 0 := by
      intro hφ0
      apply hxField_ne
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hφ0]
      · simp [hj]
    exact (Function.mem_support.2 hφ_ne)

end

end Gaussian
