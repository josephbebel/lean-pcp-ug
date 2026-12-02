import PCP.DHK.HadLintest.Linearity

/-!
# Perfect completeness inverse for the plane-vs-point test

The zero-error case of the inverse theorem for the plane-vs-point linearity test of
Moshkovitz–Raz: if the plane oracle agrees with a word `f` on every sample, then `f` is a global
linear functional (`linearMapOfForallLinTestAccepts`), and that functional agrees with `f` with
probability `1`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} [Field F] {m : ℕ}

/-- The plane parameter `(a, b) ∈ F^2`. -/
def planeParam (a b : F) : HadPlaneParam F :=
  fun i => if i = 0 then a else b

omit [Field F] in
@[simp]
theorem planeParam_zero (a b : F) : planeParam a b 0 = a := by
  simp [planeParam]

omit [Field F] in
@[simp]
theorem planeParam_one (a b : F) : planeParam a b 1 = b := by
  simp [planeParam]

@[simp]
theorem planeParam_add (a b c d : F) :
    planeParam a b + planeParam c d = planeParam (a + c) (b + d) := by
  ext i
  fin_cases i <;> simp [planeParam]

@[simp]
theorem planeParam_smul (c a b : F) :
    c • planeParam a b = planeParam (c * a) (c * b) := by
  ext i
  fin_cases i <;> simp [planeParam]

@[simp]
theorem planeLinearMap_planeParam
    (z y : HadAmbient F m) (a b : F) :
    LinTestSample.planeLinearMap z y (planeParam a b) = a • z + b • y := by
  simp [LinTestSample.planeLinearMap_apply]

/--
If the plane-vs-point test accepts on every sample, the tested word is additive.
-/
theorem additive_of_forall_linTestAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (haccept : ∀ R : LinTestSample F m, linTestAccepts f A R)
    (x y : HadAmbient F m) :
    f (x + y) = f x + f y := by
  let p10 : HadPlaneParam F := planeParam 1 0
  let p01 : HadPlaneParam F := planeParam 0 1
  let p11 : HadPlaneParam F := planeParam 1 1
  have h10 :
      A (x, y) p10 = f x := by
    simpa [p10, linTestAccepts, LinTestSample.oracleValue, LinTestSample.view,
      LinTestSample.query] using
      haccept ({ z := x, y := y, t := p10 } : LinTestSample F m)
  have h01 :
      A (x, y) p01 = f y := by
    simpa [p01, linTestAccepts, LinTestSample.oracleValue, LinTestSample.view,
      LinTestSample.query] using
      haccept ({ z := x, y := y, t := p01 } : LinTestSample F m)
  have h11 :
      A (x, y) p11 = f (x + y) := by
    simpa [p11, linTestAccepts, LinTestSample.oracleValue, LinTestSample.view,
      LinTestSample.query] using
      haccept ({ z := x, y := y, t := p11 } : LinTestSample F m)
  have hp : p11 = p10 + p01 := by
    ext i
    fin_cases i <;> simp [p11, p10, p01]
  calc
    f (x + y) = A (x, y) p11 := h11.symm
    _ = A (x, y) (p10 + p01) := by rw [hp]
    _ = A (x, y) p10 + A (x, y) p01 := by rw [map_add]
    _ = f x + f y := by rw [h10, h01]

/--
If the plane-vs-point test accepts on every sample, the tested word commutes with scalar
multiplication.
-/
theorem smul_of_forall_linTestAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (haccept : ∀ R : LinTestSample F m, linTestAccepts f A R)
    (c : F) (x : HadAmbient F m) :
    f (c • x) = c • f x := by
  let pc0 : HadPlaneParam F := planeParam c 0
  let p10 : HadPlaneParam F := planeParam 1 0
  have hc :
      A (x, 0) pc0 = f (c • x) := by
    simpa [pc0, linTestAccepts, LinTestSample.oracleValue, LinTestSample.view,
      LinTestSample.query] using
      haccept ({ z := x, y := 0, t := pc0 } : LinTestSample F m)
  have h1 :
      A (x, 0) p10 = f x := by
    simpa [p10, linTestAccepts, LinTestSample.oracleValue, LinTestSample.view,
      LinTestSample.query] using
      haccept ({ z := x, y := 0, t := p10 } : LinTestSample F m)
  have hp : pc0 = c • p10 := by
    ext i
    fin_cases i <;> simp [pc0, p10]
  calc
    f (c • x) = A (x, 0) pc0 := hc.symm
    _ = A (x, 0) (c • p10) := by rw [hp]
    _ = c • A (x, 0) p10 := by rw [map_smul]
    _ = c • f x := by rw [h1]

/--
A word accepted by some plane oracle on every sample, as a global linear functional.
-/
def linearMapOfForallLinTestAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (haccept : ∀ R : LinTestSample F m, linTestAccepts f A R) :
    HadAmbient F m →ₗ[F] F where
  toFun := f
  map_add' := additive_of_forall_linTestAccepts f A haccept
  map_smul' := smul_of_forall_linTestAccepts f A haccept

@[simp]
theorem linearMapOfForallLinTestAccepts_apply
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (haccept : ∀ R : LinTestSample F m, linTestAccepts f A R)
    (x : HadAmbient F m) :
    linearMapOfForallLinTestAccepts f A haccept x = f x := rfl

theorem exists_linear_of_forall_linTestAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (haccept : ∀ R : LinTestSample F m, linTestAccepts f A R) :
    ∃ L : HadAmbient F m →ₗ[F] F, ∀ x : HadAmbient F m, L x = f x :=
  ⟨linearMapOfForallLinTestAccepts f A haccept, fun _x => rfl⟩

/--
The linear functional extracted from a perfectly accepting plane oracle agrees with the word with
probability `1`.
-/
theorem linearAgreementProb_linearMapOfForallLinTestAccepts_eq_one
    [Fintype F] [Nonempty (HadAmbient F m)] [DecidableEq F]
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (haccept : ∀ R : LinTestSample F m, linTestAccepts f A R) :
    linearAgreementProb f (linearMapOfForallLinTestAccepts f A haccept) = 1 := by
  classical
  unfold linearAgreementProb eventProb Probability.avg
  have hcard : (Fintype.card (HadAmbient F m) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul]

end HadLintest

end

end PCP.DHK
