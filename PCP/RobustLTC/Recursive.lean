import PCP.RobustLTC.Composition
import PCP.RobustLTC.TensorGenerator

/-!
# The recursive tester of Lemma 4.3

Lemma 4.3 of Ben-Sasson–Sudan, "Robust locally testable codes and products of codes"
(arXiv:cs/0408066v1), shows that the recursively composed tester `(H^n_t, C^2)` for `C^m`,
`m = 2^t`, is robust with robustness exponential in `t`. Each recursion step composes the tester
of the previous stage with a `G_{4,2}` tester, which tests `C^4` through two-dimensional views.
To feed one stage to the next, this file groups the four tensor axes into two pairs, so that
`C^4` becomes the square of the product code `C^2`, whose generator is the explicit product
generator from `TensorGenerator`.

## Main results

* `recursiveGraph_code_eq`: the Tanner product of `recursiveGraph n s` with `C^2` is
  `C^(2^(s+2))`.
* `recursiveGraph_isRobust`: that tester is `(2^-32)^(s+1)`-robust.
* `recursiveGraph_finite_parameters`: robustness together with the relative distance bound
  `(d/n)^(2^(s+2))` of the tested code.
-/

namespace PCP.RobustLTC
section
namespace Recursive

open scoped BigOperators
open Product
open Composition
open MProduct
open NTensor
open Tensor
open TensorGenerator

noncomputable section

/-- Group four base axes into two pairs. -/
def tensorSquareAxisEquiv (N : Type*) :
    (Fin 4 → N) ≃ (Fin 2 → Fin 2 → N) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := 2) (n := 2)).symm (Equiv.refl N)).trans
    (Equiv.curry (Fin 2) (Fin 2) N)

/-- Group four `Fin N` coordinates into two `Fin (N^2)` coordinates. -/
def tensorSquareAxisFinEquiv (N : ℕ) :
    (Fin 4 → Fin N) ≃ (Fin 2 → Fin (N ^ 2)) :=
  (tensorSquareAxisEquiv (Fin N)).trans
    (Equiv.piCongrRight (fun _ : Fin 2 => (tupleIndexEquiv N 2).symm))

/-- The coordinate equivalence `Fin (N^4) ≃ Fin ((N^2)^2)` used by one recursive square step:
four `Fin N` coordinates are grouped into two `Fin (N^2)` coordinates. -/
def tensorSquareCarrierEquiv (N : ℕ) :
    Fin (N ^ 4) ≃ Fin ((N ^ 2) ^ 2) :=
  ((tupleIndexEquiv N 4).trans (tensorSquareAxisFinEquiv N)).trans
    (tupleIndexEquiv (N ^ 2) 2).symm

/-- Forward evaluation for grouping four tensor axes into two product axes. -/
theorem tensorCode_axisTensorGeneratorMatrix_pair_forward
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {N : ℕ} (M : Matrix K (Fin N) F) (r : (Fin 4 → Fin N) → F)
    (hr : r ∈ NTensor.tensorCode (fun _ : Fin 4 => M)) :
    (fun q : Fin 2 → Fin (N ^ 2) =>
        r ((tensorSquareAxisFinEquiv N).symm q)) ∈
      NTensor.tensorCode
        (fun _ : Fin 2 => axisTensorGeneratorMatrix (n := N) (k := 2) M) := by
  rcases hr with ⟨X, hX⟩
  refine ⟨fun U => X ((tensorSquareAxisEquiv K).symm U), ?_⟩
  funext q
  change (∑ U : Fin 2 → Fin 2 → K,
    X ((tensorSquareAxisEquiv K).symm U) *
      (∏ a, (∏ b, M (U a b) ((tupleIndexEquiv N 2 (q a)) b)))) =
    r ((tensorSquareAxisFinEquiv N).symm q)
  have hprod (U : Fin 2 → Fin 2 → K) (q : Fin 2 → Fin (N ^ 2)) :
      (∏ a, (∏ b, M (U a b) ((tupleIndexEquiv N 2 (q a)) b))) =
        ∏ i : Fin 4, M ((tensorSquareAxisEquiv K).symm U i)
          ((tensorSquareAxisFinEquiv N).symm q i) := by
    calc
      (∏ a, (∏ b, M (U a b) ((tupleIndexEquiv N 2 (q a)) b))) =
          ∏ p : Fin 2 × Fin 2, M (U p.1 p.2)
            ((tupleIndexEquiv N 2 (q p.1)) p.2) := by
        rw [Fintype.prod_prod_type]
      _ = ∏ i : Fin 4, M
          (U ((finProdFinEquiv (m := 2) (n := 2)).symm i).1
            ((finProdFinEquiv (m := 2) (n := 2)).symm i).2)
          ((tupleIndexEquiv N 2
            (q ((finProdFinEquiv (m := 2) (n := 2)).symm i).1))
            ((finProdFinEquiv (m := 2) (n := 2)).symm i).2) := by
        exact Fintype.prod_equiv (finProdFinEquiv (m := 2) (n := 2))
          (fun p => M (U p.1 p.2)
            ((tupleIndexEquiv N 2 (q p.1)) p.2))
          (fun i => M
            (U ((finProdFinEquiv (m := 2) (n := 2)).symm i).1
              ((finProdFinEquiv (m := 2) (n := 2)).symm i).2)
            ((tupleIndexEquiv N 2
              (q ((finProdFinEquiv (m := 2) (n := 2)).symm i).1))
              ((finProdFinEquiv (m := 2) (n := 2)).symm i).2))
          (by intro p; simp)
      _ = ∏ i : Fin 4, M ((tensorSquareAxisEquiv K).symm U i)
          ((tensorSquareAxisFinEquiv N).symm q i) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [tensorSquareAxisFinEquiv, tensorSquareAxisEquiv,
          Function.uncurry]
  have hsum :
      (∑ U : Fin 2 → Fin 2 → K,
        X ((tensorSquareAxisEquiv K).symm U) *
          (∏ a, (∏ b, M (U a b) ((tupleIndexEquiv N 2 (q a)) b)))) =
      ∑ U : Fin 2 → Fin 2 → K,
        X ((tensorSquareAxisEquiv K).symm U) *
          ∏ i : Fin 4, M ((tensorSquareAxisEquiv K).symm U i)
            ((tensorSquareAxisFinEquiv N).symm q i) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [hprod]
  rw [hsum]
  rw [← hX]
  unfold NTensor.tensorEval
  rw [Fintype.sum_equiv (tensorSquareAxisEquiv K).symm
    (fun U => X ((tensorSquareAxisEquiv K).symm U) *
      ∏ i : Fin 4, M ((tensorSquareAxisEquiv K).symm U i)
        ((tensorSquareAxisFinEquiv N).symm q i))
    (fun Z => X Z * ∏ i : Fin 4, M (Z i)
      ((tensorSquareAxisFinEquiv N).symm q i)) (by intro U; rfl)]

/-- Reverse evaluation for grouping four tensor axes into two product axes. -/
theorem tensorCode_axisTensorGeneratorMatrix_pair_reverse
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {N : ℕ} (M : Matrix K (Fin N) F) (r : (Fin 2 → Fin (N ^ 2)) → F)
    (hr : r ∈ NTensor.tensorCode
      (fun _ : Fin 2 => axisTensorGeneratorMatrix (n := N) (k := 2) M)) :
    (fun i : Fin 4 → Fin N => r ((tensorSquareAxisFinEquiv N) i)) ∈
      NTensor.tensorCode (fun _ : Fin 4 => M) := by
  rcases hr with ⟨X, hX⟩
  refine ⟨fun Z => X (tensorSquareAxisEquiv K Z), ?_⟩
  funext i
  unfold NTensor.tensorEval
  have hprod (Z : Fin 4 → K) (i : Fin 4 → Fin N) :
      (∏ a, M (Z a) (i a)) =
        ∏ j, (∏ l, M
          ((tensorSquareAxisEquiv K Z) j l)
          ((tupleIndexEquiv N 2 ((tensorSquareAxisFinEquiv N i) j)) l)) := by
    calc
      (∏ a, M (Z a) (i a)) =
          ∏ p : Fin 2 × Fin 2, M
            (Z ((finProdFinEquiv (m := 2) (n := 2)) p))
            (i ((finProdFinEquiv (m := 2) (n := 2)) p)) := by
        exact (Fintype.prod_equiv (finProdFinEquiv (m := 2) (n := 2))
          (fun p => M (Z ((finProdFinEquiv (m := 2) (n := 2)) p))
            (i ((finProdFinEquiv (m := 2) (n := 2)) p)))
          (fun a => M (Z a) (i a)) (by intro p; rfl)).symm
      _ = ∏ j, (∏ l, M
          ((tensorSquareAxisEquiv K Z) j l)
          ((tupleIndexEquiv N 2 ((tensorSquareAxisFinEquiv N i) j)) l)) := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro j hj
        apply Finset.prod_congr rfl
        intro l hl
        simp [tensorSquareAxisFinEquiv, tensorSquareAxisEquiv]
  have hsum :
      (∑ Z : Fin 4 → K, X (tensorSquareAxisEquiv K Z) *
        (∏ a, M (Z a) (i a))) =
      ∑ Z : Fin 4 → K, X (tensorSquareAxisEquiv K Z) *
        ∏ j, (∏ l, M
          ((tensorSquareAxisEquiv K Z) j l)
          ((tupleIndexEquiv N 2 ((tensorSquareAxisFinEquiv N i) j)) l)) := by
    apply Finset.sum_congr rfl
    intro Z hZ
    rw [hprod]
  rw [hsum]
  rw [Fintype.sum_equiv (tensorSquareAxisEquiv K)
    (fun Z => X (tensorSquareAxisEquiv K Z) *
      ∏ j, (∏ l, M
        ((tensorSquareAxisEquiv K Z) j l)
        ((tupleIndexEquiv N 2 ((tensorSquareAxisFinEquiv N i) j)) l)))
    (fun U => X U *
      ∏ j, (axisTensorGeneratorMatrix (n := N) (k := 2) M) (U j)
        ((tensorSquareAxisFinEquiv N i) j)) (by intro Z; rfl)]
  have hX' := congrFun hX (tensorSquareAxisFinEquiv N i)
  simpa [NTensor.tensorEval, axisTensorGeneratorMatrix] using hX'

/-- The four-axis tensor code is the pulled-back square of the product code. -/
theorem axisLocalTensorCode_eq_tensorSquare_pullback
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {N : ℕ} (M : Matrix K (Fin N) F) :
    axisLocalTensorCode (n := N) (k := 4) M =
      {x : Word (Fin (N ^ 4)) F |
        reindexWord (tensorSquareCarrierEquiv N) x ∈
          axisLocalTensorCode (n := N ^ 2) (k := 2)
            (axisTensorGeneratorMatrix (n := N) (k := 2) M)} := by
  ext x
  change axisLocalWord x ∈ NTensor.tensorCode (fun _ : Fin 4 => M) ↔
    axisLocalWord (reindexWord (tensorSquareCarrierEquiv N) x) ∈
      NTensor.tensorCode
        (fun _ : Fin 2 => axisTensorGeneratorMatrix (n := N) (k := 2) M)
  constructor
  · intro hx
    have hpair := tensorCode_axisTensorGeneratorMatrix_pair_forward M
      (axisLocalWord x) hx
    have hshape :
        (fun q : Fin 2 → Fin (N ^ 2) =>
          axisLocalWord x ((tensorSquareAxisFinEquiv N).symm q)) =
          axisLocalWord (reindexWord (tensorSquareCarrierEquiv N) x) := by
      funext q
      simp [axisLocalWord, reindexWord, tensorSquareCarrierEquiv,
        tensorSquareAxisFinEquiv]
    rw [← hshape]
    exact hpair
  · intro hx
    have hpair := tensorCode_axisTensorGeneratorMatrix_pair_reverse M
      (axisLocalWord (reindexWord (tensorSquareCarrierEquiv N) x)) hx
    have hshape :
        (fun i : Fin 4 → Fin N =>
          axisLocalWord (reindexWord (tensorSquareCarrierEquiv N) x)
            ((tensorSquareAxisFinEquiv N) i)) = axisLocalWord x := by
      funext i
      simp [axisLocalWord, reindexWord, tensorSquareCarrierEquiv,
        tensorSquareAxisFinEquiv]
    rw [hshape] at hpair
    exact hpair

/-- Pull a graph back along an equivalence of its left vertex set. -/
def pullLeft {Left Left' Right : Type*} {t : ℕ}
    (e : Left' ≃ Left) (G : OrderedBipartiteGraph Left Right t) :
    OrderedBipartiteGraph Left' Right t :=
  { neighborhood := fun j i => e.symm (G.neighborhood j i) }

theorem tannerProduct_pullLeft_eq
    {F Left Left' Right : Type*} [Fintype F] [Fintype Right]
    {t : ℕ} (e : Left' ≃ Left)
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F)) :
    tannerProduct (pullLeft e G) C =
      {x | reindexWord e x ∈ tannerProduct G C} := by
  rfl

theorem expectedRobustness_pullLeft_eq
    {F Left Left' Right : Type*} [Fintype F] [DecidableEq F] [Fintype Right]
    {t : ℕ} (e : Left' ≃ Left)
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F)) (x : Word Left' F) :
    expectedRobustness (pullLeft e G) C x =
      expectedRobustness G C (reindexWord e x) := by
  rfl

/-- For `0 < k`, the Tanner product of `axisProductGraphFin n k` with the `k`-fold tensor code
of `M` is the `(k+1)`-fold tensor code. -/
theorem axisProductGraphFin_code_eq_general
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n k : ℕ} (hk : 1 ≤ k) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    tannerProduct (axisProductGraphFin n k)
        (axisLocalTensorCode (n := n) (k := k) M) =
      axisLocalTensorCode (n := n) (k := k + 1) M := by
  ext x
  constructor
  · intro hx
    apply (mem_axisProductTesterCode_iff_tensorCode hk M hM
      (axisLocalWord x)).1
    rw [mem_axisProductTesterCode_iff]
    intro b i
    have h := hx (b, i)
    simpa [axisProductGraphFin_view] using h
  · intro hx
    rw [tannerProduct]
    intro bi
    rcases bi with ⟨b, i⟩
    have hlocal :
        axisLocalWord x ∈
          axisProductTesterCode n k
            (axisLocalTensorCode (n := n) (k := k) M) :=
      (mem_axisProductTesterCode_iff_tensorCode hk M hM
        (axisLocalWord x)).2 hx
    have hslice := (mem_axisProductTesterCode_iff n k
      (axisLocalTensorCode (n := n) (k := k) M)
      (axisLocalWord x)).1 hlocal b i
    simpa [axisProductGraphFin_view] using hslice

/-- The graph of the paper's `G_{4,2}` stage: it tests the four-fold tensor code on
`Fin (n^4)` through two-dimensional views, by composing the axis-parallel graphs for three and
two axes. -/
def fourTwoGraphFin (n : ℕ) :
    OrderedBipartiteGraph (Fin (n ^ 4))
      (AxisRight n 3 × AxisRight n 2) (n ^ 2) :=
  (axisProductGraphFin n 3).compose (axisProductGraphFin n 2)

theorem fourTwoGraphFin_code_eq
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    tannerProduct (fourTwoGraphFin n)
        (axisLocalTensorCode (n := n) (k := 2) M) =
      axisLocalTensorCode (n := n) (k := 4) M := by
  rw [fourTwoGraphFin, ← tannerProduct_comp]
  rw [axisProductGraphFin_code_eq_general (by omega) M hM]
  exact axisProductGraphFin_code_eq_general (by omega) M hM

theorem fourTwoGraphFin_code_eq_tensorSquare
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    tannerProduct (fourTwoGraphFin n)
        (axisLocalTensorCode (n := n) (k := 2) M) =
      {x : Word (Fin (n ^ 4)) F |
        reindexWord (tensorSquareCarrierEquiv n) x ∈
          axisLocalTensorCode (n := n ^ 2) (k := 2)
            (axisTensorGeneratorMatrix (n := n) (k := 2) M)} := by
  rw [fourTwoGraphFin_code_eq M hM,
    axisLocalTensorCode_eq_tensorSquare_pullback]

universe u

/-!
The following recursion uses normalized square index sets. At stage `s`,
`recursiveGenerator M s` is the generator of `C^(2^s)`, while `recursiveGraph n s` is the
normalized version of `H^n_(s+2)`: its left vertex set is the coordinate set of `C^(2^(s+2))`,
obtained by applying one more square to `recursiveGenerator M s`. The inverse square-coordinate
pullback in the definition makes consecutive Tanner products compose on the nose, with no
further reindexing.
-/

/-- The block length `n^(2^s)` of `C^(2^s)`, defined by repeated squaring. -/
def recursiveLength (n : ℕ) : ℕ → ℕ
  | 0 => n
  | Nat.succ s => recursiveLength n s ^ 2

/-- The row index type of the generator of `C^(2^s)`: `K` at `s = 0`, and pairs of rows of the
previous stage after each squaring. -/
def recursiveRows (K : Type u) : ℕ → Type u
  | 0 => K
  | Nat.succ s => Fin 2 → recursiveRows K s

/-- The `Fintype` instance on `recursiveRows K s`, by recursion on `s`. -/
@[instance_reducible]
def recursiveRowsFintype
    {K : Type u} [Fintype K] :
    (s : ℕ) → Fintype (recursiveRows K s)
  | 0 => by
      change Fintype K
      infer_instance
  | Nat.succ s => by
      letI := recursiveRowsFintype (K := K) s
      change Fintype (Fin 2 → recursiveRows K s)
      infer_instance

/-- The `DecidableEq` instance on `recursiveRows K s`, by recursion on `s`. -/
def recursiveRowsDecidableEq
    {K : Type u} [DecidableEq K] :
    (s : ℕ) → DecidableEq (recursiveRows K s)
  | 0 => by
      change DecidableEq K
      infer_instance
  | Nat.succ s => by
      letI := recursiveRowsDecidableEq (K := K) s
      change DecidableEq (Fin 2 → recursiveRows K s)
      infer_instance

/-- The generator matrix of `C^(2^s)`, obtained from `M` by `s` squarings with the product
generator `axisTensorGeneratorMatrix`. -/
def recursiveGenerator
    {F K : Type*} [Field F] [Fintype K]
    {n : ℕ} (M : Matrix K (Fin n) F) :
    (s : ℕ) → Matrix (recursiveRows K s) (Fin (recursiveLength n s)) F
  | 0 => M
  | Nat.succ s => by
      let hrows := recursiveRowsFintype (K := K) s
      letI : Fintype (recursiveRows K s) := hrows
      exact axisTensorGeneratorMatrix (n := recursiveLength n s) (k := 2)
        (recursiveGenerator M s)

/-- The right vertices of `recursiveGraph n s`: one right vertex of a `G_{4,2}` graph for each
level of the recursion. -/
def recursiveRight (n : ℕ) : ℕ → Type
  | 0 => AxisRight n 3 × AxisRight n 2
  | Nat.succ s =>
      (AxisRight (recursiveLength n (Nat.succ s)) 3 ×
        AxisRight (recursiveLength n (Nat.succ s)) 2) × recursiveRight n s

/-- The `Fintype` instance on `recursiveRight n s`, by recursion on `s`. -/
@[instance_reducible]
def recursiveRightFintype (n : ℕ) : (s : ℕ) → Fintype (recursiveRight n s)
  | 0 => by
      change Fintype (AxisRight n 3 × AxisRight n 2)
      infer_instance
  | Nat.succ s => by
      let hright := recursiveRightFintype n s
      letI : Fintype (recursiveRight n s) := hright
      change Fintype
        ((AxisRight (recursiveLength n (Nat.succ s)) 3 ×
          AxisRight (recursiveLength n (Nat.succ s)) 2) × recursiveRight n s)
      infer_instance

/-- The recursive tester graph at stage `s`, the normalized `H^n_(s+2)`: its left vertices are
the `n^(2^(s+2))` coordinates of `C^(2^(s+2))`, and each right vertex queries `n^2` of them. Stage
`s + 1` composes the `G_{4,2}` graph for block length `n^(2^(s+1))` with stage `s`. -/
def recursiveGraph (n : ℕ) :
    (s : ℕ) →
      OrderedBipartiteGraph
        (Fin ((recursiveLength n (Nat.succ s)) ^ 2))
        (recursiveRight n s) (n ^ 2)
  | 0 =>
      pullLeft (tensorSquareCarrierEquiv n).symm (fourTwoGraphFin n)
  | Nat.succ s =>
      pullLeft
        (tensorSquareCarrierEquiv (recursiveLength n (Nat.succ s))).symm
        ((fourTwoGraphFin (recursiveLength n (Nat.succ s))).compose
          (recursiveGraph n s))

theorem recursiveGenerator_injective
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq K]
    {n : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    ∀ s, letI := recursiveRowsFintype (K := K) s
      letI := recursiveRowsDecidableEq (K := K) s
      Function.Injective (recursiveGenerator M s).vecMulLinear
  | 0 => by
      let := recursiveRowsFintype (K := K) 0
      let := recursiveRowsDecidableEq (K := K) 0
      exact hM
  | Nat.succ s => by
      let hrows := recursiveRowsFintype (K := K) s
      let : Fintype (recursiveRows K s) := hrows
      let hdec := recursiveRowsDecidableEq (K := K) s
      let : DecidableEq (recursiveRows K s) := hdec
      exact axisTensorGeneratorMatrix_injective (recursiveGenerator M s)
        (recursiveGenerator_injective M hM s)

theorem recursiveLength_eq_pow (n s : ℕ) :
    recursiveLength n s = n ^ (2 ^ s) := by
  induction s with
  | zero =>
      simp [recursiveLength]
  | succ s ih =>
      rw [recursiveLength, ih, ← Nat.pow_mul, pow_succ]

theorem recursiveGenerator_minDistance
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n d : ℕ} (s : ℕ) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y) :
    letI := recursiveRowsFintype (K := K) s
    letI := recursiveRowsDecidableEq (K := K) s
    ∀ {x y},
      x ∈ Tensor.generatorCode (recursiveGenerator M s) →
      y ∈ Tensor.generatorCode (recursiveGenerator M s) →
      x ≠ y →
      d ^ (2 ^ s) ≤ hammingDistance x y := by
  let hrows := recursiveRowsFintype (K := K) s
  let : Fintype (recursiveRows K s) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) s
  let : DecidableEq (recursiveRows K s) := hdec
  induction s with
  | zero =>
      intro x y hx hy hxy
      simpa [recursiveGenerator, recursiveLength] using (hd hx hy hxy)
  | succ s ih =>
      let hrows := recursiveRowsFintype (K := K) s
      let : Fintype (recursiveRows K s) := hrows
      let hdec := recursiveRowsDecidableEq (K := K) s
      let : DecidableEq (recursiveRows K s) := hdec
      intro x y hx hy hxy
      have hstep := axisTensorGeneratorMatrix_minDistance
        (recursiveGenerator M s)
        (recursiveGenerator_injective M hM s)
        ih
        hx hy hxy
      calc
        d ^ (2 ^ (Nat.succ s)) =
            (d ^ (2 ^ s)) ^ 2 := by
          rw [pow_succ, pow_mul]
        _ ≤ hammingDistance x y := hstep

theorem recursiveGenerator_relativeDistance_ge_ratio
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n d : ℕ} (s : ℕ) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 0 < n) :
    letI := recursiveRowsFintype (K := K) s
    letI := recursiveRowsDecidableEq (K := K) s
    ∀ {x y : Word (Fin (recursiveLength n s)) F},
      x ∈ Tensor.generatorCode (recursiveGenerator M s) →
      y ∈ Tensor.generatorCode (recursiveGenerator M s) →
      x ≠ y →
      ((d : ℝ) / (n : ℝ)) ^ (2 ^ s) ≤ relativeDistance x y := by
  let hrows := recursiveRowsFintype (K := K) s
  let : Fintype (recursiveRows K s) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) s
  let : DecidableEq (recursiveRows K s) := hdec
  intro x y hx hy hxy
  have hdist :
      d ^ (2 ^ s) ≤ hammingDistance x y :=
    (recursiveGenerator_minDistance s M hM hd) hx hy hxy
  have hdistR :
      ((d ^ (2 ^ s) : ℕ) : ℝ) ≤ (hammingDistance x y : ℝ) := by
    exact_mod_cast hdist
  have hlen : 0 < (recursiveLength n s : ℝ) := by
    rw [recursiveLength_eq_pow]
    positivity
  calc
    ((d : ℝ) / (n : ℝ)) ^ (2 ^ s) =
        ((d ^ (2 ^ s) : ℕ) : ℝ) /
          (recursiveLength n s : ℝ) := by
      simp [recursiveLength_eq_pow, Nat.cast_pow, div_pow]
    _ ≤ (hammingDistance x y : ℝ) /
          (recursiveLength n s : ℝ) :=
      (div_le_div_iff_of_pos_right hlen).2 hdistR
    _ = relativeDistance x y := by
      simp [relativeDistance]

theorem recursiveTensorCode_relativeDistance_ge_ratio
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n d : ℕ} (s : ℕ) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 0 < n) :
    letI := recursiveRowsFintype (K := K) (Nat.succ s)
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ s)
    ∀ {x y :
        Word (Fin ((recursiveLength n (Nat.succ s)) ^ 2)) F},
      x ∈ axisLocalTensorCode
        (recursiveGenerator M (Nat.succ s)) (k := 2) →
      y ∈ axisLocalTensorCode
        (recursiveGenerator M (Nat.succ s)) (k := 2) →
      x ≠ y →
      ((d : ℝ) / (n : ℝ)) ^ (2 ^ (Nat.succ (Nat.succ s))) ≤
        relativeDistance x y := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ s)
  let : Fintype (recursiveRows K (Nat.succ s)) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ s)
  let : DecidableEq (recursiveRows K (Nat.succ s)) := hdec
  intro x y hx hy hxy
  have hbase :
      ∀ {u v : Fin (recursiveLength n (Nat.succ s)) → F},
        u ∈ Tensor.generatorCode (recursiveGenerator M (Nat.succ s)) →
        v ∈ Tensor.generatorCode (recursiveGenerator M (Nat.succ s)) →
        u ≠ v →
        d ^ (2 ^ (Nat.succ s)) ≤ hammingDistance u v := by
    exact recursiveGenerator_minDistance (Nat.succ s) M hM hd
  have hdist :
      d ^ (2 ^ (Nat.succ (Nat.succ s))) ≤ hammingDistance x y := by
    have hstep := axisLocalTensorCode_minDistance
      (recursiveGenerator M (Nat.succ s))
      (recursiveGenerator_injective M hM (Nat.succ s))
      hbase hx hy hxy
    calc
      d ^ (2 ^ (Nat.succ (Nat.succ s))) =
          (d ^ (2 ^ (Nat.succ s))) ^ 2 := by
            rw [pow_succ, pow_mul]
      _ ≤ hammingDistance x y := hstep
  have hdistR :
      ((d ^ (2 ^ (Nat.succ (Nat.succ s))) : ℕ) : ℝ) ≤
        (hammingDistance x y : ℝ) := by
    exact_mod_cast hdist
  have hlen :
      0 < ((recursiveLength n (Nat.succ s)) ^ 2 : ℕ) := by
    exact pow_pos (by
      rw [recursiveLength_eq_pow]
      positivity) 2
  calc
    ((d : ℝ) / (n : ℝ)) ^ (2 ^ (Nat.succ (Nat.succ s))) =
        ((d ^ (2 ^ (Nat.succ (Nat.succ s))) : ℕ) : ℝ) /
          (((recursiveLength n (Nat.succ s)) ^ 2 : ℕ) : ℝ) := by
      simp [recursiveLength_eq_pow, Nat.cast_pow, div_pow, pow_succ]
      rw [← pow_add]
      congr 2; ring
    _ ≤ (hammingDistance x y : ℝ) /
          (((recursiveLength n (Nat.succ s)) ^ 2 : ℕ) : ℝ) :=
      (div_le_div_iff_of_pos_right (by exact_mod_cast hlen)).2 hdistR
    _ = relativeDistance x y := by
      simp [relativeDistance]

/-- The Tanner product of `recursiveGraph n s` with the two-fold tensor code `C^2` of `M` is
`C^(2^(s+2))`, the two-fold tensor code of `recursiveGenerator M (s + 1)`. -/
theorem recursiveGraph_code_eq
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n : ℕ} (s : ℕ) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    letI := recursiveRowsFintype (K := K) (Nat.succ s)
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ s)
    letI := recursiveRightFintype n s
    tannerProduct (recursiveGraph n s)
        (axisLocalTensorCode (n := n) (k := 2) M) =
      axisLocalTensorCode (recursiveGenerator M (Nat.succ s)) (k := 2) := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ s)
  let : Fintype (recursiveRows K (Nat.succ s)) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ s)
  let : DecidableEq (recursiveRows K (Nat.succ s)) := hdec
  let := recursiveRightFintype n s
  induction s with
  | zero =>
      change tannerProduct
          (pullLeft (tensorSquareCarrierEquiv n).symm (fourTwoGraphFin n))
          (axisLocalTensorCode (n := n) (k := 2) M) =
        axisLocalTensorCode (recursiveGenerator M 1) (k := 2)
      rw [tannerProduct_pullLeft_eq,
        fourTwoGraphFin_code_eq_tensorSquare M hM]
      ext x
      have hshape :
          reindexWord (tensorSquareCarrierEquiv n)
              (reindexWord (tensorSquareCarrierEquiv n).symm x) = x := by
        funext q
        simp [reindexWord]
      change
        reindexWord (tensorSquareCarrierEquiv n)
            (reindexWord (tensorSquareCarrierEquiv n).symm x) ∈
            axisLocalTensorCode (axisTensorGeneratorMatrix M) (k := 2) ↔
          x ∈ axisLocalTensorCode (recursiveGenerator M 1) (k := 2)
      rw [hshape]
      rfl
  | succ s ih =>
      let houterRows := recursiveRowsFintype (K := K) (Nat.succ s)
      let : Fintype (recursiveRows K (Nat.succ s)) := houterRows
      let houterDec := recursiveRowsDecidableEq (K := K) (Nat.succ s)
      let : DecidableEq (recursiveRows K (Nat.succ s)) := houterDec
      let hprev := recursiveRightFintype n s
      let : Fintype (recursiveRight n s) := hprev
      let hright := recursiveRightFintype n (Nat.succ s)
      let : Fintype (recursiveRight n (Nat.succ s)) := hright
      let : Fintype
          ((AxisRight (recursiveLength n (Nat.succ s)) 3 ×
            AxisRight (recursiveLength n (Nat.succ s)) 2) ×
            recursiveRight n s) := by
        simpa [recursiveRight] using hright
      change tannerProduct
          (pullLeft
            (tensorSquareCarrierEquiv (recursiveLength n (Nat.succ s))).symm
            ((fourTwoGraphFin (recursiveLength n (Nat.succ s))).compose
              (recursiveGraph n s)))
          (axisLocalTensorCode (n := n) (k := 2) M) =
        axisLocalTensorCode
          (recursiveGenerator M (Nat.succ (Nat.succ s))) (k := 2)
      have hcomp :
          tannerProduct
              ((fourTwoGraphFin (recursiveLength n (Nat.succ s))).compose
                (recursiveGraph n s))
              (axisLocalTensorCode (n := n) (k := 2) M) =
            tannerProduct (fourTwoGraphFin (recursiveLength n (Nat.succ s)))
              (tannerProduct (recursiveGraph n s)
                (axisLocalTensorCode (n := n) (k := 2) M)) :=
        (tannerProduct_comp (fourTwoGraphFin (recursiveLength n (Nat.succ s)))
          (recursiveGraph n s) (axisLocalTensorCode (n := n) (k := 2) M)).symm
      rw [tannerProduct_pullLeft_eq, hcomp]
      rw [ih]
      rw [fourTwoGraphFin_code_eq_tensorSquare
        (recursiveGenerator M (Nat.succ s))
        (recursiveGenerator_injective M hM (Nat.succ s))]
      ext x
      have hshape :
          reindexWord
              (tensorSquareCarrierEquiv (recursiveLength n (Nat.succ s)))
              (reindexWord
                (tensorSquareCarrierEquiv
                  (recursiveLength n (Nat.succ s))).symm x) = x := by
        funext q
        simp [reindexWord]
      change
        reindexWord
            (tensorSquareCarrierEquiv (recursiveLength n (Nat.succ s)))
            (reindexWord
              (tensorSquareCarrierEquiv
                (recursiveLength n (Nat.succ s))).symm x) ∈
            axisLocalTensorCode
              (recursiveGenerator M (Nat.succ (Nat.succ s))) (k := 2) ↔
          x ∈ axisLocalTensorCode
            (recursiveGenerator M (Nat.succ (Nat.succ s))) (k := 2)
      rw [hshape]

theorem axisLocalTensorCode_zero
    {F K : Type*} [Field F] [Fintype K]
    {n k : ℕ} (M : Matrix K (Fin n) F) :
    (0 : Word (Fin (n ^ k)) F) ∈ axisLocalTensorCode M := by
  change axisLocalWord (0 : Word (Fin (n ^ k)) F) ∈
    NTensor.tensorCode (fun _ : Fin k => M)
  refine ⟨0, ?_⟩
  funext q
  simp [NTensor.tensorEval, axisLocalWord]

theorem tannerProduct_zero_mem
    {F Left Right : Type*} [Zero F] [Fintype Right] {t : ℕ}
    (G : OrderedBipartiteGraph Left Right t)
    {C : Set (Word (Fin t) F)}
    (hzero : (0 : Word (Fin t) F) ∈ C) :
    (0 : Word Left F) ∈ tannerProduct G C := by
  intro j
  change (fun _ : Fin t => (0 : F)) ∈ C
  exact hzero

theorem distanceToCode_pullLeft_eq
    {F Left Left' Right : Type*}
    [Fintype F] [DecidableEq F]
    [Fintype Left] [Fintype Left'] [DecidableEq Left] [DecidableEq Left']
    [Fintype Right] {t : ℕ}
    (e : Left' ≃ Left) (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F))
    (hC : (tannerProduct G C).Nonempty) (x : Word Left' F) :
    distanceToCode (tannerProduct (pullLeft e G) C) x =
      distanceToCode (tannerProduct G C) (reindexWord e x) := by
  rw [tannerProduct_pullLeft_eq]
  exact distanceToCode_reindex_eq e (tannerProduct G C) hC x

theorem isRobust_pullLeft
    {F Left Left' Right : Type*}
    [Fintype F] [DecidableEq F]
    [Fintype Left] [Fintype Left'] [DecidableEq Left] [DecidableEq Left']
    [Fintype Right] [Nonempty Right] {t : ℕ}
    (e : Left' ≃ Left) (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F)) (α : ℝ)
    (hC : (tannerProduct G C).Nonempty)
    (hG : IsRobust G C α) :
    IsRobust (pullLeft e G) C α := by
  refine ⟨hG.1, ?_⟩
  intro x
  rw [distanceToCode_pullLeft_eq e G C hC x,
    expectedRobustness_pullLeft_eq e G C x]
  exact hG.2 (reindexWord e x)

theorem fourTwoGraphFin_eq_pullLeft (n : ℕ) :
    fourTwoGraphFin n =
      pullLeft (tupleIndexEquiv n 4)
        ((axisProductGraph n 3).compose (axisProductGraphFin n 2)) := by
  rfl

/-- The `G_{4,2}` tester for `C^4` with local code `C^2` is `2^-32`-robust when `C` has an
injective generator `M`, block length `n ≥ 2` and minimum distance at least `d`, with
`1 < d ≤ n` and `((d - 1)/n)^4 ≥ 7/8`. -/
theorem fourTwoGraphFin_isRobust
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hq4 : (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4) :
    letI : Nonempty (AxisRight n 3 × AxisRight n 2) :=
      ⟨((⟨0, Nat.zero_lt_succ 3⟩,
          ⟨0, Nat.zero_lt_two.trans_le hn⟩),
        (⟨0, Nat.zero_lt_succ 2⟩,
          ⟨0, Nat.zero_lt_two.trans_le hn⟩))⟩
    IsRobust (fourTwoGraphFin n) (axisLocalTensorCode M)
      ((2 : ℝ)⁻¹ ^ 32) := by
  have hn0 : 0 < n := Nat.zero_lt_two.trans_le hn
  let : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let : Nonempty (AxisRight n 2) :=
    ⟨(⟨0, Nat.zero_lt_succ 2⟩, ⟨0, hn0⟩)⟩
  let : Nonempty (AxisRight n 3) :=
    ⟨(⟨0, Nat.zero_lt_succ 3⟩, ⟨0, hn0⟩)⟩
  let : Nonempty (AxisRight n 3 × AxisRight n 2) := inferInstance
  have hraw := fourTwo_soundness M hM hd hn hd1 hdn hq4
  have hrob :
      IsRobust ((axisProductGraph n 3).compose (axisProductGraphFin n 2))
        (axisLocalTensorCode M) ((2 : ℝ)⁻¹ ^ 32) := by
    exact ⟨hraw.1, hraw.2⟩
  have hzero := axisLocalTensorCode_zero (k := 2) M
  have hC :
      (tannerProduct
        ((axisProductGraph n 3).compose (axisProductGraphFin n 2))
        (axisLocalTensorCode M)).Nonempty :=
    ⟨0, tannerProduct_zero_mem
      ((axisProductGraph n 3).compose (axisProductGraphFin n 2)) hzero⟩
  have hpull := isRobust_pullLeft
    (tupleIndexEquiv n 4)
    ((axisProductGraph n 3).compose (axisProductGraphFin n 2))
    (axisLocalTensorCode M) ((2 : ℝ)⁻¹ ^ 32) hC hrob
  rw [fourTwoGraphFin_eq_pullLeft]
  exact hpull

theorem recursiveLength_pos
    {n : ℕ} (hn : 0 < n) : ∀ s, 0 < recursiveLength n s
  | 0 => hn
  | Nat.succ s => by
      exact pow_pos (recursiveLength_pos hn s) 2

theorem recursiveRight_nonempty
    {n : ℕ} (hn : 0 < n) : ∀ s, Nonempty (recursiveRight n s)
  | 0 => by
      exact ⟨((⟨0, by omega⟩, ⟨0, hn⟩),
        (⟨0, by omega⟩, ⟨0, hn⟩))⟩
  | Nat.succ s => by
      obtain ⟨r⟩ := recursiveRight_nonempty hn s
      have hN := recursiveLength_pos hn (Nat.succ s)
      exact ⟨(((⟨0, by omega⟩, ⟨0, hN⟩),
        (⟨0, by omega⟩, ⟨0, hN⟩)), r)⟩

theorem recursiveStage_degree_condition
    {n d : ℕ} (s : ℕ) (hn : 0 < n) (hd0 : 0 < d) (hdn : d ≤ n)
    (hq : (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ (s + 3))) :
    (7 : ℝ) / 8 ≤
      (((d ^ (2 ^ (Nat.succ s)) - 1 : ℕ) : ℝ) /
        (recursiveLength n (Nat.succ s) : ℝ)) ^ 4 := by
  let a : ℕ := 2 ^ (Nat.succ s)
  let q : ℝ := ((d - 1 : ℕ) : ℝ) / (n : ℝ)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ (by exact_mod_cast hn)).2
    norm_num
    exact_mod_cast (show d ≤ n + 1 by omega)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hpowlt : (d - 1) ^ a < d ^ a := by
    apply Nat.pow_lt_pow_left
    · omega
    · omega
  have hplus : (d - 1) ^ a + 1 ≤ d ^ a :=
    (Nat.lt_iff_add_one_le).mp hpowlt
  have hsub : (d - 1) ^ a ≤ d ^ a - 1 :=
    Nat.le_sub_of_add_le hplus
  have hratio :
      (((d - 1) ^ a : ℕ) : ℝ) / (n ^ a : ℝ) ≤
        (((d ^ a - 1 : ℕ) : ℝ) / (n ^ a : ℝ)) := by
    apply div_le_div_of_nonneg_right
    · exact_mod_cast hsub
    · positivity
  have hqpow :
      q ^ a = (((d - 1) ^ a : ℕ) : ℝ) / (n ^ a : ℝ) := by
    simp [q, div_pow, Nat.cast_pow]
  have hexp : 2 ^ (s + 3) = a * 4 := by
    dsimp [a]
    rw [pow_succ, pow_succ]
    ring
  have hpow : q ^ (2 ^ (s + 3)) = (q ^ a) ^ 4 := by
    rw [hexp, pow_mul]
  have hpowle :
      (q ^ a) ^ 4 ≤
        (((d ^ a - 1 : ℕ) : ℝ) / (n ^ a : ℝ)) ^ 4 := by
    rw [hqpow]
    gcongr
  calc
    (7 : ℝ) / 8 ≤ q ^ (2 ^ (s + 3)) := by
      simpa [q] using hq
    _ = (q ^ a) ^ 4 := hpow
    _ ≤ (((d ^ a - 1 : ℕ) : ℝ) / (n ^ a : ℝ)) ^ 4 := hpowle
    _ = (((d ^ (2 ^ (Nat.succ s)) - 1 : ℕ) : ℝ) /
        (recursiveLength n (Nat.succ s) : ℝ)) ^ 4 := by
      simp [recursiveLength_eq_pow, a, Nat.cast_pow]

/-- Lemma 4.3 of Ben-Sasson–Sudan for this construction: if `C` has block length `n ≥ 2` and
minimum distance at least `d`, with `1 < d ≤ n` and `((d - 1)/n)^(2^(s+2)) ≥ 7/8`, then the
recursive tester `recursiveGraph n s` with local code `C^2` is `(2^-32)^(s+1)`-robust. -/
theorem recursiveGraph_isRobust
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (s : ℕ) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n) :
    ∀ _hq : (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ (s + 2)),
      letI := recursiveRowsFintype (K := K) (Nat.succ s)
      letI := recursiveRowsDecidableEq (K := K) (Nat.succ s)
      letI := recursiveRightFintype n s
      letI := recursiveRight_nonempty
        (Nat.zero_lt_two.trans_le hn) s
      IsRobust (recursiveGraph n s)
        (axisLocalTensorCode (n := n) (k := 2) M)
        (((2 : ℝ)⁻¹ ^ 32) ^ (s + 1)) := by
  intro hq
  let hn0 : 0 < n := Nat.zero_lt_two.trans_le hn
  let hd0 : 0 < d := by omega
  induction s with
  | zero =>
      let hright := recursiveRightFintype n 0
      let : Fintype (recursiveRight n 0) := hright
      let hnonempty := recursiveRight_nonempty hn0 0
      let : Nonempty (recursiveRight n 0) := hnonempty
      let : Nonempty (AxisRight n 3 × AxisRight n 2) :=
        ⟨((⟨0, Nat.zero_lt_succ 3⟩, ⟨0, hn0⟩),
          (⟨0, Nat.zero_lt_succ 2⟩, ⟨0, hn0⟩))⟩
      have houter := fourTwoGraphFin_isRobust
        M hM hd hn hd1 hdn hq
      have hzero := axisLocalTensorCode_zero (k := 2) M
      have hC :
          (tannerProduct (fourTwoGraphFin n)
            (axisLocalTensorCode (n := n) (k := 2) M)).Nonempty :=
        ⟨0, tannerProduct_zero_mem (fourTwoGraphFin n) hzero⟩
      have hpull := isRobust_pullLeft
        (tensorSquareCarrierEquiv n).symm
        (fourTwoGraphFin n)
        (axisLocalTensorCode (n := n) (k := 2) M)
        ((2 : ℝ)⁻¹ ^ 32) hC houter
      change IsRobust
        (pullLeft (tensorSquareCarrierEquiv n).symm (fourTwoGraphFin n))
        (axisLocalTensorCode (n := n) (k := 2) M)
        (((2 : ℝ)⁻¹ ^ 32) ^ 1)
      simpa [pow_one] using hpull
  | succ s ih =>
      let hrows := recursiveRowsFintype (K := K) (Nat.succ s)
      let : Fintype (recursiveRows K (Nat.succ s)) := hrows
      let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ s)
      let : DecidableEq (recursiveRows K (Nat.succ s)) := hdec
      let hprev := recursiveRightFintype n s
      let : Fintype (recursiveRight n s) := hprev
      let hnonempty := recursiveRight_nonempty hn0 s
      let : Nonempty (recursiveRight n s) := hnonempty
      let N := recursiveLength n (Nat.succ s)
      let hNpos := recursiveLength_pos hn0 (Nat.succ s)
      let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      let : Nonempty (AxisRight N 2) :=
        ⟨(⟨0, Nat.zero_lt_succ 2⟩, ⟨0, hNpos⟩)⟩
      let : Nonempty (AxisRight N 3) :=
        ⟨(⟨0, Nat.zero_lt_succ 3⟩, ⟨0, hNpos⟩)⟩
      let : Nonempty (AxisRight N 3 × AxisRight N 2) := inferInstance
      let hright := recursiveRightFintype n (Nat.succ s)
      let : Fintype (recursiveRight n (Nat.succ s)) := hright
      have hq' : (7 : ℝ) / 8 ≤
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ (s + 3)) := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hq
      have hqprev : (7 : ℝ) / 8 ≤
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ (s + 2)) := by
        let q : ℝ := ((d - 1 : ℕ) : ℝ) / (n : ℝ)
        have hq0 : 0 ≤ q := by
          dsimp [q]
          positivity
        have hq1 : q ≤ 1 := by
          dsimp [q]
          apply (div_le_iff₀ (by exact_mod_cast hn0)).2
          norm_num
          exact_mod_cast (show d ≤ n + 1 by omega)
        have hqa : q ^ (2 ^ (s + 2)) ≤ 1 :=
          pow_le_one₀ hq0 hq1
        have hpow :
            q ^ (2 ^ (s + 3)) =
              (q ^ (2 ^ (s + 2))) ^ 2 := by
          have hexp : 2 ^ (s + 3) = 2 ^ (s + 2) * 2 := by
            rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]
          rw [hexp, pow_mul]
        have hqprevQ : (7 : ℝ) / 8 ≤
            q ^ (2 ^ (s + 2)) := by
          calc
            (7 : ℝ) / 8 ≤ q ^ (2 ^ (s + 3)) := by
              simpa [q] using hq'
            _ = (q ^ (2 ^ (s + 2))) ^ 2 := hpow
            _ ≤ q ^ (2 ^ (s + 2)) * 1 :=
              by
                have hmul := mul_le_mul_of_nonneg_left hqa
                  (show 0 ≤ q ^ (2 ^ (s + 2)) by positivity)
                simpa [pow_two] using hmul
            _ = q ^ (2 ^ (s + 2)) := by ring
        simpa [q] using hqprevQ
      have hdegreeOuter :=
        recursiveStage_degree_condition s hn0 hd0 hdn hq'
      have hdOuter :
          ∀ {x y : Fin (recursiveLength n (Nat.succ s)) → F},
            x ∈ Tensor.generatorCode (recursiveGenerator M (Nat.succ s)) →
            y ∈ Tensor.generatorCode (recursiveGenerator M (Nat.succ s)) →
            x ≠ y →
            d ^ (2 ^ (Nat.succ s)) ≤ hammingDistance x y := by
        have hdist :
            ∀ {x y : Fin (recursiveLength n (Nat.succ s)) → F},
              x ∈ Tensor.generatorCode (recursiveGenerator M (Nat.succ s)) →
              y ∈ Tensor.generatorCode (recursiveGenerator M (Nat.succ s)) →
              x ≠ y →
              d ^ (2 ^ (Nat.succ s)) ≤ hammingDistance x y :=
          recursiveGenerator_minDistance (Nat.succ s) M hM hd
        intro x y hx hy hxy
        exact hdist hx hy hxy
      have hnStage : 2 ≤ N := by
        dsimp [N]
        rw [recursiveLength_eq_pow]
        have hbase : 2 ≤ 2 ^ (2 ^ (Nat.succ s)) :=
          Nat.le_pow (by positivity)
        exact hbase.trans (Nat.pow_le_pow_left hn (2 ^ (Nat.succ s)))
      have hd1Outer : 1 < d ^ (2 ^ (Nat.succ s)) :=
        Nat.one_lt_pow (by positivity) hd1
      have hdnOuter : d ^ (2 ^ (Nat.succ s)) ≤ N := by
        dsimp [N]
        rw [recursiveLength_eq_pow]
        exact Nat.pow_le_pow_left hdn _
      have houter := fourTwoGraphFin_isRobust
        (recursiveGenerator M (Nat.succ s))
        (recursiveGenerator_injective M hM (Nat.succ s))
        hdOuter hnStage hd1Outer hdnOuter hdegreeOuter
      have hcode := recursiveGraph_code_eq s M hM
      rw [← hcode] at houter
      have hinner := ih hqprev
      have hcomp := isRobust_comp
        (fourTwoGraphFin N) (recursiveGraph n s)
        (axisLocalTensorCode (n := n) (k := 2) M) houter hinner
      have hzero := axisLocalTensorCode_zero (k := 2) M
      have hC :
          (tannerProduct
              ((fourTwoGraphFin N).compose (recursiveGraph n s))
              (axisLocalTensorCode (n := n) (k := 2) M)).Nonempty :=
        ⟨0, tannerProduct_zero_mem
          ((fourTwoGraphFin N).compose (recursiveGraph n s)) hzero⟩
      have hconst :
          ((2 : ℝ)⁻¹ ^ 32) * ((2 : ℝ)⁻¹ ^ 32) ^ (s + 1) =
            ((2 : ℝ)⁻¹ ^ 32) ^ (Nat.succ (Nat.succ s)) := by
        calc
          ((2 : ℝ)⁻¹ ^ 32) * ((2 : ℝ)⁻¹ ^ 32) ^ (s + 1) =
              ((2 : ℝ)⁻¹ ^ 32) ^ (s + 1) * ((2 : ℝ)⁻¹ ^ 32) := by
                ring
          _ = ((2 : ℝ)⁻¹ ^ 32) ^ ((s + 1) + 1) := by
                symm
                rw [pow_succ]
          _ = ((2 : ℝ)⁻¹ ^ 32) ^ (Nat.succ (Nat.succ s)) := by
                congr 1
      have hpull := isRobust_pullLeft
        (tensorSquareCarrierEquiv N).symm
        ((fourTwoGraphFin N).compose (recursiveGraph n s))
        (axisLocalTensorCode (n := n) (k := 2) M)
        (((2 : ℝ)⁻¹ ^ 32) * ((2 : ℝ)⁻¹ ^ 32) ^ (s + 1)) hC hcomp
      change IsRobust
        (pullLeft (tensorSquareCarrierEquiv N).symm
          ((fourTwoGraphFin N).compose (recursiveGraph n s)))
        (axisLocalTensorCode (n := n) (k := 2) M)
        (((2 : ℝ)⁻¹ ^ 32) ^ (Nat.succ (Nat.succ s)))
      rw [← hconst]
      exact hpull

/-- The parameters of the recursive tester: under the hypotheses of `recursiveGraph_isRobust`,
it is `(2^-32)^(s+1)`-robust, and distinct codewords of its Tanner product code are at relative
distance at least `(d/n)^(2^(s+2))`. -/
theorem recursiveGraph_finite_parameters
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (s : ℕ) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hq : (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ (s + 2))) :
    letI := recursiveRowsFintype (K := K) (Nat.succ s)
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ s)
    letI := recursiveRightFintype n s
    letI := recursiveRight_nonempty
      (Nat.zero_lt_two.trans_le hn) s
    IsRobust (recursiveGraph n s)
        (axisLocalTensorCode (n := n) (k := 2) M)
        (((2 : ℝ)⁻¹ ^ 32) ^ (s + 1)) ∧
      ∀ {x y :
          Word (Fin ((recursiveLength n (Nat.succ s)) ^ 2)) F},
        x ∈ tannerProduct (recursiveGraph n s)
          (axisLocalTensorCode (n := n) (k := 2) M) →
        y ∈ tannerProduct (recursiveGraph n s)
          (axisLocalTensorCode (n := n) (k := 2) M) →
        x ≠ y →
        ((d : ℝ) / (n : ℝ)) ^ (2 ^ (Nat.succ (Nat.succ s))) ≤
          relativeDistance x y := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ s)
  let : Fintype (recursiveRows K (Nat.succ s)) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ s)
  let : DecidableEq (recursiveRows K (Nat.succ s)) := hdec
  let hright := recursiveRightFintype n s
  let : Fintype (recursiveRight n s) := hright
  let hnonempty := recursiveRight_nonempty
    (Nat.zero_lt_two.trans_le hn) s
  let : Nonempty (recursiveRight n s) := hnonempty
  have hrob := recursiveGraph_isRobust s M hM hd hn hd1 hdn hq
  have hdist :
      ∀ {x y :
          Word (Fin ((recursiveLength n (Nat.succ s)) ^ 2)) F},
        x ∈ axisLocalTensorCode
            (recursiveGenerator M (Nat.succ s)) (k := 2) →
        y ∈ axisLocalTensorCode
            (recursiveGenerator M (Nat.succ s)) (k := 2) →
        x ≠ y →
        ((d : ℝ) / (n : ℝ)) ^ (2 ^ (Nat.succ (Nat.succ s))) ≤
          relativeDistance x y :=
    recursiveTensorCode_relativeDistance_ge_ratio
      s M hM hd (Nat.zero_lt_two.trans_le hn)
  have hcode := recursiveGraph_code_eq s M hM
  constructor
  · exact hrob
  · intro x y hx hy hxy
    rw [hcode] at hx hy
    exact hdist hx hy hxy

end
end Recursive
end
end PCP.RobustLTC
