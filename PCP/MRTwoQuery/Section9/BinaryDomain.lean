import PCP.MRTwoQuery.Section9.EdgeToBinary
import PCP.MRTwoQuery.Section18.InnerRMHad
import Mathlib.LinearAlgebra.Lagrange

/-!
# A `BinaryAssociatedDomain` for the two-degree RM ◇ Had inner code domain

The conversion of the §9.5 edge-reading LDRC (locally decode/reject code) into a binary
`BinaryBipartiteLDRC`
(`edgeReadingConstruction_to_binary_with_deltaMin_and_polynomialListMax`, in
`PCP.MRTwoQuery.Section9.EdgeToBinary`) needs a domain associated with `{0,1}^n`
(Corollary 17 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error").  A
`BinaryAssociatedDomain D n` records how to read a Boolean word from decoded messages at `n`
embedded points (`embed`/`binVal`) and how to encode every Boolean word as an encoded codeword
(`binEncode`) with the prescribed coordinate bits (`binEncode_spec`).

For the inner domain `ConcreteInnerRMHad.codeInnerDomWithDegree2 d d' w hdd' vecOf`
(point space `𝔽^w × 𝕃^τ`, value space `𝕃`, encoded = Reed-Muller ◇ Hadamard codewords of
degree `≤ d`) the construction is Reed-Muller interpolation:

* **embed** `i := (a i, basisVector b)`: `a i : 𝔽^w` are `n` distinct RM evaluation points and
  `basisVector b : 𝕃^τ` is a fixed Hadamard coordinate, so the per-point value read is
  `hadEncode (vecOf (rmEncode P (a i))) (basisVector b) = vecOf (P(a i)) b`
  (`hadEncode_basisVector`).
* **binVal** `v := decide (v = vecOf c₁ b)` where `c₀ c₁ : 𝔽` are two field constants with
  `vecOf c₀ b ≠ vecOf c₁ b`, so the two encoded values map to distinct bits.
* **binEncode** `x := ` the RM ◇ Had codeword of the interpolating polynomial `P_x` with
  `P_x (a i) = (if x i then c₁ else c₀)`.

The interpolation itself (a degree-`≤ d` `MvPolynomial (Fin w) F` through prescribed values at
the `n` distinct points `a`) is the structure `RMInterpolationData`.  It is constructed twice:
from univariate Lagrange interpolation along one axis (`rmInterpolationDataOfLagrange`) and from
the tensor Lagrange interpolant on the paper's §9.6 grid (`rmInterpolationDataOfGrid`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open Codes.Hadamard PCP.MRTwoQuery.RMHadEncoder Codes.Hadamard Codes.Hadamard

namespace ConcreteInnerRMHad

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ : ℕ}

/-- **Reed-Muller interpolation data.**

`points : Fin n → (Fin w → F)` are the `n` chosen RM evaluation points and `interp` produces,
for every prescribed value vector `g : Fin n → F`, a polynomial `interp g` of total degree
`≤ d` with `eval (points i) (interp g) = g i` for all `i`.  So the degree-`≤ d` Reed-Muller
code over `F^w` can encode any message indexed by `points` (equivalently: the evaluation map
at `points` is surjective onto `Fin n → F` within degree `d`).  The constructions below obtain
these laws from distinct univariate nodes or from distinct grid points. -/
structure RMInterpolationData (F : Type) [Field F] (d w n : ℕ) where
  /-- The `n` Reed-Muller evaluation points. -/
  points : Fin n → (Fin w → F)
  /-- Interpolant of a prescribed value vector. -/
  interp : (Fin n → F) → MvPolynomial (Fin w) F
  /-- The interpolant has total degree `≤ d`. -/
  interp_deg : ∀ g, (interp g).totalDegree ≤ d
  /-- The interpolant reproduces the prescribed values at the chosen points. -/
  interp_eval : ∀ g i, MvPolynomial.eval (points i) (interp g) = g i

variable {d d' w n : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] in
/-- Reading a single Hadamard coordinate `basisVector b` off a RM ⋄ Had codeword recovers the
underlying `vecOf`-embedded base value at that coordinate. -/
theorem hadEncode_basisVector (vecOf : F → (Fin τ → L)) (a : F) (b : Fin τ) :
    hadEncode (vecOf a) (basisVector (K := L) b) = (vecOf a) b := by
  unfold hadEncode
  exact hadamard_basisVector (vecOf a) b

/-- The codeword of a degree-`≤ d` polynomial `P`, as an encoded message of the two-degree
inner domain. -/
def binEncodeOfPoly (d d' w : ℕ) (hdd' : d ≤ d') (vecOf : F → (Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hP : P.totalDegree ≤ d) :
    (codeInnerDomWithDegree2 (F := F) (L := L) (τ := τ) d d' w hdd' vecOf).Encoded :=
  ⟨fun xy => hadEncode (ι := Fin τ) (K := L) (vecOf (rmEncode (K := F) (n := w) P xy.1)) xy.2,
    ⟨P, hP, rfl⟩⟩

/-- **The binary-associated domain for the two-degree RM ◇ Had inner code domain.**

Given Reed-Muller interpolation data `data` (degree-`≤ d` interpolation through `n`
chosen evaluation points), a fixed Hadamard coordinate `b`, and two field constants `c₀ c₁`
whose `b`-th Hadamard-embedded values differ, this is the §9.5 "domain associated with
`{0,1}^n`" used by Corollary 17.  All four fields follow from the interpolation laws
and `hadEncode_basisVector`. -/
def codeInnerDomWithDegree2_binaryAssociatedDomain
    (d d' w : ℕ) (hdd' : d ≤ d') (vecOf : F → (Fin τ → L))
    (data : RMInterpolationData F d w n)
    (b : Fin τ) (c₀ c₁ : F) (hc : (vecOf c₀) b ≠ (vecOf c₁) b) :
    BinaryAssociatedDomain
      (codeInnerDomWithDegree2 (F := F) (L := L) (τ := τ) d d' w hdd' vecOf) n where
  embed i := (data.points i, basisVector (K := L) b)
  -- Annotate `v : L` explicitly (rather than letting it default to the unreduced
  -- `(codeInnerDomWithDegree2 ...).Value` projection): the *function type* `L → Bool` is still
  -- accepted against the expected `D.Value → Bool` via a defeq check (which unfolds the `def`),
  -- but typeclass search for `Decidable (v = ·)` does not unfold that `def` on its own, so
  -- leaving `v`'s type to be inferred as the unreduced projection makes `decide` fail to find
  -- `DecidableEq (codeInnerDomWithDegree2 ...).Value`.
  binVal (v : L) := decide (v = (vecOf c₁) b)
  binEncode x :=
    binEncodeOfPoly d d' w hdd' vecOf
      (data.interp (fun i => if x i then c₁ else c₀))
      (data.interp_deg _)
  binEncode_spec x i := by
    -- Read the value at the embedded point `(points i, basisVector b)`.
    show decide
        (hadEncode (ι := Fin τ) (K := L)
            (vecOf (rmEncode (K := F) (n := w)
              (data.interp (fun i => if x i then c₁ else c₀)) (data.points i)))
            (basisVector (K := L) b) = (vecOf c₁) b) = x i
    -- `rmEncode P p = eval p P`, the Hadamard read picks coordinate `b`.
    rw [show rmEncode (K := F) (n := w)
          (data.interp (fun i => if x i then c₁ else c₀)) (data.points i)
        = MvPolynomial.eval (data.points i)
            (data.interp (fun i => if x i then c₁ else c₀)) from rfl,
      data.interp_eval, hadEncode_basisVector]
    cases hx : x i with
    | true => simp
    | false =>
        simp only [decide_eq_false_iff_not]
        exact fun h => hc h

/-! ### `RMInterpolationData` from univariate Lagrange interpolation

For `w ≥ 1` and `n` distinct nodes along the first axis, the interpolation data comes from
mathlib's univariate `Lagrange.interpolate` lifted to `MvPolynomial (Fin w) F` through
`X 0`.  The lifted polynomial has total degree `≤ n - 1`, the Reed-Muller degree bound. -/

omit [Fintype F] [DecidableEq F] [Field L] [Fintype L] [DecidableEq L] in
open MvPolynomial in
/-- Lifting a univariate polynomial `p` to `MvPolynomial (Fin w) F` via `X 0 ↦ X 0`
(`Polynomial.aeval (X 0)`) has total degree `≤ p.natDegree`.  Proved by expanding `aeval` as a
range sum (`aeval_eq_sum_range'`) and bounding each monomial `C (coeff k) * (X 0)^k` by `k`. -/
theorem totalDegree_aeval_X_le (w : ℕ) (hw : 0 < w) (p : Polynomial F) :
    (Polynomial.aeval (MvPolynomial.X (⟨0, hw⟩ : Fin w)) p :
        MvPolynomial (Fin w) F).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le ?_
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
  rw [MvPolynomial.totalDegree_X]
  simpa using hk

open MvPolynomial in
/-- **`RMInterpolationData` via univariate Lagrange interpolation.**

Given `w ≥ 1` and `n` distinct field elements `node : Fin n → F`, place the `n` Reed-Muller
evaluation points along the first axis at `node`, and interpolate prescribed values by the
univariate Lagrange polynomial lifted through `X 0`.  This produces an `RMInterpolationData` at
degree `n - 1` (degree `≤ n-1` suffices to interpolate `n` points). -/
def rmInterpolationDataOfLagrange (w : ℕ) (hw : 0 < w) {n : ℕ}
    (node : Fin n → F) (hnode : Function.Injective node) :
    RMInterpolationData F (n - 1) w n where
  points i := fun j => if j = ⟨0, hw⟩ then node i else 0
  interp g :=
    Polynomial.aeval (MvPolynomial.X (⟨0, hw⟩ : Fin w))
      (Lagrange.interpolate (Finset.univ) node (fun a => g a))
  interp_deg g := by
    refine le_trans (totalDegree_aeval_X_le w hw _) ?_
    have hdlt : (Lagrange.interpolate (Finset.univ) node (fun a => g a)).degree
        < (n : WithBot ℕ) := by
      refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hnode.injOn) ?_
      rw [Finset.card_univ, Fintype.card_fin]
    by_cases hz : Lagrange.interpolate (Finset.univ) node (fun a => g a) = 0
    · rw [hz, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hnat : (Lagrange.interpolate (Finset.univ) node (fun a => g a)).natDegree < n :=
        (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hdlt
      omega
  interp_eval g i := by
    rw [← MvPolynomial.aeval_eq_eval,
      ← Polynomial.aeval_algHom_apply
        (MvPolynomial.aeval (R := F) (S₁ := F)
          (fun j => if j = (⟨0, hw⟩ : Fin w) then node i else (0 : F)))
        (MvPolynomial.X (⟨0, hw⟩ : Fin w))]
    have hX : (MvPolynomial.aeval (R := F) (S₁ := F)
          (fun j => if j = (⟨0, hw⟩ : Fin w) then node i else (0 : F)))
        (MvPolynomial.X (⟨0, hw⟩ : Fin w)) = node i := by
      rw [MvPolynomial.aeval_X]; simp
    rw [hX, Polynomial.coe_aeval_eq_eval,
      Lagrange.eval_interpolate_at_node _ hnode.injOn (Finset.mem_univ i)]

/-! ### `RMInterpolationData` from a multivariate grid (§9.6 of the paper)

The paper (Corollary 17) encodes `n` bits not by `n ≤ |F|` but by a **grid**: pick
`h`, dimension `m` with `h^m ≥ n`, a subset `H ⊆ F` with `|H| = h`, identify `[n]` with `n`
distinct points in `H^m`, and encode by an RM ◇ Had codeword of total degree
`≤ m·(h−1) = d`.  This is the multivariate (tensor) Lagrange interpolant: for a prescribed value
vector `g : Fin n → F`, extend `g` to a function `ĝ` on the grid `H^m` (zero off the chosen
points) and take
`interp g = ∑_{a ∈ H^m} ĝ(a) • ∏_{i} (Lagrange.basis H id (a i))^{lifted to variable i}`.

Each univariate Lagrange basis over the `h`-node set `H` has degree `h−1`; lifted into one
variable it keeps total degree `≤ h−1`, the product over `m` variables has total degree
`≤ m·(h−1)`, and the `•`-scaled sum keeps that bound, giving the paper's `d = m·(h−1)`.
Evaluation at a grid point collapses by Lagrange orthogonality
(`eval_basis_self`/`eval_basis_of_ne`) to `ĝ(points j) = g j`. -/

omit [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- A single tensor-Lagrange basis factor: the univariate Lagrange basis over the node set `H`
for node `c`, lifted into variable `i` of `MvPolynomial (Fin m) F`. -/
noncomputable def gridLagrangeFactor (H : Finset F) (m : ℕ) (c : F) (i : Fin m) :
    MvPolynomial (Fin m) F :=
  Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin m) F) (Lagrange.basis H id c)

omit [Fintype F] [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- Evaluating a lifted Lagrange factor `gridLagrangeFactor H m c i` at `x` is the univariate
basis evaluated at the `i`-th coordinate. -/
theorem eval_gridLagrangeFactor (H : Finset F) (m : ℕ) (c : F) (i : Fin m) (x : Fin m → F) :
    MvPolynomial.eval x (gridLagrangeFactor H m c i)
      = (Lagrange.basis H id c).eval (x i) := by
  unfold gridLagrangeFactor
  rw [show MvPolynomial.eval x = (MvPolynomial.aeval x).toRingHom from rfl,
    ← Polynomial.coe_aeval_eq_eval,
    show (MvPolynomial.aeval x).toRingHom
          ((Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin m) F))
            (Lagrange.basis H id c))
        = ((MvPolynomial.aeval x).comp (Polynomial.aeval (MvPolynomial.X i)))
            (Lagrange.basis H id c) from rfl]
  congr 1
  apply Polynomial.algHom_ext
  simp

omit [Fintype F] [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- The lifted Lagrange factor has total degree `≤ H.card - 1` (the univariate Lagrange basis
over `H.card` nodes has degree `H.card - 1`, and lifting into one variable preserves it). -/
theorem totalDegree_gridLagrangeFactor_le (H : Finset F) (m : ℕ) (c : F) (i : Fin m)
    (hc : c ∈ H) : (gridLagrangeFactor H m c i).totalDegree ≤ H.card - 1 := by
  unfold gridLagrangeFactor
  -- General total-degree bound for a single-variable embedding via `aeval (X i)`.
  have hle : (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin m) F)
        (Lagrange.basis H id c)).totalDegree ≤ (Lagrange.basis H id c).natDegree := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self (Lagrange.basis H id c).natDegree)]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le ?_
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    rw [MvPolynomial.totalDegree_X]
    simpa using hk
  refine le_trans hle ?_
  rw [Lagrange.natDegree_basis (Set.injOn_id _) hc]

omit [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- The grid tensor-Lagrange interpolant: `∑_{a ∈ H^m} ĝ(a) • ∏_i (lifted basis)`,
where `ĝ` is the extension `ghat` of the prescribed values to the full grid. -/
noncomputable def gridInterp (H : Finset F) (m : ℕ) (ghat : (Fin m → F) → F) :
    MvPolynomial (Fin m) F :=
  ∑ a ∈ Fintype.piFinset (fun _ : Fin m => H),
    MvPolynomial.C (ghat a) * ∏ i : Fin m, gridLagrangeFactor H m (a i) i

omit [Fintype F] [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- Total degree of the grid interpolant is `≤ m * (H.card - 1)`, the paper's
`d = (h−1)·m`. -/
theorem totalDegree_gridInterp_le (H : Finset F) (m : ℕ) (ghat : (Fin m → F) → F) :
    (gridInterp H m ghat).totalDegree ≤ m * (H.card - 1) := by
  unfold gridInterp
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro a ha
  rw [Fintype.mem_piFinset] at ha
  calc (MvPolynomial.C (ghat a) * ∏ i : Fin m, gridLagrangeFactor H m (a i) i).totalDegree
      ≤ (MvPolynomial.C (ghat a)).totalDegree
          + (∏ i : Fin m, gridLagrangeFactor H m (a i) i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (∏ i : Fin m, gridLagrangeFactor H m (a i) i).totalDegree := by
          rw [MvPolynomial.totalDegree_C]; ring
    _ ≤ ∑ i : Fin m, (gridLagrangeFactor H m (a i) i).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin m, (H.card - 1) := by
          apply Finset.sum_le_sum
          intro i _
          exact totalDegree_gridLagrangeFactor_le H m (a i) i (ha i)
    _ = m * (H.card - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

omit [Fintype F] [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- The tensor-Lagrange product is a delta: evaluated at a grid point `p ∈ H^m`, the product
`∏_i (basis H id (a i)).eval (p i)` is `1` if `a = p` and `0` otherwise (for `a ∈ H^m`). -/
theorem prod_gridLagrange_eval_delta (H : Finset F) (m : ℕ)
    (a p : Fin m → F) (ha : ∀ i, a i ∈ H) (hp : ∀ i, p i ∈ H) :
    (∏ i : Fin m, (Lagrange.basis H id (a i)).eval (p i)) = if a = p then 1 else 0 := by
  by_cases hap : a = p
  · subst hap
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one ?_
    intro i _
    have : (Lagrange.basis H id (a i)).eval (id (a i)) = 1 :=
      Lagrange.eval_basis_self (Set.injOn_id _) (ha i)
    simpa using this
  · rw [ite_eq_right hap]
    -- some coordinate differs; that factor is 0
    have : ∃ i, a i ≠ p i := by
      by_contra h
      push Not at h
      exact hap (funext h)
    obtain ⟨i, hi⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : (Lagrange.basis H id (a i)).eval (id (p i)) = 0 :=
      Lagrange.eval_basis_of_ne hi (hp i)
    simpa using this

omit [Fintype F] [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- Evaluating the grid interpolant at a grid point `p ∈ H^m` recovers `ghat p`. -/
theorem eval_gridInterp_at_grid (H : Finset F) (m : ℕ) (ghat : (Fin m → F) → F)
    (p : Fin m → F) (hp : ∀ i, p i ∈ H) :
    MvPolynomial.eval p (gridInterp H m ghat) = ghat p := by
  unfold gridInterp
  rw [map_sum]
  -- Each summand evaluates to `ghat a * (delta a p)`.
  have hsum : ∀ a ∈ Fintype.piFinset (fun _ : Fin m => H),
      MvPolynomial.eval p
        (MvPolynomial.C (ghat a) * ∏ i : Fin m, gridLagrangeFactor H m (a i) i)
        = if a = p then ghat a else 0 := by
    intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    have hprod : (∏ i : Fin m, MvPolynomial.eval p (gridLagrangeFactor H m (a i) i))
        = if a = p then 1 else 0 := by
      rw [Finset.prod_congr rfl (fun i _ => eval_gridLagrangeFactor H m (a i) i p)]
      exact prod_gridLagrange_eval_delta H m a p ha hp
    rw [hprod]
    by_cases hap : a = p <;> simp [hap]
  rw [Finset.sum_congr rfl hsum]
  -- Only the `a = p` term survives; `p ∈ H^m` so it's in the index set.
  rw [Finset.sum_ite_eq' (Fintype.piFinset (fun _ : Fin m => H)) p (fun a => ghat a)]
  rw [ite_eq_left (Fintype.mem_piFinset.mpr hp)]

omit [Fintype L] [DecidableEq L] [Field L] in
open MvPolynomial in
/-- **`RMInterpolationData` via the §9.6 grid.**

Given a subset `H ⊆ F` (the grid alphabet), a dimension `m`, and `n` distinct points
`points : Fin n → (Fin m → F)` all landing in the grid `H^m`, this produces an
`RMInterpolationData F (m * (H.card - 1)) m n`: total degree `≤ m·(h−1)` with `h = H.card`,
the paper's `d = (h−1)·m`.  The only inputs are grid membership and injectivity of the points
(the capacity condition `n ≤ h^m`, in the form of `n` distinct grid points). -/
noncomputable def rmInterpolationDataOfGrid (H : Finset F) (m : ℕ) {n : ℕ}
    (points : Fin n → (Fin m → F))
    (hpoints_mem : ∀ j i, points j i ∈ H)
    (hpoints_inj : Function.Injective points) :
    RMInterpolationData F (m * (H.card - 1)) m n where
  points := points
  interp g :=
    gridInterp H m
      (fun a => if h : ∃ j, points j = a then g h.choose else 0)
  interp_deg g := totalDegree_gridInterp_le H m _
  interp_eval g j := by
    rw [eval_gridInterp_at_grid H m _ (points j) (hpoints_mem j)]
    -- The extension `ghat (points j) = g j` because `points j` is a chosen point.
    have hex : ∃ k, points k = points j := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    congr 1
    exact hpoints_inj hex.choose_spec

/-- The binary-associated domain built from the §9.6 grid:
`codeInnerDomWithDegree2_binaryAssociatedDomain` applied to `rmInterpolationDataOfGrid`.  The
encoding degree is the paper's `d = m·(H.card−1)`. -/
noncomputable def codeInnerDomWithDegree2_gridBinaryAssociatedDomain
    (d' : ℕ) (H : Finset F) (m : ℕ) {n : ℕ}
    (hdd' : m * (H.card - 1) ≤ d') (vecOf : F → (Fin τ → L))
    (points : Fin n → (Fin m → F))
    (hpoints_mem : ∀ j i, points j i ∈ H)
    (hpoints_inj : Function.Injective points)
    (b : Fin τ) (c₀ c₁ : F) (hc : (vecOf c₀) b ≠ (vecOf c₁) b) :
    BinaryAssociatedDomain
      (codeInnerDomWithDegree2 (F := F) (L := L) (τ := τ)
        (m * (H.card - 1)) d' m hdd' vecOf) n :=
  codeInnerDomWithDegree2_binaryAssociatedDomain (m * (H.card - 1)) d' m hdd' vecOf
    (rmInterpolationDataOfGrid H m points hpoints_mem hpoints_inj) b c₀ c₁ hc

omit [Field F] [Fintype F] [DecidableEq F] [Field L] [Fintype L] [DecidableEq L] in
/-- **Grid points from capacity.** Given a grid alphabet `H ⊆ F` of size `h = H.card` and a
dimension `m` with `n ≤ h^m`, there are `n` distinct grid points `points : Fin n → (Fin m → F)`
all landing in `H` (`points j i ∈ H`).  This is the §9.6 capacity statement: the `n`
instance vertices embed injectively into the grid `H^m` when `h^m ≥ n`.

Built by taking an injection `Fin n ↪ ↥(H^m)` (which exists since `|H^m| = h^m ≥ n`) and
forgetting the membership proof. -/
theorem exists_gridPoints (H : Finset F) (m n : ℕ) (hcap : n ≤ H.card ^ m) :
    ∃ points : Fin n → (Fin m → F),
      (∀ j i, points j i ∈ H) ∧ Function.Injective points := by
  classical
  let S : Finset (Fin m → F) := Fintype.piFinset (fun _ : Fin m => H)
  have hScard : S.card = H.card ^ m := Fintype.card_piFinset_const H m
  -- An embedding `Fin n ↪ ↥S` exists since `Fintype.card ↥S = S.card ≥ n`.
  have hcard_le : Fintype.card (Fin n) ≤ Fintype.card (↥S) := by
    rw [Fintype.card_fin, Fintype.card_coe, hScard]; exact hcap
  obtain ⟨emb⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard_le
  refine ⟨fun j => (emb j : Fin m → F), ?_, ?_⟩
  · intro j i
    have hmem : (emb j : Fin m → F) ∈ S := (emb j).2
    rw [Fintype.mem_piFinset] at hmem
    exact hmem i
  · intro j₁ j₂ hj
    exact emb.injective (Subtype.ext hj)

end ConcreteInnerRMHad

end

end
end PCP.MRTwoQuery
