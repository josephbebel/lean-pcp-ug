import Slice.SymmetricGroup.AnalyticGlobal

/-!
# The degree-one comparison of pseudo-randomness and analytic globalness

For a degree-one function `F` on `S_n` with a layered normalized representation `a`, the
decomposition `F = c + Σ_{i,j} A i j · 1_{π(i) = j}` with a doubly normalized matrix `A` gives
explicit formulas for the empty and singleton analytic influences in terms of the global and
conditional second moments. If `F` is `ε`-pseudo-random then `a` is `4ε`-analytically global
(`analyticallyGlobal_degree_one_of_pseudoRandom`); the loss `4` is sharp
(`exists_degreeOne_counterexample_of_lt_four`).
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

namespace DegreeOneBridge

open UniqueGames.RichGames

/-- The unique ordered `0`-tuple. -/
def emptyTuple {n : ℕ} : OrderedTuple 0 n :=
  ⟨fun i => Fin.elim0 i, by
    intro i j h
    exact Fin.elim0 i⟩

/-- The degree-one coefficients of `a` as an `n × n` matrix: entry `(i, j)` is the coefficient
at the singleton pair `((i), (j))`. -/
def degreeOneMatrix {n : ℕ} (a : CoefficientArray 1 n) : Fin n → Fin n → ℝ :=
  fun i j => a (orderedTupleSingleton i) (orderedTupleSingleton j)

/-- The pair of empty tuples, as an extension of the pair `(R, V)` by `0`-tuples. -/
def emptyPairRemainder {s n : ℕ} (R V : OrderedTuple s n) :
    orderedTuplePairRemainder (m := 0) R V :=
  ⟨(emptyTuple, emptyTuple), by
    constructor <;> intro a b
    · exact Fin.elim0 b
    · exact Fin.elim0 b⟩

/-- The pair `(R, V)` has exactly one extension by `0`-tuples. -/
@[instance_reducible]
def emptyPairRemainderUnique {s n : ℕ} (R V : OrderedTuple s n) :
    Unique (orderedTuplePairRemainder (m := 0) R V) :=
  { default := emptyPairRemainder R V
    uniq := by
      intro IJ
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        funext b
        exact Fin.elim0 b
      · apply Subtype.ext
        funext b
        exact Fin.elim0 b }

lemma orderedTuplePairRemainderAppend_empty {s n : ℕ} (R V : OrderedTuple s n)
    (h : s + 0 = s) :
    orderedTuplePairRemainderAppend h R V (emptyPairRemainder R V) = (R, V) := by
  apply Prod.ext
  · apply Subtype.ext
    funext x
    change Fin.append R.1 emptyTuple.1 (Fin.cast h.symm x) = R.1 x
    have hx : Fin.cast h.symm x = Fin.castAdd 0 x := by
      apply Fin.ext
      rfl
    rw [hx]
    exact Fin.append_left R.1 emptyTuple.1 x
  · apply Subtype.ext
    funext x
    change Fin.append V.1 emptyTuple.1 (Fin.cast h.symm x) = V.1 x
    have hx : Fin.cast h.symm x = Fin.castAdd 0 x := by
      apply Fin.ext
      rfl
    rw [hx]
    exact Fin.append_left V.1 emptyTuple.1 x

/-- `OrderedTuple 0 n` has exactly one element. -/
@[instance_reducible]
def emptyTupleUnique {n : ℕ} : Unique (OrderedTuple 0 n) :=
  { default := emptyTuple
    uniq := by
      intro S
      apply Subtype.ext
      funext x
      exact Fin.elim0 x }

/-- Extensions of the pair of empty tuples by `m`-tuples are arbitrary pairs of ordered
`m`-tuples. -/
def emptyPairRemainderEquiv {m n : ℕ} :
    orderedTuplePairRemainder (m := m) (emptyTuple : OrderedTuple 0 n)
        (emptyTuple : OrderedTuple 0 n) ≃
      OrderedTuple m n × OrderedTuple m n where
  toFun IJ := IJ.1
  invFun IJ :=
    ⟨IJ, by
      constructor <;> intro a b
      · exact Fin.elim0 a
      · exact Fin.elim0 a⟩
  left_inv IJ := by
    apply Subtype.ext
    rfl
  right_inv IJ := rfl

lemma orderedTuplePairRemainderAppend_empty_prefix {m n : ℕ}
    (IJ : orderedTuplePairRemainder (m := m)
      (emptyTuple : OrderedTuple 0 n) (emptyTuple : OrderedTuple 0 n)) :
    orderedTuplePairRemainderAppend (Nat.add_sub_of_le (Nat.zero_le m))
        (emptyTuple : OrderedTuple 0 n) (emptyTuple : OrderedTuple 0 n) IJ = IJ.1 := by
  apply Prod.ext
  · apply Subtype.ext
    funext x
    change Fin.append emptyTuple.1 IJ.1.1.1
        (Fin.cast (Nat.zero_add m).symm x) = IJ.1.1.1 x
    have hx : Fin.cast (Nat.zero_add m).symm x = Fin.natAdd 0 x := by
      apply Fin.ext
      simp
    rw [hx]
    exact Fin.append_right emptyTuple.1 IJ.1.1.1 x
  · apply Subtype.ext
    funext x
    change Fin.append emptyTuple.1 IJ.1.2.1
        (Fin.cast (Nat.zero_add m).symm x) = IJ.1.2.1 x
    have hx : Fin.cast (Nat.zero_add m).symm x = Fin.natAdd 0 x := by
      apply Fin.ext
      simp
    rw [hx]
    exact Fin.append_right emptyTuple.1 IJ.1.2.1 x

lemma sum_degreeOne_coefficient_squares {n : ℕ}
    (a : OrderedTuple 1 n → OrderedTuple 1 n → ℝ) :
    (∑ S : OrderedTuple 1 n, ∑ T : OrderedTuple 1 n, (a S T) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (a (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 := by
  rw [Fintype.sum_equiv degreeOneSingletonEquiv.symm
    (fun S => ∑ T : OrderedTuple 1 n, (a S T) ^ 2)
    (fun i => ∑ T : OrderedTuple 1 n,
      (a (orderedTupleSingleton i) T) ^ 2)
    (by
      intro S
      have hS : orderedTupleSingleton (degreeOneSingletonEquiv.symm S) = S :=
        degreeOneSingletonEquiv.apply_symm_apply S
      rw [hS])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_equiv degreeOneSingletonEquiv.symm
    (fun T => (a (orderedTupleSingleton i) T) ^ 2)
    (fun j => (a (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2)
    (by
      intro T
      have hT : orderedTupleSingleton (degreeOneSingletonEquiv.symm T) = T :=
        degreeOneSingletonEquiv.apply_symm_apply T
      rw [hT])]

lemma coefficientRepresentation_zero_eq_constant {n : ℕ} (a : CoefficientArray 0 n) :
    ∃ c : ℝ, coefficientRepresentation a = fun _ => c := by
  let E : OrderedTuple 0 n := emptyTuple
  have hE : ∀ S : OrderedTuple 0 n, S = E := by
    intro S
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  let : Unique (OrderedTuple 0 n) :=
    ⟨⟨E⟩, by intro S; exact hE S⟩
  refine ⟨a E E, ?_⟩
  funext π
  unfold coefficientRepresentation
  simp [hE, E, permMonomial]

/-- A degree-one function with a layered normalized representation `a` is
`F π = c + ∑_i A i (π i)` for a constant `c`, where `A = degreeOneMatrix (a 1)`. -/
lemma degreeOne_decomposition {n : ℕ} {F : Equiv.Perm (Fin n) → ℝ}
    {a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ}
    (hrep : IsLayeredNormalizedRepresentation 1 F a) :
    ∃ c : ℝ, ∀ π : Equiv.Perm (Fin n),
      F π = c + ∑ i : Fin n, degreeOneMatrix (a 1) i (π i) := by
  obtain ⟨c, hc⟩ := coefficientRepresentation_zero_eq_constant (a 0)
  refine ⟨c, ?_⟩
  intro π
  have hsum := congrFun hrep.2 π
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.zero_apply] at hsum
  rw [hc] at hsum
  rw [Slice.SymmetricGroup.coefficientRepresentation_degreeOne] at hsum
  simpa [degreeOneMatrix] using hsum

lemma permCondSq_nonneg {n k : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (S T : OrderedTuple k n) : 0 ≤ permCondSq F S T := by
  let U : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, π (S.1 a) = T.1 a
  have hU : U.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple S T
    exact ⟨π, by simp [U, hπ]⟩
  have hcard : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
  change 0 ≤ (∑ π ∈ U, F π ^ 2) / (U.card : ℝ)
  exact div_nonneg (Finset.sum_nonneg (fun π _ => sq_nonneg (F π))) hcard

/-- Composing with the transposition `(j j')` identifies the permutations with `π i = j` and
those with `π i = j'`. -/
def pointFiberEquiv {n : ℕ} (i j j' : Fin n) :
    {π : Equiv.Perm (Fin n) // π i = j} ≃
      {π : Equiv.Perm (Fin n) // π i = j'} where
  toFun p := ⟨(Equiv.swap j j') * p.1, by
    simp [Equiv.Perm.mul_def, p.2]⟩
  invFun q := ⟨(Equiv.swap j j') * q.1, by
    simp [Equiv.Perm.mul_def, q.2]⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]
  right_inv q := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]

lemma pointFiber_card_eq {n : ℕ} (i j j' : Fin n) :
    Fintype.card {π : Equiv.Perm (Fin n) // π i = j} =
      Fintype.card {π : Equiv.Perm (Fin n) // π i = j'} := by
  exact Fintype.card_congr (pointFiberEquiv i j j')

lemma pointFiber_finset_card_eq {n : ℕ} (i j j' : Fin n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j')).card := by
  have hcard (t : Fin n) :
      (univ.filter (fun π : Equiv.Perm (Fin n) => π i = t)).card =
        Fintype.card {π : Equiv.Perm (Fin n) // π i = t} := by
    have hcard' :
        (univ.filter (fun π : Equiv.Perm (Fin n) => π i = t)).card =
          Nat.card {π : Equiv.Perm (Fin n) // π i = t} := by
      rw [Nat.card_eq_fintype_card]
      symm
      exact Fintype.card_subtype _
    simpa only [Nat.card_eq_fintype_card] using hcard'
  rw [hcard j, hcard j', pointFiber_card_eq]

/-- Precomposing with the transposition `(i i')` identifies the permutations with `π i = j` and
those with `π i' = j`. -/
def sourceFiberEquiv {n : ℕ} (i i' j : Fin n) :
    {π : Equiv.Perm (Fin n) // π i = j} ≃
      {π : Equiv.Perm (Fin n) // π i' = j} where
  toFun p := ⟨p.1 * Equiv.swap i i', by
    simp [Equiv.Perm.mul_def, p.2]⟩
  invFun q := ⟨q.1 * Equiv.swap i i', by
    simp [Equiv.Perm.mul_def, q.2]⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]
  right_inv q := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]

lemma sourceFiber_finset_card_eq {n : ℕ} (i i' j : Fin n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => π i' = j)).card := by
  have hcard (r : Fin n) :
      (univ.filter (fun π : Equiv.Perm (Fin n) => π r = j)).card =
        Fintype.card {π : Equiv.Perm (Fin n) // π r = j} := by
    have hcard' :
        (univ.filter (fun π : Equiv.Perm (Fin n) => π r = j)).card =
          Nat.card {π : Equiv.Perm (Fin n) // π r = j} := by
      rw [Nat.card_eq_fintype_card]
      symm
      exact Fintype.card_subtype _
    simpa only [Nat.card_eq_fintype_card] using hcard'
  rw [hcard i, hcard i', Fintype.card_congr (sourceFiberEquiv i i' j)]

lemma pointFiber_partition_sum {n : ℕ} (i : Fin n) (H : Equiv.Perm (Fin n) → ℝ) :
    (∑ π : Equiv.Perm (Fin n), H π) =
      ∑ j : Fin n, ∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)), H π := by
  exact (Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n)))
    (fun π => π i) H).symm

lemma pointFiber_row_square_sum {n : ℕ} (i j₀ : Fin n) (A : Fin n → Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2) =
      ((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j₀)).card : ℝ) *
        ∑ j : Fin n, A i j ^ 2 := by
  let U (j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)
  have hinner (j : Fin n) :
      (∑ π ∈ U j, A i (π i) ^ 2) = (U j).card * A i j ^ 2 := by
    calc
      (∑ π ∈ U j, A i (π i) ^ 2) = ∑ π ∈ U j, A i j ^ 2 := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [(Finset.mem_filter.mp hπ).2]
      _ = (U j).card * A i j ^ 2 := by simp [nsmul_eq_mul]
  rw [pointFiber_partition_sum i (fun π => A i (π i) ^ 2)]
  calc
    (∑ j : Fin n, ∑ π ∈ U j, A i (π i) ^ 2) =
        ∑ j : Fin n, (U j).card * A i j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hinner j
    _ = ∑ j : Fin n,
        ((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j₀)).card : ℝ) *
          A i j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pointFiber_finset_card_eq i j j₀]
    _ = ((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j₀)).card : ℝ) *
          ∑ j : Fin n, A i j ^ 2 := by
      rw [Finset.mul_sum]

/-- The factorial of the number of points outside `{i, r}`; for `i ≠ r` it is `(n - 2)!`, the
number of permutations with prescribed distinct values at `i` and `r`. -/
def twoRowFactor {n : ℕ} (i r : Fin n) : ℝ :=
  (Nat.factorial (Nat.card (Set.compl (Set.range (![i, r] : Fin 2 → Fin n))) : ℕ) : ℝ)

lemma twoRowMap_injective {n : ℕ} {i r : Fin n} (hir : i ≠ r) :
    Function.Injective (![i, r] : Fin 2 → Fin n) := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact (hir hxy).elim
  · exact (hir hxy.symm).elim
  · rfl

lemma pointFiber_linear_row_sum {n : ℕ} (i r j : Fin n) (hir : i ≠ r)
    (A : Fin n → Fin n → ℝ) :
    (∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)), A r (π r)) =
      twoRowFactor i r * ∑ t ∈ (univ.erase j), A r t := by
  classical
  let I : Fin 2 → Fin n := ![i, r]
  have hI : Function.Injective I := by
    simpa [I] using twoRowMap_injective hir
  let g : Fin 2 → Fin n → ℝ := fun q y =>
    if q = 0 then (if y = j then 1 else 0) else A r y
  have hsum := Slice.SymmetricGroup.sum_perm_prod_of_injective_row I hI g
  have hleft :
      (∑ π : Equiv.Perm (Fin n), (if π i = j then 1 else 0) * A r (π r)) =
        ∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)), A r (π r) := by
    calc
      (∑ π : Equiv.Perm (Fin n), (if π i = j then 1 else 0) * A r (π r)) =
          ∑ π : Equiv.Perm (Fin n), if π i = j then A r (π r) else 0 := by
        apply Finset.sum_congr rfl
        intro π hπ
        by_cases h : π i = j <;> simp [h]
      _ = ∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)), A r (π r) :=
        (Finset.sum_filter (fun π : Equiv.Perm (Fin n) => π i = j)
          (fun π => A r (π r))).symm
  have hprod :
      (∑ π : Equiv.Perm (Fin n), ∏ q : Fin 2, g q (π (I q))) =
        ∑ π : Equiv.Perm (Fin n), (if π i = j then 1 else 0) * A r (π r) := by
    apply Finset.sum_congr rfl
    intro π hπ
    simp [g, I, Fin.prod_univ_succ]
    by_cases h : π i = j <;> simp [h]
  have hsumJ :
      (∑ J : InjectiveTuple 2 n, ∏ q : Fin 2, g q (J.1 q)) =
        ∑ t ∈ (univ.erase j), A r t := by
    have hs := Slice.SymmetricGroup.sum_injective_two (n := n)
      (fun x => if x = j then 1 else 0) (fun x => A r x)
    have hs' :
        (∑ J : InjectiveTuple 2 n,
          (if J.1 0 = j then 1 else 0) * A r (J.1 1)) =
          ∑ x : Fin n, (if x = j then 1 else 0) *
            ∑ y ∈ (univ.erase x), A r y := by
      simpa only [InjectiveTuple] using hs
    calc
      (∑ J : InjectiveTuple 2 n, ∏ q : Fin 2, g q (J.1 q)) =
          ∑ J : InjectiveTuple 2 n,
            (if J.1 0 = j then 1 else 0) * A r (J.1 1) := by
        apply Finset.sum_congr rfl
        intro J hJ
        simp [g, Fin.prod_univ_succ]
      _ = ∑ x : Fin n, (if x = j then 1 else 0) *
          ∑ y ∈ (univ.erase x), A r y := hs'
      _ = ∑ t ∈ (univ.erase j), A r t := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b hb hbj
          simp [hbj]
        · simp
  calc
    (∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)), A r (π r)) =
        ∑ π : Equiv.Perm (Fin n), (if π i = j then 1 else 0) * A r (π r) := hleft.symm
    _ = ∑ π : Equiv.Perm (Fin n), ∏ q : Fin 2, g q (π (I q)) := hprod.symm
    _ = twoRowFactor i r *
          ∑ J : InjectiveTuple 2 n, ∏ q : Fin 2, g q (J.1 q) := by
      simpa [twoRowFactor, I] using hsum
    _ = twoRowFactor i r * ∑ t ∈ (univ.erase j), A r t := by rw [hsumJ]

lemma pointFiber_card_factor {n : ℕ} (i r j : Fin n) (hir : i ≠ r) :
    ((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card : ℝ) =
      twoRowFactor i r * (univ.erase j).card := by
  have h := pointFiber_linear_row_sum i r j hir (fun _ _ => (1 : ℝ))
  simpa [nsmul_eq_mul] using h

lemma pointFiber_row_product_sum {n : ℕ} (hn : 2 ≤ n) (i r j₀ : Fin n)
    (hir : i ≠ r) (A : Fin n → Fin n → ℝ) (hrow : ∀ q, ∑ t, A q t = 0) :
    (∑ π : Equiv.Perm (Fin n), A i (π i) * A r (π r)) =
      -(((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j₀)).card : ℝ) /
        ((univ.erase j₀).card : ℝ)) *
        ∑ j : Fin n, A i j * A r j := by
  classical
  let U (j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)
  let B : ℝ := (univ.erase j₀).card
  let C : ℝ := (U j₀).card
  have hBnat : 0 < (univ.erase j₀ : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    simp
    omega
  have hBpos : (0 : ℝ) < B := by
    dsimp [B]
    exact_mod_cast hBnat
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hfactor : twoRowFactor i r = C / B := by
    have h := pointFiber_card_factor i r j₀ hir
    have h' : C = twoRowFactor i r * B := by
      simpa [U, B, C] using h
    apply (eq_div_iff hBne).2
    exact h'.symm
  have hrowtail (j : Fin n) (q : Fin n) :
      (∑ t ∈ (univ.erase j), A q t) = -A q j := by
    have h := Finset.sum_erase_eq_sub (s := (univ : Finset (Fin n)))
      (f := fun t => A q t) (a := j) (Finset.mem_univ j)
    rw [hrow q] at h
    simpa using h
  have hinner (j : Fin n) :
      (∑ π ∈ U j, A i (π i) * A r (π r)) =
        (C / B) * (-(A i j * A r j)) := by
    calc
      (∑ π ∈ U j, A i (π i) * A r (π r)) =
          ∑ π ∈ U j, A i j * A r (π r) := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [(Finset.mem_filter.mp hπ).2]
      _ = A i j * ∑ π ∈ U j, A r (π r) := by rw [Finset.mul_sum]
      _ = A i j * (twoRowFactor i r * ∑ t ∈ (univ.erase j), A r t) := by
        rw [pointFiber_linear_row_sum i r j hir A]
      _ = (C / B) * (-(A i j * A r j)) := by
        rw [hfactor, hrowtail j r]
        ring
  rw [pointFiber_partition_sum i (fun π => A i (π i) * A r (π r))]
  calc
    (∑ j : Fin n, ∑ π ∈ U j, A i (π i) * A r (π r)) =
        ∑ j : Fin n, (C / B) * (-(A i j * A r j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hinner j
    _ = -(C / B) * ∑ j : Fin n, A i j * A r j := by
      rw [← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    _ = -(((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j₀)).card : ℝ) /
        ((univ.erase j₀).card : ℝ)) *
        ∑ j : Fin n, A i j * A r j := by
      rfl

lemma degreeOne_linear_square_sum {n : ℕ} (hn : 2 ≤ n) (i₀ j₀ : Fin n)
    (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0) :
    (∑ π : Equiv.Perm (Fin n), (∑ i, A i (π i)) ^ 2) =
      ((univ.filter (fun π : Equiv.Perm (Fin n) => π i₀ = j₀)).card : ℝ) *
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  classical
  let C : ℝ :=
    (univ.filter (fun π : Equiv.Perm (Fin n) => π i₀ = j₀)).card
  let B : ℝ := (univ.erase j₀).card
  have hBcard : (B : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    simp
  have hBpos : (0 : ℝ) < B := by
    rw [hBcard]
    exact_mod_cast (Nat.sub_pos_of_lt hn)
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hCpos : (0 : ℝ) < C := by
    dsimp [C]
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple
      (orderedTupleSingleton i₀) (orderedTupleSingleton j₀)
    have hmem : π ∈ univ.filter (fun ρ : Equiv.Perm (Fin n) => ρ i₀ = j₀) := by
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa [orderedTupleSingleton] using hπ (0 : Fin 1)⟩
    exact_mod_cast Finset.card_pos.2 ⟨π, hmem⟩
  have hpoint (π : Equiv.Perm (Fin n)) :
      (∑ i, A i (π i)) ^ 2 =
        ∑ i, A i (π i) ^ 2 +
          ∑ i, ∑ r ∈ (univ.erase i), A i (π i) * A r (π r) := by
    let x : Fin n → ℝ := fun i => A i (π i)
    have hsplit (i : Fin n) :
        (∑ r : Fin n, x r) = x i + ∑ r ∈ (univ.erase i), x r := by
      have h := Finset.sum_erase_add (univ : Finset (Fin n)) x (Finset.mem_univ i)
      calc
        (∑ r : Fin n, x r) = (∑ r ∈ (univ.erase i), x r) + x i := h.symm
        _ = x i + ∑ r ∈ (univ.erase i), x r := by ring
    calc
      (∑ i, A i (π i)) ^ 2 = (∑ i, x i) ^ 2 := by rfl
      _ = (∑ i, x i) * (∑ r, x r) := by ring
      _ = ∑ i, x i * (∑ r, x r) := by rw [Finset.sum_mul]
      _ = ∑ i, x i * (x i + ∑ r ∈ (univ.erase i), x r) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsplit i]
      _ = ∑ i, (x i) ^ 2 +
          ∑ i, ∑ r ∈ (univ.erase i), x i * x r := by
        calc
          (∑ i, x i * (x i + ∑ r ∈ (univ.erase i), x r)) =
              ∑ i, (x i * x i + x i * ∑ r ∈ (univ.erase i), x r) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [mul_add]
          _ = ∑ i, x i * x i +
              ∑ i, x i * ∑ r ∈ (univ.erase i), x r := by
            rw [Finset.sum_add_distrib]
          _ = ∑ i, (x i) ^ 2 +
              ∑ i, ∑ r ∈ (univ.erase i), x i * x r := by
            apply congrArg₂ (· + ·)
            · apply Finset.sum_congr rfl
              intro i hi
              ring
            · apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]
  have hpoint_sum :
      (∑ π : Equiv.Perm (Fin n), (∑ i, A i (π i)) ^ 2) =
        ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 +
          ∑ i : Fin n, ∑ r ∈ (univ.erase i),
            ∑ π : Equiv.Perm (Fin n), A i (π i) * A r (π r) := by
    calc
      (∑ π : Equiv.Perm (Fin n), (∑ i, A i (π i)) ^ 2) =
          ∑ π : Equiv.Perm (Fin n),
            (∑ i, A i (π i) ^ 2 +
              ∑ i, ∑ r ∈ (univ.erase i), A i (π i) * A r (π r)) := by
        apply Finset.sum_congr rfl
        intro π hπ
        exact hpoint π
      _ = ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 +
          ∑ i : Fin n, ∑ r ∈ (univ.erase i),
            ∑ π : Equiv.Perm (Fin n), A i (π i) * A r (π r) := by
        rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
  rw [hpoint_sum]
  have hrowsq (i : Fin n) :
      (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2) =
        C * ∑ j : Fin n, A i j ^ 2 := by
    rw [pointFiber_row_square_sum i j₀ A]
    congr 1
    dsimp [C]
    rw [sourceFiber_finset_card_eq i i₀ j₀]
  have hcross (i r : Fin n) (hir : i ≠ r) :
      (∑ π : Equiv.Perm (Fin n), A i (π i) * A r (π r)) =
        -(C / B) * ∑ j : Fin n, A i j * A r j := by
    have h := pointFiber_row_product_sum hn i r j₀ hir A hrow
    have hCeq :
        ((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j₀)).card : ℝ) = C := by
      dsimp [C]
      rw [sourceFiber_finset_card_eq i i₀ j₀]
    rw [hCeq] at h
    simpa [B] using h
  have hcross_sum :
      (∑ i : Fin n, ∑ r ∈ (univ.erase i),
          (-(C / B) * ∑ j : Fin n, A i j * A r j)) =
        (C / B) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    have hcoltail (i j : Fin n) :
        (∑ r ∈ (univ.erase i), A r j) = -A i j := by
      have h := Finset.sum_erase_eq_sub (s := (univ : Finset (Fin n)))
        (f := fun r => A r j) (a := i) (Finset.mem_univ i)
      rw [hcol j] at h
      simpa using h
    have hinner (i : Fin n) :
        (∑ r ∈ (univ.erase i), ∑ j : Fin n, A i j * A r j) =
          -∑ j : Fin n, A i j ^ 2 := by
      calc
        (∑ r ∈ (univ.erase i), ∑ j : Fin n, A i j * A r j) =
            ∑ j : Fin n, ∑ r ∈ (univ.erase i), A i j * A r j := by
          rw [Finset.sum_comm]
        _ = ∑ j : Fin n, A i j * ∑ r ∈ (univ.erase i), A r j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
        _ = ∑ j : Fin n, A i j * (-A i j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hcoltail i j]
        _ = -∑ j : Fin n, A i j ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    calc
      (∑ i : Fin n, ∑ r ∈ (univ.erase i),
          (-(C / B) * ∑ j : Fin n, A i j * A r j)) =
          ∑ i : Fin n, (-(C / B)) *
            (∑ r ∈ (univ.erase i), ∑ j : Fin n, A i j * A r j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = ∑ i : Fin n, (C / B) * ∑ j : Fin n, A i j ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hinner i]
        ring
      _ = (C / B) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
        rw [Finset.mul_sum]
  have hrowsq_sum :
      (∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2) =
        C * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    calc
      (∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2) =
          ∑ i : Fin n, C * ∑ j : Fin n, A i j ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hrowsq i
      _ = C * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
        rw [Finset.mul_sum]
  calc
    ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 +
        ∑ i : Fin n, ∑ r ∈ (univ.erase i),
          ∑ π : Equiv.Perm (Fin n), A i (π i) * A r (π r) =
      C * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 +
        ∑ i : Fin n, ∑ r ∈ (univ.erase i),
          (-(C / B) * ∑ j : Fin n, A i j * A r j) := by
      rw [hrowsq_sum]
      apply congrArg (fun X => C * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 + X)
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro r hr
      exact hcross i r (Finset.mem_erase.mp hr).1.symm
    _ = C * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 +
        (C / B) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
      rw [hcross_sum]
    _ = (C / B) * (B + 1) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
      field_simp [hBne]
    _ = C * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
      rw [hBcard]
      have hBne' : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
        rw [← hBcard]
        exact hBne
      field_simp [hBne']
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [← hcast]
      ring

/-- The conditional mean of `c + ∑_r A r (π r)` on `π i = j`, for a doubly normalized `A` and
`n ≥ 2`, is `c + (n/(n-1)) · A i j`. -/
lemma degreeOne_conditional_mean {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (A : Fin n → Fin n → ℝ) (i j : Fin n)
    (hrow : ∀ r, ∑ t, A r t = 0) (hcol : ∀ t, ∑ r, A r t = 0) :
    (∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)),
        (c + ∑ r, A r (π r))) /
        ((univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card : ℝ) =
      c + ((((univ.erase j).card : ℝ) + 1) / ((univ.erase j).card : ℝ)) * A i j := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)
  let B : ℝ := (univ.erase j).card
  let C : ℝ := U.card
  have hBnat : 0 < (univ.erase j : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
    omega
  have hBpos : (0 : ℝ) < B := by
    dsimp [B]
    exact_mod_cast hBnat
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hUnonempty : U.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple
      (orderedTupleSingleton i) (orderedTupleSingleton j)
    refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [orderedTupleSingleton] using hπ (0 : Fin 1)
  have hCpos : (0 : ℝ) < C := by
    dsimp [C]
    exact_mod_cast Finset.card_pos.2 hUnonempty
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hrowtail (r : Fin n) :
      (∑ t ∈ (univ.erase j), A r t) = -A r j := by
    have h := Finset.sum_erase_eq_sub (s := (univ : Finset (Fin n)))
      (f := fun t => A r t) (a := j) (Finset.mem_univ j)
    rw [hrow r] at h
    simpa using h
  have hcoltail :
      (∑ r ∈ (univ.erase i), A r j) = -A i j := by
    have h := Finset.sum_erase_eq_sub (s := (univ : Finset (Fin n)))
      (f := fun r => A r j) (a := i) (Finset.mem_univ i)
    rw [hcol j] at h
    simpa using h
  have hfiber_i :
      (∑ π ∈ U, A i (π i)) = C * A i j := by
    calc
      (∑ π ∈ U, A i (π i)) = ∑ π ∈ U, A i j := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [(Finset.mem_filter.mp hπ).2]
      _ = C * A i j := by
        simp [C, nsmul_eq_mul]
  have hfactor (r : Fin n) (hr : r ∈ (univ.erase i)) :
      twoRowFactor i r = C / B := by
    have hri : i ≠ r := by
      exact (Finset.mem_erase.mp hr).1.symm
    have h := pointFiber_card_factor i r j hri
    have h' : C = twoRowFactor i r * B := by
      simpa [U, B, C] using h
    apply (eq_div_iff hBne).2
    exact h'.symm
  have hfiber_rest (r : Fin n) (hr : r ∈ (univ.erase i)) :
      (∑ π ∈ U, A r (π r)) = (C / B) * (-A r j) := by
    have hri : i ≠ r := by
      exact (Finset.mem_erase.mp hr).1.symm
    rw [pointFiber_linear_row_sum i r j hri A, hrowtail r, hfactor r hr]
  have hlinear :
      (∑ π ∈ U, ∑ r, A r (π r)) =
        C * ((((B + 1) / B) * A i j)) := by
    rw [Finset.sum_comm]
    have hsplit' :
        (∑ r : Fin n, ∑ π ∈ U, A r (π r)) =
          (∑ π ∈ U, A i (π i)) +
            ∑ r ∈ (univ.erase i), ∑ π ∈ U, A r (π r) := by
      have hsplit := Finset.sum_erase_add (univ : Finset (Fin n))
        (fun r : Fin n => ∑ π ∈ U, A r (π r)) (Finset.mem_univ i)
      calc
        (∑ r : Fin n, ∑ π ∈ U, A r (π r)) =
            (∑ r ∈ (univ.erase i), ∑ π ∈ U, A r (π r)) +
              (∑ π ∈ U, A i (π i)) := hsplit.symm
        _ = (∑ π ∈ U, A i (π i)) +
              ∑ r ∈ (univ.erase i), ∑ π ∈ U, A r (π r) := by ring
    rw [hsplit', hfiber_i]
    have hrest :
        (∑ r ∈ (univ.erase i), ∑ π ∈ U, A r (π r)) =
          ∑ r ∈ (univ.erase i), (C / B) * (-A r j) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact hfiber_rest r hr
    have hcoltail_neg :
        (∑ r ∈ (univ.erase i), -A r j) = A i j := by
      rw [Finset.sum_neg_distrib, hcoltail]
      ring
    rw [hrest, ← Finset.mul_sum]
    rw [hcoltail_neg]
    field_simp [hBne]
  have hsumF :
      (∑ π ∈ U, (c + ∑ r, A r (π r))) =
        C * c + ∑ π ∈ U, ∑ r, A r (π r) := by
    calc
      (∑ π ∈ U, (c + ∑ r, A r (π r))) =
          ∑ π ∈ U, c + ∑ π ∈ U, ∑ r, A r (π r) := by
        rw [Finset.sum_add_distrib]
      _ = C * c + ∑ π ∈ U, ∑ r, A r (π r) := by
        simp [C, nsmul_eq_mul]
  rw [hsumF, hlinear]
  show (C * c + C * ((B + 1) / B * A i j)) / C = c + (B + 1) / B * A i j
  field_simp [hCne, hBne]

/-- Injective `1`-tuples in `Fin n` are the elements of `Fin n`. -/
def injectiveOneEquiv {n : ℕ} : InjectiveTuple 1 n ≃ Fin n where
  toFun := fun J => J.1 0
  invFun := fun i => ⟨![i], by
    intro x y hxy
    fin_cases x; fin_cases y; rfl⟩
  left_inv := by
    intro J
    apply Subtype.ext
    funext x
    fin_cases x
    rfl
  right_inv := by
    intro i
    rfl

lemma sum_injective_one {n : ℕ} (f : Fin n → ℝ) :
    (∑ J : InjectiveTuple 1 n, f (J.1 0)) = ∑ i : Fin n, f i := by
  rw [Fintype.sum_equiv injectiveOneEquiv]
  intro J
  rfl

lemma sum_perm_row_zero {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n)
    (hrow : ∀ r, ∑ t, A r t = 0) :
    ∑ π : Equiv.Perm (Fin n), A i (π i) = 0 := by
  classical
  let I : Fin 1 → Fin n := ![i]
  have hI : Function.Injective I := by
    intro x y hxy
    fin_cases x
    fin_cases y
    rfl
  let g : Fin 1 → Fin n → ℝ := fun _ y => A i y
  have h := Slice.SymmetricGroup.sum_perm_prod_of_injective_row I hI g
  have hprod :
      (∑ π : Equiv.Perm (Fin n), ∏ q : Fin 1, g q (π (I q))) =
        ∑ π : Equiv.Perm (Fin n), A i (π i) := by
    apply Finset.sum_congr rfl
    intro π hπ
    simp [g, I]
  have hJ :
      (∑ J : InjectiveTuple 1 n, ∏ q : Fin 1, g q (J.1 q)) =
        ∑ t : Fin n, A i t := by
    calc
      (∑ J : InjectiveTuple 1 n, ∏ q : Fin 1, g q (J.1 q)) =
          ∑ J : InjectiveTuple 1 n, g 0 (J.1 0) := by
        apply Finset.sum_congr rfl
        intro J hJ
        simp
      _ = ∑ t : Fin n, g 0 t := sum_injective_one (g 0)
      _ = ∑ t : Fin n, A i t := by simp [g]
  calc
    (∑ π : Equiv.Perm (Fin n), A i (π i)) =
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
          ∑ J : InjectiveTuple 1 n, ∏ q : Fin 1, g q (J.1 q) := by
      rw [← hprod, h]
    _ = (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
          ∑ t : Fin n, A i t := by rw [hJ]
    _ = 0 := by rw [hrow i]; ring

lemma degreeOne_mean_eq_constant {n : ℕ} (c : ℝ) (F : Equiv.Perm (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ)
    (hdecomp : ∀ π : Equiv.Perm (Fin n), F π = c + ∑ i, A i (π i))
    (hrow : ∀ i, ∑ j, A i j = 0) :
    (∑ π : Equiv.Perm (Fin n), F π) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = c := by
  classical
  have hlinear :
      ∑ π : Equiv.Perm (Fin n), ∑ i, A i (π i) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    exact sum_perm_row_zero A i hrow
  have hsum :
      ∑ π : Equiv.Perm (Fin n), F π =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c := by
    calc
      (∑ π : Equiv.Perm (Fin n), F π) =
          ∑ π : Equiv.Perm (Fin n), (c + ∑ i, A i (π i)) := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [hdecomp]
      _ = (∑ _π : Equiv.Perm (Fin n), c) +
          ∑ π : Equiv.Perm (Fin n), ∑ i, A i (π i) := by
        rw [Finset.sum_add_distrib]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c := by
        simp [hlinear, nsmul_eq_mul]
  have hcardpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  apply (div_eq_iff (ne_of_gt hcardpos)).2
  simpa [mul_comm] using hsum

/-- The analytic influence of a degree-one family at the empty pair is
`a₀² + (1/n) ∑_{i,j} a₁((i),(j))²`. -/
lemma degreeOne_analytic_empty_formula {n : ℕ}
    (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ) :
    permAnalyticInfluence 1 a (emptyTuple) (emptyTuple) =
      (a 0 (emptyTuple) (emptyTuple)) ^ 2 +
        (1 / (n : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n,
            (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 := by
  classical
  let E : OrderedTuple 0 n := emptyTuple
  let : Unique (orderedTuplePairRemainder (m := 0) E E) :=
    emptyPairRemainderUnique E E
  unfold permAnalyticInfluence
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h00 : (0 : ℕ) ≤ 0 := le_rfl
  have h01 : (0 : ℕ) ≤ 1 := by omega
  simp only [dite_eq_left h00, dite_eq_left h01, zero_add]
  unfold permAnalyticInfluenceLayer
  rw [Fintype.sum_unique]
  have hdefault0 :
      (default : orderedTuplePairRemainder (m := 0) E E) = emptyPairRemainder E E :=
    Unique.default_eq _
  rw [hdefault0]
  rw [orderedTuplePairRemainderAppend_empty E E (Nat.add_sub_of_le h00)]
  have hsum1 :
      (∑ IJ : orderedTuplePairRemainder (m := 1) E E,
        (a 1 (orderedTuplePairRemainderAppend (Nat.add_sub_of_le h01) E E IJ).1
          (orderedTuplePairRemainderAppend (Nat.add_sub_of_le h01) E E IJ).2) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 := by
    let e := emptyPairRemainderEquiv (m := 1) (n := n)
    calc
      (∑ IJ : orderedTuplePairRemainder (m := 1) E E,
          (a 1 (orderedTuplePairRemainderAppend (Nat.add_sub_of_le h01) E E IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le h01) E E IJ).2) ^ 2) =
          ∑ P : OrderedTuple 1 n × OrderedTuple 1 n, (a 1 P.1 P.2) ^ 2 := by
        exact Fintype.sum_equiv e
          (fun IJ =>
            (a 1 (orderedTuplePairRemainderAppend (Nat.add_sub_of_le h01) E E IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le h01) E E IJ).2) ^ 2)
          (fun P => (a 1 P.1 P.2) ^ 2)
          (by
            intro IJ
            have happ := orderedTuplePairRemainderAppend_empty_prefix IJ
            rw [happ]
            rfl)
      _ = ∑ S : OrderedTuple 1 n, ∑ T : OrderedTuple 1 n, (a 1 S T) ^ 2 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 :=
        sum_degreeOne_coefficient_squares (a 1)
  rw [hsum1]
  simp [E, orderedTupleSingleton]

/-- For `F π = c + ∑_i A i (π i)` with `A` doubly normalized and `n ≥ 2`,
`E_π[F(π)²] = c² + (1/(n-1)) ∑_{i,j} A i j²`. -/
lemma degreeOne_global_sq_formula {n : ℕ} (hn : 2 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hdecomp : ∀ π : Equiv.Perm (Fin n),
      F π = c + ∑ i : Fin n, A i (π i))
    (hrow : ∀ i, ∑ j, A i j = 0)
    (hcol : ∀ j, ∑ i, A i j = 0) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      c ^ 2 + (1 / ((n - 1 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let C : ℝ :=
    (univ.filter (fun π : Equiv.Perm (Fin n) => π i₀ = j₀)).card
  let B : ℝ := (univ.erase j₀).card
  have hBcard : B = ((n - 1 : ℕ) : ℝ) := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    simp
  have hBpos : (0 : ℝ) < B := by
    rw [hBcard]
    exact_mod_cast (Nat.sub_pos_of_lt hn)
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hCpos : (0 : ℝ) < C := by
    dsimp [C]
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple
      (orderedTupleSingleton i₀) (orderedTupleSingleton j₀)
    have hmem : π ∈ univ.filter (fun ρ : Equiv.Perm (Fin n) => ρ i₀ = j₀) := by
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa [orderedTupleSingleton] using hπ (0 : Fin 1)⟩
    exact_mod_cast Finset.card_pos.2 ⟨π, hmem⟩
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hlinear :
      ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, A i (π i) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    exact sum_perm_row_zero A i hrow
  have hcard_partition :
      ∑ j : Fin n,
          (univ.filter (fun π : Equiv.Perm (Fin n) => π i₀ = j)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
    have h := Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n)))
      (fun π => π i₀) (fun _ : Equiv.Perm (Fin n) => (1 : ℕ))
    simpa using h
  have hcard :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n : ℝ) * C := by
    calc
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
          ∑ j : Fin n,
            ((univ.filter (fun π : Equiv.Perm (Fin n) => π i₀ = j)).card : ℝ) := by
        exact_mod_cast hcard_partition.symm
      _ = ∑ _j : Fin n, C := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [pointFiber_finset_card_eq i₀ j j₀]
      _ = (n : ℝ) * C := by simp [nsmul_eq_mul]
  have hlinear_sq :
      (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2) =
        C * ((n : ℝ) / B) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    simpa [C, B] using degreeOne_linear_square_sum hn i₀ j₀ A hrow hcol
  have hlinear_sq_avg :
      (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        (1 / B) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    rw [hlinear_sq, hcard]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp [hBne, hCne, hnne]
  have hsumF2 :
      ∑ π : Equiv.Perm (Fin n), F π ^ 2 =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 2 +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2 := by
    calc
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) =
          ∑ π : Equiv.Perm (Fin n),
            (c + ∑ i : Fin n, A i (π i)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [hdecomp]
      _ = ∑ π : Equiv.Perm (Fin n),
          (c ^ 2 + 2 * c * (∑ i : Fin n, A i (π i)) +
            (∑ i : Fin n, A i (π i)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro π hπ
        ring
      _ = (∑ _π : Equiv.Perm (Fin n), c ^ 2) +
          ∑ π : Equiv.Perm (Fin n), 2 * c * (∑ i : Fin n, A i (π i)) +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 2 +
          (2 * c) * ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, A i (π i) +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2 := by
        rw [← Finset.mul_sum]
        simp [nsmul_eq_mul]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 2 +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2 := by
        rw [hlinear]
        ring
  have hcardpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  calc
    (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 2 +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by rw [hsumF2]
    _ = c ^ 2 +
        (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      field_simp [ne_of_gt hcardpos]
    _ = c ^ 2 + (1 / B) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
      rw [hlinear_sq_avg]
    _ = c ^ 2 + (1 / ((n - 1 : ℕ) : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by rw [hBcard]

lemma degreeOne_global_sq_le_of_pseudoRandom {n : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (hpr : IsPseudoRandomPerm 1 ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let U (j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun π : Equiv.Perm (Fin n) => π i₀ = j)
  have hUnonempty (j : Fin n) : (U j).Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple
      (orderedTupleSingleton i₀) (orderedTupleSingleton j)
    refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [orderedTupleSingleton] using hπ (0 : Fin 1)
  have hcond (j : Fin n) :
      (∑ π ∈ U j, F π ^ 2) / ((U j).card : ℝ) ≤ ε := by
    have h := hpr (orderedTupleSingleton i₀) (orderedTupleSingleton j)
    simpa [permCondSq, U, orderedTupleSingleton] using h
  have hsum_bound (j : Fin n) :
      (∑ π ∈ U j, F π ^ 2) ≤ ε * (U j).card := by
    have hcardpos : (0 : ℝ) < (U j).card := by
      exact_mod_cast Finset.card_pos.2 (hUnonempty j)
    exact (div_le_iff₀ hcardpos).mp (hcond j)
  have hsum_fib :
      (∑ j : Fin n, ∑ π ∈ U j, F π ^ 2) ≤
        ∑ j : Fin n, ε * (U j).card :=
    Finset.sum_le_sum (fun j _ => hsum_bound j)
  have hcard_partition :
      ∑ j : Fin n, (U j).card = Fintype.card (Equiv.Perm (Fin n)) := by
    have h := Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n)))
      (fun π => π i₀) (fun _ : Equiv.Perm (Fin n) => (1 : ℕ))
    simpa [U] using h
  have hsum_bound' :
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) ≤
        ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [pointFiber_partition_sum i₀ (fun π => F π ^ 2)]
    calc
      (∑ j : Fin n, ∑ π ∈ U j, F π ^ 2) ≤
          ∑ j : Fin n, ε * (U j).card := hsum_fib
      _ = ε * ∑ j : Fin n, (U j).card := by
        rw [Nat.cast_sum, ← Finset.mul_sum]
      _ = ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        congr 1
        exact_mod_cast hcard_partition
  have hcardpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  exact (div_le_iff₀ hcardpos).2 hsum_bound'

/-- If `F π = c + ∑_i A i (π i)` with `A` doubly normalized, `n ≥ 2`, and `F` is `ε`-pseudo-random
at degree one, then every entry satisfies `A i j² ≤ 4ε`. -/
lemma degreeOne_entry_sq_le_of_pseudoRandom {n : ℕ} {ε c : ℝ}
    (hn : 2 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ)
    (hdecomp : ∀ π : Equiv.Perm (Fin n),
      F π = c + ∑ i : Fin n, A i (π i))
    (hrow : ∀ i, ∑ j, A i j = 0)
    (hcol : ∀ j, ∑ i, A i j = 0)
    (hpr : IsPseudoRandomPerm 1 ε F) :
    ∀ i j, A i j ^ 2 ≤ 4 * ε := by
  classical
  intro i j
  let U : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)
  let B : ℝ := (univ.erase j).card
  let C : ℝ := U.card
  have hBnat : 0 < (univ.erase j : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
    omega
  have hBpos : (0 : ℝ) < B := by
    dsimp [B]
    exact_mod_cast hBnat
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hUnonempty : U.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple
      (orderedTupleSingleton i) (orderedTupleSingleton j)
    refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [orderedTupleSingleton] using hπ (0 : Fin 1)
  have hCpos : (0 : ℝ) < C := by
    dsimp [C]
    exact_mod_cast Finset.card_pos.2 hUnonempty
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hcond :
      (∑ π ∈ U, F π ^ 2) / C ≤ ε := by
    have h := hpr (orderedTupleSingleton i) (orderedTupleSingleton j)
    simpa [permCondSq, U, C, orderedTupleSingleton] using h
  have hsum_sq :
      (∑ π ∈ U, F π ^ 2) ≤ ε * C :=
    (div_le_iff₀ hCpos).mp hcond
  have hcs :
      (∑ π ∈ U, F π) ^ 2 ≤ C * ∑ π ∈ U, F π ^ 2 := by
    simpa [C] using (sq_sum_le_card_mul_sum_sq (s := U) (f := F))
  have hmean_sq :
      ((∑ π ∈ U, F π) / C) ^ 2 ≤ ε := by
    have hmul :
        (∑ π ∈ U, F π) ^ 2 ≤ ε * C ^ 2 := by
      calc
        (∑ π ∈ U, F π) ^ 2 ≤ C * ∑ π ∈ U, F π ^ 2 := hcs
        _ ≤ C * (ε * C) :=
          mul_le_mul_of_nonneg_left hsum_sq (le_of_lt hCpos)
        _ = ε * C ^ 2 := by ring
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hCpos)).2 hmul
  have hglobal := degreeOne_global_sq_le_of_pseudoRandom hn F hpr
  have hGcardpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  have hGsum :
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) ≤
        ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    (div_le_iff₀ hGcardpos).mp hglobal
  have hGcs :
      (∑ π : Equiv.Perm (Fin n), F π) ^ 2 ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ π : Equiv.Perm (Fin n), F π ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hGmean_sq :
      ((∑ π : Equiv.Perm (Fin n), F π) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ^ 2 ≤ ε := by
    have hmul :
        (∑ π : Equiv.Perm (Fin n), F π) ^ 2 ≤
          ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 := by
      calc
        (∑ π : Equiv.Perm (Fin n), F π) ^ 2 ≤
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ∑ π : Equiv.Perm (Fin n), F π ^ 2 := hGcs
        _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hGsum (le_of_lt hGcardpos)
        _ = ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 := by ring
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hGcardpos)).2 hmul
  have hc_sq : c ^ 2 ≤ ε := by
    have hmean := degreeOne_mean_eq_constant c F A hdecomp hrow
    rw [hmean] at hGmean_sq
    exact hGmean_sq
  let μ : ℝ := (∑ π ∈ U, F π) / C
  let lam : ℝ := (B + 1) / B
  have hmean_formula : μ = c + lam * A i j := by
    have h := degreeOne_conditional_mean hn c A i j hrow hcol
    have hsumF :
        (∑ π ∈ U, F π) =
          ∑ π ∈ U, (c + ∑ r, A r (π r)) := by
      apply Finset.sum_congr rfl
      intro π hπ
      rw [hdecomp]
    dsimp [μ]
    rw [hsumF]
    simpa [lam, U, B, C] using h
  have hlamone : (1 : ℝ) ≤ lam := by
    dsimp [lam]
    rw [le_div_iff₀ hBpos]
    linarith
  have hlamsq : (1 : ℝ) ≤ lam ^ 2 := by
    nlinarith [sq_nonneg (lam - 1)]
  have hlamA_sq : (lam * A i j) ^ 2 ≤ 4 * ε := by
    have hdiff : lam * A i j = μ - c := by
      linarith [hmean_formula]
    calc
      (lam * A i j) ^ 2 = (μ - c) ^ 2 := by rw [hdiff]
      _ ≤ 2 * μ ^ 2 + 2 * c ^ 2 := by
        nlinarith [sq_nonneg (μ + c)]
      _ ≤ 4 * ε := by nlinarith [hmean_sq, hc_sq]
  calc
    A i j ^ 2 ≤ (lam * A i j) ^ 2 := by
      calc
        A i j ^ 2 = 1 * A i j ^ 2 := by ring
        _ ≤ lam ^ 2 * A i j ^ 2 :=
          mul_le_mul_of_nonneg_right hlamsq (sq_nonneg (A i j))
        _ = (lam * A i j) ^ 2 := by ring
    _ ≤ 4 * ε := hlamA_sq

lemma degreeOne_analytic_empty_le_global_sq {n : ℕ} {F : Equiv.Perm (Fin n) → ℝ}
    {a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ}
    (hn : 2 ≤ n) (hrep : IsLayeredNormalizedRepresentation 1 F a) :
    permAnalyticInfluence 1 a (emptyTuple) (emptyTuple) ≤
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  classical
  let E : OrderedTuple 0 n := emptyTuple
  let : Unique (OrderedTuple 0 n) := emptyTupleUnique
  have hconst : coefficientRepresentation (a 0) = fun _ => a 0 E E := by
    funext π
    unfold coefficientRepresentation
    have hdefault : (default : OrderedTuple 0 n) = E := Unique.default_eq _
    simp [E, permMonomial, hdefault]
  have hdecomp : ∀ π : Equiv.Perm (Fin n),
      F π = a 0 E E + ∑ i : Fin n, degreeOneMatrix (a 1) i (π i) := by
    intro π
    have hsum := congrFun hrep.2 π
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.zero_apply] at hsum
    rw [hconst, Slice.SymmetricGroup.coefficientRepresentation_degreeOne] at hsum
    simpa [degreeOneMatrix, E] using hsum
  have ha1 : IsNormalizedRepresentation (a 1) := hrep.1 1
  have hrow : ∀ i, ∑ j, degreeOneMatrix (a 1) i j = 0 := by
    intro i
    exact target_sum_zero_degreeOne (a 1) ha1 i
  have hcol : ∀ j, ∑ i, degreeOneMatrix (a 1) i j = 0 := by
    intro j
    exact source_sum_zero_degreeOne (a 1) ha1 j
  have hglobal := degreeOne_global_sq_formula hn F (a 0 E E)
    (degreeOneMatrix (a 1)) hdecomp hrow hcol
  have hcoef_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 := by
    positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hn)
  have hcoef : (1 / (n : ℝ)) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ hnpos hnm1pos).2
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  rw [degreeOne_analytic_empty_formula a]
  calc
    (a 0 (emptyTuple) (emptyTuple)) ^ 2 +
        (1 / (n : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n,
            (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 ≤
      (a 0 (emptyTuple) (emptyTuple)) ^ 2 +
        (1 / ((n - 1 : ℕ) : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n,
            (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 := by
      gcongr
    _ = (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      simpa [E, degreeOneMatrix] using hglobal.symm

lemma degreeOne_analytic_singleton_eq_entry_sq {n : ℕ}
    {a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ}
    (i j : Fin n) :
    permAnalyticInfluence 1 a (orderedTupleSingleton i) (orderedTupleSingleton j) =
      (a 1 (orderedTupleSingleton i) (orderedTupleSingleton j)) ^ 2 := by
  classical
  let R : OrderedTuple 1 n := orderedTupleSingleton i
  let V : OrderedTuple 1 n := orderedTupleSingleton j
  let : Unique (orderedTuplePairRemainder (m := 0) R V) :=
    emptyPairRemainderUnique R V
  unfold permAnalyticInfluence
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : ¬ (1 : ℕ) ≤ 0 := by omega
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  simp only [dite_eq_right h0, dite_eq_left h1, zero_add]
  unfold permAnalyticInfluenceLayer
  rw [Fintype.sum_unique]
  have hdefault :
      (default : orderedTuplePairRemainder (m := 0) R V) = emptyPairRemainder R V :=
    Unique.default_eq _
  rw [hdefault]
  rw [orderedTuplePairRemainderAppend_empty R V
    (Nat.add_sub_of_le (show 1 ≤ 1 by omega))]
  simp [R, V, orderedTupleSingleton]

/-- Degree-one case of the comparison of pseudo-randomness and analytic globalness: if `n ≥ 2`
and `F : S_n → ℝ`, with layered normalized representation `a` of degree `1`, is `ε`-pseudo-random
(every conditional second moment `E[F² | π(i) = j]` is at most `ε`), then `a` is
`4ε`-analytically global. The constant `4` is sharp
(`exists_degreeOne_counterexample_of_lt_four`). -/
theorem analyticallyGlobal_degree_one_of_pseudoRandom {n : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (hpr : IsPseudoRandomPerm 1 ε F)
    (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ)
    (hrep : IsLayeredNormalizedRepresentation 1 F a) :
    IsAnalyticallyGlobal 1 (4 * ε) a := by
  classical
  obtain ⟨c, hdecomp⟩ := degreeOne_decomposition hrep
  have ha1 : IsNormalizedRepresentation (a 1) := hrep.1 1
  have hrow : ∀ i, ∑ j, degreeOneMatrix (a 1) i j = 0 := by
    intro i
    exact target_sum_zero_degreeOne (a 1) ha1 i
  have hcol : ∀ j, ∑ i, degreeOneMatrix (a 1) i j = 0 := by
    intro j
    exact source_sum_zero_degreeOne (a 1) ha1 j
  have hglobal := degreeOne_global_sq_le_of_pseudoRandom hn F hpr
  have hglobal_nonneg :
      0 ≤ (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    positivity
  have hεnonneg : 0 ≤ ε := le_trans hglobal_nonneg hglobal
  intro s R V
  by_cases hs0 : s = 0
  · subst s
    have hR : R = (emptyTuple : OrderedTuple 0 n) := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    have hV : V = (emptyTuple : OrderedTuple 0 n) := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    rw [hR, hV]
    calc
      permAnalyticInfluence 1 a (emptyTuple) (emptyTuple) ≤
          (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
        degreeOne_analytic_empty_le_global_sq hn hrep
      _ ≤ ε := hglobal
      _ ≤ 4 * ε := by linarith
  · by_cases hs1 : s = 1
    · subst s
      have hR : R = orderedTupleSingleton (R.1 0) := by
        apply Subtype.ext
        funext i
        fin_cases i
        rfl
      have hV : V = orderedTupleSingleton (V.1 0) := by
        apply Subtype.ext
        funext i
        fin_cases i
        rfl
      rw [hR, hV, degreeOne_analytic_singleton_eq_entry_sq]
      simpa [degreeOneMatrix] using
        (degreeOne_entry_sq_le_of_pseudoRandom hn F (degreeOneMatrix (a 1)) hdecomp
          hrow hcol hpr (R.1 0) (V.1 0))
    · have hs2 : 2 ≤ s := by omega
      have hs0' : ¬ s ≤ 0 := by omega
      have hs1' : ¬ s ≤ 1 := by omega
      simp [permAnalyticInfluence, Finset.sum_range_succ, hs0', hs1', hεnonneg]

end DegreeOneBridge

end

end Slice.SymmetricGroup
