import UniqueGames.EldanMoshkovitz.LowerLeakage.GenericSphere
import UniqueGames.EldanMoshkovitz.EvenSource.EightContraction

/-!
# The generic same-parity normal projection form

Lower-leakage bound of Eldan–Moshkovitz for a source level `q + 2 * t + 2` and a target level
`q` of the same parity. Restricting the degree-`(q + 2 * t + 2)` Hermite part of `f` to a
codimension-one frame `A` (with unit normal `θ`, `A θ = 0`) and projecting onto level `q`, the
squared norm is computed exactly as a finite form `genericTargetProjectionForm` in the
coefficients of `f` and the matrix `Aᵀ A = I - θ θᵀ`.

## Main results

* `genericTargetContractionEntry`: the Gaussian contraction `∫ H_I(A y) H_J(y) dγ(y)`, computed
  by repeated Gaussian integration by parts.
* `norm_sq_levelProjL2_generic_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm`:
  the squared level-`q` norm equals `genericTargetProjectionForm`.
* `lintegral_levelProjL2_generic_even_frame_le`: averaged over a uniform codimension-one frame
  law, it is at most `genericTargetLowerConst q t / (n (n + 2)) · ‖f‖²`, using the sphere
  fourth-moment estimate of `UniqueGames.EldanMoshkovitz.LowerLeakage.GenericSphere`.
* `lintegral_lower_level_generic_frame_le`: the sum of these bounds over all lower target levels
  of the same parity as the source level `k`.

The frame bounds assume that `f` is zero-homogeneous and in `L²`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The Gaussian contraction of a source tuple `I` of length `r + q` against a target tuple `J`
of length `q`, defined recursively: for `q = 0` it is `∫ H_I(A y) dγ(y)`, and otherwise it sums,
over the source slot `p`, the entry `A (J 0) (I p)` times the contraction of `I` with slot `p`
removed against the tail of `J`. By
`integral_hermiteTensorEntry_restrict_mul_generic_contraction` it equals
`∫ H_I(A y) H_J(y) dγ(y)`. -/

def genericTargetContractionEntry {m n q r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (r + q) → Fin n) (J : Fin q → Fin m) : ℝ :=
  match q with
  | 0 => ∫ y : Fin m → ℝ,
      hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m)
  | q + 1 => ∑ p : Fin (r + q + 1), A (J 0) (I p) *
      genericTargetContractionEntry A (Fin.removeNth p I) (Fin.tail J)
termination_by q

set_option maxHeartbeats 16000000 in
/-- `∫ H_I(A y) H_J(y) dγ(y) = genericTargetContractionEntry A I J`: repeated Gaussian
integration by parts removes one source slot per target coordinate. -/
lemma integral_hermiteTensorEntry_restrict_mul_generic_contraction
    {m n q r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (r + q) → Fin n) (J : Fin q → Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y J ∂(_root_.gaussianPi m) =
      genericTargetContractionEntry A I J := by
  classical
  have hpoly_mem : ∀ (s : ℕ) (L : Fin s → Fin n),
      MemLp (fun y : Fin m → ℝ =>
        hermiteTensorEntry (embed A y) L) 2 (_root_.gaussianPi m) := by
    intro s L
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx L)))
    have hfun :
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) L) =
          mvEval (restrictPoly A (hermiteMv (multIdx L))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx L))
          (embed A y)).symm
    rw [hfun]
    exact hmem
  induction q with
  | zero =>
      simp [genericTargetContractionEntry]
  | succ q ih =>
      cases q with
      | zero =>
          have hcoord :=
            integral_hermiteTensorEntry_restrict_mul_coord_gaussianIBP
              (A := A) (I := I) (a := J 0)
          have hgrad :
              (fun y : Fin m → ℝ =>
                gradient' (fun z : Fin m → ℝ =>
                  hermiteTensorEntry (embed A z) I) y (J 0)) =
              (fun y : Fin m → ℝ =>
                ∑ p : Fin (r + 1), A (J 0) (I p) *
                  hermiteTensorEntry (embed A y) (Fin.removeNth p I)) := by
            funext y
            exact gradient_hermiteTensorEntry_restrict A I (J 0) y
          calc
            (∫ y : Fin m → ℝ,
                hermiteTensorEntry (embed A y) I *
                  hermiteTensorEntry y J ∂(_root_.gaussianPi m)) =
                ∫ y : Fin m → ℝ,
                  hermiteTensorEntry (embed A y) I * y (J 0)
                  ∂(_root_.gaussianPi m) := by
              simp only [hermiteTensorEntry_one]
            _ = ∫ y : Fin m → ℝ,
                gradient' (fun z : Fin m → ℝ =>
                  hermiteTensorEntry (embed A z) I) y (J 0)
                  ∂(_root_.gaussianPi m) := hcoord
            _ = ∫ y : Fin m → ℝ,
                ∑ p : Fin (r + 1), A (J 0) (I p) *
                  hermiteTensorEntry (embed A y) (Fin.removeNth p I)
                  ∂(_root_.gaussianPi m) := by
              rw [hgrad]
            _ = ∑ p : Fin (r + 1), A (J 0) (I p) *
                (∫ y : Fin m → ℝ,
                  hermiteTensorEntry (embed A y) (Fin.removeNth p I)
                  ∂(_root_.gaussianPi m)) := by
              rw [integral_finsetSum]
              · apply Finset.sum_congr rfl
                intro p hp
                rw [integral_const_mul]
              · intro p hp
                simpa [mul_assoc] using
                  (MemLp.integrable (q := (2 : ENNReal)) (by norm_num)
                    (hpoly_mem r (Fin.removeNth p I))).const_mul
                    (A (J 0) (I p))
            _ = genericTargetContractionEntry A I J := by
              simp [genericTargetContractionEntry]
      | succ q =>
          have hcons :=
            integral_hermiteTensorEntry_restrict_mul_cons_gaussianIBP
              (A := A) (I := I) (J := Fin.tail J) (a := J 0)
          rw [Fin.cons_self_tail J] at hcons
          have hgrad :
              (fun y : Fin m → ℝ =>
                gradient' (fun z : Fin m → ℝ =>
                  hermiteTensorEntry (embed A z) I) y (J 0) *
                    hermiteTensorEntry y (Fin.tail J)) =
              (fun y : Fin m → ℝ =>
                ∑ p : Fin (r + (q + 1) + 1), A (J 0) (I p) *
                  (hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
                    hermiteTensorEntry y (Fin.tail J))) := by
            funext y
            rw [gradient_hermiteTensorEntry_restrict, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            ring
          calc
            (∫ y : Fin m → ℝ,
                hermiteTensorEntry (embed A y) I *
                  hermiteTensorEntry y J ∂(_root_.gaussianPi m)) =
                ∫ y : Fin m → ℝ,
                  gradient' (fun z : Fin m → ℝ =>
                    hermiteTensorEntry (embed A z) I) y (J 0) *
                    hermiteTensorEntry y (Fin.tail J)
                    ∂(_root_.gaussianPi m) := hcons
            _ = ∫ y : Fin m → ℝ,
                ∑ p : Fin (r + (q + 1) + 1), A (J 0) (I p) *
                  (hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
                    hermiteTensorEntry y (Fin.tail J))
                    ∂(_root_.gaussianPi m) := by
              rw [hgrad]
            _ = ∑ p : Fin (r + (q + 1) + 1), A (J 0) (I p) *
                (∫ y : Fin m → ℝ,
                  hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
                    hermiteTensorEntry y (Fin.tail J)
                    ∂(_root_.gaussianPi m)) := by
              rw [integral_finsetSum]
              · apply Finset.sum_congr rfl
                intro p hp
                rw [integral_const_mul]
              · intro p hp
                have hprod :
                    Integrable (fun y : Fin m → ℝ =>
                      hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
                        hermiteTensorEntry y (Fin.tail J))
                    (_root_.gaussianPi m) :=
                  (hpoly_mem (r + (q + 1)) (Fin.removeNth p I)).integrable_mul
                    (hermiteMulti_memLp_two_gaussianPi (n := m)
                      (multIdx (Fin.tail J)))
                simpa [mul_assoc] using
                  hprod.const_mul (A (J 0) (I p))
            _ = ∑ p : Fin (r + (q + 1) + 1), A (J 0) (I p) *
                genericTargetContractionEntry A (Fin.removeNth p I)
                  (Fin.tail J) := by
              apply Finset.sum_congr rfl
              intro p hp
              apply congrArg (fun z : ℝ => A (J 0) (I p) * z)
              exact ih (I := Fin.removeNth p I) (J := Fin.tail J)
            _ = genericTargetContractionEntry A I J := by
              simp [genericTargetContractionEntry]

set_option maxHeartbeats 16000000 in
/-- The level-`q` barycenter of the restricted level-`(r + q)` Hermite part of `f`, expanded in
the source barycenters of `f` and the contraction `genericTargetContractionEntry`. -/
lemma barycenter_generic_restrictPoly_levelTruncMv_of_contraction
    {m n q r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (J : Fin q → Fin m) :
    barycenter q
        (mvEval (restrictPoly A (levelTruncMv (n := n) (r + q) f))) J =
      (Nat.factorial (r + q) : ℝ)⁻¹ *
        ∑ I : Fin (r + q) → Fin n, barycenter (r + q) f I *
          genericTargetContractionEntry A I J := by
  classical
  have hpoly_mem : ∀ (s : ℕ) (L : Fin s → Fin n),
      MemLp (fun y : Fin m → ℝ =>
        hermiteTensorEntry (embed A y) L) 2
        (_root_.gaussianPi m) := by
    intro s L
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx L)))
    have hfun :
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) L) =
          mvEval (restrictPoly A (hermiteMv (multIdx L))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx L))
          (embed A y)).symm
    rw [hfun]
    exact hmem
  let J' : Fin q → Fin m := J
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (restrictPoly A (levelTruncMv (n := n) (r + q) f)) y *
          hermiteTensorEntry y J') =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (r + q) : ℝ)⁻¹ *
          ∑ I : Fin (r + q) → Fin n, barycenter (r + q) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y J')) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (r + q) f))
        (embed A y) * hermiteTensorEntry y J' = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (r + q) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  have hprod_int (I : Fin (r + q) → Fin n) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) I *
            hermiteTensorEntry y J') (_root_.gaussianPi m) := by
    have hprod0 :=
      (hpoly_mem (r + q) I).integrable_mul
        (hermiteMulti_memLp_two_gaussianPi (n := m) (multIdx J'))
    apply hprod0.congr
    filter_upwards [] with y
    simp [J', Pi.mul_apply, hermiteTensorEntry]
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (r + q) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    apply congrArg (fun z : ℝ => barycenter (r + q) f I * z)
    change (∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y J' ∂(_root_.gaussianPi m)) = _
    exact integral_hermiteTensorEntry_restrict_mul_generic_contraction
      (A := A) (I := I) (J := J')
  · intro I hI
    simpa [J', hermiteTensorEntry, mul_assoc] using
      hprod_int I |>.const_mul (barycenter (r + q) f I)

/-- The index set of the terms of the recursive contraction: a sequence of `q` source slots,
the first removed at the first target coordinate and the tail a slot sequence for the remaining
target coordinates. -/

def genericTargetSlotSeq : ℕ → ℕ → Type
  | 0, _r => PUnit
  | q + 1, r => Fin (r + q + 1) × genericTargetSlotSeq q r

/-- The `Fintype` structure on `genericTargetSlotSeq q r`, by recursion on `q`. -/
@[instance_reducible] def genericTargetSlotSeqFintype :
    (q r : ℕ) → Fintype (genericTargetSlotSeq q r)
  | 0, _r => by
      change Fintype PUnit
      exact inferInstance
  | q + 1, r => by
      letI := genericTargetSlotSeqFintype q r
      change Fintype (Fin (r + q + 1) × genericTargetSlotSeq q r)
      exact inferInstance

@[instance_reducible] instance genericTargetSlotSeqFintypeInstance
    (q r : ℕ) : Fintype (genericTargetSlotSeq q r) :=
  genericTargetSlotSeqFintype q r

/-- The tail `(K 1, …, K q)` of a tuple of length `q + 1`. -/
def genericTargetSlotTail {q : ℕ} (K : Fin (q + 1) → Fin n) : Fin q → Fin n :=
  fun k => K k.succ

/-- Inserts the target tuple `K` into the residual tuple `R` at the positions recorded by a slot
sequence, producing a source tuple of length `r + q`. -/
def genericTargetSlotInsert :
    (q r : ℕ) → (Fin q → Fin n) → genericTargetSlotSeq q r →
      (Fin r → Fin n) → Fin (r + q) → Fin n
  | 0, r, _K, _slots, R => fun j => R (Fin.cast (Nat.add_zero r) j)
  | q + 1, r, K, slots, R =>
      Fin.insertNth slots.1 (K 0)
        (genericTargetSlotInsert q r (genericTargetSlotTail K) slots.2 R)

/-- The target-side tuple read off a source tuple `I` along a slot sequence: the entries of `I`
at the removed slots, in order. -/
def genericTargetSlotPath :
    (q r : ℕ) → (I : Fin (r + q) → Fin n) → genericTargetSlotSeq q r →
      Fin q → Fin n
  | 0, _r, _I, _slots, j => Fin.elim0 j
  | q + 1, r, I, slots, j =>
      Fin.cases (I slots.1)
        (fun k => genericTargetSlotPath q r
          (Fin.removeNth slots.1 I) slots.2 k) j

/-- The residual tuple of length `r` left after removing the slots of a slot sequence from `I`. -/
def genericTargetSlotResidual :
    (q r : ℕ) → (I : Fin (r + q) → Fin n) → genericTargetSlotSeq q r →
      Fin r → Fin n
  | 0, r, I, _slots, j => I (Fin.cast (Nat.add_zero r).symm j)
  | q + 1, r, I, slots, j =>
      genericTargetSlotResidual q r (Fin.removeNth slots.1 I) slots.2 j

/-- The fully expanded contraction: the sum over slot sequences of the product of the matrix
entries `A (J a) (path a)` times the remaining `q = 0` contraction of the residual tuple. -/
def genericTargetContractionSlotExpansion {m n q r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (r + q) → Fin n) (J : Fin q → Fin m) : ℝ :=
  ∑ slots : genericTargetSlotSeq q r,
    (∏ a : Fin q, A (J a) (genericTargetSlotPath q r I slots a)) *
      genericTargetContractionEntry A (genericTargetSlotResidual q r I slots)
        (fun z : Fin 0 => Fin.elim0 z)

lemma genericTargetSlotSeq_sum_zero {β : Type} {r : ℕ}
    (F : genericTargetSlotSeq 0 r → β) [AddCommMonoid β] :
    (∑ slots : genericTargetSlotSeq 0 r, F slots) = F PUnit.unit := by
  let e : genericTargetSlotSeq 0 r ≃ PUnit := Equiv.cast (by rfl)
  have h := Fintype.sum_equiv e F (fun u : PUnit => F (e.symm u))
    (fun s => by rfl)
  calc
    (∑ slots : genericTargetSlotSeq 0 r, F slots) =
        ∑ u : PUnit, F (e.symm u) := h
    _ = F (e.symm PUnit.unit) := Fintype.sum_unique _
    _ = F PUnit.unit := by congr 1

lemma genericTargetContractionSlotTerm {m n q r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (r + (q + 1)) → Fin n) (J : Fin (q + 1) → Fin m)
    (p : Fin (r + q + 1)) (tail : genericTargetSlotSeq q r) :
    (∏ a : Fin (q + 1),
      A (J a) (genericTargetSlotPath (q + 1) r I (p, tail) a)) *
        genericTargetContractionEntry A
          (genericTargetSlotResidual (q + 1) r I (p, tail))
          (fun z : Fin 0 => Fin.elim0 z) =
      A (J 0) (I p) *
        ((∏ a : Fin q,
          A ((Fin.tail J) a)
            (genericTargetSlotPath q r (Fin.removeNth p I) tail a)) *
          genericTargetContractionEntry A
            (genericTargetSlotResidual q r (Fin.removeNth p I) tail)
            (fun z : Fin 0 => Fin.elim0 z)) := by
  have h0 :
      genericTargetSlotPath (q + 1) r I (p, tail) (0 : Fin (q + 1)) = I p := by
    rfl
  have hs (a : Fin q) :
      genericTargetSlotPath (q + 1) r I (p, tail) a.succ =
        genericTargetSlotPath q r (Fin.removeNth p I) tail a := by
    rfl
  have hres :
      genericTargetSlotResidual (q + 1) r I (p, tail) =
        genericTargetSlotResidual q r (Fin.removeNth p I) tail := by
    rfl
  rw [Fin.prod_univ_succ, h0]
  simp_rw [hs]
  rw [hres]
  simp only [Fin.tail]
  ring

lemma genericTargetContractionSlotExpansion_eq
    {m n q r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (r + q) → Fin n) (J : Fin q → Fin m) :
    genericTargetContractionSlotExpansion A I J =
      genericTargetContractionEntry A I J := by
  induction q with
  | zero =>
      rw [genericTargetContractionSlotExpansion]
      rw [genericTargetSlotSeq_sum_zero (F := fun slots =>
        (∏ a : Fin 0,
          A (J a) (genericTargetSlotPath 0 r I slots a)) *
          genericTargetContractionEntry A
            (genericTargetSlotResidual 0 r I slots)
            (fun z : Fin 0 => Fin.elim0 z))]
      simp [genericTargetSlotPath, genericTargetSlotResidual,
        genericTargetContractionEntry]
  | succ q ih =>
      unfold genericTargetContractionSlotExpansion
      let T : (Fin (r + q + 1)) → genericTargetSlotSeq q r → ℝ :=
        fun p tail =>
          (∏ a : Fin (q + 1),
            A (J a) (genericTargetSlotPath (q + 1) r I (p, tail) a)) *
            genericTargetContractionEntry A
              (genericTargetSlotResidual (q + 1) r I (p, tail))
              (fun z : Fin 0 => Fin.elim0 z)
      have hprod :
          (∑ slots : Fin (r + q + 1) × genericTargetSlotSeq q r,
            T slots.1 slots.2) =
            ∑ p : Fin (r + q + 1),
              ∑ tail : genericTargetSlotSeq q r, T p tail := by
        simpa using
          (Fintype.sum_prod_type
            (fun x : Fin (r + q + 1) × genericTargetSlotSeq q r =>
              T x.1 x.2))
      change
        (∑ slots : Fin (r + q + 1) × genericTargetSlotSeq q r,
          T slots.1 slots.2) =
          genericTargetContractionEntry A I J
      rw [hprod]
      simp only [genericTargetContractionEntry]
      apply Finset.sum_congr rfl
      intro p hp
      calc
        (∑ tail : genericTargetSlotSeq q r, T p tail) =
            ∑ tail : genericTargetSlotSeq q r,
              A (J 0) (I p) *
                ((∏ a : Fin q,
                  A ((Fin.tail J) a)
                    (genericTargetSlotPath q r
                      (Fin.removeNth p I) tail a)) *
                  genericTargetContractionEntry A
                    (genericTargetSlotResidual q r
                      (Fin.removeNth p I) tail)
                    (fun z : Fin 0 => Fin.elim0 z)) := by
          apply Finset.sum_congr rfl
          intro tail htail
          exact genericTargetContractionSlotTerm A I J p tail
        _ = A (J 0) (I p) *
              genericTargetContractionSlotExpansion A
                (Fin.removeNth p I) (Fin.tail J) := by
          rw [genericTargetContractionSlotExpansion]
          rw [← Finset.mul_sum]
        _ = A (J 0) (I p) *
              genericTargetContractionEntry A
                (Fin.removeNth p I) (Fin.tail J) := by
          rw [ih]

lemma genericTargetSlotSeq_card_real (q r : ℕ) :
    (Fintype.card (genericTargetSlotSeq q r) : ℝ) =
      (Nat.factorial (r + q) : ℝ) * (Nat.factorial r : ℝ)⁻¹ := by
  induction q with
  | zero =>
      simp [genericTargetSlotSeq]
      have h : (Nat.factorial r : ℝ) ≠ 0 := by positivity
      field_simp
  | succ q ih =>
      simp only [genericTargetSlotSeq, Fintype.card_prod, Fintype.card_fin]
      rw [show r + (q + 1) = r + q + 1 by omega]
      rw [Nat.factorial_succ]
      norm_num [Nat.cast_add, Nat.cast_one]
      rw [ih]
      ring

lemma genericTargetSlotSeq_sum_const (q r : ℕ) (c : ℝ) :
    (∑ _ : genericTargetSlotSeq q r, c) =
      ((Nat.factorial (r + q) : ℝ) * (Nat.factorial r : ℝ)⁻¹) * c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.card_univ]
  rw [genericTargetSlotSeq_card_real]

lemma genericTargetSlotPath_insert {n q r : ℕ}
    (K : Fin q → Fin n) (slots : genericTargetSlotSeq q r) (R : Fin r → Fin n) :
    genericTargetSlotPath q r
        (genericTargetSlotInsert q r K slots R) slots = K := by
  induction q with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ q ih =>
      cases slots with
      | mk p tail =>
        funext j
        cases Fin.eq_zero_or_eq_succ j with
        | inl h =>
            subst j
            simp [genericTargetSlotPath, genericTargetSlotInsert]
        | inr h =>
            rcases h with ⟨k, rfl⟩
            simp only [genericTargetSlotPath, genericTargetSlotInsert]
            rw [Fin.removeNth_insertNth]
            simpa [genericTargetSlotTail] using
              congrFun (ih (K := genericTargetSlotTail K) (slots := tail)) k

lemma genericTargetSlotResidual_insert {n q r : ℕ}
    (K : Fin q → Fin n) (slots : genericTargetSlotSeq q r) (R : Fin r → Fin n) :
    genericTargetSlotResidual q r
        (genericTargetSlotInsert q r K slots R) slots = R := by
  induction q with
  | zero =>
      funext j
      simp [genericTargetSlotResidual, genericTargetSlotInsert]
  | succ q ih =>
      cases slots with
      | mk p tail =>
        simp only [genericTargetSlotResidual, genericTargetSlotInsert]
        rw [Fin.removeNth_insertNth]
        exact ih (K := genericTargetSlotTail K) (slots := tail)

lemma genericTargetSlotInsert_reconstruct {n q r : ℕ}
    (I : Fin (r + q) → Fin n) (slots : genericTargetSlotSeq q r) :
    genericTargetSlotInsert q r
        (genericTargetSlotPath q r I slots) slots
        (genericTargetSlotResidual q r I slots) = I := by
  induction q with
  | zero =>
      funext j
      simp [genericTargetSlotInsert, genericTargetSlotResidual]
  | succ q ih =>
      cases slots with
      | mk p tail =>
        funext j
        induction j using Fin.succAboveCases p with
        | x =>
            simp [genericTargetSlotInsert, genericTargetSlotPath]
        | p j =>
            simp only [genericTargetSlotInsert,
              Fin.insertNth_apply_succAbove]
            change
              (genericTargetSlotInsert q r
                (genericTargetSlotTail
                  (genericTargetSlotPath (q + 1) r I (p, tail))) tail
                (genericTargetSlotResidual q r
                  (Fin.removeNth p I) tail)) j =
              (Fin.removeNth p I) j
            have htail :
                genericTargetSlotTail
                    (genericTargetSlotPath (q + 1) r I (p, tail)) =
                  genericTargetSlotPath q r
                    (Fin.removeNth p I) tail := by
              funext k
              dsimp [genericTargetSlotTail, genericTargetSlotPath]
            rw [htail]
            exact congrFun
              (ih (I := Fin.removeNth p I) (slots := tail)) j

lemma genericTargetSlotFiber_sum {n q r : ℕ}
    (F : (Fin (r + q) → Fin n) → ℝ)
    (K : Fin q → Fin n) (slots : genericTargetSlotSeq q r) :
    (∑ I : Fin (r + q) → Fin n,
      F I * (if genericTargetSlotPath q r I slots = K then 1 else 0)) =
      ∑ R : Fin r → Fin n,
        F (genericTargetSlotInsert q r K slots R) := by
  classical
  let tset : Finset (Fin (r + q) → Fin n) :=
    (Finset.univ : Finset (Fin (r + q) → Fin n)).filter
      (fun I => genericTargetSlotPath q r I slots = K)
  have hfilter :
      (∑ I ∈ tset, F I) =
        ∑ I : Fin (r + q) → Fin n,
          F I * (if genericTargetSlotPath q r I slots = K then 1 else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I hI
    by_cases h : genericTargetSlotPath q r I slots = K <;> simp [h]
  have hbij :
      (∑ R : Fin r → Fin n,
        F (genericTargetSlotInsert q r K slots R)) =
        ∑ I ∈ tset, F I := by
    refine Finset.sum_bij
      (fun R _ => genericTargetSlotInsert q r K slots R) ?_ ?_ ?_ ?_
    · intro R hR
      simp [tset, genericTargetSlotPath_insert]
    · intro R₁ hR₁ R₂ hR₂ h
      have hres := congrArg
        (fun I => genericTargetSlotResidual q r I slots) h
      simpa [genericTargetSlotResidual_insert] using hres
    · intro I hI
      refine ⟨genericTargetSlotResidual q r I slots,
        Finset.mem_univ _, ?_⟩
      have hpath := (Finset.mem_filter.1 hI).2
      rw [← hpath]
      apply genericTargetSlotInsert_reconstruct
    · intro R hR
      rfl
  rw [← hfilter, hbij]

lemma genericTargetMultIdx_append {n k l : ℕ}
    (I : Fin k → Fin n) (J : Fin l → Fin n) :
    multIdx (Fin.append I J) = multIdx I + multIdx J := by
  funext a
  unfold multIdx
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma genericTargetSlotInsert_multIdx {n q r : ℕ}
    (K : Fin q → Fin n) (slots : genericTargetSlotSeq q r)
    (R : Fin r → Fin n) :
    multIdx (genericTargetSlotInsert q r K slots R) =
      multIdx (Fin.append R K) := by
  induction q with
  | zero =>
      simp only [genericTargetSlotInsert]
      rw [genericTargetMultIdx_append]
      funext a
      simp [multIdx]
  | succ q ih =>
      cases slots with
      | mk p tail =>
        simp only [genericTargetSlotInsert]
        rw [multIdx_insertNth,
          ih (K := genericTargetSlotTail K) (slots := tail)]
        change
          addUnit (multIdx (Fin.append R (genericTargetSlotTail K))) (K 0) =
            multIdx (Fin.append R K)
        simp only [genericTargetMultIdx_append]
        have hKfun : K = Fin.cons (K 0) (genericTargetSlotTail K) := by
          funext j
          cases Fin.eq_zero_or_eq_succ j with
          | inl h =>
              subst j
              rfl
          | inr h =>
              rcases h with ⟨j, rfl⟩
              rfl
        have hK : multIdx K =
            addUnit (multIdx (genericTargetSlotTail K)) (K 0) := by
          have h := multIdx_cons (K 0) (genericTargetSlotTail K)
          rw [← hKfun] at h
          simpa [addUnit_eq_add_ite] using h
        rw [hK]
        funext a
        by_cases h : K 0 = a <;>
          simp [addUnit, h, Nat.add_assoc]

lemma genericTargetSlotInsert_barycenter_eq_append {n q r : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin q → Fin n)
    (slots : genericTargetSlotSeq q r) (R : Fin r → Fin n) :
    barycenter (r + q) f (genericTargetSlotInsert q r K slots R) =
      barycenter (r + q) f (Fin.append R K) := by
  rw [barycenter_eq_hermiteCoeff_mul, barycenter_eq_hermiteCoeff_mul,
    genericTargetSlotInsert_multIdx K slots R]

lemma genericTargetMultIdx_residual_target {n q t : ℕ}
    (K : Fin q → Fin n) (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    multIdx (Fin.append (Fin.cons i (Fin.cons j U)) K) =
      multIdx (genericTargetSpherePath K i j U) := by
  unfold genericTargetSpherePath
  rw [genericTargetMultIdx_append]
  simp only [multIdx_cons]
  rw [genericTargetMultIdx_append]
  funext a
  simp [Nat.add_left_comm, Nat.add_comm]

lemma genericTargetSlotInsert_barycenter_eq_spherePath {n q t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin q → Fin n)
    (slots : genericTargetSlotSeq q (2 * t + 2))
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    barycenter (2 * t + 2 + q) f
        (genericTargetSlotInsert q (2 * t + 2) K slots
          (Fin.cons i (Fin.cons j U))) =
      barycenter (q + 2 * t + 2) f
        (genericTargetSpherePath K i j U) := by
  rw [barycenter_eq_hermiteCoeff_mul, barycenter_eq_hermiteCoeff_mul]
  rw [genericTargetSlotInsert_multIdx,
    genericTargetMultIdx_residual_target]

/-- The aggregate of a source tensor `b` at a target tuple `K`: the sum over the two sphere slots
`i, j` and the residual `U` of `b(i, j, K, U)`, the normal Hermite coefficient
`normalEvenHermiteCoeff (t + 1)`, and the pairwise product `evenPairProductOfProjTwo` of `pm` at
`(i, j, U)`. -/
def genericTargetPathAggregate {n q t : ℕ}
    (b : (Fin (q + 2 * t + 2) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin q → Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
    b (genericTargetSpherePath K i j U) * normalEvenHermiteCoeff (t + 1) *
      evenPairProductOfProjTwo (s := t + 1) pm (Fin.cons i (Fin.cons j U))

/-- The falling factorial `(q + 2 * t + 2)! / (2 * t + 2)!`. -/
def genericTargetFallingFactor (q t : ℕ) : ℝ :=
  (Nat.factorial (q + 2 * t + 2) : ℝ) *
    (Nat.factorial (2 * t + 2) : ℝ)⁻¹

set_option maxHeartbeats 16000000 in
/-- For a co-isometry `A` with unit normal `θ`, the contraction of the source barycenter against
a target tuple `J` is `genericTargetFallingFactor q t` times the rectangular contraction of
`genericTargetPathAggregate` by `A`. The proof reindexes slot sequences and source tuples into
the target tuple and the residual `(i, j, U)`. -/
lemma genericTargetContraction_applyRectTensor
    {m n q t : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (J : Fin q → Fin m) :
    ∑ I : Fin (2 * t + 2 + q) → Fin n,
        barycenter (2 * t + 2 + q) f I *
          genericTargetContractionEntry A I J =
      genericTargetFallingFactor q t *
        applyRectTensor A
          (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
            (A.transpose * A)) J := by
  classical
  let b : (Fin (2 * t + 2 + q) → Fin n) → ℝ :=
    barycenter (2 * t + 2 + q) f
  let bt : (Fin (q + 2 * t + 2) → Fin n) → ℝ :=
    barycenter (q + 2 * t + 2) f
  let c : ℝ := normalEvenHermiteCoeff (t + 1)
  let pm : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  have hbase (R : Fin (2 * t + 2) → Fin n) :
      genericTargetContractionEntry (q := 0) (r := 2 * t + 2) A R
          (fun z : Fin 0 => Fin.elim0 z) =
        c * evenPairProductOfProjTwo (s := t + 1) pm R := by
    dsimp [c, pm]
    simp only [genericTargetContractionEntry]
    rw [integral_hermiteTensorEntry_even_of_normal hmn A hA hθ hAθ (t + 1)]
    rw [prod_eq_evenPairProductOfProjTwo_projPerpMatrix]
    rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]
  have hexpand :
      (∑ I : Fin (2 * t + 2 + q) → Fin n,
        b I * genericTargetContractionEntry A I J) =
      ∑ I : Fin (2 * t + 2 + q) → Fin n,
        b I *
          (∑ slots : genericTargetSlotSeq q (2 * t + 2),
            (∏ a : Fin q, A (J a)
              (genericTargetSlotPath q (2 * t + 2) I slots a)) *
              genericTargetContractionEntry (q := 0) (r := 2 * t + 2) A
                (genericTargetSlotResidual q (2 * t + 2) I slots)
                (fun z : Fin 0 => Fin.elim0 z)) := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [← genericTargetContractionSlotExpansion_eq]
    unfold genericTargetContractionSlotExpansion
    rfl
  let G : (Fin q → Fin n) → (Fin (2 * t + 2 + q) → Fin n) →
      genericTargetSlotSeq q (2 * t + 2) → ℝ :=
    fun K I slots =>
      ((b I * c *
          evenPairProductOfProjTwo (s := t + 1) pm
            (genericTargetSlotResidual q (2 * t + 2) I slots)) *
        (if genericTargetSlotPath q (2 * t + 2) I slots = K then 1 else 0)) *
        ∏ a : Fin q, A (J a) (K a)
  have hguard (I : Fin (2 * t + 2 + q) → Fin n)
      (slots : genericTargetSlotSeq q (2 * t + 2)) :
      b I *
          ((∏ a : Fin q, A (J a)
              (genericTargetSlotPath q (2 * t + 2) I slots a)) *
            (c * evenPairProductOfProjTwo (s := t + 1) pm
              (genericTargetSlotResidual q (2 * t + 2) I slots))) =
        ∑ K : Fin q → Fin n, G K I slots := by
    dsimp [G]
    rw [Finset.sum_eq_single
      (genericTargetSlotPath q (2 * t + 2) I slots)]
    · simp
      ring
    · intro K hK hne
      have hne' :
          genericTargetSlotPath q (2 * t + 2) I slots ≠ K := by
        intro h
        exact hne h.symm
      simp [hne']
    · simp
  have hguardSum :
      (∑ I : Fin (2 * t + 2 + q) → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          b I *
            ((∏ a : Fin q, A (J a)
                (genericTargetSlotPath q (2 * t + 2) I slots a)) *
              (c * evenPairProductOfProjTwo (s := t + 1) pm
                (genericTargetSlotResidual q (2 * t + 2) I slots))) =
      ∑ I : Fin (2 * t + 2 + q) → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2), ∑ K, G K I slots) := by
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro slots hslots
    exact hguard I slots
  have hswap :
      (∑ I : Fin (2 * t + 2 + q) → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2), ∑ K, G K I slots) =
      ∑ K : Fin q → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          ∑ I : Fin (2 * t + 2 + q) → Fin n, G K I slots := by
    calc
      _ = ∑ K : Fin q → Fin n,
          ∑ I : Fin (2 * t + 2 + q) → Fin n,
            ∑ slots : genericTargetSlotSeq q (2 * t + 2), G K I slots := by
        exact sum_comm₃ (fun I slots K => G K I slots)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_comm]
  have hG (K : Fin q → Fin n)
      (slots : genericTargetSlotSeq q (2 * t + 2)) :
      (∑ I : Fin (2 * t + 2 + q) → Fin n, G K I slots) =
        (∑ R : Fin (2 * t + 2) → Fin n,
          b (genericTargetSlotInsert (n := n) q (2 * t + 2) K slots R) *
            c * evenPairProductOfProjTwo (s := t + 1) pm R) *
          ∏ a : Fin q, A (J a) (K a) := by
    dsimp [G]
    rw [← Finset.sum_mul]
    rw [genericTargetSlotFiber_sum
      (F := fun I => b I * c *
        evenPairProductOfProjTwo (s := t + 1) pm
          (genericTargetSlotResidual q (2 * t + 2) I slots))
      K slots]
    simp_rw [genericTargetSlotResidual_insert]
  have happend (K : Fin q → Fin n)
      (slots : genericTargetSlotSeq q (2 * t + 2))
      (R : Fin (2 * t + 2) → Fin n) :
      b (genericTargetSlotInsert (n := n) q (2 * t + 2) K slots R) =
        b (Fin.append R K) := by
    dsimp [b]
    exact genericTargetSlotInsert_barycenter_eq_append f K slots R
  have hbpath (K : Fin q → Fin n) (i j : Fin n)
      (U : Fin (2 * t) → Fin n) :
      b (Fin.append (Fin.cons i (Fin.cons j U)) K) =
        bt (genericTargetSpherePath K i j U) := by
    dsimp [b, bt]
    rw [barycenter_eq_hermiteCoeff_mul, barycenter_eq_hermiteCoeff_mul]
    rw [genericTargetMultIdx_residual_target]
  have hGsum :
      (∑ K : Fin q → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          ∑ I : Fin (2 * t + 2 + q) → Fin n, G K I slots) =
      ∑ K : Fin q → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          (∑ R : Fin (2 * t + 2) → Fin n,
            b (Fin.append R K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a) := by
    apply Finset.sum_congr rfl
    intro K hK
    apply Finset.sum_congr rfl
    intro slots hslots
    rw [hG K slots]
    apply congrArg (fun z : ℝ => z * ∏ a : Fin q, A (J a) (K a))
    apply Finset.sum_congr rfl
    intro R hR
    rw [happend K slots R]
  have hR (K : Fin q → Fin n) :
      (∑ R : Fin (2 * t + 2) → Fin n,
        b (Fin.append R K) * c *
          evenPairProductOfProjTwo (s := t + 1) pm R) =
      genericTargetPathAggregate bt pm K := by
    unfold genericTargetPathAggregate
    calc
      (∑ R : Fin (2 * t + 2) → Fin n,
          b (Fin.append R K) * c *
            evenPairProductOfProjTwo (s := t + 1) pm R) =
          ∑ i : Fin n, ∑ S : Fin (2 * t + 1) → Fin n,
            b (Fin.append (Fin.cons i S) K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm (Fin.cons i S) := by
        simpa using
          (sum_cons_index (k := 2 * t + 1) (n := n)
            (fun R : Fin (2 * t + 2) → Fin n =>
              b (Fin.append R K) * c *
                evenPairProductOfProjTwo (s := t + 1) pm R))
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            b (Fin.append (Fin.cons i (Fin.cons j U)) K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm
                (Fin.cons i (Fin.cons j U)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa using
          (sum_cons_index (k := 2 * t) (n := n)
            (fun S : Fin (2 * t + 1) → Fin n =>
              b (Fin.append (Fin.cons i S) K) * c *
                evenPairProductOfProjTwo (s := t + 1) pm (Fin.cons i S)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro U hU
        rw [hbpath K i j U]
  have hcollapse :
      (∑ K : Fin q → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          (∑ R : Fin (2 * t + 2) → Fin n,
            b (Fin.append R K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a)) =
      genericTargetFallingFactor q t *
        applyRectTensor A (genericTargetPathAggregate bt pm) J := by
    unfold applyRectTensor
    have hslot (K : Fin q → Fin n) (R : Fin (2 * t + 2) → Fin n) :
        (∑ slots : genericTargetSlotSeq q (2 * t + 2),
          b (Fin.append R K) * c *
            evenPairProductOfProjTwo (s := t + 1) pm R) =
        genericTargetFallingFactor q t *
          (b (Fin.append R K) * c *
            evenPairProductOfProjTwo (s := t + 1) pm R) := by
      rw [genericTargetSlotSeq_sum_const]
      dsimp [genericTargetFallingFactor]
      rw [show 2 * t + 2 + q = q + 2 * t + 2 by omega]
    have hinner (K : Fin q → Fin n) :
        (∑ R : Fin (2 * t + 2) → Fin n,
          ∑ slots : genericTargetSlotSeq q (2 * t + 2),
            b (Fin.append R K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a) =
        (∑ R : Fin (2 * t + 2) → Fin n,
          genericTargetFallingFactor q t *
            (b (Fin.append R K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm R)) *
            ∏ a : Fin q, A (J a) (K a) := by
      apply congrArg (fun z : ℝ => z * ∏ a : Fin q, A (J a) (K a))
      apply Finset.sum_congr rfl
      intro R hR'
      exact hslot K R
    have hfactorR (K : Fin q → Fin n) :
        (∑ R : Fin (2 * t + 2) → Fin n,
          genericTargetFallingFactor q t *
            (b (Fin.append R K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm R)) *
            ∏ a : Fin q, A (J a) (K a) =
        genericTargetFallingFactor q t *
          (∑ R : Fin (2 * t + 2) → Fin n,
            b (Fin.append R K) * c *
              evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a) := by
      rw [← Finset.mul_sum]
    have houter :
        (∑ K : Fin q → Fin n,
          genericTargetFallingFactor q t *
            (∑ R : Fin (2 * t + 2) → Fin n,
              b (Fin.append R K) * c *
                evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a)) =
        genericTargetFallingFactor q t *
          ∑ K : Fin q → Fin n,
            genericTargetPathAggregate bt pm K *
              ∏ a : Fin q, A (J a) (K a) := by
      calc
        (∑ K : Fin q → Fin n,
            genericTargetFallingFactor q t *
              (∑ R : Fin (2 * t + 2) → Fin n,
                b (Fin.append R K) * c *
                  evenPairProductOfProjTwo (s := t + 1) pm R) *
              ∏ a : Fin q, A (J a) (K a)) =
            ∑ K : Fin q → Fin n,
              genericTargetFallingFactor q t *
                ((∑ R : Fin (2 * t + 2) → Fin n,
                  b (Fin.append R K) * c *
                    evenPairProductOfProjTwo (s := t + 1) pm R) *
                  ∏ a : Fin q, A (J a) (K a)) := by
          apply Finset.sum_congr rfl
          intro K hK
          ring
        _ = genericTargetFallingFactor q t *
              ∑ K : Fin q → Fin n,
                (∑ R : Fin (2 * t + 2) → Fin n,
                  b (Fin.append R K) * c *
                    evenPairProductOfProjTwo (s := t + 1) pm R) *
                  ∏ a : Fin q, A (J a) (K a) := by
          rw [Finset.mul_sum]
        _ = genericTargetFallingFactor q t *
              ∑ K : Fin q → Fin n,
                genericTargetPathAggregate bt pm K *
                  ∏ a : Fin q, A (J a) (K a) := by
          apply congrArg (fun z : ℝ => genericTargetFallingFactor q t * z)
          apply Finset.sum_congr rfl
          intro K hK
          rw [hR K]
    calc
      _ = ∑ K : Fin q → Fin n,
          (∑ R : Fin (2 * t + 2) → Fin n,
            ∑ slots : genericTargetSlotSeq q (2 * t + 2),
              b (Fin.append R K) * c *
                evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a) := by
        apply Finset.sum_congr rfl
        intro K hK
        calc
          (∑ slots : genericTargetSlotSeq q (2 * t + 2),
              (∑ R : Fin (2 * t + 2) → Fin n,
                b (Fin.append R K) * c *
                  evenPairProductOfProjTwo (s := t + 1) pm R) *
                ∏ a : Fin q, A (J a) (K a)) =
              (∑ slots : genericTargetSlotSeq q (2 * t + 2),
                ∑ R : Fin (2 * t + 2) → Fin n,
                  b (Fin.append R K) * c *
                    evenPairProductOfProjTwo (s := t + 1) pm R) *
                ∏ a : Fin q, A (J a) (K a) := by
            rw [← Finset.sum_mul]
          _ = (∑ R : Fin (2 * t + 2) → Fin n,
                ∑ slots : genericTargetSlotSeq q (2 * t + 2),
                  b (Fin.append R K) * c *
                    evenPairProductOfProjTwo (s := t + 1) pm R) *
                ∏ a : Fin q, A (J a) (K a) := by
            apply congrArg (fun z : ℝ => z * ∏ a : Fin q, A (J a) (K a))
            rw [Finset.sum_comm]
      _ = ∑ K : Fin q → Fin n,
          (∑ R : Fin (2 * t + 2) → Fin n,
            genericTargetFallingFactor q t *
              (b (Fin.append R K) * c *
                evenPairProductOfProjTwo (s := t + 1) pm R)) *
            ∏ a : Fin q, A (J a) (K a) := by
        apply Finset.sum_congr rfl
        intro K hK
        exact hinner K
      _ = ∑ K : Fin q → Fin n,
          genericTargetFallingFactor q t *
            (∑ R : Fin (2 * t + 2) → Fin n,
              b (Fin.append R K) * c *
                evenPairProductOfProjTwo (s := t + 1) pm R) *
            ∏ a : Fin q, A (J a) (K a) := by
        apply Finset.sum_congr rfl
        intro K hK
        exact hfactorR K
      _ = _ := houter
  calc
    _ = ∑ I : Fin (2 * t + 2 + q) → Fin n,
        b I * genericTargetContractionEntry A I J := by rfl
    _ = ∑ I : Fin (2 * t + 2 + q) → Fin n,
        b I *
          (∑ slots : genericTargetSlotSeq q (2 * t + 2),
            (∏ a : Fin q, A (J a)
              (genericTargetSlotPath q (2 * t + 2) I slots a)) *
              genericTargetContractionEntry (q := 0) (r := 2 * t + 2) A
                (genericTargetSlotResidual q (2 * t + 2) I slots)
                (fun z : Fin 0 => Fin.elim0 z)) := by
      exact hexpand
    _ = ∑ I : Fin (2 * t + 2 + q) → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          b I *
            ((∏ a : Fin q, A (J a)
                (genericTargetSlotPath q (2 * t + 2) I slots a)) *
              (c * evenPairProductOfProjTwo (s := t + 1) pm
                (genericTargetSlotResidual q (2 * t + 2) I slots))) := by
      simp_rw [Finset.mul_sum, hbase]
    _ = ∑ K : Fin q → Fin n,
        ∑ slots : genericTargetSlotSeq q (2 * t + 2),
          ∑ I : Fin (2 * t + 2 + q) → Fin n, G K I slots := by
      rw [hguardSum, hswap]
    _ = _ := by
      rw [hGsum, hcollapse]

/-- The finite form `(1 / q!) ∑_K (c · (pm-projected aggregate)_K)²`, with
`c = genericTargetFallingFactor q t / (q + 2 * t + 2)!`, that computes the squared level-`q`
norm of the restricted source level. -/
def genericTargetProjectionForm {n q t : ℕ}
    (b : (Fin (q + 2 * t + 2) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial q : ℝ)⁻¹ *
    ∑ K : Fin q → Fin n,
      ((Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ *
        genericTargetFallingFactor q t *
        applyTensor pm (genericTargetPathAggregate b pm) K) ^ 2

set_option maxHeartbeats 16000000 in
/-- For a co-isometry `A` with unit normal `θ`, the squared norm of the level-`q` projection of
the restricted level-`(q + 2 * t + 2)` Hermite part of `f` equals
`genericTargetProjectionForm` at `Aᵀ A`. The proof is Parseval together with
`genericTargetContraction_applyRectTensor`. -/
lemma norm_sq_levelProjL2_generic_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n q t : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) q
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2 =
      genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
        (A.transpose * A) := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) q (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) q
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) q
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial q : ℝ)⁻¹ * hsNormSqBarycenter q (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial q : ℝ)⁻¹ *
        ∑ J : Fin q → Fin m, (barycenter q (mvEval p) J) ^ 2 := by
      rfl
    _ = (Nat.factorial q : ℝ)⁻¹ *
        ∑ J : Fin q → Fin m,
          ((Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ *
            genericTargetFallingFactor q t *
            applyRectTensor A
              (genericTargetPathAggregate
                (barycenter (q + 2 * t + 2) f) (A.transpose * A)) J) ^ 2 := by
      apply congrArg (fun z : ℝ => (Nat.factorial q : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hcoeff :=
        barycenter_generic_restrictPoly_levelTruncMv_of_contraction
          (A := A) (f := f) (J := J) (q := q) (r := 2 * t + 2)
      have hcontract :=
        genericTargetContraction_applyRectTensor
          (hmn := hmn) (A := A) (hA := hA) (hθ := hθ) (hAθ := hAθ)
          (f := f) (J := J) (q := q) (t := t)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      rw [hcontract] at hcoeff_sq
      simpa [p, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc] using hcoeff_sq
    _ = genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
        (A.transpose * A) := by
      unfold genericTargetProjectionForm
      simp only [mul_pow]
      simp_rw [← Finset.mul_sum]
      rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma genericTargetPathAggregate_projPerp_eq_weighted_quadratic
    {n q t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (θ : Fin n → ℝ) (K : Fin q → Fin n) :
    genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
        (projPerpMatrix θ) K =
      normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n,
          (∏ u : Fin (2 * t), θ (U u)) *
            (∑ i : Fin n, ∑ j : Fin n,
    genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) := by
  classical
  have hprod (i j : Fin n) (U : Fin (2 * t) → Fin n) :
      evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ)
          (Fin.cons i (Fin.cons j U)) =
        θ i * θ j * ∏ u : Fin (2 * t), θ (U u) := by
    have h := prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := t + 1) θ
      (Fin.cons i (Fin.cons j U))
    have h' :
        (∏ x : Fin (2 * t + 2),
          θ ((Fin.cons i (Fin.cons j U) : Fin (2 * t + 2) → Fin n) x)) =
          evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ)
            (Fin.cons i (Fin.cons j U)) := by
      simpa only [Nat.mul_succ] using h
    calc
      evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ)
          (Fin.cons i (Fin.cons j U)) =
          ∏ x : Fin (2 * t + 2),
            θ ((Fin.cons i (Fin.cons j U) : Fin (2 * t + 2) → Fin n) x) := h'.symm
      _ = θ i * θ j * ∏ u : Fin (2 * t), θ (U u) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp
        ring
  have hsym (U : Fin (2 * t) → Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        genericTargetSphereSliceMatrix f K U i j * θ i * θ j) =
        ∑ i : Fin n, ∑ j : Fin n,
          genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j := by
    simpa [genericTargetSphereSymSliceMatrix] using
      (sum_quadratic_sym (genericTargetSphereSliceMatrix f K U) θ)
  have hfactor (U : Fin (2 * t) → Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
          (θ i * θ j * ∏ u : Fin (2 * t), θ (U u))) =
        (∏ u : Fin (2 * t), θ (U u)) *
          (∑ i : Fin n, ∑ j : Fin n,
            genericTargetSphereSliceMatrix f K U i j * θ i * θ j) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
            (θ i * θ j * ∏ u : Fin (2 * t), θ (U u))) =
          ∑ i : Fin n, ∑ j : Fin n,
            (∏ u : Fin (2 * t), θ (U u)) *
              (barycenter (q + 2 * t + 2) f
                (genericTargetSpherePath K i j U) * θ i * θ j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (∏ u : Fin (2 * t), θ (U u)) *
          (∑ i : Fin n, ∑ j : Fin n,
            genericTargetSphereSliceMatrix f K U i j * θ i * θ j) := by
        calc
          _ = ∑ i : Fin n, (∏ u : Fin (2 * t), θ (U u)) *
              ∑ j : Fin n,
                barycenter (q + 2 * t + 2) f
                  (genericTargetSpherePath K i j U) * θ i * θ j := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.mul_sum]
          _ = (∏ u : Fin (2 * t), θ (U u)) *
              (∑ i : Fin n, ∑ j : Fin n,
                barycenter (q + 2 * t + 2) f
                  (genericTargetSpherePath K i j U) * θ i * θ j) := by
            rw [← Finset.mul_sum]
          _ = _ := by
            rfl
  let c : ℝ := normalEvenHermiteCoeff (t + 1)
  unfold genericTargetPathAggregate
  simp_rw [hprod]
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
        barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
          c * (θ i * θ j * ∏ u : Fin (2 * t), θ (U u))) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (barycenter (q + 2 * t + 2) f
            (genericTargetSpherePath K i j U) *
              (θ i * θ j * ∏ u : Fin (2 * t), θ (U u))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro U hU
      ring
    _ = c * ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
            (θ i * θ j * ∏ u : Fin (2 * t), θ (U u)) := by
      calc
        _ = ∑ i : Fin n, ∑ j : Fin n,
            c * ∑ U : Fin (2 * t) → Fin n,
              barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
                (θ i * θ j * ∏ u : Fin (2 * t), θ (U u)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.mul_sum]
        _ = ∑ i : Fin n, c * ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
              (θ i * θ j * ∏ u : Fin (2 * t), θ (U u)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
        _ = c * ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
              (θ i * θ j * ∏ u : Fin (2 * t), θ (U u)) := by
          rw [← Finset.mul_sum]
    _ = c * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
            (θ i * θ j * ∏ u : Fin (2 * t), θ (U u)) := by
      congr 1
      exact sum_comm₃ (fun i j U =>
        barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U) *
          (θ i * θ j * ∏ u : Fin (2 * t), θ (U u)))
    _ = c * ∑ U : Fin (2 * t) → Fin n,
          (∏ u : Fin (2 * t), θ (U u)) *
            (∑ i : Fin n, ∑ j : Fin n,
              genericTargetSphereSliceMatrix f K U i j * θ i * θ j) := by
      apply congrArg (fun z : ℝ => c * z)
      apply Finset.sum_congr rfl
      intro U hU
      exact hfactor U
    _ = c * ∑ U : Fin (2 * t) → Fin n,
          (∏ u : Fin (2 * t), θ (U u)) *
            (∑ i : Fin n, ∑ j : Fin n,
              genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) := by
      apply congrArg (fun z : ℝ => c * z)
      apply Finset.sum_congr rfl
      intro U hU
      rw [hsym U]
    _ = _ := by
      dsimp [c]

lemma genericTargetPathAggregate_projPerp_sq_le_aggregate
    {n q t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) (K : Fin q → Fin n) :
    (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [genericTargetPathAggregate_projPerp_eq_weighted_quadratic f θ K,
    mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ u : Fin (2 * t), θ (U u))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

set_option maxHeartbeats 6000000 in
lemma genericTargetProjectionForm_projPerp_le_aggregate
    {n q t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
        (projPerpMatrix θ) ≤
      (Nat.factorial q : ℝ)⁻¹ *
        (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
            ∑ K : Fin q → Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, ∑ j : Fin n,
                  genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (fun K : Fin q → Fin n =>
      genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
        (projPerpMatrix θ) K)
  let c : ℝ := (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ *
    genericTargetFallingFactor q t
  have hscaled :
      ∑ K : Fin q → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
              (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin q → Fin n,
          (c * genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
            (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin q → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
              (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin q → Fin n,
            (applyTensor (projPerpMatrix θ)
              (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
                (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin q → Fin n,
          (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
            (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin q → Fin n,
          (c * genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
            (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold genericTargetProjectionForm
  calc
    (Nat.factorial q : ℝ)⁻¹ *
        ∑ K : Fin q → Fin n,
          ((Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ *
            genericTargetFallingFactor q t *
            applyTensor (projPerpMatrix θ)
              (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
                (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial q : ℝ)⁻¹ *
        ∑ K : Fin q → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
              (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial q : ℝ)⁻¹ *
        ∑ K : Fin q → Fin n,
          (c * genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
            (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ ≤ (Nat.factorial q : ℝ)⁻¹ *
        (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
        (genericTargetFallingFactor q t) ^ 2 *
        (normalEvenHermiteCoeff (t + 1)) ^ 2 *
            ∑ K : Fin q → Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, ∑ j : Fin n,
                  genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
      calc
        _ = (Nat.factorial q : ℝ)⁻¹ *
            ((Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹) ^ 2 *
              (genericTargetFallingFactor q t) ^ 2 *
              ∑ K : Fin q → Fin n,
                (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
                  (projPerpMatrix θ) K) ^ 2 := by
          dsimp [c]
          simp only [mul_pow]
          rw [← Finset.mul_sum]
          ring
        _ ≤ (Nat.factorial q : ℝ)⁻¹ *
            (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
            (genericTargetFallingFactor q t) ^ 2 *
            (normalEvenHermiteCoeff (t + 1)) ^ 2 *
                ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
                  (∑ i : Fin n, ∑ j : Fin n,
                    genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
          have hsum :
              ∑ K : Fin q → Fin n,
                  (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
                    (projPerpMatrix θ) K) ^ 2 ≤
                (normalEvenHermiteCoeff (t + 1)) ^ 2 *
                  ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
                    (∑ i : Fin n, ∑ j : Fin n,
                      genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
            calc
              _ ≤ ∑ K : Fin q → Fin n,
                  (normalEvenHermiteCoeff (t + 1)) ^ 2 *
                    ∑ U : Fin (2 * t) → Fin n,
                      (∑ i : Fin n, ∑ j : Fin n,
                        genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
                exact Finset.sum_le_sum fun K _ =>
                  genericTargetPathAggregate_projPerp_sq_le_aggregate f θ hθ K
              _ = (normalEvenHermiteCoeff (t + 1)) ^ 2 *
                  ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
                    (∑ i : Fin n, ∑ j : Fin n,
                      genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
                rw [← Finset.mul_sum]
          have hq : 0 ≤ (Nat.factorial q : ℝ)⁻¹ :=
            inv_nonneg.mpr (by positivity)
          have hqsource :
              0 ≤ (Nat.factorial q : ℝ)⁻¹ *
                (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 :=
            mul_nonneg hq (sq_nonneg _)
          calc
            _ ≤ (Nat.factorial q : ℝ)⁻¹ *
                (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
                (genericTargetFallingFactor q t) ^ 2 *
                  ((normalEvenHermiteCoeff (t + 1)) ^ 2 *
                    ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
                      (∑ i : Fin n, ∑ j : Fin n,
                        genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2) := by
              exact mul_le_mul_of_nonneg_left hsum
                (mul_nonneg hqsource (sq_nonneg _))
            _ = _ := by ring

lemma measurable_genericTargetProjectionForm {n q t : ℕ}
    (b : (Fin (q + 2 * t + 2) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      genericTargetProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * t + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := t + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin q → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        genericTargetPathAggregate b pm K) := by
    unfold genericTargetPathAggregate
    apply Finset.measurable_sum
    intro i hi
    apply Finset.measurable_sum
    intro j hj
    apply Finset.measurable_sum
    intro U hU
    exact (measurable_const.mul measurable_const).mul
      (heven (Fin.cons i (Fin.cons j U)))
  unfold genericTargetProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (genericTargetPathAggregate b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin q, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

lemma genericTargetSphere_integrable_aggregate_sum {n q t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin q → Fin n,
        (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ := normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (genericTargetSphereSymSliceMatrix f K U)
  have hgsum : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro K hK
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro U hU
    exact hquad K U
  have hscaled : Integrable (fun θ : Fin n → ℝ => a ^ 2 * g θ)
      (sphereLaw n) := hgsum.const_mul (a ^ 2)
  have hpoint :
      (fun θ : Fin n → ℝ =>
        ∑ K : Fin q → Fin n,
          (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
            (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (genericTargetPathAggregate_projPerp_sq_le_aggregate f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin q → Fin n,
        (genericTargetPathAggregate (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin q → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          genericTargetPathAggregate (barycenter (q + 2 * t + 2) f) pm K) := by
      unfold genericTargetPathAggregate
      apply Finset.measurable_sum
      intro i hi
      apply Finset.measurable_sum
      intro j hj
      apply Finset.measurable_sum
      intro U hU
      exact (measurable_const.mul measurable_const).mul
        (heven (Fin.cons i (Fin.cons j U)))
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 4000000 in
lemma lintegral_genericTargetProjectionForm_sphere_le {n q t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial q : ℝ)⁻¹ *
          (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (2 * hsNormSqBarycenter (q + 2 * t + 2) f +
              ((q + 2 * t : ℕ) : ℝ) ^ 2 *
                hsNormSqBarycenter (q + 2 * t) f))) := by
  classical
  let c : ℝ := (Nat.factorial q : ℝ)⁻¹ *
    (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
    (genericTargetFallingFactor q t) ^ 2 *
    (normalEvenHermiteCoeff (t + 1)) ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (genericTargetSphereSymSliceMatrix f K U)
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro K hK
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro U hU
    exact hquad K U
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact genericTargetProjectionForm_projPerp_le_aggregate f θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * hsNormSqBarycenter (q + 2 * t + 2) f +
            ((q + 2 * t : ℕ) : ℝ) ^ 2 *
              hsNormSqBarycenter (q + 2 * t) f))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      dsimp [g]
      exact genericTargetSphere_integral_quadratic_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial q : ℝ)⁻¹ *
          (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (2 * hsNormSqBarycenter (q + 2 * t + 2) f +
              ((q + 2 * t : ℕ) : ℝ) ^ 2 *
                hsNormSqBarycenter (q + 2 * t) f))) := rfl

lemma lintegral_genericTargetProjectionForm_frame_eq_sphere {m n q t : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∫⁻ A, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (A.transpose * A)) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f) Pm)) :=
    (measurable_genericTargetProjectionForm
      (barycenter (q + 2 * t + 2) f)).ennreal_ofReal
  exact lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma lintegral_genericTargetProjectionForm_frame_le {m n q t : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ A, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (A.transpose * A)) ∂ν ≤
      ENNReal.ofReal
        ((Nat.factorial q : ℝ)⁻¹ *
          (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (2 * hsNormSqBarycenter (q + 2 * t + 2) f +
              ((q + 2 * t : ℕ) : ℝ) ^ 2 *
                hsNormSqBarycenter (q + 2 * t) f))) := by
  rw [lintegral_genericTargetProjectionForm_frame_eq_sphere hmn ν hν f]
  exact lintegral_genericTargetProjectionForm_sphere_le
    (by omega) f hf hhom r

lemma lintegral_levelProjL2_generic_even_frame_eq_sphere {m n q t : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) q
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f) Pm)) :=
    (measurable_genericTargetProjectionForm
      (barycenter (q + 2 * t + 2) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) q
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2) =
        ENNReal.ofReal (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_generic_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (q := q) (t := t) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) q
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

/-- The constant in `lintegral_levelProjL2_generic_even_frame_le`:
`(c · normalEvenHermiteCoeff (t + 1))² / q! · (2 (q + 2t + 2)! + (q + 2t)² (q + 2t)!)`, where
`c = genericTargetFallingFactor q t / (q + 2t + 2)!` is the coefficient in
`genericTargetProjectionForm`. -/
def genericTargetLowerConst (q t : ℕ) : ℝ :=
  (Nat.factorial q : ℝ)⁻¹ *
    (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
    (genericTargetFallingFactor q t) ^ 2 *
    (normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (q + 2 * t + 2) : ℝ) +
        ((q + 2 * t : ℕ) : ℝ) ^ 2 *
          (Nat.factorial (q + 2 * t) : ℝ))

/-- Under a uniform frame law, the squared level-`q` norm of the restricted
level-`(q + 2 * t + 2)` Hermite part of `f` is a.e. measurable in the frame. It is used in the
level decomposition of `UniqueGames.EldanMoshkovitz.Concentration`. -/
lemma aemeasurable_levelProjL2_generic_even_frame {m n q t : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (‖levelProjL2 (n := m) q
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2)) ν := by
  have hform : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
          (A.transpose * A))) :=
    (measurable_genericTargetProjectionForm
      (barycenter (q + 2 * t + 2) f)).ennreal_ofReal.comp
      measurable_transpose_mul_self
  have hae : (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (‖levelProjL2 (n := m) q
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2)) =ᵐ[ν]
      (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (genericTargetProjectionForm (barycenter (q + 2 * t + 2) f)
            (A.transpose * A))) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hnorm :=
      norm_sq_levelProjL2_generic_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
        (q := q) (t := t) hmn A hA hθ hAθ f
    exact congrArg ENNReal.ofReal hnorm
  exact hform.aemeasurable.congr hae.symm

set_option maxHeartbeats 5000000 in
/-- Frame bound for one pair of levels: averaged over a uniform codimension-one frame law, the
squared level-`q` norm of the restricted level-`(q + 2 * t + 2)` Hermite part of a
zero-homogeneous `L²` function `f` is at most `genericTargetLowerConst q t / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_levelProjL2_generic_even_frame_le {m n q t : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) q
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (q + 2 * t + 2) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (genericTargetLowerConst q t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_generic_even_frame_eq_sphere
    (q := q) (t := t) hmn ν hν f
  rw [heq]
  refine (lintegral_genericTargetProjectionForm_sphere_le hn f hf hhom
    ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]
    exact mul_pos hnpos (by linarith)
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hA := hsNormSqBarycenter_le_factorial
    (k := q + 2 * t + 2) f hf
  have hB := hsNormSqBarycenter_le_factorial
    (k := q + 2 * t) f hf
  have hstep :
      2 * hsNormSqBarycenter (q + 2 * t + 2) f +
          ((q + 2 * t : ℕ) : ℝ) ^ 2 * hsNormSqBarycenter (q + 2 * t) f ≤
        (2 * (Nat.factorial (q + 2 * t + 2) : ℝ) +
          ((q + 2 * t : ℕ) : ℝ) ^ 2 *
            (Nat.factorial (q + 2 * t) : ℝ)) * N := by
    have hq : 0 ≤ ((q + 2 * t : ℕ) : ℝ) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (q + 2 * t + 2) f +
            ((q + 2 * t : ℕ) : ℝ) ^ 2 * hsNormSqBarycenter (q + 2 * t) f ≤
          2 * ((Nat.factorial (q + 2 * t + 2) : ℝ) * N) +
            ((q + 2 * t : ℕ) : ℝ) ^ 2 *
              ((Nat.factorial (q + 2 * t) : ℝ) * N) := by
        gcongr
      _ = (2 * (Nat.factorial (q + 2 * t + 2) : ℝ) +
          ((q + 2 * t : ℕ) : ℝ) ^ 2 *
            (Nat.factorial (q + 2 * t) : ℝ)) * N := by ring
  dsimp [genericTargetLowerConst]
  rw [hD]
  have hscale :
      0 ≤ (Nat.factorial q : ℝ)⁻¹ *
        (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
        (genericTargetFallingFactor q t) ^ 2 *
        (normalEvenHermiteCoeff (t + 1)) ^ 2 := by positivity
  have hmain :
      (Nat.factorial q : ℝ)⁻¹ *
          (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (D⁻¹ *
            (2 * hsNormSqBarycenter (q + 2 * t + 2) f +
              ((q + 2 * t : ℕ) : ℝ) ^ 2 *
                hsNormSqBarycenter (q + 2 * t) f)) ≤
        (Nat.factorial q : ℝ)⁻¹ *
          (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (D⁻¹ *
            ((2 * (Nat.factorial (q + 2 * t + 2) : ℝ) +
              ((q + 2 * t : ℕ) : ℝ) ^ 2 *
                (Nat.factorial (q + 2 * t) : ℝ)) * N)) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hDpos.le)) hscale
  calc
    _ ≤ (Nat.factorial q : ℝ)⁻¹ *
          (Nat.factorial (q + 2 * t + 2) : ℝ)⁻¹ ^ 2 *
          (genericTargetFallingFactor q t) ^ 2 *
          (normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (D⁻¹ *
            ((2 * (Nat.factorial (q + 2 * t + 2) : ℝ) +
              ((q + 2 * t : ℕ) : ℝ) ^ 2 *
                (Nat.factorial (q + 2 * t) : ℝ)) * N)) := hmain
    _ = _ := by
      rw [hN]
      ring

/-- The sum of `genericTargetLowerConst r t` over the lower levels `r < k` with `k + r` even,
where `k = r + 2 * t + 2`. -/
def genericTargetLowerAggregateConst (k : ℕ) : ℝ :=
  ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
    genericTargetLowerConst r ((k - r - 2) / 2)

set_option maxHeartbeats 16000000 in
/-- Lower-level bound for one source level `k`: the frame average of the summed squared level-`r`
norms, over the levels `r < k` with `k + r` even, is at most
`genericTargetLowerAggregateConst k / (n (n + 2)) · ‖f‖²`, for a zero-homogeneous `L²` function
`f` and a uniform codimension-one frame law. Each summand is the case `k = r + 2 * t + 2` of
`lintegral_levelProjL2_generic_even_frame_le`. -/
theorem lintegral_lower_level_generic_frame_le {m n k : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (genericTargetLowerAggregateConst k /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  classical
  let S : Finset ℕ := (Finset.range k).filter (fun r => Even (k + r))
  let D : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  let N : ℝ := ‖hf.toLp f‖ ^ 2
  have hn : 0 < n := by omega
  have hDpos : 0 < D := by
    dsimp [D]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hrel (r : ℕ) (hr : r ∈ S) :
      ∃ t : ℕ, k = r + 2 * t + 2 := by
    have hr' : r < k := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
    have hparity : Even (k + r) := (Finset.mem_filter.1 hr).2
    have hrle : r ≤ k := Nat.le_of_lt hr'
    have hsame : Even k ↔ Even r := Nat.even_add.1 hparity
    have hdiff : Even (k - r) := (Nat.even_sub hrle).2 hsame
    rcases hdiff with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      by_contra hzero
      have huzero : u = 0 := Nat.eq_zero_of_not_pos hzero
      subst u
      simp at hu
      omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu_pos)
    subst u
    refine ⟨t, ?_⟩
    omega
  have hmeas : ∀ r ∈ S, AEMeasurable
      (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) ν := by
    intro r hr
    rcases hrel r hr with ⟨t, hkt⟩
    have hform : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (genericTargetProjectionForm (barycenter (r + 2 * t + 2) f)
            (A.transpose * A))) :=
      (measurable_genericTargetProjectionForm
        (barycenter (r + 2 * t + 2) f)).ennreal_ofReal.comp
        measurable_transpose_mul_self
    have hae : (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) =ᵐ[ν]
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          ENNReal.ofReal
            (genericTargetProjectionForm (barycenter (r + 2 * t + 2) f)
              (A.transpose * A))) := by
      filter_upwards [hν.coisometry] with A hA
      obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
      have hnorm :=
        norm_sq_levelProjL2_generic_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
          (q := r) (t := t) hmn A hA hθ hAθ f
      simpa [hkt] using congrArg ENNReal.ofReal hnorm
    exact hform.aemeasurable.congr hae.symm
  have hbound (r : ℕ) (hr : r ∈ S) :
      ∫⁻ A, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν ≤
        ENNReal.ofReal (genericTargetLowerConst r
          ((k - r - 2) / 2) / D * N) := by
    rcases hrel r hr with ⟨t, hkt⟩
    have hhalf : (k - r - 2) / 2 = t := by omega
    have hgen := lintegral_levelProjL2_generic_even_frame_le
      (q := r) (t := t) hmn ν hν f hf hhom
    rw [← hkt] at hgen
    simpa [hhalf, D, N] using hgen
  have hsplit :
      ∫⁻ A, ∑ r ∈ S, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν =
        ∑ r ∈ S, ∫⁻ A, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν :=
    lintegral_finsetSum' S hmeas
  have hsum_enn (A : Matrix (Fin m) (Fin n) ℝ) :
      ENNReal.ofReal
          (∑ r ∈ S, ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) =
        ∑ r ∈ S, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r hr => sq_nonneg _)]
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν =
        ∑ r ∈ S, ∫⁻ A, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν := by
      calc
        _ = ∫⁻ A, ∑ r ∈ S, ENNReal.ofReal
            (‖levelProjL2 (n := m) r
              (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν := by
          apply lintegral_congr
          intro A
          rw [hsum_enn]
        _ = _ := hsplit
    _ ≤ ∑ r ∈ S, ENNReal.ofReal
        (genericTargetLowerConst r ((k - r - 2) / 2) / D * N) := by
      gcongr with r hr
      exact hbound r hr
    _ = ENNReal.ofReal (genericTargetLowerAggregateConst k / D * N) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        dsimp [genericTargetLowerAggregateConst, S]
        calc
          ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
              genericTargetLowerConst r ((k - r - 2) / 2) / D * N =
              (∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
                genericTargetLowerConst r ((k - r - 2) / 2) / D) * N := by
                rw [Finset.sum_mul]
          _ = (∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
                genericTargetLowerConst r ((k - r - 2) / 2)) / D * N := by
                rw [Finset.sum_div]
      · intro r hr
        have hnon : 0 ≤ genericTargetLowerConst r ((k - r - 2) / 2) := by
          unfold genericTargetLowerConst
          positivity
        positivity
    _ = ENNReal.ofReal (genericTargetLowerAggregateConst k /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      rfl

end
end UniqueGames.EldanMoshkovitz
