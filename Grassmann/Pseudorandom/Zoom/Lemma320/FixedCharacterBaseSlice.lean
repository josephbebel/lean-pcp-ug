import Grassmann.Pseudorandom.Zoom.Lemma320.PositiveSInductionStep

/-!
# The `s = 0` base case of Lemma 3.20

The `s = 0` base case of TR18-006 Lemma 3.20 for an arbitrary fixed character block, with the
paper's numerator `2^(4r^2)` and with the coarser displayed numerator `2^(6r^3)`. Combined
with the positive-`s` semi-diagonal recurrence, it gives Lemma 3.20 for every fixed-prefix
length (`lemma320SuccPrefixFunction_le_paper`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
The `s = 0` case of TR18-006 Lemma 3.20 for a nonempty fixed character block `A`, with the
coarser displayed `2^(6r^3)` numerator.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_succ_sq_le_final
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + ((p + 1) + q)) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + ((p + 1) + q)) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : Fin (p + 1) → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (zoomLevel (t + ((p + 1) + q)) n F) (Fin.append A T) x) ^ 2) ≤
      (((2 : ℝ) ^ (6 * (t + ((p + 1) + q)) * (t + ((p + 1) + q)) *
            (t + ((p + 1) + q))) * eps) /
        (2 : ℝ) ^ ((t + 2 * (p + 1) + q) * ((t + ((p + 1) + q)) + n))) := by
  have hbase :=
    avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_succ_sq_le_paper
      B hB hF hpr h01 A
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hconst :
      (2 : ℝ) ^ (4 * (t + ((p + 1) + q)) * (t + ((p + 1) + q))) ≤
        (2 : ℝ) ^ (6 * (t + ((p + 1) + q)) * (t + ((p + 1) + q)) *
          (t + ((p + 1) + q))) := by
    simpa [Nat.zero_mul, Nat.zero_add] using
      lemma320_constant_le_final 0 (t + ((p + 1) + q))
        (Nat.zero_le (t + ((p + 1) + q)))
  have hnum :
      (2 : ℝ) ^ (4 * (t + ((p + 1) + q)) * (t + ((p + 1) + q))) * eps ≤
        (2 : ℝ) ^ (6 * (t + ((p + 1) + q)) * (t + ((p + 1) + q)) *
          (t + ((p + 1) + q))) * eps := by
    exact mul_le_mul_of_nonneg_right hconst heps_nonneg
  exact hbase.trans
    (div_le_div_of_nonneg_right hnum (by positivity))

/--
The `s = 0` base case of TR18-006 Lemma 3.20, for an arbitrary fixed character block.

The case `p = 0` is the prefix-Parseval bound. The case of positive `p` is
`avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_succ_sq_le_paper`, which reduces to
Lemma 3.19 after moving the fixed block to the front.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_sq_le_paper
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : t + (p + q) < t + (p + q) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + (p + q)) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + (p + q)) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : Fin p → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (zoomLevel (t + (p + q)) n F) (Fin.append A T) x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (t + (p + q)) * (t + (p + q))) * eps) /
        (2 : ℝ) ^ ((t + 2 * p + q) * ((t + (p + q)) + n))) := by
  cases p with
  | zero =>
      have hbase :=
        avg_sum_prefixFourierCoefficientFunction_zoomLevel_p0_sq_le_j0_paper
          (t := t) (q := 0 + q) (n := n) (F := F) (eps := eps)
          hrn B hB hF hpr h01
      have hleft :
          Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ T : Fin q → V,
                (prefixFourierCoefficientFunction B
                  (zoomLevel (t + (0 + q)) n F) (Fin.append A T) x) ^ 2) =
            Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ T : Fin (0 + q) → V,
                (prefixFourierCoefficientFunction B
                  (zoomLevel (t + (0 + q)) n F) T x) ^ 2) := by
        apply Probability.avg_eq_of_const
        intro x
        exact sum_finAppend_empty_left_eq_sum A
          (fun T => (prefixFourierCoefficientFunction B
            (zoomLevel (t + (0 + q)) n F) T x) ^ 2)
      rw [hleft]
      simpa [Nat.zero_mul, Nat.zero_add] using hbase
  | succ p =>
      simpa [Nat.succ_eq_add_one] using
        (avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_succ_sq_le_paper
          (t := t) (p := p) (q := q) (n := n) B hB hF hpr h01 A)

/--
The `s = 0` base case of TR18-006 Lemma 3.20 with the coarser displayed `2^(6r^3)` numerator.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_sq_le_final
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : t + (p + q) < t + (p + q) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + (p + q)) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + (p + q)) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : Fin p → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (zoomLevel (t + (p + q)) n F) (Fin.append A T) x) ^ 2) ≤
      (((2 : ℝ) ^ (6 * (t + (p + q)) * (t + (p + q)) * (t + (p + q))) * eps) /
        (2 : ℝ) ^ ((t + 2 * p + q) * ((t + (p + q)) + n))) := by
  cases p with
  | zero =>
      have hbase :=
        avg_sum_prefixFourierCoefficientFunction_zoomLevel_p0_sq_le_final
          (t := t) (q := 0 + q) (n := n) (F := F) (eps := eps)
          hrn B hB hF hpr h01
      have hleft :
          Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ T : Fin q → V,
                (prefixFourierCoefficientFunction B
                  (zoomLevel (t + (0 + q)) n F) (Fin.append A T) x) ^ 2) =
            Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ T : Fin (0 + q) → V,
                (prefixFourierCoefficientFunction B
                  (zoomLevel (t + (0 + q)) n F) T x) ^ 2) := by
        apply Probability.avg_eq_of_const
        intro x
        exact sum_finAppend_empty_left_eq_sum A
          (fun T => (prefixFourierCoefficientFunction B
            (zoomLevel (t + (0 + q)) n F) T x) ^ 2)
      rw [hleft]
      simpa [Nat.zero_mul, Nat.zero_add] using hbase
  | succ p =>
      simpa [Nat.succ_eq_add_one] using
        (avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_succ_sq_le_final
          (t := t) (p := p) (q := q) (n := n) B hB hF hpr h01 A)

/--
The `s = 0` base case of TR18-006 Lemma 3.20, stated with `lemma320RestrictedFourierMass` and
`lemma320PaperBound` as in the induction step.
-/
theorem lemma320RestrictedFourierMass_zoomLevel_s0_le_paper
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : t + (p + q) < t + (p + q) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + (p + q)) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + (p + q)) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : Fin p → V) :
    lemma320RestrictedFourierMass B (zoomLevel (t + (p + q)) n F) A ≤
      lemma320PaperBound 0 (t + (p + q))
        ((t + 2 * p + q) * ((t + (p + q)) + n)) eps := by
  have hbase :=
    avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_sq_le_paper
      hrn B hB hF hpr h01 A
  simpa [lemma320RestrictedFourierMass, lemma320PaperBound, Nat.zero_mul, Nat.zero_add]
    using hbase

/--
The `s = 0` base case of Lemma 3.20 with an empty fixed prefix, in the form used by the
positive-`s` induction. This is the Fourier mass of
`lemma320RestrictedFourierMass_zoomLevel_s0_le_paper`, transported across the `0 + r` rank
convention and the empty append.
-/
theorem lemma320RestrictedFourierMass_zoomLevel_s0_emptyPrefix_le_paper
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : 0 + (t + (p + q)) < (0 + (t + (p + q))) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((0 + (t + (p + q))) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (0 + (t + (p + q))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : HVertex (Fin 0) V) (A : Fin p → V) :
    lemma320RestrictedFourierMass B
        (fun z : HVertex (Fin (t + (p + q))) V =>
          zoomLevel (0 + (t + (p + q))) n F (Fin.append P z)) A ≤
      lemma320PaperBound 0 (0 + (t + (p + q)))
        ((t + 2 * p + q) * ((0 + (t + (p + q))) + n)) eps := by
  let r : ℕ := t + (p + q)
  let hlen : r + n = (0 + r) + n := by omega
  have hbase := lemma320RestrictedFourierMass_zoomLevel_s0_le_paper
    (t := t) (p := p) (q := q) (n := n) (by simpa using hrn) B hB
    (recastTupleFunction_basisInvariant hlen hF)
    (by simpa [r] using HPseudorandom.recastTupleFunction hlen hpr)
    (by
      intro x
      exact h01 (finTupleCast hlen x))
    A
  have hfun := zoomLevel_recast_emptyPrefix_eq (r := r) (n := n) F P
  rw [hfun] at hbase
  simpa [r] using hbase

/--
The `s = 1` instance of TR18-006 Lemma 3.20.

After fixing one character `a0`, the restricted Fourier mass at rank `(t + p + q) + 1` satisfies
the paper's `s = 1` bound. The proof is the strengthened semi-diagonal induction step with both
recursive `s = 0` calls discharged by
`lemma320RestrictedFourierMass_zoomLevel_s0_emptyPrefix_le_paper`.
-/
theorem lemma320_zoomLevel_one_cons_append_sq_le_paper
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : (0 + (t + (p + q))) + 1 < ((0 + (t + (p + q))) + 1) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((0 + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((0 + (t + (p + q))) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a0 : V) (A : Fin p → V) :
    let aEmpty : HVertex (Fin 0) V := fun i => Fin.elim0 i
    lemma320RestrictedFourierMass B
        (fun z : HVertex (Fin (t + (p + q))) V =>
          zoomLevel ((0 + (t + (p + q))) + 1) n F
            (Fin.cons a0 (Fin.append aEmpty z))) A ≤
      lemma320PaperBound (0 + 1) ((0 + (t + (p + q))) + 1)
        ((t + 2 * p + q) * (((0 + (t + (p + q))) + 1) + n)) eps := by
  classical
  intro aEmpty
  let r : ℕ := t + (p + q)
  have heps : 0 ≤ eps := HPseudorandom.eps_nonneg_of_zero_or_one hpr h01
  have hlower :
      lemma320RestrictedFourierMass B
          (fun z : HVertex (Fin (t + (p + q))) V =>
            zoomLevel (0 + (t + (p + q))) n (consZoomRestriction F a0)
              (Fin.append aEmpty z)) A ≤
        lemma320PaperBound 0 (0 + (t + (p + q)))
          ((t + 2 * p + q) * ((0 + (t + (p + q))) + n)) eps := by
    apply lemma320RestrictedFourierMass_zoomLevel_s0_emptyPrefix_le_paper
    · omega
    · exact hB
    · exact consZoomRestriction_basisInvariant hF a0
    · exact HPseudorandom.consZoomRestriction_succ
        (r := 0 + (t + (p + q))) (n := n) hpr a0
    · intro x
      exact consZoomRestriction_eq_zero_or_one h01 a0 x
  have havoid :
      ∀ (M : FullRowRankMap (Fin (0 + (t + (p + q))))
            (Fin ((0 + (t + (p + q))) + 1)))
          (hM : M ∈ fullRowRankMapsAvoidingFirstBasisVector (0 + (t + (p + q)))
            (0 + (t + (p + q)))),
        lemma320RestrictedFourierMass B
            (fun z : HVertex (Fin (t + (p + q))) V =>
              zoomLevel (0 + (t + (p + q)))
                ((((0 + (t + (p + q))) + 1) + n) - (0 + (t + (p + q))))
                (recastTupleFunction
                  (Nat.add_sub_of_le
                    (by omega : 0 + (t + (p + q)) ≤
                      ((0 + (t + (p + q))) + 1) + n)) F)
                (Fin.append
                  (fun i : Fin 0 =>
                    (semiDiagonalRow M.rowSpace
                        (by simpa using FullRowRankMap.finrank_rowSpace M)
                        ((mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM))
                        (Fin.castAdd (t + (p + q)) i) 0) • a0 + aEmpty i)
                  z)) A ≤
          lemma320PaperBound 0 (0 + (t + (p + q)))
            ((t + 2 * p + q) * ((0 + (t + (p + q))) + n)) eps := by
    intro M hM
    let n' : ℕ := (((0 + r) + 1) + n) - (0 + r)
    let hlen : (0 + r) + n' = ((0 + r) + 1) + n := by
      dsimp [n']
      omega
    let P : HVertex (Fin 0) V := fun i =>
      (semiDiagonalRow M.rowSpace
          (by simpa using FullRowRankMap.finrank_rowSpace M)
          ((mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM))
          (Fin.castAdd (t + (p + q)) i) 0) • a0 + aEmpty i
    have hbase :
        lemma320RestrictedFourierMass B
            (fun z : HVertex (Fin (t + (p + q))) V =>
              zoomLevel (0 + (t + (p + q))) n'
                (recastTupleFunction hlen F) (Fin.append P z)) A ≤
          lemma320PaperBound 0 (0 + (t + (p + q)))
            ((t + 2 * p + q) * ((0 + (t + (p + q))) + n')) eps := by
      apply lemma320RestrictedFourierMass_zoomLevel_s0_emptyPrefix_le_paper
      · dsimp [n', r]
        omega
      · exact hB
      · exact recastTupleFunction_basisInvariant hlen hF
      · exact (HPseudorandom.recastTupleFunction hlen hpr).mono_rank (by omega)
      · intro x
        exact h01 (finTupleCast hlen x)
    have hdenom :
        (t + 2 * p + q) * ((0 + (t + (p + q))) + n) ≤
          (t + 2 * p + q) * ((0 + (t + (p + q))) + n') := by
      apply Nat.mul_le_mul_left
      dsimp [n', r]
      omega
    have hweaken :=
      lemma320PaperBound_anti_denom 0 (0 + (t + (p + q))) hdenom heps
    exact hbase.trans hweaken
  exact lemma320_zoomLevel_succ_cons_append_sq_le_paper_step_semidiagonal_of_shorter_ambient
    (s := 0) (t := t) (p := p) (q := q) (n := n) B hF a0 aEmpty A heps
    hlower havoid

/--
TR18-006 Lemma 3.20 for a fixed prefix of any length `s + 1`.

The proof is induction on `s`, from the `s = 1` instance
`lemma320_zoomLevel_one_cons_append_sq_le_paper` and the positive-`s` semi-diagonal recurrence.
The fixed prefix is written in cons form `a0 :: a`, as in the recurrence.
-/
theorem lemma320SuccPrefixFunction_le_paper
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : (s + (t + (p + q))) + 1 < ((s + (t + (p + q))) + 1) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((s + (t + (p + q))) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a0 : V) (a : HVertex (Fin s) V)
    (A : Fin p → V) :
    lemma320RestrictedFourierMass B (lemma320SuccPrefixFunction F a0 a) A ≤
      lemma320PaperBound (s + 1) ((s + (t + (p + q))) + 1)
        (lemma320PaperDenom s t p q n) eps := by
  classical
  induction s generalizing t p q n a0 with
  | zero =>
      have ha : a = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      subst a
      exact lemma320_zoomLevel_one_cons_append_sq_le_paper
        (t := t) (p := p) (q := q) (n := n) hrn B hB hF hpr h01 a0 A
  | succ s ih =>
      let m : ℕ := t + (p + q)
      have heps : 0 ≤ eps := HPseudorandom.eps_nonneg_of_zero_or_one hpr h01
      refine
        (lemma320_zoomLevel_succ_cons_append_sq_le_paper_step_semidiagonal_of_shorter_ambient
          (s := s + 1) (t := t) (p := p) (q := q) (n := n)
          B hF a0 a A heps ?_ ?_)
      · let lowerF : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ :=
          recastTupleFunction
            (by omega : ((s + (t + (p + q))) + 1) + n =
              ((s + 1) + (t + (p + q))) + n)
            (consZoomRestriction F a0)
        have hprLower : HPseudorandom lowerF ((s + (t + (p + q))) + 1) eps := by
          dsimp [lowerF]
          exact HPseudorandom.recastTupleFunction
            (by omega : ((s + (t + (p + q))) + 1) + n =
              ((s + 1) + (t + (p + q))) + n)
            (by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                (HPseudorandom.consZoomRestriction_succ
                  (r := (s + 1) + (t + (p + q))) (n := n) hpr a0))
        have hIH := ih (t := t) (p := p) (q := q) (n := n) (a0 := a 0)
          (hrn := by omega) (F := lowerF)
          (hF := recastTupleFunction_basisInvariant
            (by omega : ((s + (t + (p + q))) + 1) + n =
              ((s + 1) + (t + (p + q))) + n)
            (consZoomRestriction_basisInvariant hF a0))
          (hpr := hprLower)
          (h01 := by
            intro x
            exact consZoomRestriction_eq_zero_or_one h01 a0
              (finTupleCast
                (by omega : ((s + (t + (p + q))) + 1) + n =
                  ((s + 1) + (t + (p + q))) + n)
                x))
          (Fin.tail a) A
        have hfun :=
          lemma320SuccPrefixFunction_recast_tail_eq_append
            (s := s) (t := t) (p := p) (q := q) (n := n)
            (F := consZoomRestriction F a0) a
        rw [hfun] at hIH
        simpa [lowerF, lemma320SuccPrefixFunction, lemma320PaperDenom, m,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hIH
      · intro M hM
        let n' : ℕ := ((((s + 1) + m) + 1) + n) - ((s + 1) + m)
        let hlen : ((s + 1) + m) + n' = (((s + 1) + m) + 1) + n := by
          dsimp [n']
          omega
        let P : HVertex (Fin (s + 1)) V := fun i =>
          (semiDiagonalRow M.rowSpace
              (by simpa using FullRowRankMap.finrank_rowSpace M)
              ((mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM))
              (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i
        let avoidF : HVertex (Fin (((s + (t + (p + q))) + 1) + n')) V → ℝ :=
          recastTupleFunction
            (by omega : ((s + (t + (p + q))) + 1) + n' = ((s + 1) + m) + n')
            (recastTupleFunction hlen F)
        have hprAvoid : HPseudorandom avoidF ((s + (t + (p + q))) + 1) eps := by
          dsimp [avoidF]
          exact (HPseudorandom.recastTupleFunction
            (by omega : ((s + (t + (p + q))) + 1) + n' = ((s + 1) + m) + n')
            ((HPseudorandom.recastTupleFunction hlen hpr).mono_rank (by omega)))
        have hbase := ih (t := t) (p := p) (q := q) (n := n') (a0 := P 0)
          (hrn := by dsimp [n', m]; omega) (F := avoidF)
          (hF := by
            dsimp [avoidF]
            exact recastTupleFunction_basisInvariant
              (by omega : ((s + (t + (p + q))) + 1) + n' = ((s + 1) + m) + n')
              (recastTupleFunction_basisInvariant hlen hF))
          (hpr := hprAvoid)
          (h01 := by
            intro x
            dsimp [avoidF]
            exact h01 (finTupleCast hlen
              (finTupleCast
                (by omega : ((s + (t + (p + q))) + 1) + n' = ((s + 1) + m) + n')
                x)))
          (Fin.tail P) A
        have hfun :=
          lemma320SuccPrefixFunction_recast_tail_eq_append
            (s := s) (t := t) (p := p) (q := q) (n := n')
            (F := recastTupleFunction hlen F) P
        rw [hfun] at hbase
        have hdenom :
            lemma320PaperDenom s t p q n ≤ lemma320PaperDenom s t p q n' := by
          dsimp [lemma320PaperDenom]
          apply Nat.mul_le_mul_left
          dsimp [n', m]
          omega
        have hweaken :=
          lemma320PaperBound_anti_denom (s + 1) ((s + (t + (p + q))) + 1)
            hdenom heps
        exact hbase.trans (by
          simpa [lemma320PaperDenom, m, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hweaken)

end Grassmann.Pseudorandom
