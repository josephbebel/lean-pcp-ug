import Slice.SymmetricGroup.Gram.SupportOperator

/-!
# The conditional-mean operator as a kernel on coefficients

This file computes the frame pairing `coefficientFramePairing a b` of two coordinate symmetric
arrays as a kernel: the sum of `a S T · b U W` over pairs with the same source and target supports,
weighted by `matchingSubsetKernel` of the common pair support `Q`, the sum of
`(n - 2d + |C|)!` over all submatchings `C ⊆ Q` (`coefficientFramePairing_eq_support_kernel`). The
key counting step is `matching_subset_weighted_average`: averaging over ordered prefixes with
weight `1/s!` counts every submatching once.

For a normalized array `a`, the conditional means of `f = coefficientRepresentation a` are given
by this kernel (`normalized_conditionalMean_eq_support_kernel`):
`E[f | π(S) = T] = d! ∑_σ a(S, σT) · matchingSubsetKernel(Q_σ) / (n-d)!`, where `Q_σ` is the common
pair support of `(S, T)` and `(S, σT)`, of size the number of fixed points of `σ`
(`card_pairSupport_inter_reindex`). The kernel is at least `(n-d)!` on the diagonal
(`factorial_le_matchingSubsetKernel_diagonal`) and decays like `(n-2d+1)^(-(d - |Q|))`
(`matchingSubsetKernel_div_factorial_le`); `Slice.SymmetricGroup.Gram.Inverse` inverts it.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
noncomputable section

/-- Two completions `(R, I)` and `(R, U)` of the same prefix have equal images if and only if the
tails `I` and `U` have equal images. -/
theorem coefficientRestrictionTuple_image_eq_iff {s t n : ℕ}
    (R : OrderedTuple s n) (I U : OrderedTuple t (n - s)) :
    univ.image (coefficientRestrictionTuple R I).val =
        univ.image (coefficientRestrictionTuple R U).val ↔
      univ.image I.val = univ.image U.val := by
  classical
  have hforward (I U : OrderedTuple t (n - s))
      (h : univ.image (coefficientRestrictionTuple R I).val =
        univ.image (coefficientRestrictionTuple R U).val) :
      univ.image I.val ⊆ univ.image U.val := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hmem : orderedTupleEmbeddingComplement ⟨R.val, R.property⟩ (I.val i) ∈
        univ.image (coefficientRestrictionTuple R U).val := by
      rw [← h]
      refine mem_image.mpr ⟨Fin.natAdd s i, mem_univ _, ?_⟩
      simp only [coefficientRestrictionTuple, orderedTupleAppend, Fin.append_right]
    obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
    revert heq
    refine Fin.addCases ?_ ?_ j
    · intro r heq
      simp only [coefficientRestrictionTuple, orderedTupleAppend, Fin.append_left] at heq
      have hbad := orderedTupleEmbeddingComplement_mem ⟨R.val, R.property⟩ (I.val i)
      exact False.elim (hbad (mem_image.mpr ⟨r, mem_univ _, heq⟩))
    · intro r heq
      simp only [coefficientRestrictionTuple, orderedTupleAppend, Fin.append_right] at heq
      have hval : U.val r = I.val i :=
        (orderedTupleEmbeddingComplement ⟨R.val, R.property⟩).injective heq
      exact mem_image.mpr ⟨r, mem_univ _, hval⟩
  constructor
  · intro h
    exact Subset.antisymm (hforward I U h) (hforward U I h.symm)
  · intro h
    apply (orderedTuple_image_eq_iff (coefficientRestrictionTuple R I)
      (coefficientRestrictionTuple R U)).mp
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro r
      refine mem_image.mpr ⟨Fin.castAdd t r, mem_univ _, ?_⟩
      simp only [coefficientRestrictionTuple, orderedTupleAppend, Fin.append_left]
    · intro r
      have hm : I.val r ∈ univ.image U.val := h ▸ mem_image.mpr ⟨r, mem_univ _, rfl⟩
      obtain ⟨j, hj, hjv⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨Fin.natAdd s j, mem_univ _, ?_⟩
      simpa only [coefficientRestrictionTuple, orderedTupleAppend, Fin.append_right] using
        congrArg (orderedTupleEmbeddingComplement ⟨R.val, R.property⟩) hjv

/-- For coordinate symmetric `a`, `b` and a prefix `(R, V)` of length `s`, the sum of
`a S T · b U W`
over pairs whose pair supports contain that of `(R, V)` and which have equal source and target
images equals `((s+t)_s)²` times the frame block of `(R, V)`: the sum over tail supports `(A, B)` of
the products of support-fiber sums of the restrictions of `a` and `b`. -/
theorem support_prefix_sum_eq_frame_block {s t n : ℕ}
    (a b : CoefficientArray (s + t) n) (ha : IsCoordinateSymmetric a)
    (hb : IsCoordinateSymmetric b) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s + t) n, ∑ T : OrderedTuple (s + t) n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        ∑ U : OrderedTuple (s + t) n, ∑ W : OrderedTuple (s + t) n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then
            (if univ.image S.val = univ.image U.val ∧ univ.image T.val = univ.image W.val
              then a S T * b U W else 0) else 0 else 0) =
      (((s + t).descFactorial s : ℝ) ^ 2) *
        ∑ A : Finset (Fin (n - s)), ∑ B : Finset (Fin (n - s)),
          (∑ I : OrderedTuple t (n - s), ∑ J : OrderedTuple t (n - s),
            if univ.image I.val = A ∧ univ.image J.val = B then coefficientRestriction a R V I J else 0) *
          (∑ U : OrderedTuple t (n - s), ∑ W : OrderedTuple t (n - s),
            if univ.image U.val = A ∧ univ.image W.val = B then coefficientRestriction b R V U W else 0) := by
  classical
  have himg (σ : Equiv.Perm (Fin (s + t))) (S : OrderedTuple (s + t) n) :
      univ.image (orderedTupleReindex σ S).val = univ.image S.val := by
    ext x
    simp only [mem_image, mem_univ, true_and, orderedTupleReindex, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩
  let G := fun S T U W : OrderedTuple (s + t) n =>
    if univ.image S.val = univ.image U.val ∧ univ.image T.val = univ.image W.val
      then a S T * b U W else 0
  have hleft : ∀ σ S T U W,
      G (orderedTupleReindex σ S) (orderedTupleReindex σ T) U W = G S T U W := by
    intro σ S T U W
    simp only [G, himg, ha σ S T]
  have hright : ∀ σ S T U W,
      G S T (orderedTupleReindex σ U) (orderedTupleReindex σ W) = G S T U W := by
    intro σ S T U W
    simp only [G, himg, hb σ U W]
  have hcut := sum_pairSupport_joint_prefix_reindex G hleft hright R V
  have hregroup {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
      (g : X → Y) (f h : X → ℝ) :
      (∑ z : Y, (∑ x : X, if g x = z then f x else 0) *
        (∑ y : X, if g y = z then h y else 0)) =
        ∑ x : X, ∑ y : X, if g x = g y then f x * h y else 0 := by
    have hs :
        (∑ x : X, f x*∑ y : X, if g y = g x then h y else 0) =
          ∑ z : Y, (∑ x : X, if g x = z then f x else 0) *
            (∑ y : X, if g y = z then h y else 0) := by
      rw [← sum_fiberwise univ g (fun x => f x*∑ y : X, if g y = g x then h y else 0)]
      apply sum_congr rfl
      intro z hz
      rw [sum_filter]
      calc
        _ = ∑ x : X, (if g x = z then f x else 0) *
            (∑ y : X, if g y = z then h y else 0) := by
          apply sum_congr rfl
          intro x hx
          by_cases hh : g x = z <;> simp [hh]
        _ = _ := by rw [← sum_mul]
    rw [← hs]
    simp only [mul_sum]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases hh : g x = g y <;> simp [hh, eq_comm]
  have htail :
      (∑ I : OrderedTuple t (n - s), ∑ J : OrderedTuple t (n - s),
        ∑ U : OrderedTuple t (n - s), ∑ W : OrderedTuple t (n - s),
          if univ.image I.val = univ.image U.val ∧ univ.image J.val = univ.image W.val
            then coefficientRestriction a R V I J * coefficientRestriction b R V U W else 0) =
        ∑ A : Finset (Fin (n - s)), ∑ B : Finset (Fin (n - s)),
          (∑ I : OrderedTuple t (n - s), ∑ J : OrderedTuple t (n - s),
            if univ.image I.val = A ∧ univ.image J.val = B then coefficientRestriction a R V I J else 0) *
          (∑ U : OrderedTuple t (n - s), ∑ W : OrderedTuple t (n - s),
            if univ.image U.val = A ∧ univ.image W.val = B then coefficientRestriction b R V U W else 0) := by
    symm
    simpa only [Fintype.sum_prod_type, Prod.mk.injEq] using
      hregroup (X := OrderedTuple t (n - s) × OrderedTuple t (n - s))
        (Y := Finset (Fin (n - s)) × Finset (Fin (n - s))) (fun IJ =>
        (univ.image IJ.1.val, univ.image IJ.2.val))
        (fun IJ => coefficientRestriction a R V IJ.1 IJ.2)
        (fun IJ => coefficientRestriction b R V IJ.1 IJ.2)
  simp only [G, coefficientRestrictionTuple_image_eq_iff] at hcut
  change _ = (((s + t).descFactorial s : ℝ) ^ 2) * _
  rw [← htail]
  simpa only [coefficientRestriction, pow_two] using hcut

/-- For `Q` contained in the pair support of `(S, T)` and any weight `w`, summing
`w s` over `s ≤ d` and ordered prefixes `(R, V)` of length `s` with pair support inside `Q`, with
weight `1/s!`, equals `∑_{C ⊆ Q} w |C|`. -/
theorem matching_subset_weighted_average {d n : ℕ} (S T : OrderedTuple d n)
    (Q : Finset (Fin (n * n))) (hQ : Q ⊆ orderedTuplePairSupport S T) (w : ℕ → ℝ) :
    (∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
      ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        if orderedTuplePairSupport R V ⊆ Q then w s.val else 0) =
      ∑ C ∈ Q.powerset, w C.card := by
  classical
  have haverage (C : Finset (Fin (n * n))) (hC : C ⊆ Q) :
      (∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if orderedTuplePairSupport R V = C then w s.val else 0) = w C.card := by
    have hCS : C ⊆ orderedTuplePairSupport S T := hC.trans hQ
    have hcard : C.card ≤ d := by
      have hh := card_le_card hCS
      simpa only [orderedTuplePairSupport_card] using hh
    let c : Fin (d + 1) := ⟨C.card, by omega⟩
    have hzero (s : Fin (d + 1)) (hs : s≠c) :
        (1/(s.val.factorial : ℝ)) *
          (∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
            if orderedTuplePairSupport R V = C then w s.val else 0) = 0 := by
      have hsum :
          (∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
            if orderedTuplePairSupport R V = C then w s.val else 0) = 0 := by
        apply sum_eq_zero
        intro R hR
        apply sum_eq_zero
        intro V hV
        apply ite_eq_right
        intro heq
        apply hs
        apply Fin.ext
        have hh := congrArg Finset.card heq
        simpa only [orderedTuplePairSupport_card, c] using hh
      rw [hsum, mul_zero]
    rw [sum_eq_single c]
    · obtain ⟨R, V, hRV⟩ := exists_orderedTuplePairSupport_eq_of_subset S T C hCS
      have hsum :
          (∑ R' : OrderedTuple c.val n, ∑ V' : OrderedTuple c.val n,
            if orderedTuplePairSupport R' V'=C then w c.val else 0) =
              (c.val.factorial : ℝ) * w c.val := by
        simpa only [hRV, c] using sum_ordered_pairSupport_fiber R V (w C.card)
      rw [hsum]
      have hf : (c.val.factorial : ℝ)≠0 := by positivity
      dsimp only [c]
      field_simp
    · intro s hs hsc
      exact hzero s hsc
    · intro hc
      exact False.elim (hc (mem_univ c))
  have hsplit (s : Fin (d + 1)) (R V : OrderedTuple s.val n) :
      (if orderedTuplePairSupport R V ⊆ Q then w s.val else 0) =
        ∑ C ∈ Q.powerset, if orderedTuplePairSupport R V = C then w s.val else 0 := by
    simp [eq_comm]
  have hmove (s : Fin (d + 1)) :
      (∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        ∑ C ∈ Q.powerset, if orderedTuplePairSupport R V = C then w s.val else 0) =
      ∑ C ∈ Q.powerset, ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        if orderedTuplePairSupport R V = C then w s.val else 0 := by
    calc
      _ = ∑ R : OrderedTuple s.val n, ∑ C ∈ Q.powerset, ∑ V : OrderedTuple s.val n,
          if orderedTuplePairSupport R V = C then w s.val else 0 := by
        apply sum_congr rfl
        intro R hR
        exact sum_comm
      _ = _ := sum_comm
  simp_rw [hsplit, hmove]
  calc
    _ = ∑ C ∈ Q.powerset, ∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if orderedTuplePairSupport R V = C then w s.val else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ = _ := sum_congr rfl (fun C hC => haverage C (mem_powerset.mp hC))

/-- The submatching kernel of a set `Q` of pairs: `∑_{C ⊆ Q} (n - (2d - |C|))!`. -/
def matchingSubsetKernel (d n : ℕ) (Q : Finset (Fin (n * n))) : ℝ :=
  ∑ C ∈ Q.powerset, (Nat.factorial (n - (d + d - C.card)) : ℝ)

/-- For coordinate symmetric `a`, `b`, the frame pairing equals the sum of `a S T · b U W` over
pairs
with equal source images and equal target images, weighted by the submatching kernel of the
intersection of their pair supports. -/
theorem coefficientFramePairing_eq_support_kernel {d n : ℕ}
    (a b : CoefficientArray d n) (ha : IsCoordinateSymmetric a) (hb : IsCoordinateSymmetric b) :
    coefficientFramePairing a b =
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
          (if univ.image S.val = univ.image U.val ∧ univ.image T.val = univ.image W.val
            then a S T * b U W else 0) *
          matchingSubsetKernel d n (orderedTuplePairSupport S T∩orderedTuplePairSupport U W) := by
  classical
  let X := (OrderedTuple d n × OrderedTuple d n) × (OrderedTuple d n × OrderedTuple d n)
  let Q : X → Finset (Fin (n * n)) := fun x =>
    orderedTuplePairSupport x.1.1 x.1.2∩orderedTuplePairSupport x.2.1 x.2.2
  let f : X → ℝ := fun x =>
    if univ.image x.1.1.val = univ.image x.2.1.val ∧ univ.image x.1.2.val = univ.image x.2.2.val
      then a x.1.1 x.1.2 * b x.2.1 x.2.2 else 0
  let w : ℕ → ℝ := fun s => Nat.factorial (n - (d + d - s))
  have hcastSym {p q : ℕ} (h : p = q) (a : CoefficientArray q n) (ha : IsCoordinateSymmetric a) :
      IsCoordinateSymmetric (fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)) := by
    cases h
    exact ha
  have htransport {p q s : ℕ} (h : p = q) (a b : CoefficientArray q n) (R V : OrderedTuple s n) :
      (∑ S : OrderedTuple p n, ∑ T : OrderedTuple p n,
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
          ∑ U : OrderedTuple p n, ∑ W : OrderedTuple p n,
            if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then
              (if univ.image S.val = univ.image U.val ∧ univ.image T.val = univ.image W.val
                then a (orderedTupleCast h S) (orderedTupleCast h T)*
                  b (orderedTupleCast h U) (orderedTupleCast h W) else 0) else 0 else 0) =
        ∑ S : OrderedTuple q n, ∑ T : OrderedTuple q n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
            ∑ U : OrderedTuple q n, ∑ W : OrderedTuple q n,
              if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then
                (if univ.image S.val = univ.image U.val ∧ univ.image T.val = univ.image W.val
                  then a S T * b U W else 0) else 0 else 0 := by
    cases h
    rfl
  have hblock (s : Fin (d + 1)) :
      let t := d - s.val
      let h : s.val + t = d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
      let a0 : CoefficientArray (s.val + t) n :=
        fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)
      let b0 : CoefficientArray (s.val + t) n :=
        fun S T => b (orderedTupleCast h S) (orderedTupleCast h T)
      (((s.val + t).descFactorial s.val : ℝ) ^ 2 *
        (Nat.factorial ((n - s.val) - (t + t)) : ℝ)/(s.val.factorial : ℝ)) *
        (∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          ∑ A : Finset (Fin (n - s.val)), ∑ B : Finset (Fin (n - s.val)),
            (∑ I : OrderedTuple t (n - s.val), ∑ J : OrderedTuple t (n - s.val),
              if univ.image I.val = A ∧ univ.image J.val = B then coefficientRestriction a0 R V I J else 0) *
            (∑ U : OrderedTuple t (n - s.val), ∑ W : OrderedTuple t (n - s.val),
              if univ.image U.val = A ∧ univ.image W.val = B then coefficientRestriction b0 R V U W else 0)) =
      (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          ∑ x : X, if orderedTuplePairSupport R V ⊆ Q x then w s.val * f x else 0 := by
    dsimp only
    let t := d - s.val
    let h : s.val + t = d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
    let a0 : CoefficientArray (s.val + t) n :=
      fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)
    let b0 : CoefficientArray (s.val + t) n :=
      fun S T => b (orderedTupleCast h S) (orderedTupleCast h T)
    have hcomponent (R V : OrderedTuple s.val n) :
        (∑ x : X, if orderedTuplePairSupport R V ⊆ Q x then f x else 0) =
          (((s.val + t).descFactorial s.val : ℝ) ^ 2) *
            ∑ A : Finset (Fin (n - s.val)), ∑ B : Finset (Fin (n - s.val)),
              (∑ I : OrderedTuple t (n - s.val), ∑ J : OrderedTuple t (n - s.val),
                if univ.image I.val = A ∧ univ.image J.val = B then coefficientRestriction a0 R V I J else 0) *
              (∑ U : OrderedTuple t (n - s.val), ∑ W : OrderedTuple t (n - s.val),
                if univ.image U.val = A ∧ univ.image W.val = B then coefficientRestriction b0 R V U W else 0) := by
      have hc := support_prefix_sum_eq_frame_block a0 b0 (hcastSym h a ha) (hcastSym h b hb) R V
      rw [htransport h a b R V] at hc
      simpa only [X, Q, f, Fintype.sum_prod_type, subset_inter_iff, ite_and,
        sum_ite_irrel, sum_const_zero] using hc
    have hfac : Nat.factorial ((n - s.val) - (t + t)) = Nat.factorial (n - (d + d - s.val)) := by
      congr 1
      omega
    have hterm (R V : OrderedTuple s.val n) :
        (∑ x : X, if orderedTuplePairSupport R V ⊆ Q x then w s.val * f x else 0) =
          w s.val*∑ x : X, if orderedTuplePairSupport R V ⊆ Q x then f x else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      by_cases hh : orderedTuplePairSupport R V ⊆ Q x <;> simp [hh]
    simp_rw [hterm, hcomponent]
    simp only [← mul_sum]
    change _ = (1/(s.val.factorial : ℝ)) *
      (w s.val * ((((s.val + t).descFactorial s.val : ℝ) ^ 2) * _))
    change _ = (1/(s.val.factorial : ℝ)) *
      ((Nat.factorial (n - (d + d - s.val)) : ℝ) * ((((s.val + t).descFactorial s.val : ℝ) ^ 2) * _))
    rw [← hfac]
    ring
  have hframe :
      coefficientFramePairing a b =
        ∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
          ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
            ∑ x : X, if orderedTuplePairSupport R V ⊆ Q x then w s.val * f x else 0 :=
    sum_congr rfl (fun s hs => hblock s)
  rw [hframe]
  have hswap :
      (∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          ∑ x : X, if orderedTuplePairSupport R V ⊆ Q x then w s.val * f x else 0) =
      ∑ x : X, ∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if orderedTuplePairSupport R V ⊆ Q x then w s.val * f x else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    rw [← mul_sum]
    congr 1
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro R hR
    exact sum_comm
  rw [hswap]
  have haverage (x : X) :
      (∑ s : Fin (d + 1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if orderedTuplePairSupport R V ⊆ Q x then w s.val * f x else 0) =
        f x * matchingSubsetKernel d n (Q x) := by
    have h := matching_subset_weighted_average x.1.1 x.1.2 (Q x)
      inter_subset_left (fun s => w s * f x)
    convert h using 1
    dsimp only [matchingSubsetKernel, w]
    rw [mul_sum]
    apply sum_congr rfl
    intro C hC
    ring
  simp_rw [haverage]
  simp only [X, Q, f, Fintype.sum_prod_type]

/-- For normalized `a`, the conditional mean of `coefficientRepresentation a` on `π(S) = T` is
`d! ∑_σ a(S, σT) · matchingSubsetKernel(Q_σ) / (n-d)!`, where `Q_σ` is the intersection of the
pair supports of `(S, T)` and `(S, σT)`. -/
theorem normalized_conditionalMean_eq_support_kernel {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) (S T : OrderedTuple d n) :
    permConditionalMeanArray d n (coefficientRepresentation a) S T =
      (Nat.factorial d : ℝ) *
        (∑ σ : Equiv.Perm (Fin d), a S (orderedTupleReindex σ T) *
          matchingSubsetKernel d n
            (orderedTuplePairSupport S T∩orderedTuplePairSupport S (orderedTupleReindex σ T))) /
        (Nat.factorial (n - d) : ℝ) := by
  classical
  let H : CoefficientArray d n := fun P Q =>
    ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
      (if univ.image P.val = univ.image U.val ∧ univ.image Q.val = univ.image W.val
        then a U W else 0) *
      matchingSubsetKernel d n (orderedTuplePairSupport P Q∩orderedTuplePairSupport U W)
  have himg (σ : Equiv.Perm (Fin d)) (P : OrderedTuple d n) :
      univ.image (orderedTupleReindex σ P).val = univ.image P.val := by
    ext x
    simp only [mem_image, mem_univ, true_and, orderedTupleReindex, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩
  have hH : IsCoordinateSymmetric H := by
    intro σ P Q
    dsimp only [H]
    simp only [himg, orderedTuplePairSupport_reindex]
  let c := coordinateSymmetrize (unitCoefficientArray S T)
  have hc : IsCoordinateSymmetric c := coordinateSymmetrize_isCoordinateSymmetric _
  have hkernel : coefficientFramePairing c a = coefficientPairing d n c H := by
    rw [coefficientFramePairing_eq_support_kernel c a hc
      (isCoordinateSymmetric_of_isNormalizedArray a ha)]
    simp only [coefficientPairing_apply, H, mul_sum]
    apply sum_congr rfl
    intro P hP
    apply sum_congr rfl
    intro Q hQ
    apply sum_congr rfl
    intro U hU
    apply sum_congr rfl
    intro W hW
    by_cases hh : univ.image P.val = univ.image U.val ∧ univ.image Q.val = univ.image W.val
    · simp only [ite_eq_left hh, mul_assoc]
    · simp only [ite_eq_right hh, mul_zero, zero_mul]
  let N : ℝ := Fintype.card (Equiv.Perm (Fin d))
  have hN : 0 < N := by dsimp [N]; positivity
  have hsympair : coefficientPairing d n c H = N * H S T := by
    rw [coefficientPairing_comm]
    change coefficientPairing d n H (coordinateSymmetrize (unitCoefficientArray S T))=_
    rw [coordinateSymmetrize_eq_sum, map_sum]
    simp_rw [coefficientPairing_coordinateReindexCoefficient_right]
    have hfix (σ : Equiv.Perm (Fin d)) : coordinateReindexCoefficient σ.symm H = H := by
      funext P Q
      exact hH σ.symm P Q
    simp_rw [hfix]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [coefficientPairing_comm, coefficientPairing_unitCoefficientArray_left]
  have hmoment : coefficientFramePairing c a =
      N*∑ π : Equiv.Perm (Fin n), permMonomial S T π * coefficientRepresentation a π := by
    rw [coefficientFramePairing_eq_moment c a hc ha]
    simp only [c, coefficientRepresentation_coordinateSymmetrize_eq,
      coefficientRepresentation_unitCoefficientArray, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
    rfl
  have hraw : (∑ π : Equiv.Perm (Fin n),
      permMonomial S T π * coefficientRepresentation a π) = H S T := by
    apply (mul_left_cancel₀ (ne_of_gt hN))
    calc
      _ = coefficientFramePairing c a := hmoment.symm
      _ = _ := hkernel.trans hsympair
  have hsub (P : OrderedTuple d n) (f : OrderedTuple d n → ℝ) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image P.val}, f U.val) =
        ∑ U : OrderedTuple d n, if univ.image U.val = univ.image P.val then f U else 0 := by
    have h :
        (∑ U ∈ univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i ∈ univ.image P.val), f U) =
          ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image P.val}, f U.val :=
      sum_subtype
      (p := fun U : OrderedTuple d n => ∀ i, U.val i ∈ univ.image P.val)
      (univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i ∈ univ.image P.val))
      (by intro U; simp) f
    rw [sum_filter] at h
    simp_rw [orderedTuple_image_eq_iff] at h
    exact h.symm
  let b : CoefficientArray d n := fun U W =>
    a U W * matchingSubsetKernel d n (orderedTuplePairSupport S T∩orderedTuplePairSupport U W)
  have hb : IsCoordinateSymmetric b := by
    intro σ U W
    simp only [b, (isCoordinateSymmetric_of_isNormalizedArray a ha) σ U W,
      orderedTuplePairSupport_reindex]
  have hinside : H S T =
      ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image S.val},
        ∑ W : {W : OrderedTuple d n // ∀ i, W.val i ∈ univ.image T.val}, b U.val W.val := by
    calc
      H S T = ∑ U : OrderedTuple d n,
          if univ.image U.val = univ.image S.val then
            ∑ W : OrderedTuple d n, if univ.image W.val = univ.image T.val then b U W else 0
          else 0 := by
        dsimp only [H]
        apply sum_congr rfl
        intro U hU
        by_cases hh : univ.image U.val = univ.image S.val
        · rw [ite_eq_left hh]
          apply sum_congr rfl
          intro W hW
          by_cases hk : univ.image W.val = univ.image T.val
          · rw [ite_eq_left ⟨hh.symm, hk.symm⟩, ite_eq_left hk]
          · rw [ite_eq_right (fun h => hk h.2.symm), ite_eq_right hk, zero_mul]
        · rw [ite_eq_right hh]
          apply sum_eq_zero
          intro W hW
          rw [ite_eq_right (fun h => hh h.1.symm), zero_mul]
      _ = ∑ U : OrderedTuple d n,
          if univ.image U.val = univ.image S.val then
            ∑ W : {W : OrderedTuple d n // ∀ i, W.val i ∈ univ.image T.val}, b U W.val
          else 0 := by
        apply sum_congr rfl
        intro U hU
        by_cases hh : univ.image U.val = univ.image S.val
        · rw [ite_eq_left hh, ite_eq_left hh]
          exact (hsub T (fun W => b U W)).symm
        · simp only [ite_eq_right hh]
      _ = _ := (hsub S (fun U =>
        ∑ W : {W : OrderedTuple d n // ∀ i, W.val i ∈ univ.image T.val}, b U W.val)).symm
  rw [sum_orderedTuple_image_fibers b hb S T] at hinside
  unfold permConditionalMeanArray
  rw [hraw, hinside]

/-- `matchingSubsetKernel d n Q = ∑_k (|Q| choose k) (n - (2d - k))!`. -/
theorem matchingSubsetKernel_eq_card_sum (d n : ℕ) (Q : Finset (Fin (n * n))) :
    matchingSubsetKernel d n Q =
      ∑ k ∈ range (Q.card + 1), (Q.card.choose k : ℝ) *
        (Nat.factorial (n - (d + d - k)) : ℝ) := by
  classical
  unfold matchingSubsetKernel
  rw [sum_powerset]
  apply sum_congr rfl
  intro k hk
  simpa only [nsmul_eq_mul] using
    sum_powersetCard k Q (fun j => (Nat.factorial (n - (d + d - j)) : ℝ))

/-- The pair supports of `(S, T)` and `(S, σT)` share exactly one pair for each fixed point
of `σ`. -/
theorem card_pairSupport_inter_reindex {d n : ℕ}
    (S T : OrderedTuple d n) (σ : Equiv.Perm (Fin d)) :
    (orderedTuplePairSupport S T∩orderedTuplePairSupport S (orderedTupleReindex σ T)).card =
      ((univ : Finset (Fin d)).filter (fun i => σ i = i)).card := by
  classical
  have heq :
      orderedTuplePairSupport S T∩orderedTuplePairSupport S (orderedTupleReindex σ T) =
        ((univ : Finset (Fin d)).filter (fun i => σ i = i)).image
          (fun i => pairCoordinate (S.val i) (T.val i)) := by
    ext q
    constructor
    · intro h
      obtain ⟨hS, hT⟩ := mem_inter.mp h
      obtain ⟨i, hi, hiq⟩ := mem_image.mp hS
      obtain ⟨j, hj, hjq⟩ := mem_image.mp hT
      have hp : (S.val i, T.val i) = (S.val j, T.val (σ j)) :=
        (finProdFinEquiv (m := n) (n := n)).injective (hiq.trans hjq.symm)
      have hij : i = j := S.property (congrArg Prod.fst hp)
      subst j
      have hfix : σ i = i := T.property (congrArg Prod.snd hp).symm
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hfix⟩, hiq⟩
    · intro h
      obtain ⟨i, hi, hiq⟩ := mem_image.mp h
      have hfix := (mem_filter.mp hi).2
      apply mem_inter.mpr
      constructor
      · exact mem_image.mpr ⟨i, mem_univ _, hiq⟩
      · refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
        simpa only [orderedTupleReindex, Function.comp_apply, hfix] using hiq
  rw [heq, card_image_of_injective _ (pairCoordinate_tuple_injective S T)]

/-- For `|Q| ≤ d`, `matchingSubsetKernel d n Q ≤ 2^|Q| (n - (2d - |Q|))!`. -/
theorem matchingSubsetKernel_le (d n : ℕ) (Q : Finset (Fin (n * n))) (hQ : Q.card ≤ d) :
    matchingSubsetKernel d n Q ≤
      (2 : ℝ)^Q.card * (Nat.factorial (n - (d + d - Q.card)) : ℝ) := by
  classical
  have hpoint (C : Finset (Fin (n * n))) (hC : C ∈ Q.powerset) :
      (Nat.factorial (n - (d + d - C.card)) : ℝ) ≤
        (Nat.factorial (n - (d + d - Q.card)) : ℝ) := by
    have hc := card_le_card (mem_powerset.mp hC)
    exact_mod_cast Nat.factorial_le (by omega : n - (d + d - C.card) ≤ n - (d + d - Q.card))
  have h := sum_le_sum hpoint
  simpa only [matchingSubsetKernel, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-- For `2d ≤ n` and `|Q| ≤ d`,
`matchingSubsetKernel d n Q / (n-d)! ≤ 2^|Q| / (n-2d+1)^(d-|Q|)`. -/
theorem matchingSubsetKernel_div_factorial_le {d n : ℕ} (hn : 2 * d ≤ n)
    (Q : Finset (Fin (n * n))) (hQ : Q.card ≤ d) :
    matchingSubsetKernel d n Q/(Nat.factorial (n - d) : ℝ) ≤
      (2 : ℝ)^Q.card / ((n - 2 * d + 1 : ℕ) : ℝ)^(d - Q.card) := by
  let q := Q.card
  let r := d - q
  let b := n - (d + d - q)
  let g := n - 2 * d + 1
  have hg : 0 < g := by dsimp [g]; omega
  have hbg : g ≤ b + 1 := by dsimp [g, b, q]; omega
  have hsum : b + r = n - d := by dsimp [b, r, q]; omega
  have hnat : Nat.factorial b * g^r ≤ Nat.factorial (n - d) := by
    calc
      _ ≤ Nat.factorial b * (b + 1)^r := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hbg r)
      _ ≤ Nat.factorial (b + r) := Nat.factorial_mul_pow_le_factorial
      _ = _ := by rw [hsum]
  have hcast : (Nat.factorial b : ℝ) * (g : ℝ)^r ≤ (Nat.factorial (n - d) : ℝ) := by
    exact_mod_cast hnat
  have hC : (0 : ℝ) < Nat.factorial (n - d) := by positivity
  have hG : (0 : ℝ) < (g : ℝ)^r := pow_pos (by exact_mod_cast hg) _
  change matchingSubsetKernel d n Q/(Nat.factorial (n - d) : ℝ) ≤
    (2 : ℝ)^q/(g : ℝ)^r
  apply (div_le_div_iff₀ hC hG).mpr
  calc
    _ ≤ ((2 : ℝ)^q * (Nat.factorial b : ℝ)) * (g : ℝ)^r :=
      mul_le_mul_of_nonneg_right (matchingSubsetKernel_le d n Q hQ) hG.le
    _ = (2 : ℝ)^q * ((Nat.factorial b : ℝ) * (g : ℝ)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (by positivity)

/-- On a full pair support, the kernel is at least `(n-d)!`, the term `C = Q`. -/
theorem factorial_le_matchingSubsetKernel_diagonal {d n : ℕ} (S T : OrderedTuple d n) :
    (Nat.factorial (n - d) : ℝ) ≤ matchingSubsetKernel d n (orderedTuplePairSupport S T) := by
  classical
  let Q := orderedTuplePairSupport S T
  have h :
      (Nat.factorial (n - (d + d - Q.card)) : ℝ) ≤
        ∑ C ∈ Q.powerset, (Nat.factorial (n - (d + d - C.card)) : ℝ) :=
    single_le_sum (f := fun C : Finset (Fin (n * n)) =>
      (Nat.factorial (n - (d + d - C.card)) : ℝ))
      (fun C hC => by positivity) (mem_powerset.mpr (Subset.refl Q))
  simpa only [matchingSubsetKernel, Q, orderedTuplePairSupport_card, Nat.add_sub_cancel_left] using h

end

end Slice.SymmetricGroup
