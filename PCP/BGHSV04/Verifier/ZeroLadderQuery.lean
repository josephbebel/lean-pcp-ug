import PCP.BGHSV04.General.Readback

/-!
# From the zero-propagation queries to the `m`-round ladder

`zeroPropagation_ladder` is stated for an abstract family of auxiliary polynomials
`P : ℕ → (Fin m → F) → F` satisfying `ZeroPropagationRelation`, that is, Equation (4) of §6.3 at
every ambient point. `bundledConjugatedStage_zero_on_nodeTail_of_terminal_zero` instantiates it at
the conjugated family of Equation (6), but still takes Equation (4) as a hypothesis, which only an
honest prover is guaranteed to satisfy.

This file derives Equation (4) from what the verifier reads: the predicate
`zeroPropagationQueryAccepts` on the two lines queried over a sampled first-axis line. Since every
ambient point lies on a line parallel to the first axis, acceptance on every such line is
equivalent to Equation (4):

* `zeroPropagationRelation_of_generalZeroPropagationAccepts`: accepting reads on all lines give
  Equation (4) for the conjugated pair `(c, c+1)`;
* `bundledConjugatedStage_zero_on_nodeTail_of_accepts`: together with the vanishing of the last
  polynomial (certified by the Identity Test), the ladder forces
  `Q^{(b)}_{i,0} = P^{(b)}_{i,0} ∘ S^{⌊i/h⌋}` to vanish on `H^m`;
* `constraint_zero_on_nodeTail_of_accepts`: since `S(H^m) = H^m`, `P^{(b)}_{i,0}` itself vanishes
  on `H^m`, which is the hypothesis of Lemma 6.14.

In the soundness analysis acceptance holds only on most lines; the missing fraction is accounted
for by Claim 8.4 (`zeroPropagation_avg_axisLineDistance_ge_claim84`). The statements here, for all
lines, are the algebraic part of that argument.

## References

* E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, S. Vadhan, *Robust PCPs of Proximity, Shorter
  PCPs and Applications to Coding*.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree

noncomputable section

/-- The value read on side `side` of the zero-propagation query, at line parameter `s`, equals the
conjugated polynomial of Equation (6) at the corresponding point.

This is the reading step inside `bundledPhysicalZeroLine_firstAxis_interpolation`, stated on its
own: both sides land on the same first-axis line through `S^{c}(base)`, free in coordinate `c`. -/
theorem bundledPhysicalZeroLine_read_eq_conjugatedStage
    {F : Type*} [Field F] {l n shiftHeight : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (i : Fin l) (c : Fin (n + 1)) (b side : Fin 2)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) (s : F) :
    bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase s))
        (constraintSlot i (bundledPhysicalZeroStage side c) b) =
      bundledConjugatedStage shiftHeight constraint i b (bundledPhysicalZeroStage side c)
        (Function.update (rightCyclicShiftIterate c.val zeroBase.1) c s) := by
  rw [bundledPhysicalZeroLine_fieldOracle_eq_paper (h := shiftHeight) assignment constraint i c b
    side (axisLinePoint (0 : Fin (n + 1)) zeroBase s)]
  unfold bundledConjugatedStage
  congr 1
  rw [← rightCyclicShiftIterate_firstAxisLinePoint c zeroBase s]
  change (rightCyclicShift (F := F))^[c.val + i.val / shiftHeight] _ =
    (rightCyclicShift (F := F))^[i.val / shiftHeight]
      ((rightCyclicShift (F := F))^[c.val] _)
  rw [Nat.add_comm c.val (i.val / shiftHeight), Function.iterate_add_apply]

/-- The first-axis line whose `S^{c}`-image passes through `x` in the direction of coordinate `c`.

Its base point is `S^{-c}(x)` with the free coordinate zeroed; `S^{-c}` is `S^{m-c}` because
`S^m = id`. -/
def firstAxisZeroBase {F : Type*} [Field F] {n : ℕ} (c : Fin (n + 1)) (x : Fin (n + 1) → F) :
    axisLineBase F (n + 1) (0 : Fin (n + 1)) :=
  ⟨Function.update (rightCyclicShiftIterate (n + 1 - c.val) x) (0 : Fin (n + 1)) 0, by simp⟩

/-- `S^{c}` carries `firstAxisZeroBase c x`'s line onto the coordinate-`c` line through `x`. -/
theorem firstAxisZeroBase_shift_update
    {F : Type*} [Field F] {n : ℕ} (c : Fin (n + 1)) (x : Fin (n + 1) → F) (s : F) :
    Function.update (rightCyclicShiftIterate c.val (firstAxisZeroBase c x).1) c s =
      Function.update x c s := by
  have hrot : (finRotate (n + 1))^[c.val] (0 : Fin (n + 1)) = c := by
    have h := finRotate_iterate_zero (m := n + 1) (Nat.succ_pos n) c.val
    have hzero : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (0 : Fin (n + 1)) := rfl
    rw [hzero] at h
    rw [h]
    exact Fin.ext (Nat.mod_eq_of_lt c.isLt)
  have hcomp : rightCyclicShiftIterate c.val
      (rightCyclicShiftIterate (n + 1 - c.val) x) = x := by
    change (rightCyclicShift (F := F))^[c.val]
      ((rightCyclicShift (F := F))^[n + 1 - c.val] x) = x
    rw [← Function.iterate_add_apply]
    have hval : c.val + (n + 1 - c.val) = n + 1 := by omega
    rw [hval]
    exact rightCyclicShiftIterate_dim x
  show Function.update (rightCyclicShiftIterate c.val
      (Function.update (rightCyclicShiftIterate (n + 1 - c.val) x)
        (0 : Fin (n + 1)) 0)) c s = _
  rw [rightCyclicShiftIterate_update, hrot, Function.update_idem, hcomp]

/-- At the line parameter `x c` the point is `x` itself. -/
theorem firstAxisZeroBase_shift_self
    {F : Type*} [Field F] {n : ℕ} (c : Fin (n + 1)) (x : Fin (n + 1) → F) :
    Function.update (rightCyclicShiftIterate c.val (firstAxisZeroBase c x).1) c (x c) = x := by
  rw [firstAxisZeroBase_shift_update, Function.update_eq_self]

/-- **Equation (4) from the zero-propagation queries.**

If the general-`m` Robust Zero Propagation Test accepts the reads on every first-axis-parallel
line, then the conjugated pair `(c, c+1)` of Equation (6) satisfies Equation (4) at every ambient
point.

Only the third and fourth conjuncts of `zeroPropagationQueryAccepts` are used: the interpolation
identity and the agreement at the nodes. This is the converse of
`bundledPhysicalGeneralZeroPropagation_accepts_of_relation`. -/
theorem zeroPropagationRelation_of_generalZeroPropagationAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight constraintDegree : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (haccept : ∀ zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)),
      bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
        (fun q => bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
            (Sum.inr (Sum.inr (Sum.inl q))))))
    (i : Fin l) (c : Fin (n + 1)) (b : Fin 2) :
    ZeroPropagationRelation nodes c
      (bundledConjugatedStage shiftHeight constraint i b c.castSucc)
      (bundledConjugatedStage shiftHeight constraint i b c.succ) := by
  intro x
  obtain ⟨-, -, hinterp, hnodes⟩ := haccept (firstAxisZeroBase c x) i c b
  have hcur : bundledPhysicalFieldOracle shiftHeight assignment constraint
      (bundledPhysicalZeroLinePoint (0 : Fin 2)
        (axisLinePoint (0 : Fin (n + 1)) (firstAxisZeroBase c x) (x c)))
      (constraintSlot i c.succ b) =
      ∑ k : Fin h, bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalZeroLinePoint (1 : Fin 2)
          (axisLinePoint (0 : Fin (n + 1)) (firstAxisZeroBase c x) (nodes k)))
        (constraintSlot i c.castSucc b) * (x c) ^ (k : ℕ) := by
    refine (hinterp (x c)).trans (Finset.sum_congr rfl ?_)
    intro k _
    rw [hnodes k]
    rfl
  have hstage0 : bundledPhysicalZeroStage (0 : Fin 2) c = c.succ := rfl
  have hstage1 : bundledPhysicalZeroStage (1 : Fin 2) c = c.castSucc := rfl
  have hread0 := bundledPhysicalZeroLine_read_eq_conjugatedStage (shiftHeight := shiftHeight)
    assignment constraint i c b (0 : Fin 2) (firstAxisZeroBase c x) (x c)
  rw [hstage0, firstAxisZeroBase_shift_self] at hread0
  rw [hread0] at hcur
  rw [hcur]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hreadk := bundledPhysicalZeroLine_read_eq_conjugatedStage (shiftHeight := shiftHeight)
    assignment constraint i c b (1 : Fin 2) (firstAxisZeroBase c x) (nodes k)
  rw [hstage1, firstAxisZeroBase_shift_update] at hreadk
  rw [hreadk]

/-- **The ladder, from the verifier's reads.**

Acceptance of the zero-propagation queries on every first-axis line, together with the vanishing
of the last conjugated polynomial (which the Identity Test certifies), forces the first conjugated
polynomial `Q^{(b)}_{i,0}` to vanish on `H^m`. -/
theorem bundledConjugatedStage_zero_on_nodeTail_of_accepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight constraintDegree : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F) (hh : h ≤ Fintype.card F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (haccept : ∀ zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)),
      bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
        (fun q => bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
            (Sum.inr (Sum.inr (Sum.inl q))))))
    (i : Fin l) (b : Fin 2)
    (hterminal : ∀ x : Fin (n + 1) → F, constraint i (Fin.last (n + 1)) b x = 0) :
    ∀ x ∈ nodeTailSet (m := n + 1) nodes 0,
      bundledConjugatedStage shiftHeight constraint i b (0 : Fin (n + 2)) x = 0 :=
  bundledConjugatedStage_zero_on_nodeTail_of_terminal_zero constraint nodes hh i b
    (fun c => zeroPropagationRelation_of_generalZeroPropagationAccepts assignment constraint
      direction pivot nodes r haccept i c b)
    hterminal

/-- Equation (5)'s shift is surjective on `F^m`: `S^{m - (k mod m)}` inverts `S^k`, because
`S^m = id`. -/
theorem exists_rightCyclicShiftIterate_eq
    {F : Type*} {m : ℕ} (hm : 0 < m) (k : ℕ) (x : Fin m → F) :
    ∃ j : ℕ, rightCyclicShiftIterate k (rightCyclicShiftIterate j x) = x := by
  refine ⟨m - k % m, ?_⟩
  have hdm : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have he : k % m ≤ m := (Nat.mod_lt _ hm).le
  have hsum : k + (m - k % m) = 0 + m * (k / m + 1) := by
    rw [Nat.mul_succ]
    omega
  change (rightCyclicShift (F := F))^[k] ((rightCyclicShift (F := F))^[m - k % m] x) = x
  rw [← Function.iterate_add_apply]
  change rightCyclicShiftIterate (k + (m - k % m)) x = x
  rw [hsum, rightCyclicShiftIterate_add_mul_dim]
  rfl

/-- `H^m` is invariant under Equation (5)'s shift: `S` permutes the coordinates, so it maps a point
all of whose coordinates are interpolation nodes to another such point. -/
theorem nodeTailSet_zero_rightCyclicShiftIterate
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m h : ℕ} (k : ℕ)
    (nodes : Fin h → F) (x : Fin m → F)
    (hx : x ∈ nodeTailSet (m := m) nodes 0) :
    rightCyclicShiftIterate k x ∈ nodeTailSet (m := m) nodes 0 := by
  intro q _
  obtain ⟨q', hq'⟩ := ((finRotate m).bijective.iterate k).surjective q
  obtain ⟨u, hu⟩ := hx q' (Nat.zero_le _)
  refine ⟨u, ?_⟩
  rw [← hq', rightCyclicShiftIterate_eval_rotate, hu]

/-- **The hypothesis of Lemma 6.14, from the verifier's reads.**

Since `S(H^m) = H^m`, the conclusion of `bundledConjugatedStage_zero_on_nodeTail_of_accepts`
transfers to the unconjugated polynomial: the zero-propagation queries and the Identity Test
together force `P^{(b)}_{i,0}` to vanish on `H^m`. -/
theorem constraint_zero_on_nodeTail_of_accepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight constraintDegree : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F) (hh : h ≤ Fintype.card F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (haccept : ∀ zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)),
      bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
        (fun q => bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
            (Sum.inr (Sum.inr (Sum.inl q))))))
    (i : Fin l) (b : Fin 2)
    (hterminal : ∀ x : Fin (n + 1) → F, constraint i (Fin.last (n + 1)) b x = 0) :
    ∀ x ∈ nodeTailSet (m := n + 1) nodes 0,
      constraint i (0 : Fin (n + 2)) b x = 0 := by
  intro x hx
  obtain ⟨j, hshift⟩ :=
    exists_rightCyclicShiftIterate_eq (F := F) (Nat.succ_pos n) (i.val / shiftHeight) x
  have hmem : rightCyclicShiftIterate j x ∈ nodeTailSet (m := n + 1) nodes 0 :=
    nodeTailSet_zero_rightCyclicShiftIterate j nodes x hx
  have hzero := bundledConjugatedStage_zero_on_nodeTail_of_accepts assignment constraint
    direction pivot nodes hh r haccept i b hterminal _ hmem
  rw [bundledConjugatedStage] at hzero
  rw [← hshift]
  exact hzero

end

end
end PCP.BGHSV04
