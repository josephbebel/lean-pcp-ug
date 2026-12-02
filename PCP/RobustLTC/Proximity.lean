import PCP.RobustLTC.Soundness
import PCP.RobustLTC.NTensor

/-!
# The tensor-product proximity argument

This file proves Lemma 3.2 of Ben-Sasson–Sudan, *Robust Locally Testable Codes and Products of
Codes*: for `m > 2`, if the `τ`-soundness-error `ε` of a word `r` (the fraction of plane views
farther than `τ` from the `(m-1)`-fold tensor code) satisfies
`τ + 2ε ≤ ((d-1)/n)^m / 12`, then `r` is within relative distance `16 (n/d)^(m-1) (τ + ε)` of
the `m`-fold tensor code (`exists_tensorCodeword_close_of_thresholdError_le_final`).

Following the paper, every plane view gets a chosen closest codeword (from the finite minimum in
`distanceToCode`; the plane code is nonempty since it contains the zero tensor word). The
inconsistency graph `G` on planes is then analyzed: the paper's Structure-of-`G` and
Density-of-`G` steps bound the degrees and the edge density, which yields a large independent
set of low-degree planes, and the pairwise consistent planes of that set extend to a global
tensor codeword.
-/

namespace PCP.RobustLTC
section
namespace Proximity

open scoped BigOperators
open NTensor

noncomputable section

/-- A word on all axes except a fixed plane axis. -/
abbrev PlaneWord {F : Type*} (m n : ℕ) (b : Fin m) :=
  NTensor.AxisWord (fun _ : {j // j ≠ b} => Fin n) F

/-- The axes other than two distinct fixed plane axes `a` and `b`. -/
abbrev CommonAxis (m : ℕ) (a b : Fin m) :=
  {j : Fin m // j ≠ a ∧ j ≠ b}

/-- Reindex the axes left after fixing `a` and then `b` to `CommonAxis`. -/
def commonAxisEquiv12 {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    {j : {j // j ≠ a} // j ≠ (⟨b, Ne.symm hab⟩ : {j // j ≠ a})} ≃
      CommonAxis m a b :=
  { toFun := fun j =>
      ⟨j.1.1, ⟨j.1.2, by
        intro h
        exact j.2 (Subtype.ext h)⟩⟩
    invFun := fun j =>
      ⟨⟨j.1, j.2.1⟩, by
        intro h
        exact j.2.2 (congrArg Subtype.val h)⟩
    left_inv := by
      intro j
      apply Subtype.ext
      apply Subtype.ext
      rfl
    right_inv := by
      intro j
      apply Subtype.ext
      rfl }

/-- Reindex the axes left after fixing `b` and then `a` to `CommonAxis`. -/
def commonAxisEquiv21 {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    {j : {j // j ≠ b} // j ≠ (⟨a, hab⟩ : {j // j ≠ b})} ≃
      CommonAxis m a b :=
  { toFun := fun j =>
      ⟨j.1.1, ⟨by
        intro h
        exact j.2 (Subtype.ext h), j.1.2⟩⟩
    invFun := fun j =>
      ⟨⟨j.1, j.2.2⟩, by
        intro h
        exact j.2.1 (congrArg Subtype.val h)⟩
    left_inv := by
      intro j
      apply Subtype.ext
      apply Subtype.ext
      rfl
    right_inv := by
      intro j
      apply Subtype.ext
      rfl }

/-- Two distinct axes remove exactly two elements from `Fin m`. -/
theorem commonAxis_card
    {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    Fintype.card (CommonAxis m a b) = m - 2 := by
  let s : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter
      (fun j => j ≠ a ∧ j ≠ b)
  let e : CommonAxis m a b ≃ s :=
    { toFun := fun j =>
        ⟨j.1, by
          simp [s, j.2.1, j.2.2]⟩
      invFun := fun j =>
        ⟨j.1, by
          have hj := Finset.mem_filter.mp j.2
          exact ⟨hj.2.1, hj.2.2⟩⟩
      left_inv := by
        intro j
        apply Subtype.ext
        rfl
      right_inv := by
        intro j
        apply Subtype.ext
        rfl }
  have hs : s = (Finset.univ.erase a).erase b := by
    ext j
    simp [s, and_comm]
  have hb : b ∈ (Finset.univ.erase a : Finset (Fin m)) := by
    simp [Ne.symm hab]
  have ha : a ∈ (Finset.univ : Finset (Fin m)) := by simp
  calc
    Fintype.card (CommonAxis m a b) = Fintype.card s :=
      Fintype.card_congr e
    _ = s.card := Fintype.card_coe s
    _ = (((Finset.univ : Finset (Fin m)).erase a).erase b).card := by
      rw [hs]
    _ = (Finset.univ : Finset (Fin m)).card - 1 - 1 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    _ = m - 2 := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega

/-- The constant product over the common residual axes is the paper's
`d^(m-2)` expression. -/
theorem commonAxis_prod_eq_pow
    {m : ℕ} (a b : Fin m) (hab : a ≠ b) (d : ℕ) :
    (∏ _ : CommonAxis m a b, d) = d ^ (m - 2) := by
  simp [Finset.prod_const, commonAxis_card a b hab]

/-- Full point assignments with two prescribed coordinates. -/
abbrev IntersectionPoint
    (m n : ℕ) (a b : Fin m) (i₁ i₂ : Fin n) :=
  {p : Fin m → Fin n // p a = i₁ ∧ p b = i₂}

/-- Assemble a full point from its two fixed coordinates and common residual
coordinates. -/
def commonToIntersection
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (x : CommonAxis m a b → Fin n) : Fin m → Fin n :=
  (Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm
    (i₁, (Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
      (fun _ : {j // j ≠ a} => Fin n)).symm
        (i₂, fun j => x (commonAxisEquiv12 a b hab j)))

/-- Forget the two fixed coordinates of an intersection point. -/
def intersectionToCommon
    {m n : ℕ} {a b : Fin m} {i₁ i₂ : Fin n}
    (p : IntersectionPoint m n a b i₁ i₂) :
    CommonAxis m a b → Fin n :=
  fun j => p.1 j.1

/-- The common residual coordinates are equivalent to full points in the
intersection of two distinct planes. -/
def commonIntersectionEquiv
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n) :
    (CommonAxis m a b → Fin n) ≃ IntersectionPoint m n a b i₁ i₂ :=
  { toFun := fun x =>
      ⟨commonToIntersection a b hab i₁ i₂ x, by
        constructor
        · simp [commonToIntersection, Equiv.piSplitAt_symm_apply]
        · have hba : b ≠ a := Ne.symm hab
          simp [commonToIntersection, Equiv.piSplitAt_symm_apply, hba]⟩
    invFun := intersectionToCommon
    left_inv := by
      intro x
      funext j
      have hja : j.1 ≠ a := j.2.1
      have hjb : j.1 ≠ b := j.2.2
      simp [intersectionToCommon, commonToIntersection,
        Equiv.piSplitAt_symm_apply, hja, hjb, commonAxisEquiv12]
    right_inv := by
      intro p
      apply Subtype.ext
      funext j
      by_cases hja : j = a
      · subst j
        simp [commonToIntersection, Equiv.piSplitAt_symm_apply, p.2.1]
      · by_cases hjb : j = b
        · subst j
          simp [commonToIntersection, Equiv.piSplitAt_symm_apply,
            Ne.symm hab, p.2.2]
        · have hpword :
            (fun k : {k // k ≠ a} => p.1 k.1) =
              (Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {k // k ≠ a})
                (fun _ : {k // k ≠ a} => Fin n)).symm
                (p.1 b, fun k => p.1 k.1) := by
            funext k
            by_cases hkb : k = (⟨b, Ne.symm hab⟩ : {k // k ≠ a})
            · subst k
              simp [Equiv.piSplitAt_symm_apply]
            · have hkba : k.1 ≠ b := by
                intro h
                apply hkb
                apply Subtype.ext
                exact h
              simp [Equiv.piSplitAt_symm_apply, hkb]
          simp [intersectionToCommon, commonToIntersection,
            Equiv.piSplitAt_symm_apply, hja, hjb, commonAxisEquiv12] }

/-- For distinct axes `a ≠ b`, the intersection of the planes `p a = i₁` and `p b = i₂` has
`n^(m-2)` points. -/
theorem intersectionPoint_card_eq_pow
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n) :
    Fintype.card (IntersectionPoint m n a b i₁ i₂) = n ^ (m - 2) := by
  rw [← Fintype.card_congr (commonIntersectionEquiv a b hab i₁ i₂)]
  simp [commonAxis_card a b hab]

/-! ### The sample space of the plane/intersection-point tester -/

/-- Ordered pairs of planes whose axes are distinct. -/
abbrev DistinctPlanePair (m n : ℕ) :=
  {p : (Fin m × Fin n) × (Fin m × Fin n) // p.1.1 ≠ p.2.1}

/-- Samples of the paper's tester: an ordered distinct-axis plane pair and a
point in its intersection. -/
abbrev PlaneTestSample (m n : ℕ) :=
  Σ q : DistinctPlanePair m n,
    IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2

/-- The number of tester samples is the number of ordered distinct-axis plane pairs times the
intersection size `n^(m-2)`. -/
theorem planeTestSample_card_eq_pair_mul_pow
    {m n : ℕ} :
    Fintype.card (PlaneTestSample m n) =
      Fintype.card (DistinctPlanePair m n) * n ^ (m - 2) := by
  rw [Fintype.card_sigma]
  calc
    (∑ q : DistinctPlanePair m n,
        Fintype.card
          (IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2)) =
        ∑ _q : DistinctPlanePair m n, n ^ (m - 2) := by
          apply Fintype.sum_congr
          intro q
          exact intersectionPoint_card_eq_pow q.1.1.1 q.1.2.1 q.2
            q.1.1.2 q.1.2.2
    _ = Fintype.card (DistinctPlanePair m n) * n ^ (m - 2) := by
      simp

/-- The tester sample space written with its first axis, first coordinate, second axis, second
coordinate and common residual point as separate components. -/
abbrev PlaneTestExpandedSample (m n : ℕ) :=
  Σ a : Fin m, Fin n ×
    Σ b : {b // b ≠ a}, Fin n × (CommonAxis m a b → Fin n)

/-- The tail of an expanded tester sample after fixing its first axis. -/
abbrev PlaneTestTail (m n : ℕ) (a : Fin m) :=
  Σ b : {b : Fin m // b ≠ a},
    Fin n × (CommonAxis m a b.1 → Fin n)

/-- A tail written as a full point on the first plane together with the
second plane's axis. -/
abbrev PlanePointAxisPair (m n : ℕ) (a : Fin m) :=
  (∀ _j : {j // j ≠ a}, Fin n) × {b : Fin m // b ≠ a}

/-- Reindex the second plane's coordinate and common residual point by the
full residual point on the first plane. -/
def planeTestTailEquiv {m n : ℕ} (a : Fin m) :
    PlaneTestTail m n a ≃ PlanePointAxisPair m n a where
  toFun := fun s =>
    let b := s.1
    let j := s.2.1
    let x := s.2.2
    let e := commonAxisEquiv12 a b.1 (Ne.symm b.2)
    let z :=
      (Equiv.piSplitAt (⟨b.1, b.2⟩ : {j // j ≠ a})
        (fun _ : {j // j ≠ a} => Fin n)).symm
        (j, fun k => x (e k))
    ⟨z, b⟩
  invFun := fun t =>
    let z := t.1
    let b := t.2
    let e := commonAxisEquiv12 a b.1 (Ne.symm b.2)
    let x := fun k => z (e.symm k).1
    ⟨b, (z b, x)⟩
  left_inv := by
    intro s
    rcases s with ⟨b, j, x⟩
    let e := commonAxisEquiv12 a b.1 (Ne.symm b.2)
    let z' :
        (∀ k : {k // k ≠ a}, Fin n) :=
      (Equiv.piSplitAt (⟨b.1, b.2⟩ : {k // k ≠ a})
        (fun _ : {k // k ≠ a} => Fin n)).symm
        (j, fun k => x (e k))
    have hz : z' b = j := by
      simp [z', Equiv.piSplitAt_symm_apply]
    have hx :
        (fun k : CommonAxis m a b.1 => z' (e.symm k).1) = x := by
      funext k
      by_cases hkb :
          (e.symm k).1 = (⟨b.1, b.2⟩ : {j // j ≠ a})
      · have hval : (e.symm k).1.1 = k.1 := by
          exact congrArg Subtype.val (e.apply_symm_apply k)
        have hkbval : (e.symm k).1.1 = b.1 := congrArg Subtype.val hkb
        have hval' : k.1 = b.1 := hval.symm.trans hkbval
        exact (k.2.2 hval').elim
      · simp [z', e, Equiv.piSplitAt_symm_apply, hkb]
    have hpair :
        (z' b, fun k : CommonAxis m a b.1 => z' (e.symm k).1) =
          (j, x) := Prod.ext hz hx
    dsimp
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    simpa [z', e] using hpair
  right_inv := by
    intro t
    rcases t with ⟨z, b⟩
    dsimp
    apply Prod.ext
    · funext k
      by_cases hk : k = (⟨b.1, b.2⟩ : {j // j ≠ a})
      · subst k
        simp [Equiv.piSplitAt_symm_apply]
      · have hka : k.1 ≠ b.1 := by
          intro h
          apply hk
          apply Subtype.ext
          exact h
        simp [Equiv.piSplitAt_symm_apply, hk, commonAxisEquiv12]
    · rfl

/-- The tester sample space written as a first plane `(a, i)` together with a full residual point
on that plane and the second plane's axis. -/
abbrev PlaneTestFixedFirstSample (m n : ℕ) :=
  Σ a : Fin m, Σ _i : Fin n, PlanePointAxisPair m n a

/-- The second-plane axis choices after fixing the first plane axis. -/
theorem planeOtherAxis_card_eq_sub
    {m : ℕ} (a : Fin m) :
    Fintype.card {b : Fin m // b ≠ a} = m - 1 := by
  have h := Fintype.card_subtype_compl (p := fun b : Fin m => b = a)
  simp

/-- The residual point on a fixed plane has one `Fin n` coordinate on each of
the other `m - 1` axes. -/
theorem planeResidual_card_eq_pow
    {m n : ℕ} (a : Fin m) :
    Fintype.card (∀ _j : {j // j ≠ a}, Fin n) = n ^ (m - 1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [planeOtherAxis_card_eq_sub]

/-- `PlanePointAxisPair m n a` has `n^(m-1) * (m-1)` elements. -/
theorem planePointAxisPair_card_eq_pow_mul_sub
    {m n : ℕ} (a : Fin m) :
    Fintype.card (PlanePointAxisPair m n a) =
      n ^ (m - 1) * (m - 1) := by
  rw [Fintype.card_prod]
  rw [planeResidual_card_eq_pow a, planeOtherAxis_card_eq_sub a]

/-- The cardinality of `PlaneTestFixedFirstSample m n`. -/
theorem planeTestFixedFirstSample_card_eq_mul
    {m n : ℕ} :
    Fintype.card (PlaneTestFixedFirstSample m n) =
      m * n * (n ^ (m - 1) * (m - 1)) := by
  change Fintype.card (Σ a : Fin m, Σ i : Fin n,
    PlanePointAxisPair m n a) = _
  rw [Fintype.card_sigma]
  calc
    (∑ a : Fin m, Fintype.card (Σ i : Fin n,
        PlanePointAxisPair m n a)) =
        ∑ a : Fin m, ∑ _i : Fin n,
          Fintype.card (PlanePointAxisPair m n a) := by
      apply Fintype.sum_congr
      intro a
      rw [Fintype.card_sigma]
    _ = ∑ a : Fin m, ∑ _i : Fin n,
          n ^ (m - 1) * (m - 1) := by
      apply Fintype.sum_congr
      intro a
      apply Fintype.sum_congr
      intro i
      rw [planePointAxisPair_card_eq_pow_mul_sub]
    _ = m * n * (n ^ (m - 1) * (m - 1)) := by
      simp [Nat.mul_assoc]

/-- Reindex the expanded tester sample space to the fixed-first-plane form. -/
def planeTestFixedFirstEquiv {m n : ℕ} :
    PlaneTestExpandedSample m n ≃ PlaneTestFixedFirstSample m n where
  toFun := fun s =>
    ⟨s.1, ⟨s.2.1, planeTestTailEquiv s.1 s.2.2⟩⟩
  invFun := fun s =>
    ⟨s.1, (s.2.1, (planeTestTailEquiv s.1).symm s.2.2)⟩
  left_inv := by
    intro s
    rcases s with ⟨a, i, t⟩
    simp
  right_inv := by
    intro s
    rcases s with ⟨a, i, t⟩
    simp

/-- Map an expanded tester sample back to a plane pair together with a point in its
intersection. -/
def planeTestExpandedToSample {m n : ℕ} :
    PlaneTestExpandedSample m n → PlaneTestSample m n :=
  fun s =>
    let a := s.1
    let i := s.2.1
    let b := s.2.2.1
    let j := s.2.2.2.1
    let x := s.2.2.2.2
    let q : DistinctPlanePair m n :=
      ⟨((a, i), (b.1, j)), Ne.symm b.2⟩
    ⟨q, by
      change IntersectionPoint m n a b.1 i j
      exact (commonIntersectionEquiv a b.1 (Ne.symm b.2) i j).toFun x⟩

/-- Inverse reindexing of a tester sample to its two plane labels and common
residual coordinates. -/
def planeTestSampleToExpanded {m n : ℕ} :
    PlaneTestSample m n → PlaneTestExpandedSample m n :=
  fun s =>
    let a := s.1.1.1.1
    let i := s.1.1.1.2
    let b := s.1.1.2.1
    let j := s.1.1.2.2
    let hab := s.1.2
    let p : IntersectionPoint m n a b i j := by
      exact s.2
    let b' : {b // b ≠ a} := ⟨b, Ne.symm hab⟩
    ⟨a, (i, ⟨b', (j, (commonIntersectionEquiv a b hab i j).invFun p)⟩)⟩

theorem planeTestExpanded_left_inv {m n : ℕ}
    (s : PlaneTestExpandedSample m n) :
    planeTestSampleToExpanded
      (planeTestExpandedToSample s) = s := by
  rcases s with ⟨a, i, b, j, x⟩
  simp [planeTestSampleToExpanded, planeTestExpandedToSample]

theorem planeTestExpanded_right_inv {m n : ℕ}
    (s : PlaneTestSample m n) :
    planeTestExpandedToSample
      (planeTestSampleToExpanded s) = s := by
  rcases s with ⟨q, p⟩
  rcases q with ⟨pair, hp⟩
  rcases pair with ⟨v, w⟩
  rcases v with ⟨a, i⟩
  rcases w with ⟨b, j⟩
  change IntersectionPoint m n a b i j at p
  dsimp [planeTestSampleToExpanded, planeTestExpandedToSample]
  apply Sigma.ext
  · apply Subtype.ext
    rfl
  · exact heq_of_eq ((commonIntersectionEquiv a b hp i j).right_inv p)

/-- Equivalence between the tester samples (a plane pair and an intersection point) and their
expanded-variable form. -/
def planeTestExpandedEquiv {m n : ℕ} :
    PlaneTestExpandedSample m n ≃ PlaneTestSample m n where
  toFun := planeTestExpandedToSample
  invFun := planeTestSampleToExpanded
  left_inv := planeTestExpanded_left_inv
  right_inv := planeTestExpanded_right_inv

/-- The rejection event for the tester, using the closest word on the first
plane of the sampled ordered pair. -/
def planeTestReject
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (s : PlaneTestSample m n) : Prop :=
  c s.1.1.1.1 s.1.1.1.2 (fun j => s.2.1 j.1) ≠ r s.2.1

/-- Evaluating a common-to-intersection point on the residual axes of the
first plane recovers the nested point-slice word. -/
theorem commonToIntersection_residual_word12
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (x : CommonAxis m a b → Fin n) :
    (fun j : {j // j ≠ a} =>
      commonToIntersection a b hab i₁ i₂ x j.1) =
      (Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
        (fun _ : {j // j ≠ a} => Fin n)).symm
        (i₂, fun j => x (commonAxisEquiv12 a b hab j)) := by
  funext j
  by_cases hj : j = (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
  · subst j
    have hba : b ≠ a := Ne.symm hab
    simp [commonToIntersection, Equiv.piSplitAt_symm_apply, hba]
  · have hja : j.1 ≠ b := by
      intro h
      apply hj
      apply Subtype.ext
      exact h
    simp [commonToIntersection, Equiv.piSplitAt_symm_apply, hj,
      commonAxisEquiv12, j.2]

/-- The analogous residual identity for the second plane, including the
proof transport between the two common-axis presentations. -/
theorem commonToIntersection_residual_word21
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (x : CommonAxis m a b → Fin n) :
    (fun j : {j // j ≠ b} =>
      commonToIntersection a b hab i₁ i₂ x j.1) =
      (Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
        (fun _ : {j // j ≠ b} => Fin n)).symm
        (i₁, fun j => x (commonAxisEquiv21 a b hab j)) := by
  funext j
  by_cases hj : j = (⟨a, hab⟩ : {j // j ≠ b})
  · subst j
    have hba : b ≠ a := Ne.symm hab
    simp [commonToIntersection, Equiv.piSplitAt_symm_apply]
  · have hjb : j.1 ≠ a := by
      intro h
      apply hj
      apply Subtype.ext
      exact h
    let q₂ : {j : {j // j ≠ b} // j ≠
        (⟨a, hab⟩ : {j // j ≠ b})} := ⟨j, by
      intro h
      apply hj
      exact h⟩
    let ja : {j // j ≠ a} := ⟨j.1, hjb⟩
    let q₁ : {j : {j // j ≠ a} // j ≠
        (⟨b, Ne.symm hab⟩ : {j // j ≠ a})} := ⟨ja, by
      intro h
      apply j.2
      exact congrArg Subtype.val h⟩
    have heq :
        commonAxisEquiv12 a b hab q₁ =
          commonAxisEquiv21 a b hab q₂ := by
      apply Subtype.ext
      rfl
    simp [commonToIntersection, Equiv.piSplitAt_symm_apply, hj, hjb,
      commonAxisEquiv12, commonAxisEquiv21, j.2]

/-- The plane vertices `(b,i)` used by the inconsistency graph. -/
abbrev PlaneVertex (m n : ℕ) := Fin m × Fin n

/-- The coordinates `i` with `(a, i) ∈ I`: the planes of `I` on axis `a`. -/
def planeFiber {m n : ℕ} (I : Finset (PlaneVertex m n)) (a : Fin m) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => (a, i) ∈ I)

/-- Summing the axis fibers `planeFiber I a` over all axes gives `I.card`. -/
theorem planeFiber_card_sum
    {m n : ℕ} (I : Finset (PlaneVertex m n)) :
    ∑ a : Fin m, (planeFiber I a).card = I.card := by
  classical
  unfold planeFiber
  simp_rw [Finset.card_filter]
  have hI :
      (Finset.univ : Finset (PlaneVertex m n)).filter (fun v => v ∈ I) = I := by
    ext v
    simp
  conv_rhs =>
    rw [← hI, Finset.card_filter]
  change
    (∑ a : Fin m, ∑ i : Fin n,
      if (a, i) ∈ I then 1 else 0) =
      ∑ p : PlaneVertex m n, if p ∈ I then 1 else 0
  rw [Fintype.sum_prod_type]

/-- A set `I` of at least `m(n-d) + d + 1` planes has two distinct axes `a ≠ b` each carrying more
than `n - d` planes of `I`. -/
theorem exists_two_planeFibers_large
    {m n d : ℕ} (I : Finset (PlaneVertex m n))
    (hm : 1 < m) (hdn : d ≤ n)
    (hI : m * (n - d) + d + 1 ≤ I.card) :
    ∃ a b : Fin m, a ≠ b ∧
      n - d < (planeFiber I a).card ∧
      n - d < (planeFiber I b).card := by
  classical
  have hfiber_le : ∀ a : Fin m, (planeFiber I a).card ≤ n := by
    intro a
    unfold planeFiber
    have hle := Finset.card_filter_le
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => (a, i) ∈ I)
    simpa [Fintype.card_fin] using hle
  have hfirst : ∃ a : Fin m, n - d < (planeFiber I a).card := by
    by_contra hnone
    have hall : ∀ a : Fin m, (planeFiber I a).card ≤ n - d := by
      intro a
      by_contra hnot
      exact hnone ⟨a, Nat.lt_of_not_ge hnot⟩
    have hsum_le : I.card ≤ m * (n - d) := by
      rw [← planeFiber_card_sum I]
      calc
        (∑ a : Fin m, (planeFiber I a).card) ≤
            ∑ _a : Fin m, (n - d) :=
          Finset.sum_le_sum fun a _ => hall a
        _ = m * (n - d) := by simp
    omega
  rcases hfirst with ⟨a, ha⟩
  have hsecond : ∃ b : Fin m, b ≠ a ∧
      n - d < (planeFiber I b).card := by
    by_contra hnone
    have hother : ∀ b : Fin m, b ≠ a →
        (planeFiber I b).card ≤ n - d := by
      intro b hba
      by_contra hnot
      exact hnone ⟨b, hba, Nat.lt_of_not_ge hnot⟩
    have hsum_bound :
        (∑ b : Fin m, (planeFiber I b).card) ≤
          ∑ b : Fin m, if b = a then n else n - d := by
      apply Finset.sum_le_sum
      intro b _hb
      by_cases hba : b = a
      · subst b
        simpa using hfiber_le a
      · simp [hba, hother b hba]
    have hsum_ite :
        (∑ b : Fin m, if b = a then n else n - d) =
          n + (m - 1) * (n - d) := by
      rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
      simp
    have htotal : I.card ≤ n + (m - 1) * (n - d) := by
      calc
        I.card = ∑ b : Fin m, (planeFiber I b).card :=
          (planeFiber_card_sum I).symm
        _ ≤ ∑ b : Fin m, if b = a then n else n - d := hsum_bound
        _ = n + (m - 1) * (n - d) := hsum_ite
    have hm1 : 1 ≤ m := le_trans (by omega) (le_of_lt hm)
    have harith :
        n + (m - 1) * (n - d) = m * (n - d) + d := by
      calc
        n + (m - 1) * (n - d) =
            (n - d) + d + (m - 1) * (n - d) := by
          rw [Nat.sub_add_cancel hdn]
        _ = ((m - 1) + 1) * (n - d) + d := by
          rw [Nat.add_mul]
          ac_rfl
        _ = m * (n - d) + d := by
          rw [Nat.sub_add_cancel hm1]
    omega
  rcases hsecond with ⟨b, hba, hb⟩
  exact ⟨a, b, Ne.symm hba, ha, hb⟩

/-- The first selected fiber may be chosen maximal, as in the paper's
largest-fiber averaging step, while retaining a distinct large second fiber. -/
theorem exists_two_planeFibers_large_with_max
    {m n d : ℕ} (I : Finset (PlaneVertex m n))
    (hm : 1 < m) (hdn : d ≤ n)
    (hI : m * (n - d) + d + 1 ≤ I.card) :
    ∃ a b : Fin m, a ≠ b ∧
      n - d < (planeFiber I a).card ∧
      n - d < (planeFiber I b).card ∧
      I.card ≤ m * (planeFiber I a).card := by
  classical
  have hm0 : 0 < m := by omega
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  obtain ⟨a, _ha_univ, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun a => (planeFiber I a).card) huniv
  have hmax' : ∀ u : Fin m, (planeFiber I u).card ≤
      (planeFiber I a).card := by
    intro u
    exact hmax u (Finset.mem_univ u)
  have hcardmax : I.card ≤ m * (planeFiber I a).card := by
    rw [← planeFiber_card_sum I]
    calc
      (∑ u : Fin m, (planeFiber I u).card) ≤
          ∑ _u : Fin m, (planeFiber I a).card :=
        Finset.sum_le_sum fun u _ => hmax' u
      _ = m * (planeFiber I a).card := by simp
  rcases exists_two_planeFibers_large I hm hdn hI with ⟨u, v, huv, hu, hv⟩
  have ha_large : n - d < (planeFiber I a).card :=
    lt_of_lt_of_le hu (hmax' u)
  by_cases hau : a = u
  · have hav : a ≠ v := by
      intro hav
      exact huv (hau.symm.trans hav)
    exact ⟨a, v, hav, ha_large, hv, hcardmax⟩
  · exact ⟨a, u, hau, ha_large, hu, hcardmax⟩

/-- The number of plane vertices whose axis differs from a fixed plane axis. -/
theorem planeVertex_otherAxis_card_eq_mul
    {m n : ℕ} (v : PlaneVertex m n) :
    Fintype.card {w : PlaneVertex m n // v.1 ≠ w.1} = (m - 1) * n := by
  let eTail :
      {w : PlaneVertex m n // v.1 ≠ w.1} ≃
        Σ b : {b : Fin m // b ≠ v.1}, Fin n :=
    { toFun := fun w =>
        ⟨⟨w.1.1, by
            intro h
            exact w.2 h.symm⟩, w.1.2⟩
      invFun := fun q =>
        ⟨(q.1.1, q.2), by
          intro h
          exact q.1.2 h.symm⟩
      left_inv := by
        intro w
        rfl
      right_inv := by
        intro q
        rfl }
  rw [Fintype.card_congr eTail, Fintype.card_sigma]
  simp

/-- The number of ordered distinct-axis plane pairs, used by the paper's conditional plane
sampler. -/
theorem distinctPlanePair_card_eq_mul
    {m n : ℕ} :
    Fintype.card (DistinctPlanePair m n) =
      (m * n) * ((m - 1) * n) := by
  let ePair :
      DistinctPlanePair m n ≃
        Σ v : PlaneVertex m n, {w : PlaneVertex m n // v.1 ≠ w.1} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := by
        intro p
        rfl
      right_inv := by
        intro q
        rfl }
  rw [Fintype.card_congr ePair, Fintype.card_sigma]
  simp_rw [planeVertex_otherAxis_card_eq_mul]
  simp [PlaneVertex]

/-- The homogeneous `(m-1)`-fold tensor code appearing on a plane. -/
def planeCode {F K : Type*} [Field F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (b : Fin m) :
    Set (PlaneWord (F := F) m n b) :=
  NTensor.tensorCode (fun _ : {j // j ≠ b} => M)

/-- The `(m-1)`-dimensional view obtained by fixing one coordinate of a word. -/
def planeView {F : Type*} {m n : ℕ}
    (b : Fin m) (i : Fin n) (r : (Fin m → Fin n) → F) :
    (∀ _j : {j // j ≠ b}, Fin n) → F :=
  fun z => r ((Equiv.piSplitAt b (fun _ : Fin m => Fin n)).symm (i, z))

/-- The first-plane rejection event in the fixed-first-plane form of the tester sample space. -/
def planeTestFixedFirstReject
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (s : PlaneTestFixedFirstSample m n) : Prop :=
  c s.1 s.2.1 s.2.2.1 ≠
    planeView s.1 s.2.1 r s.2.2.1

/-- The fixed-first-plane equivalence transports the tester rejection event to the local
mismatch event on the first plane. -/
theorem planeTestExpandedReject_iff_fixedFirst
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (s : PlaneTestExpandedSample m n) :
    planeTestReject r c (planeTestExpandedToSample s) ↔
      planeTestFixedFirstReject r c (planeTestFixedFirstEquiv s) := by
  rcases s with ⟨a, i, b, j, x⟩
  let hab : a ≠ b := Ne.symm b.2
  let e₁ :
      (Fin m → Fin n) ≃
        (Fin n × (∀ k : {k // k ≠ a}, Fin n)) :=
    Equiv.piSplitAt a (fun _ : Fin m => Fin n)
  let z :
      (∀ k : {k // k ≠ a}, Fin n) :=
    (Equiv.piSplitAt (⟨b.1, b.2⟩ : {k // k ≠ a})
      (fun _ : {k // k ≠ a} => Fin n)).symm
      (j, fun k => x (commonAxisEquiv12 a b.1 hab k))
  have hz :
      (fun k : {k // k ≠ a} =>
        commonToIntersection a b.1 hab i j x k.1) = z := by
    exact commonToIntersection_residual_word12 a b.1 hab i j x
  have hp :
      e₁.symm (i, z) = commonToIntersection a b.1 hab i j x := by
    rw [← e₁.symm_apply_apply (commonToIntersection a b.1 hab i j x)]
    apply congrArg e₁.symm
    apply Prod.ext
    · simp [e₁, commonToIntersection]
    · change z = (fun k : {k // k ≠ a} =>
        commonToIntersection a b.1 hab i j x k.1)
      exact hz.symm
  change
    c a i (fun k : {k // k ≠ a} =>
      commonToIntersection a b.1 hab i j x k.1) ≠
        r (commonToIntersection a b.1 hab i j x) ↔
      c a i z ≠ r (e₁.symm (i, z))
  rw [hz, hp]

/-- The fixed-first-plane equivalence for the original tester sample space. -/
def planeTestFixedFirstEquivFromSample {m n : ℕ} :
    PlaneTestSample m n ≃ PlaneTestFixedFirstSample m n :=
  planeTestExpandedEquiv.symm.trans planeTestFixedFirstEquiv

/-! ### Fixed-first rejection fibers -/

/-- The rejected fixed-first samples with a prescribed first plane. -/
noncomputable def planeRejectPairSet
    {F : Type*} [DecidableEq F] {m n : ℕ} (a : Fin m) (i : Fin n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    Finset (PlanePointAxisPair m n a) := by
  classical
  exact Finset.univ.filter
    (fun t => planeTestFixedFirstReject r c ⟨a, ⟨i, t⟩⟩)

/-- A fixed first plane contributes its local Hamming support once for each
second axis in the tester fiber. -/
theorem planeRejectPairSet_card_eq_hamming_mul_axis
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (a : Fin m) (i : Fin n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (planeRejectPairSet a i r c).card =
      hammingDistance (planeView a i r) (c a i) *
        Fintype.card {b : Fin m // b ≠ a} := by
  classical
  unfold planeRejectPairSet
  rw [Finset.card_filter]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_product]
  have hcount :
      (∑ x : (∀ j : {j // j ≠ a}, Fin n),
          if c a i x ≠ planeView a i r x then 1 else 0) =
        hammingDistance (planeView a i r) (c a i) := by
    unfold hammingDistance
    rw [Finset.card_filter]
    apply Fintype.sum_congr
    intro x
    by_cases hx : c a i x = planeView a i r x
    · simp [hx]
    · have hx' : planeView a i r x ≠ c a i x := Ne.symm hx
      simp [hx, hx']
  have hcalc :
      (∑ x : (∀ j : {j // j ≠ a}, Fin n),
          ∑ y : {b : Fin m // b ≠ a},
            if c a i x ≠ planeView a i r x then 1 else 0) =
        hammingDistance (planeView a i r) (c a i) *
          Fintype.card {b : Fin m // b ≠ a} := by
    have hinner :
        ∀ x : (∀ j : {j // j ≠ a}, Fin n),
          (∑ y : {b : Fin m // b ≠ a},
            if c a i x ≠ planeView a i r x then 1 else 0) =
          if c a i x ≠ planeView a i r x then
            Fintype.card {b : Fin m // b ≠ a} else 0 := by
      intro x
      by_cases hx : c a i x ≠ planeView a i r x <;> simp [hx]
    calc
      (∑ x : (∀ j : {j // j ≠ a}, Fin n),
          ∑ y : {b : Fin m // b ≠ a},
            if c a i x ≠ planeView a i r x then 1 else 0) =
          ∑ x : (∀ j : {j // j ≠ a}, Fin n),
            if c a i x ≠ planeView a i r x then
              Fintype.card {b : Fin m // b ≠ a} else 0 := by
        apply Fintype.sum_congr
        intro x
        exact hinner x
      _ = ∑ x : (∀ j : {j // j ≠ a}, Fin n),
          (if c a i x ≠ planeView a i r x then 1 else 0) *
            Fintype.card {b : Fin m // b ≠ a} := by
        apply Fintype.sum_congr
        intro x
        by_cases hx : c a i x ≠ planeView a i r x <;> simp [hx]
      _ = (∑ x : (∀ j : {j // j ≠ a}, Fin n),
            if c a i x ≠ planeView a i r x then 1 else 0) *
          Fintype.card {b : Fin m // b ≠ a} := by
        rw [Finset.sum_mul]
      _ = hammingDistance (planeView a i r) (c a i) *
          Fintype.card {b : Fin m // b ≠ a} := by
        rw [hcount]
  have hpred :
      (∑ x : (∀ j : {j // j ≠ a}, Fin n),
          ∑ y : {b : Fin m // b ≠ a},
            if planeTestFixedFirstReject r c ⟨a, ⟨i, (x, y)⟩⟩ then 1 else 0) =
        (∑ x : (∀ j : {j // j ≠ a}, Fin n),
          ∑ y : {b : Fin m // b ≠ a},
            if c a i x ≠ planeView a i r x then 1 else 0) := by
    apply Fintype.sum_congr
    intro x
    apply Fintype.sum_congr
    intro y
    by_cases hx : c a i x ≠ planeView a i r x <;>
      simp [planeTestFixedFirstReject, hx]
  rw [hpred]
  exact hcalc

/-- The rejected samples in the fixed-first-plane form of the tester sample space. -/
noncomputable def planeTestFixedFirstRejectSet
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    Finset (PlaneTestFixedFirstSample m n) := by
  classical
  exact Finset.univ.filter (planeTestFixedFirstReject r c)

/-- The fixed-first rejection filter splits exactly into its `(a,i)` fibers. -/
theorem planeTestFixedFirstRejectSet_card_eq_sum_planeRejectPair
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (planeTestFixedFirstRejectSet r c).card =
      ∑ a : Fin m, ∑ i : Fin n,
        (planeRejectPairSet a i r c).card := by
  classical
  unfold planeTestFixedFirstRejectSet
  rw [Finset.card_filter]
  rw [← Finset.univ_sigma_univ]
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.univ_sigma_univ]
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  unfold planeRejectPairSet
  rw [Finset.card_filter]

/-- The number of rejected fixed-first samples is the sum over first planes of the Hamming
distance between the plane view and its chosen codeword, times the number `m - 1` of second
axes. -/
theorem planeTestFixedFirstRejectSet_card_eq_sum_hamming_mul_axis
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (planeTestFixedFirstRejectSet r c).card =
      ∑ a : Fin m, ∑ i : Fin n,
        hammingDistance (planeView a i r) (c a i) *
          Fintype.card {b : Fin m // b ≠ a} := by
  rw [planeTestFixedFirstRejectSet_card_eq_sum_planeRejectPair]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro i
  exact planeRejectPairSet_card_eq_hamming_mul_axis (F := F) a i r c

/-- The rejected samples of the tester. -/
noncomputable def planeTestRejectSet
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    Finset (PlaneTestSample m n) := by
  classical
  exact Finset.univ.filter (planeTestReject r c)

/-- The fixed-first reindexing preserves the number of rejected samples. -/
theorem planeTestRejectSet_card_eq_fixedFirstRejectSet
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (planeTestRejectSet r c).card =
      (planeTestFixedFirstRejectSet r c).card := by
  classical
  let e := planeTestFixedFirstEquivFromSample (m := m) (n := n)
  have hpred : ∀ s : PlaneTestSample m n,
      planeTestReject r c s ↔
        planeTestFixedFirstReject r c (e s) := by
    intro s
    change planeTestReject r c s ↔
      planeTestFixedFirstReject r c
        (planeTestFixedFirstEquiv (planeTestSampleToExpanded s))
    have h := planeTestExpandedReject_iff_fixedFirst r c
      (planeTestSampleToExpanded s)
    rw [planeTestExpanded_right_inv] at h
    exact h
  let sube := e.subtypeEquiv hpred
  have hsource : (planeTestRejectSet r c).card =
      Fintype.card {s : PlaneTestSample m n // planeTestReject r c s} := by
    symm
    simpa [planeTestRejectSet] using
      (Fintype.card_subtype (fun s : PlaneTestSample m n =>
        planeTestReject r c s))
  have htarget : (planeTestFixedFirstRejectSet r c).card =
      Fintype.card {s : PlaneTestFixedFirstSample m n //
        planeTestFixedFirstReject r c s} := by
    symm
    simpa [planeTestFixedFirstRejectSet] using
      (Fintype.card_subtype (fun s : PlaneTestFixedFirstSample m n =>
        planeTestFixedFirstReject r c s))
  rw [hsource, htarget]
  exact Fintype.card_congr sube

/-- The tester rejection probability equals the average, over planes, of the relative distance
between the plane view and its chosen closest codeword. -/
theorem planeTestRejectProbability_eq_planeVertex_avg
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (planeTestRejectSet r c).card /
      (Fintype.card (PlaneTestSample m n) : ℝ) =
    Probability.avg (fun v : PlaneVertex m n =>
      relativeDistance (planeView v.1 v.2 r) (c v.1 v.2)) := by
  classical
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm
  let : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsample :
      Fintype.card (PlaneTestSample m n) =
        Fintype.card (PlaneTestFixedFirstSample m n) :=
    Fintype.card_congr (planeTestFixedFirstEquivFromSample (m := m) (n := n))
  rw [planeTestRejectSet_card_eq_fixedFirstRejectSet]
  rw [planeTestFixedFirstRejectSet_card_eq_sum_hamming_mul_axis]
  rw [hsample, planeTestFixedFirstSample_card_eq_mul]
  change _ =
    Probability.avg (fun ab : Fin m × Fin n =>
      relativeDistance (planeView ab.1 ab.2 r) (c ab.1 ab.2))
  rw [Probability.avg_product_right_eq_avg_sum_div
    (f := fun a i => relativeDistance (planeView a i r) (c a i))]
  simp_rw [relativeDistance, planeResidual_card_eq_pow]
  rw [Probability.avg_fin_eq_sum_div]
  simp only [Fintype.card_fin]
  simp_rw [planeOtherAxis_card_eq_sub]
  push_cast
  have hsum_div :
      (∑ a : Fin m, ∑ i : Fin n,
        (hammingDistance (planeView a i r) (c a i) : ℝ) /
          (n : ℝ) ^ (m - 1)) =
        (∑ a : Fin m, ∑ i : Fin n,
          (hammingDistance (planeView a i r) (c a i) : ℝ)) /
          (n : ℝ) ^ (m - 1) := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
    apply Fintype.sum_congr
    intro a
    rw [Finset.sum_mul]
  rw [hsum_div]
  have hsum_mul :
      (∑ a : Fin m, ∑ i : Fin n,
        (hammingDistance (planeView a i r) (c a i) : ℝ) *
          ((m - 1 : ℕ) : ℝ)) =
        (∑ a : Fin m, ∑ i : Fin n,
          (hammingDistance (planeView a i r) (c a i) : ℝ)) *
          ((m - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    apply Fintype.sum_congr
    intro a
    rw [Finset.sum_mul]
  rw [hsum_mul]
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hm1nat : 0 < m - 1 := Nat.sub_pos_of_lt hm
  have hm1Rpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hm1nat
  have hm1R : ((m - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1Rpos
  have hpowR : ((n : ℝ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ hnR
  field_simp [hmR, hnR, hm1R, hpowR]

/-- The upper bound on the tester rejection probability: it is at most `τ` plus the
`τ`-threshold error of the plane views. -/
theorem planeTestRejectProbability_le_tau_add_thresholdError
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (hc : ∀ b i,
      distanceToCode (planeCode M b) (planeView b i r) =
        relativeDistance (planeView b i r) (c b i))
    (hm : 1 < m) (hn : 0 < n) (hτ : 0 ≤ τ) :
    (planeTestRejectSet r c).card /
      (Fintype.card (PlaneTestSample m n) : ℝ) ≤
      τ + thresholdError
        (fun v : PlaneVertex m n =>
          distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ := by
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm
  let : Nonempty (PlaneVertex m n) :=
    ⟨⟨⟨0, hm0⟩, ⟨0, hn⟩⟩⟩
  calc
    (planeTestRejectSet r c).card /
        (Fintype.card (PlaneTestSample m n) : ℝ) =
        Probability.avg (fun v : PlaneVertex m n =>
          relativeDistance (planeView v.1 v.2 r) (c v.1 v.2)) :=
      planeTestRejectProbability_eq_planeVertex_avg hm hn r c
    _ ≤ Probability.avg (fun v : PlaneVertex m n =>
        τ + if τ < distanceToCode (planeCode M v.1)
            (planeView v.1 v.2 r) then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro v
      by_cases hbad : τ < distanceToCode (planeCode M v.1)
          (planeView v.1 v.2 r)
      · let : Nonempty (∀ j : {j // j ≠ v.1}, Fin n) :=
          ⟨fun _ => ⟨0, hn⟩⟩
        have hcard :
            0 < (Fintype.card (∀ j : {j // j ≠ v.1}, Fin n) : ℝ) := by
          rw [planeResidual_card_eq_pow]
          positivity
        have hreal :
            (hammingDistance (planeView v.1 v.2 r) (c v.1 v.2) : ℝ) ≤
              (Fintype.card (∀ j : {j // j ≠ v.1}, Fin n) : ℝ) := by
          unfold hammingDistance
          exact_mod_cast Finset.card_filter_le
            (s := (Finset.univ : Finset (∀ j : {j // j ≠ v.1}, Fin n)))
            (p := fun x => planeView v.1 v.2 r x ≠ c v.1 v.2 x)
        have hle : relativeDistance (planeView v.1 v.2 r) (c v.1 v.2) ≤ 1 := by
          apply (div_le_iff₀ hcard).2
          simpa using hreal
        have hupper : (1 : ℝ) ≤ τ + 1 := by
          linarith
        simpa [hbad] using le_trans hle hupper
      · have hdist : distanceToCode (planeCode M v.1)
            (planeView v.1 v.2 r) ≤ τ := le_of_not_gt hbad
        have hle : relativeDistance (planeView v.1 v.2 r) (c v.1 v.2) ≤ τ := by
          rw [← hc v.1 v.2]
          exact hdist
        simpa [hbad] using hle
    _ = τ + thresholdError
        (fun v : PlaneVertex m n =>
          distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ := by
      rw [Probability.avg_const_add]
      rfl

/-- The upper tester bound in the paper's form `κ ≤ τ + ε`, for any `ε` bounding the
`τ`-threshold error. -/
theorem planeTestRejectProbability_le_tau_add_of_thresholdError_le
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ ε : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (hc : ∀ b i,
      distanceToCode (planeCode M b) (planeView b i r) =
        relativeDistance (planeView b i r) (c b i))
    (hm : 1 < m) (hn : 0 < n) (hτ : 0 ≤ τ)
    (hε : thresholdError
      (fun v : PlaneVertex m n =>
        distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ ≤ ε) :
    (planeTestRejectSet r c).card /
      (Fintype.card (PlaneTestSample m n) : ℝ) ≤ τ + ε := by
  calc
    (planeTestRejectSet r c).card /
        (Fintype.card (PlaneTestSample m n) : ℝ) ≤
        τ + thresholdError
          (fun v : PlaneVertex m n =>
            distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ :=
      planeTestRejectProbability_le_tau_add_thresholdError M r τ c hc hm hn hτ
    _ ≤ τ + ε := by
      simpa [add_comm] using add_le_add_left hε τ

/-- The coordinate rectangle retaining two selected plane fibers. -/
def twoAxisCoordinates {m n : ℕ} (a b : Fin m)
    (I₁ I₂ : Finset (Fin n)) (j : Fin m) : Finset (Fin n) :=
  if j = a then I₁ else if j = b then I₂ else Finset.univ

/-- A partial word assembled from the codewords on the `a`-planes. -/
def partialPlaneWord {F : Type*}
    {m n : ℕ} (a b : Fin m)
    (I₁ I₂ : Finset (Fin n))
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j) :
    (∀ j, twoAxisCoordinates a b I₁ I₂ j) → F :=
  fun x => c a (x a).1 (fun j => (x j.1).1)

/-- Agreement of two selected plane codewords on their intersection. -/
def planeConsistent {F : Type*}
    {m n : ℕ} (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (a b : Fin m) (i₁ i₂ : Fin n) : Prop :=
  ∀ p : Fin m → Fin n, p a = i₁ → p b = i₂ →
    c a i₁ (fun j => p j.1) = c b i₂ (fun j => p j.1)

/-- The plane tensor code is nonempty because it contains the zero word. -/
theorem zero_mem_planeCode {F K : Type*} [Field F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (b : Fin m) :
    (0 : PlaneWord (F := F) m n b) ∈ planeCode M b := by
  refine ⟨0, ?_⟩
  funext x
  simp [NTensor.tensorEval]

/-- A finite nonempty code contains a word attaining `distanceToCode`. -/
theorem exists_closest_word
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (Word Index Alphabet)} {r : Word Index Alphabet}
    (hC : C.Nonempty) :
    ∃ c, c ∈ C ∧ distanceToCode C r = relativeDistance r c := by
  classical
  let candidates :=
    (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C)
  have hcandidates : candidates.Nonempty := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simp [candidates, hc]⟩
  unfold distanceToCode
  dsimp
  rw [dite_eq_left hcandidates]
  obtain ⟨c, hc, heq⟩ :=
    Finset.exists_mem_eq_inf' hcandidates (fun c => relativeDistance r c)
  refine ⟨c, ?_, heq⟩
  exact (Finset.mem_filter.mp hc).2

/-- A component codeword determined on a retained rectangle gives an
injective restricted generator map. -/
theorem restricted_vecMulLinear_injective
    {F K : Type*} [Field F] [Fintype K]
    {n : ℕ} (M : Matrix K (Fin n) F) (I : Finset (Fin n))
    (hM : Function.Injective M.vecMulLinear)
    (hI : Set.InjOn (Projection.restrictWord I) (Tensor.generatorCode M)) :
    Function.Injective
      (fun u : K → F => fun i : I => ∑ k : K, u k * M k i.1) := by
  intro u v huv
  apply hM
  apply hI
  · exact ⟨u, rfl⟩
  · exact ⟨v, rfl⟩
  funext i
  change (∑ k : K, u k * M k i.1) = ∑ k : K, v k * M k i.1
  exact congrFun huv i

/-- Restricting a component codeword gives a word for the restricted matrix. -/
theorem restricted_generatorCode_mem
    {F K : Type*} [Field F] [Fintype K]
    {n : ℕ} (M : Matrix K (Fin n) F) (I : Finset (Fin n))
    {v : Fin n → F} (hv : v ∈ Tensor.generatorCode M) :
    (fun i : I => v i.1) ∈
      Tensor.generatorCode (fun k i => M k i.1) := by
  rcases hv with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  funext i
  change (∑ k : K, u k * M k i.1) = v i.1
  exact congrFun hu i.1

/-- Hamming distance is invariant under reindexing by a finite equivalence. -/
theorem hammingDistance_comp_equiv
    {α β F : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [DecidableEq F] (e : α ≃ β) (r s : β → F) :
    hammingDistance (fun x => r (e x)) (fun x => s (e x)) =
      hammingDistance r s := by
  classical
  unfold hammingDistance
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e
    (fun x => if r (e x) ≠ s (e x) then 1 else 0)
    (fun y => if r y ≠ s y then 1 else 0)
    (by intro x; rfl)

/-- Relative distance is invariant under a finite reindexing equivalence. -/
theorem relativeDistance_comp_equiv
    {α β F : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [DecidableEq F] (e : α ≃ β) (r s : β → F) :
    relativeDistance (fun x => r (e x)) (fun x => s (e x)) =
      relativeDistance r s := by
  unfold relativeDistance
  rw [hammingDistance_comp_equiv e r s, Fintype.card_congr e]

/-- A selected collection of close fibers gives the corresponding global
proximity estimate. -/
theorem relativeDistance_prod_fiber_le
    {A B F : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B] [DecidableEq F]
    (r s : A × B → F) (I : Finset A) (τ : ℝ)
    (hplane : ∀ a, a ∈ I →
      relativeDistance (fun b : B => r (a, b))
        (fun b : B => s (a, b)) ≤ τ) :
    relativeDistance r s ≤
      1 - ((I.card : ℝ) / (Fintype.card A : ℝ)) * (1 - τ) := by
  classical
  have hcount :
      hammingDistance r s =
        ∑ a : A, hammingDistance (fun b : B => r (a, b))
          (fun b : B => s (a, b)) := by
    unfold hammingDistance
    rw [Finset.card_filter]
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.card_filter]
  have hcountR :
      (hammingDistance r s : ℝ) =
        ∑ a : A, (hammingDistance (fun b : B => r (a, b))
          (fun b : B => s (a, b)) : ℝ) := by
    rw [hcount]
    norm_num
  have hcardA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  have hcardBpos : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hfiber :
      ∀ a, (hammingDistance (fun b : B => r (a, b))
          (fun b : B => s (a, b)) : ℝ) ≤
        (if a ∈ I then τ * (Fintype.card B : ℝ)
          else (Fintype.card B : ℝ)) := by
    intro a
    by_cases ha : a ∈ I
    · simp only [ha, ↓reduceIte]
      have h := hplane a ha
      unfold relativeDistance at h
      exact (div_le_iff₀ hcardBpos).mp h
    · simp only [ha, ↓reduceIte]
      exact_mod_cast (Finset.card_filter_le _ _)
  have hsum :
      (∑ a : A, (hammingDistance (fun b : B => r (a, b))
          (fun b : B => s (a, b)) : ℝ)) ≤
        ∑ a : A, (if a ∈ I then τ * (Fintype.card B : ℝ)
          else (Fintype.card B : ℝ)) :=
    Finset.sum_le_sum fun a _ha => hfiber a
  have hbound :
      (∑ a : A, (hammingDistance (fun b : B => r (a, b))
          (fun b : B => s (a, b)) : ℝ)) ≤
        (Fintype.card A : ℝ) * (Fintype.card B : ℝ) -
          (I.card : ℝ) * (1 - τ) * (Fintype.card B : ℝ) := by
    calc
      _ ≤ ∑ a : A, (if a ∈ I then τ * (Fintype.card B : ℝ)
          else (Fintype.card B : ℝ)) := hsum
      _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) -
          (I.card : ℝ) * (1 - τ) * (Fintype.card B : ℝ) := by
        rw [Finset.sum_ite]
        have hmem :
            {x ∈ (Finset.univ : Finset A) | x ∈ I} = I := by
          ext x
          simp
        have hnot :
            {x ∈ (Finset.univ : Finset A) | ¬x ∈ I} = Iᶜ := by
          ext x
          simp
        rw [hmem, hnot]
        simp [Finset.sum_const, Finset.card_compl]
        have hIcard : I.card ≤ Fintype.card A := by
          simpa [Finset.card_univ] using
            Finset.card_le_card (Finset.subset_univ I)
        rw [Nat.cast_sub hIcard]
        ring
  calc
    relativeDistance r s =
        (∑ a : A, (hammingDistance (fun b : B => r (a, b))
          (fun b : B => s (a, b)) : ℝ)) /
          ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by
      unfold relativeDistance
      rw [hcountR, Fintype.card_prod, Nat.cast_mul]
    _ ≤ ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) -
          (I.card : ℝ) * (1 - τ) * (Fintype.card B : ℝ)) /
          ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) :=
      div_le_div_of_nonneg_right hbound (le_of_lt (mul_pos
        (by positivity) hcardBpos))
    _ = 1 - ((I.card : ℝ) / (Fintype.card A : ℝ)) * (1 - τ) := by
      field_simp

/-- The product-fiber estimate transported to the coordinate decomposition of a
plane. -/
theorem relativeDistance_planeView_le
    {F : Type*} [Fintype F] [DecidableEq F]
    {m n : ℕ} (a : Fin m) (hn : 0 < n)
    (r s : (Fin m → Fin n) → F) (I : Finset (Fin n)) (τ : ℝ)
    (hplane : ∀ i, i ∈ I →
      relativeDistance (planeView a i r) (planeView a i s) ≤ τ) :
    relativeDistance r s ≤
      1 - ((I.card : ℝ) / n) * (1 - τ) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (∀ j : {j // j ≠ a}, Fin n) :=
    ⟨fun _ => ⟨0, hn⟩⟩
  let e : (Fin n × (∀ j : {j // j ≠ a}, Fin n)) ≃
      (Fin m → Fin n) :=
    (Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm
  have hprod := relativeDistance_prod_fiber_le
    (fun p => r (e p)) (fun p => s (e p)) I τ (by
      intro i hi
      have hi' := hplane i hi
      change relativeDistance
          (fun b : (∀ j : {j // j ≠ a}, Fin n) =>
            r ((Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm (i, b)))
          (fun b : (∀ j : {j // j ≠ a}, Fin n) =>
            s ((Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm (i, b))) ≤ τ at hi'
      exact hi')
  rw [relativeDistance_comp_equiv e r s] at hprod
  simpa using hprod

/-- The zero word is always in a tensor code. -/
theorem zero_mem_tensorCode
    {F Axis : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Axis] [DecidableEq Axis]
    {K N : Axis → Type*} [∀ b, Fintype (K b)]
    (M : ∀ b, Matrix (K b) (N b) F) :
    (0 : NTensor.AxisWord N F) ∈ NTensor.tensorCode M := by
  refine ⟨0, ?_⟩
  funext i
  simp [NTensor.tensorEval]

/-- Tensor-code words are closed under pointwise subtraction. -/
theorem tensorCode_sub
    {F Axis : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Axis] [DecidableEq Axis]
    {K N : Axis → Type*} [∀ b, Fintype (K b)]
    (M : ∀ b, Matrix (K b) (N b) F)
    {r s : NTensor.AxisWord N F}
    (hr : r ∈ NTensor.tensorCode M) (hs : s ∈ NTensor.tensorCode M) :
    (fun i => r i - s i) ∈ NTensor.tensorCode M := by
  rcases hr with ⟨X, rfl⟩
  rcases hs with ⟨Y, rfl⟩
  refine ⟨fun k => X k - Y k, ?_⟩
  funext i
  unfold NTensor.tensorEval
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]

/-- The coordinate projection of the support where two tensor words disagree. -/
def tensorDisagreementProjection
    {F Axis : Type*} [DecidableEq F] [Fintype Axis] [DecidableEq Axis]
    {N : Axis → Type*} [∀ b, Fintype (N b)]
    [∀ b, DecidableEq (N b)]
    (a : Axis) (r s : NTensor.AxisWord N F) : Finset (N a) :=
  ((Finset.univ : Finset (∀ b, N b)).filter (fun p => r p ≠ s p)).image
    (fun p => p a)

/-- A nonzero tensor-code difference projects to at least the component
distance on every coordinate.  This is the per-axis support statement used in
the Structure-of-`G` part of Lemma 3.2. -/
theorem tensorCode_disagreementProjection_card_ge
    {F Axis : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Axis] [DecidableEq Axis]
    {K N : Axis → Type*} [∀ b, Fintype (K b)]
    [∀ b, Fintype (N b)] [∀ b, DecidableEq (K b)]
    [∀ b, DecidableEq (N b)]
    (M : ∀ b, Matrix (K b) (N b) F)
    (d : Axis → ℕ)
    (hd : ∀ b {x y : N b → F},
      x ∈ Tensor.generatorCode (M b) →
      y ∈ Tensor.generatorCode (M b) →
      x ≠ y → d b ≤ hammingDistance x y)
    {r s : NTensor.AxisWord N F}
    (hr : r ∈ NTensor.tensorCode M) (hs : s ∈ NTensor.tensorCode M)
    (hrs : r ≠ s) (a : Axis) :
    d a ≤ (tensorDisagreementProjection a r s).card := by
  let t : NTensor.AxisWord N F := fun p => r p - s p
  have ht : t ∈ NTensor.tensorCode M := tensorCode_sub M hr hs
  have htne : t ≠ 0 := by
    intro ht0
    apply hrs
    funext i
    have hi := congrFun ht0 i
    dsimp [t] at hi
    exact sub_eq_zero.mp hi
  obtain ⟨p, hp⟩ : ∃ p : (∀ b, N b), t p ≠ 0 := by
    by_contra h
    apply htne
    funext p
    by_contra hp'
    exact h ⟨p, hp'⟩
  let z : (∀ j : {j // j ≠ a}, N j) := fun j => p j.1
  have hcoord :
      (Equiv.piSplitAt a N).symm (p a, z) = p := by
    funext b
    by_cases hba : b = a
    · subst b
      simp [Equiv.piSplitAt_symm_apply]
    · simp [Equiv.piSplitAt_symm_apply, hba, z]
  have hslice :
      NTensor.axisSlice a z t ∈ Tensor.generatorCode (M a) :=
    NTensor.axisSlice_mem_generatorCode a z M ht
  have hslice_ne : NTensor.axisSlice a z t ≠ (0 : N a → F) := by
    intro hzero
    apply hp
    rw [← hcoord]
    simpa [NTensor.axisSlice] using congrFun hzero (p a)
  have hzero : (0 : N a → F) ∈ Tensor.generatorCode (M a) := by
    refine ⟨0, ?_⟩
    exact (M a).vecMulLinear.map_zero
  have hdist :
      d a ≤ hammingDistance (NTensor.axisSlice a z t) (0 : N a → F) :=
    hd a hslice hzero hslice_ne
  let S : Finset (N a) :=
    (Finset.univ : Finset (N a)).filter
      (fun i => NTensor.axisSlice a z t i ≠ 0)
  have hsub : S ⊆ tensorDisagreementProjection a r s := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    apply Finset.mem_image.mpr
    refine ⟨(Equiv.piSplitAt a N).symm (i, z), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro heq
      apply hi'.2
      change t ((Equiv.piSplitAt a N).symm (i, z)) = 0
      dsimp [t]
      rw [heq]
      simp
    · simp [Equiv.piSplitAt_symm_apply]
  have hcard :
      hammingDistance (NTensor.axisSlice a z t) (0 : N a → F) = S.card := by
    simp [hammingDistance, S]
  calc
    d a ≤ hammingDistance (NTensor.axisSlice a z t) (0 : N a → F) := hdist
    _ = S.card := hcard
    _ ≤ (tensorDisagreementProjection a r s).card :=
      Finset.card_le_card hsub

/-- Fixing one coordinate of a tensor-code word leaves a tensor-code word on
the remaining axes. -/
theorem pointSlice_mem_tensorCode
    {F Axis : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Axis] [DecidableEq Axis]
    {K N : Axis → Type*} [∀ b, Fintype (K b)]
    [∀ b, Fintype (N b)] [∀ b, DecidableEq (K b)]
    [∀ b, DecidableEq (N b)]
    (M : ∀ b, Matrix (K b) (N b) F)
    (hM : ∀ b, Function.Injective (M b).vecMulLinear)
    {r : NTensor.AxisWord N F} (hr : r ∈ NTensor.tensorCode M)
    (a : Axis) (i : N a) :
    (fun z : (∀ j : {j // j ≠ a}, N j) =>
      r ((Equiv.piSplitAt a N).symm (i, z))) ∈
      NTensor.tensorCode (fun j : {j // j ≠ a} => M j.1) := by
  let q : (∀ j : {j // j ≠ a}, N j) → F :=
    fun z => r ((Equiv.piSplitAt a N).symm (i, z))
  change q ∈ NTensor.tensorCode (fun j : {j // j ≠ a} => M j.1)
  apply (NTensor.tensorCode_iff_axisSlices
    (M := fun j : {j // j ≠ a} => M j.1)
    (hM := fun j => hM j.1)).2
  intro b w
  let zOrig : (∀ j : {j // j ≠ b.1}, N j) :=
    fun j =>
      dite (j.1 = a)
        (fun h => h.symm.rec i)
        (fun h => w ⟨⟨j.1, h⟩, by
          intro heq
          exact j.2 (congrArg Subtype.val heq)⟩)
  have hcoord (ib : N b.1) :
      (Equiv.piSplitAt a N).symm
          (i, (Equiv.piSplitAt b
            (fun j : {j // j ≠ a} => N j.1)).symm (ib, w)) =
        (Equiv.piSplitAt b.1 N).symm (ib, zOrig) := by
    funext j
    by_cases hja : j = a
    · subst j
      simp only [Equiv.piSplitAt_symm_apply]
      by_cases hab : a = b.1
      · exact (b.2 hab.symm).elim
      · simp [hab, zOrig]
    · by_cases hjb : j = b.1
      · subst j
        simp only [Equiv.piSplitAt_symm_apply]
        simp_all
      · have hres : (⟨j, hja⟩ : {j // j ≠ a}) ≠ b := by
          intro heq
          exact hjb (congrArg Subtype.val heq)
        simp only [Equiv.piSplitAt_symm_apply]
        simp_all [zOrig]
  have hEq :
      NTensor.axisSlice b w q = NTensor.axisSlice b.1 zOrig r := by
    funext ib
    change r ((Equiv.piSplitAt a N).symm
        (i, (Equiv.piSplitAt b
          (fun j : {j // j ≠ a} => N j.1)).symm (ib, w))) =
      r ((Equiv.piSplitAt b.1 N).symm (ib, zOrig))
    rw [hcoord]
  rw [hEq]
  exact NTensor.axisSlice_mem_generatorCode b.1 zOrig M hr

/-- Hamming distance decomposes into the distances of the slices obtained by
fixing all axes except one. -/
theorem hammingDistance_axisSlices
    {F Axis : Type*} [Fintype F] [DecidableEq F]
    [Fintype Axis] [DecidableEq Axis]
    {N : Axis → Type*} [∀ b, Fintype (N b)]
    [∀ b, DecidableEq (N b)]
    (a : Axis) (r s : NTensor.AxisWord N F) :
    hammingDistance r s =
      ∑ z : (∀ j : {j // j ≠ a}, N j),
        hammingDistance (NTensor.axisSlice a z r)
          (NTensor.axisSlice a z s) := by
  classical
  unfold hammingDistance
  rw [Finset.card_filter]
  rw [Fintype.sum_equiv (Equiv.piSplitAt a N)
    (fun x => if r x ≠ s x then 1 else 0)
    (fun p => if r ((Equiv.piSplitAt a N).symm p) ≠
        s ((Equiv.piSplitAt a N).symm p) then 1 else 0) (by
      intro x
      simp only [Equiv.symm_apply_apply])]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_product]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro i hi
  simp only [NTensor.axisSlice]
  rfl

/-- A nonzero tensor-code word has Hamming weight at least the product of the
component distance bounds. -/
theorem tensorCode_nonzero_hammingDistance_ge_prod
    {F Axis : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Axis] [DecidableEq Axis]
    {K N : Axis → Type*} [∀ b, Fintype (K b)]
    [∀ b, Fintype (N b)] [∀ b, DecidableEq (K b)]
    [∀ b, DecidableEq (N b)]
    (M : ∀ b, Matrix (K b) (N b) F)
    (hM : ∀ b, Function.Injective (M b).vecMulLinear)
    (d : Axis → ℕ)
    (hd : ∀ b {x y : N b → F},
      x ∈ Tensor.generatorCode (M b) →
      y ∈ Tensor.generatorCode (M b) →
      x ≠ y → d b ≤ hammingDistance x y)
    {t : NTensor.AxisWord N F}
    (ht : t ∈ NTensor.tensorCode M) (htne : t ≠ 0) :
    (∏ b, d b) ≤ hammingDistance t 0 := by
  classical
  cases isEmpty_or_nonempty Axis with
  | inl hEmpty =>
      let : IsEmpty Axis := hEmpty
      let i₀ : ∀ b, N b := fun b => isEmptyElim b
      let : Unique (∀ b, N b) :=
        { default := i₀
          uniq := by
            intro x
            funext b
            exact isEmptyElim b }
      have ht0 : t i₀ ≠ 0 := by
        intro hzero
        apply htne
        funext x
        have hx : x = i₀ := Subsingleton.elim _ _
        rw [hx]
        exact hzero
      have hfilter :
          (Finset.univ : Finset (∀ b, N b)).filter
              (fun x => t x ≠ (0 : NTensor.AxisWord N F) x) =
            Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro _
          trivial
        · intro _
          have hx : x = i₀ := Subsingleton.elim _ _
          rw [hx]
          change t i₀ ≠ 0
          exact ht0
      change (∏ b, d b) ≤
        ((Finset.univ : Finset (∀ b, N b)).filter
          (fun x => t x ≠ (0 : NTensor.AxisWord N F) x)).card
      have hprod : (∏ b, d b) = 1 := Fintype.prod_empty d
      rw [hprod, hfilter, Finset.card_univ, Fintype.card_unique]
  | inr hNonempty =>
      let a : Axis := Classical.choice hNonempty
      have hpoint : ∃ p : (∀ b, N b), t p ≠ 0 := by
        by_contra h
        apply htne
        funext p
        have hp : t p = 0 := by
          by_contra hp'
          exact h ⟨p, hp'⟩
        exact hp
      obtain ⟨p, hp⟩ := hpoint
      let z₀ : (∀ j : {j // j ≠ a}, N j) := fun j => p j.1
      let q : (∀ j : {j // j ≠ a}, N j.1) → F :=
        fun z => t ((Equiv.piSplitAt a N).symm (p a, z))
      have hq :
          q ∈ NTensor.tensorCode (fun j : {j // j ≠ a} => M j.1) := by
        exact pointSlice_mem_tensorCode M hM ht a (p a)
      have hqne : q ≠ 0 := by
        intro hq0
        have hqval := congrFun hq0 z₀
        have hcoord :
            (Equiv.piSplitAt a N).symm (p a, z₀) = p := by
          funext b
          by_cases hba : b = a
          · subst b
            simp [Equiv.piSplitAt_symm_apply]
          · simp [Equiv.piSplitAt_symm_apply, hba, z₀]
        apply hp
        change t ((Equiv.piSplitAt a N).symm (p a, z₀)) = 0 at hqval
        rw [hcoord] at hqval
        exact hqval
      have hres := tensorCode_nonzero_hammingDistance_ge_prod
        (Axis := {j // j ≠ a})
        (K := fun j => K j.1)
        (N := fun j => N j.1)
        (M := fun j => M j.1)
        (hM := fun j => hM j.1)
        (d := fun j => d j.1)
        (hd := fun j => hd j.1)
        (t := q) hq hqne
      have hzeroA : (0 : N a → F) ∈ Tensor.generatorCode (M a) := by
        refine ⟨0, ?_⟩
        exact (M a).vecMulLinear.map_zero
      have hfiber (z : ∀ j : {j // j ≠ a}, N j) :
          d a * (if q z ≠ 0 then 1 else 0) ≤
            hammingDistance (NTensor.axisSlice a z t) (0 : N a → F) := by
        by_cases hz : q z ≠ 0
        · simp [hz]
          have hqeq : q z = NTensor.axisSlice a z t (p a) := by
            rfl
          have hslice_ne :
              NTensor.axisSlice a z t ≠ (0 : N a → F) := by
            intro hzero'
            apply hz
            rw [hqeq, congrFun hzero' (p a)]
            rfl
          exact hd a (NTensor.axisSlice_mem_generatorCode a z M ht)
            hzeroA hslice_ne
        · simp [hz]
      have hsum :
          (∑ z, d a * (if q z ≠ 0 then 1 else 0)) ≤
            ∑ z, hammingDistance (NTensor.axisSlice a z t) (0 : N a → F) :=
        Finset.sum_le_sum fun z _hz => hfiber z
      have hqcard :
          hammingDistance q
              (0 : (∀ j : {j // j ≠ a}, N j.1) → F) =
            ∑ z, if q z ≠ 0 then 1 else 0 := by
        unfold hammingDistance
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro z hz
        rfl
      have hsum' :
          d a * hammingDistance q
              (0 : (∀ j : {j // j ≠ a}, N j.1) → F) ≤
            ∑ z, hammingDistance (NTensor.axisSlice a z t)
              (0 : N a → F) := by
        rw [hqcard, Finset.mul_sum]
        exact hsum
      have htotal :
          d a * hammingDistance q
              (0 : (∀ j : {j // j ≠ a}, N j.1) → F) ≤
            hammingDistance t 0 := by
        rw [hammingDistance_axisSlices a t 0]
        exact hsum'
      calc
        (∏ b, d b) = d a * ∏ j : {j // j ≠ a}, d j.1 := by
          rw [Fintype.prod_eq_mul_prod_subtype_ne (fun b => d b) a]
        _ ≤ d a * hammingDistance q
              (0 : (∀ j : {j // j ≠ a}, N j.1) → F) :=
          Nat.mul_le_mul_left _ hres
        _ ≤ hammingDistance t 0 := htotal
  termination_by Fintype.card Axis
  decreasing_by
    exact Fintype.card_subtype_lt (p := fun j : Axis => j ≠ a)
      (x := a) (by simp)

/-- Distinct words in a tensor code are separated by the product of the
component distance bounds. -/
theorem tensorCode_hammingDistance_ge_prod
    {F Axis : Type*} [Field F] [Fintype F] [DecidableEq Axis]
    [Fintype Axis] [DecidableEq F]
    {K N : Axis → Type*} [∀ b, Fintype (K b)]
    [∀ b, Fintype (N b)] [∀ b, DecidableEq (K b)]
    [∀ b, DecidableEq (N b)]
    (M : ∀ b, Matrix (K b) (N b) F)
    (hM : ∀ b, Function.Injective (M b).vecMulLinear)
    (d : Axis → ℕ)
    (hd : ∀ b {x y : N b → F},
      x ∈ Tensor.generatorCode (M b) →
      y ∈ Tensor.generatorCode (M b) →
      x ≠ y → d b ≤ hammingDistance x y)
    {r s : NTensor.AxisWord N F}
    (hr : r ∈ NTensor.tensorCode M) (hs : s ∈ NTensor.tensorCode M)
    (hrs : r ≠ s) :
    (∏ b, d b) ≤ hammingDistance r s := by
  let t : NTensor.AxisWord N F := fun i => r i - s i
  have ht : t ∈ NTensor.tensorCode M := tensorCode_sub M hr hs
  have htne : t ≠ 0 := by
    intro ht0
    apply hrs
    funext i
    have hi := congrFun ht0 i
    dsimp [t] at hi
    exact sub_eq_zero.mp hi
  have hweight := tensorCode_nonzero_hammingDistance_ge_prod
    M hM d hd ht htne
  have hdist : hammingDistance t 0 = hammingDistance r s := by
    unfold hammingDistance
    apply congrArg Finset.card
    congr 1
    ext i
    simp [t, sub_ne_zero]
  rw [hdist] at hweight
  exact hweight

/-- Tensor-code membership is preserved by reindexing the axis coordinates. -/
theorem tensorCode_comp_axisEquiv
    {F K N A B : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [Fintype N] [DecidableEq K] [DecidableEq N]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix K N F) (e : A ≃ B)
    {r : (A → N) → F}
    (hr : r ∈ NTensor.tensorCode (fun _ : A => M)) :
    (fun x : B → N => r (fun a => x (e a))) ∈
      NTensor.tensorCode (fun _ : B => M) := by
  rcases hr with ⟨X, rfl⟩
  let eCoeff : (A → K) ≃ (B → K) :=
    Equiv.piCongrLeft (fun _ : B => K) e
  refine ⟨fun y => X (eCoeff.symm y), ?_⟩
  funext x
  unfold NTensor.tensorEval
  rw [Fintype.sum_equiv eCoeff
    (fun k => X k * ∏ a, M (k a) (x (e a)))
    (fun y => X (eCoeff.symm y) * ∏ b, M (y b) (x b)) (by
      intro k
      have hprod :
          ∏ a, M (k a) (x (e a)) =
            ∏ b, M ((eCoeff k) b) (x b) := by
        rw [Fintype.prod_equiv e
          (fun a => M (k a) (x (e a)))
          (fun b => M ((eCoeff k) b) (x b)) (by
            intro a
            simp [eCoeff])]
      rw [hprod]
      congr 1
      simp [eCoeff])]

/-- The two restrictions of an inconsistent plane pair are distinct words on
the common residual axis family, and hence inherit the tensor distance bound.
This is the common-`(m-2)`-axis step in Lemma 3.2. -/
theorem planePair_commonAxisDistance
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (r₁ : (∀ _j : {j // j ≠ a}, Fin n) → F)
    (r₂ : (∀ _j : {j // j ≠ b}, Fin n) → F)
    (hr₁ : r₁ ∈ NTensor.tensorCode (fun _ : {j // j ≠ a} => M))
    (hr₂ : r₂ ∈ NTensor.tensorCode (fun _ : {j // j ≠ b} => M))
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        r₁ (fun j => p j.1) ≠ r₂ (fun j => p j.1)) :
    (∏ _ : CommonAxis m a b, d) ≤
      hammingDistance
        (fun x : CommonAxis m a b → Fin n =>
          r₁ ((Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
            (fun _ : {j // j ≠ a} => Fin n)).symm
              (i₂, fun j => x (commonAxisEquiv12 a b hab j))))
        (fun x : CommonAxis m a b → Fin n =>
          r₂ ((Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
            (fun _ : {j // j ≠ b} => Fin n)).symm
              (i₁, fun j => x (commonAxisEquiv21 a b hab j)))) := by
  let r₁' :
      (∀ j : {j : {j // j ≠ a} // j ≠
        (⟨b, Ne.symm hab⟩ : {j // j ≠ a})}, Fin n) → F :=
    fun z => r₁ ((Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
      (fun _ : {j // j ≠ a} => Fin n)).symm (i₂, z))
  let r₂' :
      (∀ j : {j : {j // j ≠ b} // j ≠
        (⟨a, hab⟩ : {j // j ≠ b})}, Fin n) → F :=
    fun z => r₂ ((Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
      (fun _ : {j // j ≠ b} => Fin n)).symm (i₁, z))
  have hr₁' : r₁' ∈ NTensor.tensorCode
      (fun _ : {j : {j // j ≠ a} // j ≠
        (⟨b, Ne.symm hab⟩ : {j // j ≠ a})} => M) := by
    dsimp [r₁']
    exact pointSlice_mem_tensorCode
      (fun _ : {j // j ≠ a} => M) (fun _ => hM) hr₁
      (⟨b, Ne.symm hab⟩ : {j // j ≠ a}) i₂
  have hr₂' : r₂' ∈ NTensor.tensorCode
      (fun _ : {j : {j // j ≠ b} // j ≠
        (⟨a, hab⟩ : {j // j ≠ b})} => M) := by
    dsimp [r₂']
    exact pointSlice_mem_tensorCode
      (fun _ : {j // j ≠ b} => M) (fun _ => hM) hr₂
      (⟨a, hab⟩ : {j // j ≠ b}) i₁
  have hneq :
      (fun x : CommonAxis m a b → Fin n =>
        r₁' (fun j => x (commonAxisEquiv12 a b hab j))) ≠
        (fun x : CommonAxis m a b → Fin n =>
          r₂' (fun j => x (commonAxisEquiv21 a b hab j))) := by
    rcases hdis with ⟨p, hpa, hpb, hne⟩
    intro heq
    apply hne
    have h12 :
        (Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
          (fun _ : {j // j ≠ a} => Fin n)).symm
            (i₂, fun j =>
              (fun x : CommonAxis m a b => p x.1)
                (commonAxisEquiv12 a b hab j)) =
          (fun j : {j // j ≠ a} => p j.1) := by
      funext j
      by_cases hj : j = (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
      · subst j
        simp [Equiv.piSplitAt_symm_apply, hpb]
      · have hja : j.1 ≠ b := by
          intro h
          apply hj
          apply Subtype.ext
          exact h
        simp [Equiv.piSplitAt_symm_apply, hj, commonAxisEquiv12]
    have h21 :
        (Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
          (fun _ : {j // j ≠ b} => Fin n)).symm
            (i₁, fun j =>
              (fun x : CommonAxis m a b => p x.1)
                (commonAxisEquiv21 a b hab j)) =
          (fun j : {j // j ≠ b} => p j.1) := by
      funext j
      by_cases hj : j = (⟨a, hab⟩ : {j // j ≠ b})
      · subst j
        simp [Equiv.piSplitAt_symm_apply, hpa]
      · have hjb : j.1 ≠ a := by
          intro h
          apply hj
          apply Subtype.ext
          exact h
        simp [Equiv.piSplitAt_symm_apply, hj, commonAxisEquiv21]
    rw [← h12, ← h21]
    exact congrFun heq (fun x : CommonAxis m a b => p x.1)
  have h₁ := tensorCode_comp_axisEquiv M (commonAxisEquiv12 a b hab) hr₁'
  have h₂ := tensorCode_comp_axisEquiv M (commonAxisEquiv21 a b hab) hr₂'
  have hdist := tensorCode_hammingDistance_ge_prod
    (M := fun _ : CommonAxis m a b => M)
    (hM := fun _ => hM)
    (d := fun _ : CommonAxis m a b => d)
    (hd := by
      intro _ x y hx hy hxy
      exact hd hx hy hxy)
    h₁ h₂ hneq
  simpa [r₁', r₂'] using hdist

/-- The finite set of ordered pairs `(v, w)` with `R v w`. -/
def relationPairSet {V : Type*} [Fintype V]
    (R : V → V → Prop) : Finset (V × V) := by
  classical
  exact ((Finset.univ : Finset V).product Finset.univ).filter
    (fun p => R p.1 p.2)

/-- A plane is bad when its local word is farther than the paper's threshold
from its plane tensor code. -/
def planeBad
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) (v : PlaneVertex m n) : Prop :=
  τ < distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)

/-- Two plane codewords are inconsistent when they disagree at a point in
their intersection. -/
def planeInconsistent
    {F : Type*} {m n : ℕ} [DecidableEq F]
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (v w : PlaneVertex m n) : Prop :=
  v.1 ≠ w.1 ∧ ∃ p : Fin m → Fin n,
    p v.1 = v.2 ∧ p w.1 = w.2 ∧
    c v.1 v.2 (fun j => p j.1) ≠ c w.1 w.2 (fun j => p j.1)

/-- The points in the intersection of two plane fibers where the two chosen plane words
disagree. -/
def intersectionDisagreementSet
    {F : Type*} {m n : ℕ} [DecidableEq F]
    (a b : Fin m) (i₁ i₂ : Fin n)
    (r₁ : (∀ _j : {j // j ≠ a}, Fin n) → F)
    (r₂ : (∀ _j : {j // j ≠ b}, Fin n) → F) :
    Finset (IntersectionPoint m n a b i₁ i₂) := by
  classical
  exact Finset.univ.filter
    (fun p => r₁ (fun j => p.1 j.1) ≠ r₂ (fun j => p.1 j.1))

/-- The first-plane rejection support on one fixed intersection. -/
def planePairFirstRejectSet
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (a b : Fin m) (i₁ i₂ : Fin n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j) :
    Finset (IntersectionPoint m n a b i₁ i₂) := by
  classical
  exact Finset.univ.filter
    (fun p => c a i₁ (fun j => p.1 j.1) ≠ r p.1)

/-- The second-plane rejection support on one fixed intersection. -/
def planePairSecondRejectSet
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (a b : Fin m) (i₁ i₂ : Fin n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j) :
    Finset (IntersectionPoint m n a b i₁ i₂) := by
  classical
  exact Finset.univ.filter
    (fun p => c b i₂ (fun j => p.1 j.1) ≠ r p.1)

/-- Every point where the two plane words disagree is rejected in at least
one of the two orientations. -/
theorem planePair_disagreementCard_le_rejectCards
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (a b : Fin m) (i₁ i₂ : Fin n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j) :
    (intersectionDisagreementSet a b i₁ i₂ (c a i₁) (c b i₂)).card ≤
      (planePairFirstRejectSet a b i₁ i₂ r c).card +
        (planePairSecondRejectSet a b i₁ i₂ r c).card := by
  classical
  let S := intersectionDisagreementSet a b i₁ i₂ (c a i₁) (c b i₂)
  let A := planePairFirstRejectSet a b i₁ i₂ r c
  let B := planePairSecondRejectSet a b i₁ i₂ r c
  have hsub : S ⊆ A ∪ B := by
    intro p hp
    have hpdis := (Finset.mem_filter.mp hp).2
    by_cases hfirst :
        c a i₁ (fun j => p.1 j.1) ≠ r p.1
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩))
    · have heq : c a i₁ (fun j => p.1 j.1) = r p.1 :=
        not_ne_iff.mp hfirst
      have hsecond :
          c b i₂ (fun j => p.1 j.1) ≠ r p.1 := by
        intro hsecond
        apply hpdis
        exact heq.trans hsecond.symm
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsecond⟩))
  have hcard : S.card ≤ (A ∪ B).card := Finset.card_le_card hsub
  have hunion : (A ∪ B).card ≤ A.card + B.card :=
    Finset.card_union_le _ _
  calc
    S.card ≤ (A ∪ B).card := hcard
    _ ≤ A.card + B.card := hunion

/-- The first plane word restricted to the common residual axes. -/
def commonPlaneRestriction12
    {F : Type*} {m n : ℕ} (a b : Fin m) (hab : a ≠ b)
    (i₂ : Fin n)
    (r₁ : (∀ _j : {j // j ≠ a}, Fin n) → F) :
    (CommonAxis m a b → Fin n) → F :=
  fun x =>
    r₁ ((Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
      (fun _ : {j // j ≠ a} => Fin n)).symm
        (i₂, fun j => x (commonAxisEquiv12 a b hab j)))

/-- The second plane word restricted to the common residual axes. -/
def commonPlaneRestriction21
    {F : Type*} {m n : ℕ} (a b : Fin m) (hab : a ≠ b)
    (i₁ : Fin n)
    (r₂ : (∀ _j : {j // j ≠ b}, Fin n) → F) :
    (CommonAxis m a b → Fin n) → F :=
  fun x =>
    r₂ ((Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
      (fun _ : {j // j ≠ b} => Fin n)).symm
        (i₁, fun j => x (commonAxisEquiv21 a b hab j)))

/-- The projection of the intersection disagreement set onto one residual axis. -/
def intersectionDisagreementProjection
    {F : Type*} [DecidableEq F]
    {m n : ℕ} (a b : Fin m) (i₁ i₂ : Fin n)
    (r₁ : (∀ _j : {j // j ≠ a}, Fin n) → F)
    (r₂ : (∀ _j : {j // j ≠ b}, Fin n) → F)
    (j : CommonAxis m a b) : Finset (Fin n) :=
  (intersectionDisagreementSet a b i₁ i₂ r₁ r₂).image
    (fun p => p.1 j.1)

/-- The common-axis tensor disagreement projection equals the intersection disagreement
projection, after the two residual index types are identified. -/
theorem commonIntersection_projection_eq
    {F : Type*} [DecidableEq F]
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (r₁ : (∀ _j : {j // j ≠ a}, Fin n) → F)
    (r₂ : (∀ _j : {j // j ≠ b}, Fin n) → F)
    (j : CommonAxis m a b) :
    tensorDisagreementProjection j
      (commonPlaneRestriction12 a b hab i₂ r₁)
      (commonPlaneRestriction21 a b hab i₁ r₂) =
    intersectionDisagreementProjection a b i₁ i₂ r₁ r₂ j := by
  classical
  ext k
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, hxk⟩
    let p : IntersectionPoint m n a b i₁ i₂ :=
      commonIntersectionEquiv a b hab i₁ i₂ x
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx' := Finset.mem_filter.mp hx
      change r₁ (fun q : {q // q ≠ a} =>
          commonToIntersection a b hab i₁ i₂ x q.1) ≠
        r₂ (fun q : {q // q ≠ b} =>
          commonToIntersection a b hab i₁ i₂ x q.1)
      rw [commonToIntersection_residual_word12,
        commonToIntersection_residual_word21]
      exact hx'.2
    · calc
        p.1 j.1 = x j := by
          change intersectionToCommon p j = x j
          exact congrFun ((commonIntersectionEquiv a b hab i₁ i₂).left_inv x) j
        _ = k := hxk
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, hpk⟩
    let x : CommonAxis m a b → Fin n := intersectionToCommon p
    have hxeq : commonToIntersection a b hab i₁ i₂ x = p.1 := by
      change (commonIntersectionEquiv a b hab i₁ i₂ x).1 = p.1
      exact congrArg Subtype.val
        ((commonIntersectionEquiv a b hab i₁ i₂).apply_symm_apply p)
    apply Finset.mem_image.mpr
    refine ⟨x, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp' := Finset.mem_filter.mp hp
      intro heq
      apply hp'.2
      calc
        r₁ (fun q : {q // q ≠ a} => p.1 q.1) =
            r₁ (fun q : {q // q ≠ a} =>
              commonToIntersection a b hab i₁ i₂ x q.1) := by
          apply congrArg r₁
          funext q
          rw [hxeq]
        _ = r₂ (fun q : {q // q ≠ b} =>
              commonToIntersection a b hab i₁ i₂ x q.1) := by
          dsimp [commonPlaneRestriction12, commonPlaneRestriction21] at heq
          rw [commonToIntersection_residual_word12,
            commonToIntersection_residual_word21]
          exact heq
        _ = r₂ (fun q : {q // q ≠ b} => p.1 q.1) := by
          apply congrArg r₂
          funext q
          rw [hxeq]
    · simpa [x, intersectionToCommon] using hpk

/-- Every residual-axis projection of an inconsistent plane pair has at least
the component distance many coordinates.  This is the projection step in the
Structure-of-`G` part of Lemma 3.2. -/
theorem planePair_intersectionProjection_card_ge
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        c a i₁ (fun j => p j.1) ≠ c b i₂ (fun j => p j.1)) :
    ∀ j : CommonAxis m a b,
      d ≤ (intersectionDisagreementProjection a b i₁ i₂
        (c a i₁) (c b i₂) j).card := by
  intro j
  have hr₁ : c a i₁ ∈ NTensor.tensorCode
      (fun _ : {j // j ≠ a} => M) := by
    simpa [planeCode] using hc a i₁
  have hr₂ : c b i₂ ∈ NTensor.tensorCode
      (fun _ : {j // j ≠ b} => M) := by
    simpa [planeCode] using hc b i₂
  let r₁' :
      (∀ j : {j : {j // j ≠ a} // j ≠
        (⟨b, Ne.symm hab⟩ : {j // j ≠ a})}, Fin n) → F :=
    fun z => c a i₁ ((Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
      (fun _ : {j // j ≠ a} => Fin n)).symm (i₂, z))
  let r₂' :
      (∀ j : {j : {j // j ≠ b} // j ≠
        (⟨a, hab⟩ : {j // j ≠ b})}, Fin n) → F :=
    fun z => c b i₂ ((Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
      (fun _ : {j // j ≠ b} => Fin n)).symm (i₁, z))
  have hr₁' : r₁' ∈ NTensor.tensorCode
      (fun _ : {j : {j // j ≠ a} // j ≠
        (⟨b, Ne.symm hab⟩ : {j // j ≠ a})} => M) := by
    dsimp [r₁']
    exact pointSlice_mem_tensorCode
      (fun _ : {j // j ≠ a} => M) (fun _ => hM) hr₁
      (⟨b, Ne.symm hab⟩ : {j // j ≠ a}) i₂
  have hr₂' : r₂' ∈ NTensor.tensorCode
      (fun _ : {j : {j // j ≠ b} // j ≠
        (⟨a, hab⟩ : {j // j ≠ b})} => M) := by
    dsimp [r₂']
    exact pointSlice_mem_tensorCode
      (fun _ : {j // j ≠ b} => M) (fun _ => hM) hr₂
      (⟨a, hab⟩ : {j // j ≠ b}) i₁
  have h₁ := tensorCode_comp_axisEquiv M (commonAxisEquiv12 a b hab) hr₁'
  have h₂ := tensorCode_comp_axisEquiv M (commonAxisEquiv21 a b hab) hr₂'
  let u : (CommonAxis m a b → Fin n) → F :=
    commonPlaneRestriction12 a b hab i₂ (c a i₁)
  let v : (CommonAxis m a b → Fin n) → F :=
    commonPlaneRestriction21 a b hab i₁ (c b i₂)
  have h₁' : u ∈ NTensor.tensorCode
      (fun _ : CommonAxis m a b => M) := by
    change
      (fun x => r₁' (fun q => x (commonAxisEquiv12 a b hab q))) ∈
        NTensor.tensorCode (fun _ : CommonAxis m a b => M)
    exact h₁
  have h₂' : v ∈ NTensor.tensorCode
      (fun _ : CommonAxis m a b => M) := by
    change
      (fun x => r₂' (fun q => x (commonAxisEquiv21 a b hab q))) ∈
        NTensor.tensorCode (fun _ : CommonAxis m a b => M)
    exact h₂
  have hprojEq :
      tensorDisagreementProjection j u v =
        intersectionDisagreementProjection a b i₁ i₂
          (c a i₁) (c b i₂) j := by
    simpa [u, v] using
      (commonIntersection_projection_eq a b hab i₁ i₂
        (c a i₁) (c b i₂) j)
  have hnonempty :
      (tensorDisagreementProjection j u v).Nonempty := by
    rcases hdis with ⟨p, hpa, hpb, hne⟩
    let q : IntersectionPoint m n a b i₁ i₂ := ⟨p, ⟨hpa, hpb⟩⟩
    have hq : q ∈ intersectionDisagreementSet a b i₁ i₂
        (c a i₁) (c b i₂) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [q] using hne
    have hq' : q.1 j.1 ∈
        intersectionDisagreementProjection a b i₁ i₂
          (c a i₁) (c b i₂) j := by
      apply Finset.mem_image.mpr
      exact ⟨q, hq, rfl⟩
    refine ⟨q.1 j.1, ?_⟩
    rw [hprojEq]
    exact hq'
  have hne : u ≠ v := by
    intro heq
    rcases hnonempty with ⟨k, hk⟩
    rcases Finset.mem_image.mp hk with ⟨x, hx, hxk⟩
    have hfalse := Finset.mem_filter.mp hx
    exact hfalse.2 (congrFun heq x)
  have hcard := tensorCode_disagreementProjection_card_ge
    (M := fun _ : CommonAxis m a b => M)
    (d := fun _ : CommonAxis m a b => d)
    (hd := by
      intro _ x y hx hy hxy
      exact hd hx hy hxy)
    h₁' h₂' hne j
  rw [hprojEq] at hcard
  simpa using hcard

/-- The Hamming distance between the common-axis restrictions of two plane words is the number of
disagreement points in the two-plane intersection. -/
theorem hammingDistance_planePair_eq_intersectionCard
    {F : Type*} [DecidableEq F]
    {m n : ℕ} (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (r₁ : (∀ _j : {j // j ≠ a}, Fin n) → F)
    (r₂ : (∀ _j : {j // j ≠ b}, Fin n) → F) :
    hammingDistance
        (fun x : CommonAxis m a b → Fin n =>
          r₁ ((Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
            (fun _ : {j // j ≠ a} => Fin n)).symm
              (i₂, fun j => x (commonAxisEquiv12 a b hab j))))
        (fun x : CommonAxis m a b → Fin n =>
          r₂ ((Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
            (fun _ : {j // j ≠ b} => Fin n)).symm
              (i₁, fun j => x (commonAxisEquiv21 a b hab j)))) =
      (intersectionDisagreementSet a b i₁ i₂ r₁ r₂).card := by
  let u : (CommonAxis m a b → Fin n) → F := fun x =>
    r₁ ((Equiv.piSplitAt (⟨b, Ne.symm hab⟩ : {j // j ≠ a})
      (fun _ : {j // j ≠ a} => Fin n)).symm
        (i₂, fun j => x (commonAxisEquiv12 a b hab j)))
  let v : (CommonAxis m a b → Fin n) → F := fun x =>
    r₂ ((Equiv.piSplitAt (⟨a, hab⟩ : {j // j ≠ b})
      (fun _ : {j // j ≠ b} => Fin n)).symm
        (i₁, fun j => x (commonAxisEquiv21 a b hab j)))
  have hsub :
      {x : CommonAxis m a b → Fin n // u x ≠ v x} ≃
        {p : IntersectionPoint m n a b i₁ i₂ //
          r₁ (fun j => p.1 j.1) ≠ r₂ (fun j => p.1 j.1)} :=
    (commonIntersectionEquiv a b hab i₁ i₂).subtypeEquiv (by
      intro x
      dsimp [commonIntersectionEquiv]
      change u x ≠ v x ↔
        r₁ (fun j : {j // j ≠ a} =>
          commonToIntersection a b hab i₁ i₂ x j.1) ≠
          r₂ (fun j : {j // j ≠ b} =>
            commonToIntersection a b hab i₁ i₂ x j.1)
      rw [commonToIntersection_residual_word12,
        commonToIntersection_residual_word21])
  let D : Finset (CommonAxis m a b → Fin n) :=
    Finset.univ.filter (fun x => u x ≠ v x)
  have hcard :
      D.card = (intersectionDisagreementSet a b i₁ i₂ r₁ r₂).card := by
    have hcard' := Fintype.card_congr hsub
    calc
      D.card = Fintype.card D := (Fintype.card_coe D).symm
      _ = Fintype.card {x : CommonAxis m a b → Fin n // u x ≠ v x} := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      _ = Fintype.card
          {p : IntersectionPoint m n a b i₁ i₂ //
            r₁ (fun j => p.1 j.1) ≠ r₂ (fun j => p.1 j.1)} := hcard'
      _ = Fintype.card (intersectionDisagreementSet a b i₁ i₂ r₁ r₂) := by
        symm
        simp only [intersectionDisagreementSet, Finset.mem_filter,
          Finset.mem_univ, true_and]
      _ = (intersectionDisagreementSet a b i₁ i₂ r₁ r₂).card :=
        Fintype.card_coe _
  unfold hammingDistance
  dsimp [u, v] at hcard ⊢
  rw [hcard]

/-- An inconsistent plane pair disagrees on at least the product of the component distances
many points of its intersection. -/
theorem planePair_intersectionCard_ge_prod
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        c a i₁ (fun j => p j.1) ≠ c b i₂ (fun j => p j.1)) :
    (∏ _ : CommonAxis m a b, d) ≤
      (intersectionDisagreementSet a b i₁ i₂ (c a i₁) (c b i₂)).card := by
  have hr₁ : c a i₁ ∈ NTensor.tensorCode
      (fun _ : {j // j ≠ a} => M) := by
    simpa [planeCode] using hc a i₁
  have hr₂ : c b i₂ ∈ NTensor.tensorCode
      (fun _ : {j // j ≠ b} => M) := by
    simpa [planeCode] using hc b i₂
  have hdist := planePair_commonAxisDistance M d hM hd a b hab i₁ i₂
    (c a i₁) (c b i₂) hr₁ hr₂ hdis
  rw [hammingDistance_planePair_eq_intersectionCard a b hab i₁ i₂
    (c a i₁) (c b i₂)] at hdist
  exact hdist

/-- The per-edge disagreement count in the paper's `d^(m-2)` form. -/
theorem planePair_intersectionCard_ge_pow
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        c a i₁ (fun j => p j.1) ≠ c b i₂ (fun j => p j.1)) :
    d ^ (m - 2) ≤
      (intersectionDisagreementSet a b i₁ i₂ (c a i₁) (c b i₂)).card := by
  rw [← commonAxis_prod_eq_pow a b hab d]
  exact planePair_intersectionCard_ge_prod M d hM hd a b hab i₁ i₂ c hc hdis

/-- An inconsistent ordered plane pair contributes at least the tensor
distance in the two tester orientations combined. -/
theorem planePair_rejectCards_ge_pow
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        c a i₁ (fun j => p j.1) ≠ c b i₂ (fun j => p j.1)) :
    d ^ (m - 2) ≤
      (planePairFirstRejectSet a b i₁ i₂ r c).card +
        (planePairSecondRejectSet a b i₁ i₂ r c).card := by
  calc
    d ^ (m - 2) ≤
        (intersectionDisagreementSet a b i₁ i₂ (c a i₁) (c b i₂)).card :=
      planePair_intersectionCard_ge_pow M d hM hd a b hab i₁ i₂ c hc hdis
    _ ≤ (planePairFirstRejectSet a b i₁ i₂ r c).card +
        (planePairSecondRejectSet a b i₁ i₂ r c).card :=
      planePair_disagreementCard_le_rejectCards a b i₁ i₂ r c

/-- The first-orientation rejection supports, summed over ordered inconsistent plane pairs, form
a subset of the rejected tester samples, so their total is at most the number of rejected
samples. -/
theorem planeInconsistent_firstRejectCard_sum_le
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j) :
    (∑ q : {q : PlaneVertex m n × PlaneVertex m n //
        q ∈ relationPairSet (planeInconsistent c)},
      (planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card) ≤
      (planeTestRejectSet r c).card := by
  classical
  let P := {q : PlaneVertex m n × PlaneVertex m n //
    q ∈ relationPairSet (planeInconsistent c)}
  let AType := Σ q : P,
    {p : IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 //
      c q.1.1.1 q.1.1.2 (fun j => p.1 j.1) ≠ r p.1}
  let RType := {s : PlaneTestSample m n // planeTestReject r c s}
  let eA : AType → RType := fun z =>
    let q := z.1
    let hq : q.1.1.1 ≠ q.1.2.1 := by
      have hmem : planeInconsistent c q.1.1 q.1.2 := by
        simpa [relationPairSet] using q.2
      exact hmem.1
    let dq : DistinctPlanePair m n := ⟨q.1, hq⟩
    ⟨⟨dq, z.2.1⟩, by
      simpa [planeTestReject, dq] using z.2.2⟩
  have hAc :
      Fintype.card AType =
        ∑ q : P, Fintype.card
          {p : IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 //
            c q.1.1.1 q.1.1.2 (fun j => p.1 j.1) ≠ r p.1} := by
    dsimp [AType]
    rw [Fintype.card_sigma]
  have hAfilter (q : P) :
      Fintype.card
          {p : IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 //
            c q.1.1.1 q.1.1.2 (fun j => p.1 j.1) ≠ r p.1} =
        (planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card := by
    have h := Fintype.card_subtype (fun p :
        IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 =>
          c q.1.1.1 q.1.1.2 (fun j => p.1 j.1) ≠ r p.1)
    simpa [planePairFirstRejectSet] using h
  have heA : Function.Injective eA := by
    intro z z' h
    rcases z with ⟨q, p⟩
    rcases z' with ⟨q', p'⟩
    dsimp [eA] at h
    have hqval : q.1 = q'.1 :=
      congrArg (fun x : RType => x.1.1.1) h
    have hq : q = q' := Subtype.ext hqval
    subst q'
    have hp : p = p' := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : RType => x.1.2.1) h
    subst p'
    rfl
  have hR :
      Fintype.card RType = (planeTestRejectSet r c).card := by
    simpa [RType, planeTestRejectSet] using
      (Fintype.card_subtype (fun s : PlaneTestSample m n =>
        planeTestReject r c s))
  have hcard := Fintype.card_le_of_injective eA heA
  rw [hAc] at hcard
  rw [hR] at hcard
  simp_rw [hAfilter] at hcard
  exact hcard

/-- The second-orientation rejection supports, summed over ordered inconsistent plane pairs,
inject into the rejected tester samples after reversing each pair. -/
theorem planeInconsistent_secondRejectCard_sum_le
    {F : Type*} [DecidableEq F] {m n : ℕ}
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j) :
    (∑ q : {q : PlaneVertex m n × PlaneVertex m n //
        q ∈ relationPairSet (planeInconsistent c)},
      (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card) ≤
      (planeTestRejectSet r c).card := by
  classical
  let P := {q : PlaneVertex m n × PlaneVertex m n //
    q ∈ relationPairSet (planeInconsistent c)}
  let BType := Σ q : P,
    {p : IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 //
      c q.1.2.1 q.1.2.2 (fun j => p.1 j.1) ≠ r p.1}
  let RType := {s : PlaneTestSample m n // planeTestReject r c s}
  let eB : BType → RType := fun z =>
    let q := z.1
    let hmem : planeInconsistent c q.1.1 q.1.2 := by
      simpa [relationPairSet] using q.2
    let dq : DistinctPlanePair m n := ⟨(q.1.2, q.1.1), Ne.symm hmem.1⟩
    let pRev : IntersectionPoint m n q.1.2.1 q.1.1.1 q.1.2.2 q.1.1.2 :=
      ⟨z.2.1.1, ⟨z.2.1.2.2, z.2.1.2.1⟩⟩
    ⟨⟨dq, pRev⟩, by
      simpa [planeTestReject, dq, pRev] using z.2.2⟩
  have hBc :
      Fintype.card BType =
        ∑ q : P, Fintype.card
          {p : IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 //
            c q.1.2.1 q.1.2.2 (fun j => p.1 j.1) ≠ r p.1} := by
    dsimp [BType]
    rw [Fintype.card_sigma]
  have hBfilter (q : P) :
      Fintype.card
          {p : IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 //
            c q.1.2.1 q.1.2.2 (fun j => p.1 j.1) ≠ r p.1} =
        (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card := by
    have h := Fintype.card_subtype (fun p :
        IntersectionPoint m n q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 =>
          c q.1.2.1 q.1.2.2 (fun j => p.1 j.1) ≠ r p.1)
    simpa [planePairSecondRejectSet] using h
  have heB : Function.Injective eB := by
    intro z z' h
    rcases z with ⟨q, p⟩
    rcases z' with ⟨q', p'⟩
    dsimp [eB] at h
    have hqswap :
        (q.1.2, q.1.1) = (q'.1.2, q'.1.1) :=
      congrArg (fun x : RType => x.1.1.1) h
    have hv : q.1.1 = q'.1.1 := congrArg Prod.snd hqswap
    have hw : q.1.2 = q'.1.2 := congrArg Prod.fst hqswap
    have hqval : q.1 = q'.1 := Prod.ext hv hw
    have hq : q = q' := Subtype.ext hqval
    subst q'
    have hp : p = p' := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : RType => x.1.2.1) h
    subst p'
    rfl
  have hR :
      Fintype.card RType = (planeTestRejectSet r c).card := by
    simpa [RType, planeTestRejectSet] using
      (Fintype.card_subtype (fun s : PlaneTestSample m n =>
        planeTestReject r c s))
  have hcard := Fintype.card_le_of_injective eB heB
  rw [hBc] at hcard
  rw [hR] at hcard
  simp_rw [hBfilter] at hcard
  exact hcard

/-- `d^(m-2)` times the number of ordered inconsistent plane pairs is at most twice the number of
rejected tester samples: each pair contributes at least `d^(m-2)` rejections over its two
orientations. -/
theorem planeInconsistentPairCount_mul_pow_le_two_rejectCount
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j) :
    d ^ (m - 2) * (relationPairSet (planeInconsistent c)).card ≤
      2 * (planeTestRejectSet r c).card := by
  classical
  let P := {q : PlaneVertex m n × PlaneVertex m n //
    q ∈ relationPairSet (planeInconsistent c)}
  have hpow (q : P) :
      d ^ (m - 2) ≤
        (planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card +
          (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card := by
    have hmem : planeInconsistent c q.1.1 q.1.2 := by
      simpa [relationPairSet] using q.2
    exact planePair_rejectCards_ge_pow M d hM hd
      q.1.1.1 q.1.2.1 hmem.1 q.1.1.2 q.1.2.2 r c hc hmem.2
  have hsum :
      (∑ q : P, d ^ (m - 2)) ≤
        (∑ q : P, ((planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card +
            (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card)) := by
    apply Finset.sum_le_sum
    intro q hq
    exact hpow q
  have hPcard :
      Fintype.card P = (relationPairSet (planeInconsistent c)).card := by
    change Fintype.card {q : PlaneVertex m n × PlaneVertex m n //
      q ∈ relationPairSet (planeInconsistent c)} = _
    exact Fintype.card_coe _
  have hleft :
      d ^ (m - 2) * (relationPairSet (planeInconsistent c)).card =
        ∑ q : P, d ^ (m - 2) := by
    rw [← hPcard]
    simp [Nat.mul_comm]
  have hright :
      (∑ q : P, ((planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card +
            (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card)) ≤
        2 * (planeTestRejectSet r c).card := by
    calc
      (∑ q : P, ((planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card +
            (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card)) =
          (∑ q : P,
            (planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card) +
            ∑ q : P,
              (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card := by
            rw [Finset.sum_add_distrib]
      _ ≤ (planeTestRejectSet r c).card + (planeTestRejectSet r c).card :=
        Nat.add_le_add
          (planeInconsistent_firstRejectCard_sum_le r c)
          (planeInconsistent_secondRejectCard_sum_le r c)
      _ = 2 * (planeTestRejectSet r c).card := by omega
  calc
    d ^ (m - 2) * (relationPairSet (planeInconsistent c)).card =
        ∑ q : P, d ^ (m - 2) := hleft
    _ ≤ ∑ q : P, ((planePairFirstRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card +
            (planePairSecondRejectSet q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2 r c).card) := hsum
    _ ≤ 2 * (planeTestRejectSet r c).card := hright

/-- The lower bound on the tester rejection probability from the Density-of-`G` paragraph:
`d^(m-2) · #(inconsistent ordered pairs) / (2 · #samples)` is at most the rejection
probability. -/
theorem planeTestRejectProbability_ge_inconsistentPairCount_mul_pow
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hm : 1 < m) (hn : 0 < n) :
    ((d ^ (m - 2) : ℕ) : ℝ) *
        ((relationPairSet (planeInconsistent c)).card : ℝ) /
        (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) ≤
      ((planeTestRejectSet r c).card : ℝ) /
        (Fintype.card (PlaneTestSample m n) : ℝ) := by
  classical
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm
  let : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a : Fin m := ⟨0, hm0⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  let i : Fin n := ⟨0, hn⟩
  let s : PlaneTestSample m n :=
    ⟨⟨((a, i), (b, i)), hab⟩,
      (commonIntersectionEquiv a b hab i i).toFun (fun _ => i)⟩
  let : Nonempty (PlaneTestSample m n) := ⟨s⟩
  have hS : 0 < (Fintype.card (PlaneTestSample m n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (PlaneTestSample m n))
  have hnat :=
    planeInconsistentPairCount_mul_pow_le_two_rejectCount
      M d hM hd r c hc
  have hreal :
      ((d ^ (m - 2) : ℕ) : ℝ) *
          ((relationPairSet (planeInconsistent c)).card : ℝ) ≤
        2 * ((planeTestRejectSet r c).card : ℝ) := by
    exact_mod_cast hnat
  have hdenpos :
      0 < (2 : ℝ) * (Fintype.card (PlaneTestSample m n) : ℝ) :=
    mul_pos (by norm_num) hS
  calc
    ((d ^ (m - 2) : ℕ) : ℝ) *
          ((relationPairSet (planeInconsistent c)).card : ℝ) /
        (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) ≤
        (2 * ((planeTestRejectSet r c).card : ℝ)) /
          (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) := by
      exact div_le_div_of_nonneg_right hreal hdenpos.le
    _ = ((planeTestRejectSet r c).card : ℝ) /
        (Fintype.card (PlaneTestSample m n) : ℝ) := by
      field_simp [ne_of_gt hS]

/-- The inconsistency graph edge relation from Lemma 3.2. -/
def planeGraphEdge
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (v w : PlaneVertex m n) : Prop :=
  v.1 ≠ w.1 ∧
    (planeInconsistent c v w ∨ planeBad M r τ v ∨ planeBad M r τ w)

/-- The graph neighbors of a plane vertex in the inconsistency graph. -/
def planeGraphNeighborSet
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (v : PlaneVertex m n) : Finset (PlaneVertex m n) := by
  classical
  exact (Finset.univ : Finset (PlaneVertex m n)).filter
    (fun w => planeGraphEdge M r τ c v w)

/-- The degree of a plane vertex in the inconsistency graph. -/
def planeGraphDegree
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (v : PlaneVertex m n) : ℕ :=
  (planeGraphNeighborSet M r τ c v).card

/-- A bad endpoint is adjacent to every plane vertex on a different axis. -/
theorem planeBad_planeGraphDegree_eq_otherAxisCard
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (v : PlaneVertex m n)
    (hbad : planeBad M r τ v) :
    planeGraphDegree M r τ c v = (m - 1) * n := by
  classical
  unfold planeGraphDegree planeGraphNeighborSet
  have hset :
      (Finset.univ : Finset (PlaneVertex m n)).filter
          (fun w => planeGraphEdge M r τ c v w) =
        (Finset.univ : Finset (PlaneVertex m n)).filter
          (fun w => v.1 ≠ w.1) := by
    ext w
    simp [planeGraphEdge, hbad]
  rw [hset]
  calc
    ((Finset.univ : Finset (PlaneVertex m n)).filter
        (fun w => v.1 ≠ w.1)).card =
        Fintype.card {w : PlaneVertex m n // v.1 ≠ w.1} := by
      symm
      simpa using
        (Fintype.card_subtype (fun w : PlaneVertex m n => v.1 ≠ w.1))
    _ = (m - 1) * n := planeVertex_otherAxis_card_eq_mul v

/-- The two endpoints of an inconsistent good pair have total degree at least
the number of projected disagreement coordinates in all common axes. -/
theorem planeGraph_goodPair_degreeSum_ge
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        c a i₁ (fun j => p j.1) ≠ c b i₂ (fun j => p j.1)) :
    planeGraphDegree M r τ c (a, i₁) +
        planeGraphDegree M r τ c (b, i₂) ≥
      (m - 2) * d := by
  classical
  let P : Finset (Σ j : CommonAxis m a b, Fin n) :=
    Finset.sigma Finset.univ
      (fun j => intersectionDisagreementProjection a b i₁ i₂
        (c a i₁) (c b i₂) j)
  let N₁ := planeGraphNeighborSet M r τ c (a, i₁)
  let N₂ := planeGraphNeighborSet M r τ c (b, i₂)
  have hproj : ∀ j : CommonAxis m a b, d ≤
      (intersectionDisagreementProjection a b i₁ i₂
        (c a i₁) (c b i₂) j).card := by
    intro j
    exact planePair_intersectionProjection_card_ge M d hM hd a b hab i₁ i₂ c hc
      hdis j
  have hPcard : (m - 2) * d ≤ P.card := by
    have hsum :
        (∑ j ∈ (Finset.univ : Finset (CommonAxis m a b)), d) ≤
          ∑ j ∈ (Finset.univ : Finset (CommonAxis m a b)),
            (intersectionDisagreementProjection a b i₁ i₂
              (c a i₁) (c b i₂) j).card := by
      apply Finset.sum_le_sum
      intro j hj
      exact hproj j
    calc
      (m - 2) * d =
          ∑ j ∈ (Finset.univ : Finset (CommonAxis m a b)), d := by
            simp [commonAxis_card a b hab]
      _ ≤ ∑ j ∈ (Finset.univ : Finset (CommonAxis m a b)),
          (intersectionDisagreementProjection a b i₁ i₂
            (c a i₁) (c b i₂) j).card := hsum
      _ = P.card := by
        simp [P, Finset.card_sigma]
  let f : (Σ j : CommonAxis m a b, Fin n) → PlaneVertex m n :=
    fun x => (x.1.1, x.2)
  let Q := P.image f
  have hf : Function.Injective f := by
    intro x y hxy
    rcases x with ⟨j, k⟩
    rcases y with ⟨j', k'⟩
    change (j.1, k) = (j'.1, k') at hxy
    have hj : j = j' := Subtype.ext (congrArg Prod.fst hxy)
    have hk : k = k' := congrArg Prod.snd hxy
    subst j'
    subst k'
    rfl
  have hPQ : P.card = Q.card := by
    symm
    apply (Finset.card_image_iff).2
    intro x hx y hy hxy
    exact hf hxy
  have hQsub : Q ⊆ N₁ ∪ N₂ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_sigma.mp hx
    rcases Finset.mem_image.mp hx'.2 with ⟨p, hp, hpk⟩
    have hp' := Finset.mem_filter.mp hp
    by_cases hleft :
        c a i₁ (fun q => p.1 q.1) ≠
          c x.1.1 x.2 (fun q => p.1 q.1)
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨Ne.symm x.1.2.1, ?_⟩
      exact Or.inl ⟨Ne.symm x.1.2.1, ⟨p.1, p.2.1, hpk, hleft⟩⟩
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨Ne.symm x.1.2.2, ?_⟩
      apply Or.inl
      refine ⟨Ne.symm x.1.2.2, p.1, p.2.2, hpk, ?_⟩
      intro hright
      apply hp'.2
      exact (not_ne_iff.mp hleft).trans hright.symm
  have hQcard : Q.card ≤ N₁.card + N₂.card := by
    calc
      Q.card ≤ (N₁ ∪ N₂).card := Finset.card_le_card hQsub
      _ ≤ N₁.card + N₂.card := Finset.card_union_le _ _
  have hsum : (m - 2) * d ≤ N₁.card + N₂.card := by
    calc
      (m - 2) * d ≤ P.card := hPcard
      _ = Q.card := hPQ
      _ ≤ N₁.card + N₂.card := hQcard
  simpa [planeGraphDegree, N₁, N₂] using hsum

/-- An inconsistent pair has an endpoint whose doubled degree reaches the
paper's half-sum threshold. -/
theorem planeGraph_goodPair_endpoint_twoMulDegree_ge
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (a b : Fin m) (hab : a ≠ b) (i₁ i₂ : Fin n)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hdis : ∃ p : Fin m → Fin n,
      p a = i₁ ∧ p b = i₂ ∧
        c a i₁ (fun j => p j.1) ≠ c b i₂ (fun j => p j.1)) :
    (m - 2) * d ≤ 2 * planeGraphDegree M r τ c (a, i₁) ∨
      (m - 2) * d ≤ 2 * planeGraphDegree M r τ c (b, i₂) := by
  have hsum := planeGraph_goodPair_degreeSum_ge M d hM hd r τ c a b hab i₁ i₂
    hc hdis
  omega

/-- Every inconsistency-graph edge has an endpoint whose doubled degree is at
least `(m - 2) * d`.  The bad-plane and good-inconsistency cases are both
included in the paper's Structure-of-`G` step. -/
theorem planeGraphEdge_endpoint_twoMulDegree_ge
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hdn : d ≤ n)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (v w : PlaneVertex m n)
    (hEdge : planeGraphEdge M r τ c v w) :
    (m - 2) * d ≤ 2 * planeGraphDegree M r τ c v ∨
      (m - 2) * d ≤ 2 * planeGraphDegree M r τ c w := by
  rcases hEdge with ⟨_, hEdge⟩
  rcases v with ⟨a, i₁⟩
  rcases w with ⟨b, i₂⟩
  rcases hEdge with hdis | hbad | hbad
  · rcases hdis with ⟨hab, hdis⟩
    exact planeGraph_goodPair_endpoint_twoMulDegree_ge M d hM hd r τ c
      a b hab i₁ i₂ hc hdis
  · left
    have hdeg := planeBad_planeGraphDegree_eq_otherAxisCard M r τ c (a, i₁) hbad
    rw [hdeg]
    calc
      (m - 2) * d ≤ (m - 2) * n := Nat.mul_le_mul_left _ hdn
      _ ≤ 2 * ((m - 1) * n) := by
        have hcoef : m - 2 ≤ 2 * (m - 1) := by omega
        have hmul := Nat.mul_le_mul_right n hcoef
        simpa [Nat.mul_assoc] using hmul
  · right
    have hdeg := planeBad_planeGraphDegree_eq_otherAxisCard M r τ c (b, i₂) hbad
    rw [hdeg]
    calc
      (m - 2) * d ≤ (m - 2) * n := Nat.mul_le_mul_left _ hdn
      _ ≤ 2 * ((m - 1) * n) := by
        have hcoef : m - 2 ≤ 2 * (m - 1) := by omega
        have hmul := Nat.mul_le_mul_right n hcoef
        simpa [Nat.mul_assoc] using hmul

/-- The vertices below the Structure-of-`G` degree threshold. -/
def planeGraphLowDegreeSet
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) (d : ℕ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    Finset (PlaneVertex m n) := by
  classical
  exact (Finset.univ : Finset (PlaneVertex m n)).filter
    (fun v => 2 * planeGraphDegree M r τ c v < (m - 2) * d)

/-- The vertices at or above the Structure-of-`G` degree threshold. -/
def planeGraphHighDegreeSet
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) (d : ℕ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    Finset (PlaneVertex m n) := by
  classical
  exact (Finset.univ : Finset (PlaneVertex m n)).filter
    (fun v => (m - 2) * d ≤ 2 * planeGraphDegree M r τ c v)

/-- The low-degree vertices form an independent set in the inconsistency
graph. -/
theorem planeGraph_lowDegreeSet_isIndependent
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hdn : d ≤ n)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j) :
    ∀ v ∈ planeGraphLowDegreeSet M r τ d c,
      ∀ w ∈ planeGraphLowDegreeSet M r τ d c,
        ¬ planeGraphEdge M r τ c v w := by
  intro v hv w hw hEdge
  have hv' := Finset.mem_filter.mp hv
  have hw' := Finset.mem_filter.mp hw
  rcases planeGraphEdge_endpoint_twoMulDegree_ge M d hM hd hdn r τ c hc v w hEdge
    with hhigh | hhigh
  · omega
  · omega

/-- The sum of the degrees in the inconsistency graph is the number of ordered edges. -/
theorem planeGraph_degreeSum_eq_edgeCount
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    ∑ v : PlaneVertex m n, planeGraphDegree M r τ c v =
      (relationPairSet (planeGraphEdge M r τ c)).card := by
  classical
  unfold planeGraphDegree planeGraphNeighborSet relationPairSet
  simp_rw [Finset.card_filter]
  conv_rhs =>
    rw [← Finset.univ_product_univ]
  change
    (∑ v : PlaneVertex m n, ∑ w : PlaneVertex m n,
      if planeGraphEdge M r τ c v w then 1 else 0) =
      ∑ p : PlaneVertex m n × PlaneVertex m n,
        if planeGraphEdge M r τ c p.1 p.2 then 1 else 0
  conv_rhs =>
    rw [Fintype.sum_prod_type]

/-- The number of high-degree vertices times the degree threshold is at most twice the number of
ordered edges. -/
theorem planeGraph_highDegree_card_mul_le_two_edgeCount
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) (d : ℕ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (m - 2) * d * (planeGraphHighDegreeSet M r τ d c).card ≤
      2 * (relationPairSet (planeGraphEdge M r τ c)).card := by
  classical
  let H := planeGraphHighDegreeSet M r τ d c
  change (m - 2) * d * H.card ≤
    2 * (relationPairSet (planeGraphEdge M r τ c)).card
  have hpoint : ∀ v ∈ H, (m - 2) * d ≤
      2 * planeGraphDegree M r τ c v := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact hv'.2
  have hsumH :
      (∑ v ∈ H, (m - 2) * d) ≤
        ∑ v ∈ H, 2 * planeGraphDegree M r τ c v := by
    apply Finset.sum_le_sum
    intro v hv
    exact hpoint v hv
  have hsumSub :
      (∑ v ∈ H, planeGraphDegree M r τ c v) ≤
        ∑ v : PlaneVertex m n, planeGraphDegree M r τ c v := by
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ H)
  have hscaled :
      (∑ v ∈ H, 2 * planeGraphDegree M r τ c v) ≤
        2 * ∑ v : PlaneVertex m n, planeGraphDegree M r τ c v := by
    calc
      (∑ v ∈ H, 2 * planeGraphDegree M r τ c v) =
          2 * ∑ v ∈ H, planeGraphDegree M r τ c v := by
            rw [Finset.mul_sum]
      _ ≤ 2 * ∑ v : PlaneVertex m n, planeGraphDegree M r τ c v :=
        Nat.mul_le_mul_left 2 hsumSub
  calc
    (m - 2) * d * H.card =
        ∑ v ∈ H, (m - 2) * d := by
      simp [Nat.mul_comm, Nat.mul_assoc]
    _ ≤ ∑ v ∈ H, 2 * planeGraphDegree M r τ c v := hsumH
    _ ≤ 2 * ∑ v : PlaneVertex m n, planeGraphDegree M r τ c v := hscaled
    _ = 2 * (relationPairSet (planeGraphEdge M r τ c)).card := by
      rw [planeGraph_degreeSum_eq_edgeCount]

/-- `(m-2)·d` times the number of vertices outside the low-degree set is at most twice the number
of ordered edges of the inconsistency graph. -/
theorem planeGraph_lowDegree_card_boundary
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) (d : ℕ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    (m - 2) * d *
        (Fintype.card (PlaneVertex m n) -
          (planeGraphLowDegreeSet M r τ d c).card) ≤
      2 * (relationPairSet (planeGraphEdge M r τ c)).card := by
  classical
  let L := planeGraphLowDegreeSet M r τ d c
  let H := planeGraphHighDegreeSet M r τ d c
  have hdisj : Disjoint L H := by
    refine Finset.disjoint_left.2 ?_
    intro v hvL hvH
    have hvL' := Finset.mem_filter.mp hvL
    have hvH' := Finset.mem_filter.mp hvH
    omega
  have hunion : L ∪ H = (Finset.univ : Finset (PlaneVertex m n)) := by
    ext v
    simp [L, H, planeGraphLowDegreeSet, planeGraphHighDegreeSet]
    omega
  have hcard : L.card + H.card = Fintype.card (PlaneVertex m n) := by
    calc
      L.card + H.card = (L ∪ H).card := by
        rw [Finset.card_union_of_disjoint hdisj]
      _ = (Finset.univ : Finset (PlaneVertex m n)).card := by rw [hunion]
      _ = Fintype.card (PlaneVertex m n) := Finset.card_univ
  have hbound := planeGraph_highDegree_card_mul_le_two_edgeCount M r τ d c
  have hHcard : H.card =
      Fintype.card (PlaneVertex m n) - L.card := by
    omega
  rw [hHcard] at hbound
  exact hbound

/-- If the number of vertices minus `2 · #edges / ((m-2)·d)` is at least `m(n-d) + d + 1`, the
low-degree set has at least `m(n-d) + d + 1` vertices, the size the independent-set extension
needs. -/
theorem planeGraph_lowDegree_card_ge_of_density_condition
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hm2 : 2 < m) (hdpos : 0 < d)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (hcond :
      ((m * (n - d) + d + 1 : ℕ) : ℝ) ≤
        (Fintype.card (PlaneVertex m n) : ℝ) -
          2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m - 2) * d : ℕ) : ℝ)) :
    m * (n - d) + d + 1 ≤
      (planeGraphLowDegreeSet M r τ d c).card := by
  have hboundary := planeGraph_lowDegree_card_boundary M r τ d c
  have hTpos : 0 < (m - 2) * d := Nat.mul_pos (Nat.sub_pos_of_lt hm2) hdpos
  have hTR : 0 < (((m - 2) * d : ℕ) : ℝ) := by
    exact_mod_cast hTpos
  have hboundR :
      (((m - 2) * d : ℕ) : ℝ) *
          ((Fintype.card (PlaneVertex m n) -
            (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) ≤
        2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) := by
    exact_mod_cast hboundary
  have hLcard :
      (planeGraphLowDegreeSet M r τ d c).card ≤
        Fintype.card (PlaneVertex m n) := by
    exact Finset.card_le_card (Finset.subset_univ _)
  have hVminus :
      ((Fintype.card (PlaneVertex m n) -
        (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) =
        (Fintype.card (PlaneVertex m n) : ℝ) -
          (planeGraphLowDegreeSet M r τ d c).card := by
    rw [Nat.cast_sub hLcard]
  have hVL :
      ((Fintype.card (PlaneVertex m n) -
        (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) ≤
        2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m - 2) * d : ℕ) : ℝ) := by
    apply (le_div_iff₀ hTR).2
    simpa [mul_comm] using hboundR
  have hLreal :
      ((m * (n - d) + d + 1 : ℕ) : ℝ) ≤
        (planeGraphLowDegreeSet M r τ d c).card := by
    calc
      ((m * (n - d) + d + 1 : ℕ) : ℝ) ≤
          (Fintype.card (PlaneVertex m n) : ℝ) -
            2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (((m - 2) * d : ℕ) : ℝ) := hcond
      _ ≤ (Fintype.card (PlaneVertex m n) : ℝ) -
          ((Fintype.card (PlaneVertex m n) -
            (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) := by
        linarith
      _ = (planeGraphLowDegreeSet M r τ d c).card := by
        rw [hVminus]
        ring
  exact_mod_cast hLreal

/-- The bad-plane vertices of the inconsistency graph. -/
def badPlaneSet
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) : Finset (PlaneVertex m n) := by
  classical
  exact (Finset.univ : Finset (PlaneVertex m n)).filter
    (planeBad M r τ)

/-- The fraction of bad planes is the `τ`-threshold error of the plane views. -/
theorem badPlaneSet_fraction_eq_thresholdError
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ) :
    (badPlaneSet M r τ).card /
        (Fintype.card (PlaneVertex m n) : ℝ) =
      thresholdError
        (fun v : PlaneVertex m n =>
          distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ := by
  classical
  unfold thresholdError
  rw [Probability.avg_dite_indicator]
  rfl

/-- If `edge v w ↔ good v w ∨ v ∈ bad ∨ w ∈ bad`, then the number of `good` pairs is at least the
number of `edge` pairs minus `2 · #bad · #V`. -/
theorem goodPairCount_ge_edgeCount_sub_badEndpoints
    {V : Type*} [Fintype V] [DecidableEq V]
    (bad : Finset V) (good edge : V → V → Prop)
    (hEdge : ∀ v w, edge v w ↔
      good v w ∨ v ∈ bad ∨ w ∈ bad) :
    ((relationPairSet good).card : ℝ) ≥
      (relationPairSet edge).card -
        2 * (bad.card : ℝ) * (Fintype.card V : ℝ) := by
  classical
  let E := relationPairSet edge
  let G := relationPairSet good
  let U : Finset (V × V) :=
    (Finset.univ : Finset V).product Finset.univ
  let B := U.filter (fun p => p.1 ∈ bad ∨ p.2 ∈ bad)
  have hsub : E ⊆ G ∪ B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have h := (hEdge p.1 p.2).mp hp'.2
    rcases h with hg | hb | hb
    · exact Finset.mem_union.mpr (Or.inl (by
        simp [G, relationPairSet, hg]))
    · exact Finset.mem_union.mpr (Or.inr (by
        apply Finset.mem_filter.mpr
        exact ⟨hp'.1, Or.inl hb⟩))
    · exact Finset.mem_union.mpr (Or.inr (by
        apply Finset.mem_filter.mpr
        exact ⟨hp'.1, Or.inr hb⟩))
  have hnat : E.card ≤ G.card + B.card := by
    calc
      E.card ≤ (G ∪ B).card := Finset.card_le_card hsub
      _ ≤ G.card + B.card := Finset.card_union_le _ _
  have hBnat : B.card ≤ 2 * bad.card * Fintype.card V := by
    let B₁ := U.filter (fun p => p.1 ∈ bad)
    let B₂ := U.filter (fun p => p.2 ∈ bad)
    have hBsub : B ⊆ B₁ ∪ B₂ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      rcases hp'.2 with hb | hb
      · exact Finset.mem_union.mpr (Or.inl (by
          apply Finset.mem_filter.mpr
          exact ⟨hp'.1, hb⟩))
      · exact Finset.mem_union.mpr (Or.inr (by
          apply Finset.mem_filter.mpr
          exact ⟨hp'.1, hb⟩))
    have hBcard : B.card ≤ B₁.card + B₂.card := by
      calc
        B.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hBsub
        _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
    have hB₁ : B₁ = bad.product (Finset.univ : Finset V) := by
      ext p
      simp [B₁, U]
    have hB₂ : B₂ = (Finset.univ : Finset V).product bad := by
      ext p
      simp [B₂, U]
    rw [hB₁, hB₂] at hBcard
    have hBcard' : B.card ≤ bad.card * Fintype.card V +
        bad.card * Fintype.card V := by
      simpa [Finset.card_product, Finset.card_univ, Nat.mul_comm] using hBcard
    calc
      B.card ≤ bad.card * Fintype.card V + bad.card * Fintype.card V := hBcard'
      _ = 2 * bad.card * Fintype.card V := by ring
  have hreal : (E.card : ℝ) ≤ (G.card : ℝ) +
      2 * (bad.card : ℝ) * (Fintype.card V : ℝ) := by
    have hnat' : (E.card : ℝ) ≤ (G.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hnat
    have hBreal : (B.card : ℝ) ≤
        2 * (bad.card : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hBnat
    linarith
  dsimp [E, G] at hreal ⊢
  linarith

/-- The variant of `goodPairCount_ge_edgeCount_sub_badEndpoints` for edges between planes on
distinct axes: each bad vertex meets at most `(m - 1) * n` such pairs on each side, as in the
paper's density calculation. -/
theorem goodPairCount_ge_distinctAxisEdgeCount_sub_badEndpoints
    {m n : ℕ} (bad : Finset (PlaneVertex m n))
    (good edge : PlaneVertex m n → PlaneVertex m n → Prop)
    (hEdge : ∀ v w, edge v w ↔
      v.1 ≠ w.1 ∧ (good v w ∨ v ∈ bad ∨ w ∈ bad)) :
    ((relationPairSet good).card : ℝ) ≥
      (relationPairSet edge).card -
        2 * (bad.card : ℝ) * (((m - 1) * n : ℕ) : ℝ) := by
  classical
  let U : Finset (PlaneVertex m n × PlaneVertex m n) :=
    (Finset.univ : Finset (PlaneVertex m n)).product Finset.univ
  let E := relationPairSet edge
  let G := relationPairSet good
  let B := U.filter (fun p =>
    p.1.1 ≠ p.2.1 ∧ (p.1 ∈ bad ∨ p.2 ∈ bad))
  let B₁ := U.filter (fun p => p.1 ∈ bad ∧ p.1.1 ≠ p.2.1)
  let B₂ := U.filter (fun p => p.1.1 ≠ p.2.1 ∧ p.2 ∈ bad)
  have hsub : E ⊆ G ∪ B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have h := (hEdge p.1 p.2).mp hp'.2
    rcases h with ⟨haxis, hg | hb | hb⟩
    · exact Finset.mem_union.mpr (Or.inl (by
        simp [G, relationPairSet, hg]))
    · exact Finset.mem_union.mpr (Or.inr (by
        apply Finset.mem_filter.mpr
        exact ⟨hp'.1, haxis, Or.inl hb⟩))
    · exact Finset.mem_union.mpr (Or.inr (by
        apply Finset.mem_filter.mpr
        exact ⟨hp'.1, haxis, Or.inr hb⟩))
  have hnat : E.card ≤ G.card + B.card := by
    calc
      E.card ≤ (G ∪ B).card := Finset.card_le_card hsub
      _ ≤ G.card + B.card := Finset.card_union_le _ _
  have hBsub : B ⊆ B₁ ∪ B₂ := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    rcases hp'.2.2 with hb | hb
    · exact Finset.mem_union.mpr (Or.inl (by
        apply Finset.mem_filter.mpr
        exact ⟨hp'.1, ⟨hb, hp'.2.1⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr (by
        apply Finset.mem_filter.mpr
        exact ⟨hp'.1, ⟨hp'.2.1, hb⟩⟩))
  have hBcard : B.card ≤ B₁.card + B₂.card := by
    calc
      B.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hBsub
      _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
  have htail (v : PlaneVertex m n) :
      Fintype.card {w : PlaneVertex m n // v.1 ≠ w.1} =
        (m - 1) * n := by
    exact planeVertex_otherAxis_card_eq_mul v
  have hB₁ : B₁.card = bad.card * ((m - 1) * n) := by
    let e₁ :
        {p : PlaneVertex m n × PlaneVertex m n //
            p.1 ∈ bad ∧ p.1.1 ≠ p.2.1} ≃
          Σ v : {v : PlaneVertex m n // v ∈ bad},
            {w : PlaneVertex m n // v.1.1 ≠ w.1} :=
      { toFun := fun p =>
          ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
        invFun := fun q =>
          ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
        left_inv := by
          intro p
          rfl
        right_inv := by
          intro q
          rfl }
    have hsubtype :
        B₁.card =
          Fintype.card {p : PlaneVertex m n × PlaneVertex m n //
            p.1 ∈ bad ∧ p.1.1 ≠ p.2.1} := by
      symm
      simpa [B₁, U] using
        (Fintype.card_subtype (fun p : PlaneVertex m n × PlaneVertex m n =>
          p.1 ∈ bad ∧ p.1.1 ≠ p.2.1))
    calc
      B₁.card =
          Fintype.card {p : PlaneVertex m n × PlaneVertex m n //
            p.1 ∈ bad ∧ p.1.1 ≠ p.2.1} := hsubtype
      _ = Fintype.card
          (Σ v : {v : PlaneVertex m n // v ∈ bad},
            {w : PlaneVertex m n // v.1.1 ≠ w.1}) :=
        Fintype.card_congr e₁
      _ = ∑ v : {v : PlaneVertex m n // v ∈ bad},
          Fintype.card {w : PlaneVertex m n // v.1.1 ≠ w.1} := by
        rw [Fintype.card_sigma]
      _ = ∑ v : {v : PlaneVertex m n // v ∈ bad},
          ((m - 1) * n) := by
        apply Fintype.sum_congr
        intro v
        simpa using htail v.1
      _ = bad.card * ((m - 1) * n) := by
        simp
  have htail' (v : PlaneVertex m n) :
      Fintype.card {w : PlaneVertex m n // w.1 ≠ v.1} =
        (m - 1) * n := by
    let eTail :
        {w : PlaneVertex m n // w.1 ≠ v.1} ≃
          Σ b : {b : Fin m // b ≠ v.1}, Fin n :=
      { toFun := fun w =>
          ⟨⟨w.1.1, w.2⟩, w.1.2⟩
        invFun := fun q =>
          ⟨(q.1.1, q.2), q.1.2⟩
        left_inv := by
          intro w
          rfl
        right_inv := by
          intro q
          rfl }
    rw [Fintype.card_congr eTail, Fintype.card_sigma]
    simp
  have hB₂ : B₂.card = bad.card * ((m - 1) * n) := by
    let e₂ :
        {p : PlaneVertex m n × PlaneVertex m n //
            p.1.1 ≠ p.2.1 ∧ p.2 ∈ bad} ≃
          Σ w : {w : PlaneVertex m n // w ∈ bad},
            {v : PlaneVertex m n // v.1 ≠ w.1.1} :=
      { toFun := fun p =>
          ⟨⟨p.1.2, p.2.2⟩, ⟨p.1.1, p.2.1⟩⟩
        invFun := fun q =>
          ⟨(q.2.1, q.1.1), ⟨q.2.2, q.1.2⟩⟩
        left_inv := by
          intro p
          rfl
        right_inv := by
          intro q
          rfl }
    have hsubtype :
        B₂.card =
          Fintype.card {p : PlaneVertex m n × PlaneVertex m n //
            p.1.1 ≠ p.2.1 ∧ p.2 ∈ bad} := by
      symm
      simpa [B₂, U] using
        (Fintype.card_subtype (fun p : PlaneVertex m n × PlaneVertex m n =>
          p.1.1 ≠ p.2.1 ∧ p.2 ∈ bad))
    calc
      B₂.card =
          Fintype.card {p : PlaneVertex m n × PlaneVertex m n //
            p.1.1 ≠ p.2.1 ∧ p.2 ∈ bad} := hsubtype
      _ = Fintype.card
          (Σ w : {w : PlaneVertex m n // w ∈ bad},
            {v : PlaneVertex m n // v.1 ≠ w.1.1}) :=
        Fintype.card_congr e₂
      _ = ∑ w : {w : PlaneVertex m n // w ∈ bad},
          Fintype.card {v : PlaneVertex m n // v.1 ≠ w.1.1} := by
        rw [Fintype.card_sigma]
      _ = ∑ w : {w : PlaneVertex m n // w ∈ bad},
          ((m - 1) * n) := by
        apply Fintype.sum_congr
        intro w
        simpa using htail' w.1
      _ = bad.card * ((m - 1) * n) := by
        simp
  rw [hB₁, hB₂] at hBcard
  have hBnat : B.card ≤ 2 * bad.card * ((m - 1) * n) := by
    calc
      B.card ≤ bad.card * ((m - 1) * n) +
          bad.card * ((m - 1) * n) := hBcard
      _ = 2 * bad.card * ((m - 1) * n) := by ring
  have hreal : (E.card : ℝ) ≤ (G.card : ℝ) +
      2 * (bad.card : ℝ) * (((m - 1) * n : ℕ) : ℝ) := by
    have hnat' : (E.card : ℝ) ≤ (G.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hnat
    have hBreal : (B.card : ℝ) ≤
        2 * (bad.card : ℝ) * (((m - 1) * n : ℕ) : ℝ) := by
      exact_mod_cast hBnat
    linarith
  dsimp [E, G] at hreal ⊢
  linarith

/-- `goodPairCount_ge_distinctAxisEdgeCount_sub_badEndpoints` for the inconsistency graph: the
number of inconsistent ordered pairs is at least the number of edges minus twice the number of
bad planes times `(m - 1) * n`. -/
theorem planeInconsistentPairCount_ge_planeGraphEdgeCount_sub_bad
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b) :
    ((relationPairSet (planeInconsistent c)).card : ℝ) ≥
      (relationPairSet (planeGraphEdge M r τ c)).card -
        2 * (badPlaneSet M r τ).card *
          (((m - 1) * n : ℕ) : ℝ) := by
  apply goodPairCount_ge_distinctAxisEdgeCount_sub_badEndpoints
  intro v w
  simp [planeGraphEdge, badPlaneSet]

/-- The lower tester bound with the inconsistent-pair count replaced by the edge count minus the
bad-plane correction. -/
theorem planeTestRejectProbability_ge_planeGraphEdgeCount_sub_bad
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hm : 1 < m) (hn : 0 < n) :
    ((d ^ (m - 2) : ℕ) : ℝ) *
        (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) -
          2 * (badPlaneSet M r τ).card *
            (((m - 1) * n : ℕ) : ℝ)) /
        (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) ≤
      ((planeTestRejectSet r c).card : ℝ) /
        (Fintype.card (PlaneTestSample m n) : ℝ) := by
  classical
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm
  let : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a : Fin m := ⟨0, hm0⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  let i : Fin n := ⟨0, hn⟩
  let s : PlaneTestSample m n :=
    ⟨⟨((a, i), (b, i)), hab⟩,
      (commonIntersectionEquiv a b hab i i).toFun (fun _ => i)⟩
  let : Nonempty (PlaneTestSample m n) := ⟨s⟩
  have hS : 0 < (Fintype.card (PlaneTestSample m n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (PlaneTestSample m n))
  have hnorm :=
    planeTestRejectProbability_ge_inconsistentPairCount_mul_pow
      M d hM hd r c hc hm hn
  have hgraph :=
    planeInconsistentPairCount_ge_planeGraphEdgeCount_sub_bad M r τ c
  have hmul :
      ((d ^ (m - 2) : ℕ) : ℝ) *
          (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) -
            2 * (badPlaneSet M r τ).card *
              (((m - 1) * n : ℕ) : ℝ)) ≤
        ((d ^ (m - 2) : ℕ) : ℝ) *
          ((relationPairSet (planeInconsistent c)).card : ℝ) := by
    exact mul_le_mul_of_nonneg_left hgraph.le (by positivity)
  have hdenpos :
      0 < (2 : ℝ) * (Fintype.card (PlaneTestSample m n) : ℝ) :=
    mul_pos (by norm_num) hS
  calc
    ((d ^ (m - 2) : ℕ) : ℝ) *
          (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) -
            2 * (badPlaneSet M r τ).card *
              (((m - 1) * n : ℕ) : ℝ)) /
        (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) ≤
        ((d ^ (m - 2) : ℕ) : ℝ) *
          ((relationPairSet (planeInconsistent c)).card : ℝ) /
        (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) := by
      exact div_le_div_of_nonneg_right hmul hdenpos.le
    _ ≤ ((planeTestRejectSet r c).card : ℝ) /
        (Fintype.card (PlaneTestSample m n) : ℝ) := hnorm

/-- The paper's lower tester bound in terms of the normalized edge density
`γ = m · #edges / ((mn)² (m-1))` and the bad-plane fraction:
`d^(m-2) / (2 n^(m-2)) · (γ - 2 · #bad / (mn))` is at most the rejection probability. -/
theorem planeTestRejectProbability_ge_graphDensity_lower
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hm : 1 < m) (hn : 0 < n) :
    ((d ^ (m - 2) : ℕ) : ℝ) /
        (2 * ((n ^ (m - 2) : ℕ) : ℝ)) *
        ((m : ℝ) *
            ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
              ((m - 1 : ℕ) : ℝ) -
          2 * ((badPlaneSet M r τ).card : ℝ) /
            (Fintype.card (PlaneVertex m n) : ℝ)) ≤
      ((planeTestRejectSet r c).card : ℝ) /
        (Fintype.card (PlaneTestSample m n) : ℝ) := by
  classical
  have hV : Fintype.card (PlaneVertex m n) = m * n := by
    simp [PlaneVertex]
  have hpair := distinctPlanePair_card_eq_mul (m := m) (n := n)
  have hsample := planeTestSample_card_eq_pair_mul_pow (m := m) (n := n)
  have hdirect :=
    planeTestRejectProbability_ge_planeGraphEdgeCount_sub_bad
      M d hM hd r τ c hc hm hn
  have hm1nat : 0 < m - 1 := Nat.sub_pos_of_lt hm
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hm1R : ((m - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hm1nat.ne'
  have hnpow : 0 < ((n ^ (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos hn)
  have hnpowR : ((n ^ (m - 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hnpow
  have hVpos : 0 < (m * n : ℝ) := by positivity
  have hVR : (m * n : ℝ) ≠ 0 := ne_of_gt hVpos
  have hleft :
      ((d ^ (m - 2) : ℕ) : ℝ) /
          (2 * ((n ^ (m - 2) : ℕ) : ℝ)) *
          ((m : ℝ) *
              ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
                (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
                ((m - 1 : ℕ) : ℝ) -
            2 * ((badPlaneSet M r τ).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ)) =
        ((d ^ (m - 2) : ℕ) : ℝ) *
            (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) -
              2 * (badPlaneSet M r τ).card *
                (((m - 1) * n : ℕ) : ℝ)) /
          (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) := by
    rw [hsample, hpair, hV]
    push_cast
    field_simp [hmR, hnR, hm1R, hnpowR, hVR]
  calc
    ((d ^ (m - 2) : ℕ) : ℝ) /
          (2 * ((n ^ (m - 2) : ℕ) : ℝ)) *
        ((m : ℝ) *
            ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
              ((m - 1 : ℕ) : ℝ) -
          2 * ((badPlaneSet M r τ).card : ℝ) /
            (Fintype.card (PlaneVertex m n) : ℝ)) =
        ((d ^ (m - 2) : ℕ) : ℝ) *
            (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) -
              2 * (badPlaneSet M r τ).card *
                (((m - 1) * n : ℕ) : ℝ)) /
          (2 * (Fintype.card (PlaneTestSample m n) : ℝ)) := hleft
    _ ≤ ((planeTestRejectSet r c).card : ℝ) /
        (Fintype.card (PlaneTestSample m n) : ℝ) := hdirect

/-- Combining the upper and lower tester bounds: the normalized edge density is at most
`2 · #bad / (mn) + 2 (n^(m-2) / d^(m-2)) (τ + ε)`. -/
theorem planeGraphDensity_upper_of_thresholdError_le
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hdpos : 0 < d)
    (r : (Fin m → Fin n) → F) (τ ε : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hclosest : ∀ j i,
      distanceToCode (planeCode M j) (planeView j i r) =
        relativeDistance (planeView j i r) (c j i))
    (hm : 1 < m) (hn : 0 < n) (hτ : 0 ≤ τ)
    (hε : thresholdError
      (fun v : PlaneVertex m n =>
        distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ ≤ ε) :
    (m : ℝ) *
          ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
            ((m - 1 : ℕ) : ℝ) ≤
      2 * (badPlaneSet M r τ).card /
          (Fintype.card (PlaneVertex m n) : ℝ) +
        2 * ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) := by
  have hupper :=
    planeTestRejectProbability_le_tau_add_of_thresholdError_le
      M r τ ε c hclosest hm hn hτ hε
  have hlower :=
    planeTestRejectProbability_ge_graphDensity_lower
      M d hM hd r τ c hc hm hn
  have hcomb := hlower.trans hupper
  have hnpow : 0 < ((n ^ (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos hn)
  have hnpowR : ((n ^ (m - 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hnpow
  have hdpow : 0 < ((d ^ (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos hdpos)
  have hdpowR : ((d ^ (m - 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hdpow
  have hX :
      (m : ℝ) *
            ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
              ((m - 1 : ℕ) : ℝ) -
          2 * (badPlaneSet M r τ).card /
            (Fintype.card (PlaneVertex m n) : ℝ) ≤
        2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) := by
    have hcoef :
        0 < ((d ^ (m - 2) : ℕ) : ℝ) /
          (2 * ((n ^ (m - 2) : ℕ) : ℝ)) := by
      positivity
    have hXraw :
        (m : ℝ) *
              ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
                (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
                ((m - 1 : ℕ) : ℝ) -
            2 * (badPlaneSet M r τ).card /
              (Fintype.card (PlaneVertex m n) : ℝ) ≤
          (τ + ε) /
            (((d ^ (m - 2) : ℕ) : ℝ) /
              (2 * ((n ^ (m - 2) : ℕ) : ℝ))) := by
      apply (le_div_iff₀ hcoef).2
      simpa [mul_comm] using hcomb
    calc
      _ ≤ (τ + ε) /
          (((d ^ (m - 2) : ℕ) : ℝ) /
            (2 * ((n ^ (m - 2) : ℕ) : ℝ))) := hXraw
      _ = 2 * ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) := by
        field_simp [hnpowR, hdpowR]
  linarith

/-- The edge density bound in the paper's form:
`#edges / (mn)² ≤ ((m-1)/m) (2ε + 2 (n^(m-2) / d^(m-2)) (τ + ε))`. -/
theorem planeGraphDensity_upper_bound_of_thresholdError_le
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hdpos : 0 < d)
    (r : (Fin m → Fin n) → F) (τ ε : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hclosest : ∀ j i,
      distanceToCode (planeCode M j) (planeView j i r) =
        relativeDistance (planeView j i r) (c j i))
    (hm : 1 < m) (hn : 0 < n) (hτ : 0 ≤ τ)
    (hε : thresholdError
      (fun v : PlaneVertex m n =>
        distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ ≤ ε) :
    ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
        (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 ≤
      ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
        (2 * ε +
          2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := by
  have hupper :=
    planeGraphDensity_upper_of_thresholdError_le
      M d hM hd hdpos r τ ε c hc hclosest hm hn hτ hε
  have hfrac :=
    badPlaneSet_fraction_eq_thresholdError M r τ
  have hbadfrac :
      (badPlaneSet M r τ).card /
          (Fintype.card (PlaneVertex m n) : ℝ) ≤ ε := by
    rw [hfrac]
    exact hε
  have hbad :
      2 * (badPlaneSet M r τ).card /
          (Fintype.card (PlaneVertex m n) : ℝ) ≤ 2 * ε := by
    calc
      2 * (badPlaneSet M r τ).card /
          (Fintype.card (PlaneVertex m n) : ℝ) =
          2 * ((badPlaneSet M r τ).card /
            (Fintype.card (PlaneVertex m n) : ℝ)) := by ring
      _ ≤ 2 * ε := by
        exact mul_le_mul_of_nonneg_left hbadfrac (by norm_num)
  have hsum :
      2 * (badPlaneSet M r τ).card /
          (Fintype.card (PlaneVertex m n) : ℝ) +
        2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
      2 * ε +
        2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) := by
    linarith
  have hm1pos : 0 < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hm)
  have hmpos : 0 < (m : ℝ) := by positivity
  have hcoef : 0 ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hscale := mul_le_mul_of_nonneg_left hsum hcoef
  have hV : Fintype.card (PlaneVertex m n) = m * n := by
    simp [PlaneVertex]
  have hVpos : 0 < (Fintype.card (PlaneVertex m n) : ℝ) := by
    rw [hV]
    positivity
  have hmR : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hm1R : ((m - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1pos
  have hVR : (Fintype.card (PlaneVertex m n) : ℝ) ≠ 0 := ne_of_gt hVpos
  calc
    ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 =
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          ((m : ℝ) *
            ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
              ((m - 1 : ℕ) : ℝ)) := by
      field_simp [hmR, hm1R, hVR]
    _ ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          (2 * (badPlaneSet M r τ).card /
            (Fintype.card (PlaneVertex m n) : ℝ) +
            2 * ((n ^ (m - 2) : ℕ) : ℝ) /
              ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := by
      exact mul_le_mul_of_nonneg_left hupper hcoef
    _ ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          (2 * ε +
            2 * ((n ^ (m - 2) : ℕ) : ℝ) /
              ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := hscale

/-- Under the threshold hypothesis `τ + 2ε ≤ ((d-1)/n)^m / 12`, the density error term
`2ε + 2 (n^(m-2) / d^(m-2)) (τ + ε)` is at most `((d-1)/n)² / 6`. -/
theorem planeGraphDensity_term_le_oneSixth_of_threshold_assumption
    (m n d : ℕ) (τ ε : ℝ)
    (hm2 : 2 < m) (hn : 0 < n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε)
    (hsmall :
      τ + 2 * ε ≤
        (1 / 12 : ℝ) *
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) :
    2 * ε +
          2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
      (1 / 6 : ℝ) *
        (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
  have hm2le : 2 ≤ m := by omega
  have hd1R : 0 < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hd1)
  have hd1Rne : ((d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd1R
  have hnRpos : 0 < (n : ℝ) := by positivity
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
  have hdRpos : 0 < (d : ℝ) := by positivity
  have hratio_nat :
      ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) =
        ((n : ℝ) / (d : ℝ)) ^ (m - 2) := by
    push_cast
    rw [div_pow]
  have hbase :
      (n : ℝ) / (d : ℝ) ≤
        (n : ℝ) / ((d - 1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ hdRpos hd1R).2
    have hdl : d - 1 ≤ d := Nat.sub_le _ _
    exact_mod_cast (Nat.mul_le_mul_left n hdl)
  have hpowbase :
      ((n : ℝ) / (d : ℝ)) ^ (m - 2) ≤
        ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) := by
    exact pow_le_pow_left₀ (by positivity) hbase _
  have ha_le_b :
      ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) ≤
        ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) := by
    rw [hratio_nat]
    exact hpowbase
  have hqbase :
      (1 : ℝ) ≤ (n : ℝ) / ((d - 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hd1R).2
    have hd1n : d - 1 ≤ n := le_trans (Nat.sub_le _ _) hdn
    rw [one_mul]
    exact_mod_cast hd1n
  have hbge :
      1 ≤ ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) :=
    one_le_pow₀ hqbase
  have htaueps : τ + ε ≤ τ + 2 * ε := by linarith
  have hepsS : ε ≤ τ + 2 * ε := by linarith
  have hSnonneg : 0 ≤ τ + 2 * ε := by linarith
  have h_eps_term :
      ε ≤ ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) * ε := by
    calc
      ε = 1 * ε := by ring
      _ ≤ ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) * ε :=
        mul_le_mul_of_nonneg_right hbge hε0
  have h_prod_term :
      ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
        ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) * (τ + ε) := by
    exact mul_le_mul_of_nonneg_right ha_le_b (by linarith)
  have h_term_base :
      ε +
          ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
        ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (τ + 2 * ε) := by
    calc
      ε + ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
          ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) * ε +
            ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) * (τ + ε) :=
        add_le_add h_eps_term h_prod_term
      _ = ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (τ + 2 * ε) := by ring
  have hterm :
      2 * ε +
          2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
        2 * ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (τ + 2 * ε) := by
    calc
      2 * ε + 2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) =
          2 * (ε + ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := by ring
      _ ≤ 2 * (((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (τ + 2 * ε)) :=
        mul_le_mul_of_nonneg_left h_term_base (by norm_num)
      _ = 2 * ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (τ + 2 * ε) := by ring
  have hcancel :
      ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m =
        (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
    rw [show m = (m - 2) + 2 by omega, pow_add]
    field_simp [hnR, hd1Rne]
    simp
    have hinner :
        (n : ℝ) / ((d - 1 : ℕ) : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 := by
      field_simp [hnR, hd1Rne]
    rw [← mul_pow, hinner]
    simp
  have hmul :=
    mul_le_mul_of_nonneg_left hsmall
      (by positivity :
        0 ≤ 2 * ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2))
  calc
    2 * ε +
          2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
        2 * ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          (τ + 2 * ε) := hterm
    _ ≤ 2 * ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
          ((1 / 12 : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) := hmul
    _ = (1 / 6 : ℝ) *
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
      calc
        2 * ((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
              ((1 / 12 : ℝ) *
                (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) =
            (1 / 6 : ℝ) *
              (((n : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (m - 2) *
                (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) := by ring
        _ = (1 / 6 : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by rw [hcancel]

/-- Without the threshold hypothesis, the density error term
`2ε + 2 (n^(m-2) / d^(m-2)) (τ + ε)` is at most `2 (n/d)^(m-2) (τ + 2ε)`. -/
theorem planeGraphDensity_term_le_two_ratio
    (m n d : ℕ) (τ ε : ℝ)
    (hm2 : 2 < m) (hn : 0 < n) (hdpos : 0 < d) (hdn : d ≤ n)
    (_hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) :
    2 * ε +
          2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
      2 * ((n : ℝ) / (d : ℝ)) ^ (m - 2) * (τ + 2 * ε) := by
  have hm2le : 2 ≤ m := by omega
  have hnRpos : 0 < (n : ℝ) := by positivity
  have hdRpos : 0 < (d : ℝ) := by positivity
  have hdR : (d : ℝ) ≠ 0 := ne_of_gt hdRpos
  have hratio_nat :
      ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) =
        ((n : ℝ) / (d : ℝ)) ^ (m - 2) := by
    push_cast
    rw [div_pow]
  have hqbase : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    apply (le_div_iff₀ hdRpos).2
    rw [one_mul]
    exact_mod_cast hdn
  have hqge : 1 ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 2) :=
    one_le_pow₀ hqbase
  have htaueps : τ + ε ≤ τ + 2 * ε := by linarith
  have haeps : ε ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 2) * ε := by
    calc
      ε = 1 * ε := by ring
      _ ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 2) * ε :=
        mul_le_mul_of_nonneg_right hqge hε0
  have hratio_term :
      ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
        ((n : ℝ) / (d : ℝ)) ^ (m - 2) * (τ + ε) := by
    rw [hratio_nat]
  have hbase :
      ε +
          ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
        ((n : ℝ) / (d : ℝ)) ^ (m - 2) * (τ + 2 * ε) := by
    calc
      ε + ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) ≤
          ((n : ℝ) / (d : ℝ)) ^ (m - 2) * ε +
            ((n : ℝ) / (d : ℝ)) ^ (m - 2) * (τ + ε) :=
        add_le_add haeps hratio_term
      _ = ((n : ℝ) / (d : ℝ)) ^ (m - 2) *
          (τ + 2 * ε) := by ring
  calc
    2 * ε +
          2 * ((n ^ (m - 2) : ℕ) : ℝ) /
            ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε) =
        2 * (ε + ((n ^ (m - 2) : ℕ) : ℝ) /
          ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := by ring
    _ ≤ 2 * (((n : ℝ) / (d : ℝ)) ^ (m - 2) *
        (τ + 2 * ε)) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = 2 * ((n : ℝ) / (d : ℝ)) ^ (m - 2) *
        (τ + 2 * ε) := by ring

/-- The final numerical inequality of the "Putting it together" paragraph: if `0 ≤ Q` and
`Q ≤ 4 ((m-1)/(m-2)) (n/d)^(m-1) (τ + 2ε)`, then `τ + (1 - τ) Q ≤ 16 (n/d)^(m-1) (τ + ε)`. -/
theorem planeGraph_gamma_term_le_final_bound
    (m n d : ℕ) (τ ε Q : ℝ)
    (hm2 : 2 < m) (hn : 0 < n) (hdpos : 0 < d) (hdn : d ≤ n)
    (hτ : 0 ≤ τ) (_hτle : τ ≤ 1) (hε0 : 0 ≤ ε)
    (hQ : Q ≤
      4 * (((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) *
        ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε))
    (hQ0 : 0 ≤ Q) :
    τ + (1 - τ) * Q ≤
      16 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + ε) := by
  have hm2le : 2 ≤ m := by omega
  have hm2Rpos : 0 < ((m - 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hm2)
  have hdRpos : 0 < (d : ℝ) := by positivity
  have hRbase : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    apply (le_div_iff₀ hdRpos).2
    rw [one_mul]
    exact_mod_cast hdn
  have hRge : 1 ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 1) :=
    one_le_pow₀ hRbase
  have hm3R : (3 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 3 ≤ m by omega)
  have hqle :
      ((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hm2Rpos).2
    have hm2cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub hm2le]
      norm_num
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hm2cast, hm1cast]
    nlinarith
  have hRnonneg : 0 ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 1) := by positivity
  have hqterm :
      4 * (((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) *
          ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε) ≤
        8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε) := by
    have hmul := mul_le_mul_of_nonneg_right hqle
      (by positivity : 0 ≤ 4 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) *
        (τ + 2 * ε))
    calc
      4 * (((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) *
            ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε) =
          (((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) *
            (4 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) *
              (τ + 2 * ε)) := by ring
      _ ≤ 2 * (4 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) *
          (τ + 2 * ε)) := hmul
      _ = 8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) *
          (τ + 2 * ε) := by ring
  have hQbig :
      Q ≤ 8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε) :=
    hQ.trans hqterm
  have hfactor_le : 1 - τ ≤ 1 := by linarith
  have hfactorQ : (1 - τ) * Q ≤ Q := by
    have hq := mul_le_mul_of_nonneg_right hfactor_le (by exact hQ0)
    simpa using hq
  have hRtau : τ ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ := by
    calc
      τ = 1 * τ := by ring
      _ ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ :=
        mul_le_mul_of_nonneg_right hRge hτ
  have htaub : τ ≤ 8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ := by
    calc
      τ ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ := hRtau
      _ ≤ 8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ := by
        have hnonneg : 0 ≤ ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ :=
          mul_nonneg hRnonneg hτ
        nlinarith
  calc
    τ + (1 - τ) * Q ≤ τ + Q := by linarith
    _ ≤ τ + 8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) *
        (τ + 2 * ε) := by linarith
    _ = τ + 8 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ +
        16 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * ε := by ring
    _ ≤ 16 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * τ +
        16 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * ε := by
      linarith
    _ = 16 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + ε) := by ring

/-- Under the threshold hypothesis of Lemma 3.2, the number of vertices minus
`2 · #edges / ((m-2)·d)` is at least `m(n-d) + d + 1`, so the low-degree set is large enough for
the independent-set extension. -/
theorem planeGraph_lowDegree_condition_of_thresholdError_le
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ ε : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hclosest : ∀ j i,
      distanceToCode (planeCode M j) (planeView j i r) =
        relativeDistance (planeView j i r) (c j i))
    (hm2 : 2 < m) (hn : 0 < n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε)
    (hε : thresholdError
      (fun v : PlaneVertex m n =>
        distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ ≤ ε)
    (hsmall :
      τ + 2 * ε ≤
        (1 / 12 : ℝ) *
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) :
    ((m * (n - d) + d + 1 : ℕ) : ℝ) ≤
      (Fintype.card (PlaneVertex m n) : ℝ) -
        2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m - 2) * d : ℕ) : ℝ) := by
  have hm : 1 < m := by omega
  have hdpos : 0 < d := by omega
  have hm2le : 2 ≤ m := by omega
  have hm2cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm2le]
    norm_num
  have hm2Rpos : 0 < (m : ℝ) - 2 := by
    have : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hmRpos : 0 < (m : ℝ) := by positivity
  have hmR : (m : ℝ) ≠ 0 := ne_of_gt hmRpos
  have hm1R : ((m - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
  have hnRpos : 0 < (n : ℝ) := by positivity
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
  have hdRpos : 0 < (d : ℝ) := by positivity
  have hdR : (d : ℝ) ≠ 0 := ne_of_gt hdRpos
  have hm1Rpos : 0 < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hm)
  have hTpos : 0 < (((m - 2) * d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hm2) hdpos)
  have hTR : (((m - 2) * d : ℕ) : ℝ) ≠ 0 := ne_of_gt hTpos
  have hV : Fintype.card (PlaneVertex m n) = m * n := by
    simp [PlaneVertex]
  have hVpos : 0 < (Fintype.card (PlaneVertex m n) : ℝ) := by
    rw [hV]
    positivity
  have hVR : (Fintype.card (PlaneVertex m n) : ℝ) ≠ 0 := ne_of_gt hVpos
  have hgamma :=
    planeGraphDensity_upper_bound_of_thresholdError_le
      M d hM hd hdpos r τ ε c hc hclosest hm hn hτ hε
  have hterm :=
    planeGraphDensity_term_le_oneSixth_of_threshold_assumption
      m n d τ ε hm2 hn hd1 hdn hτ hε0 hsmall
  have hmcoef : 0 ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hgamma_small :
      ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 ≤
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          ((1 / 6 : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) := by
    calc
      ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 ≤
          ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
            (2 * ε +
              2 * ((n ^ (m - 2) : ℕ) : ℝ) /
                ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := hgamma
      _ ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          ((1 / 6 : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hterm hmcoef
  have hfactor :
      0 ≤ 2 * (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
        (((m - 2) * d : ℕ) : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hgamma_small hfactor
  have hEaux :
      2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m - 2) * d : ℕ) : ℝ) ≤
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) *
          ((d - 1 : ℕ) : ℝ) ^ 2 /
            (3 * ((m : ℝ) - 2) * (d : ℝ)) := by
    calc
      2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m - 2) * d : ℕ) : ℝ) =
          (2 * (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
            (((m - 2) * d : ℕ) : ℝ)) *
            (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ) ^ 2) := by
        rw [hV]
        push_cast
        field_simp [hTR, hmR, hnR]
      _ ≤ (2 * (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 /
            (((m - 2) * d : ℕ) : ℝ)) *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ) *
            ((1 / 6 : ℝ) *
              (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2)) := hscaled
      _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) *
          ((d - 1 : ℕ) : ℝ) ^ 2 /
            (3 * ((m : ℝ) - 2) * (d : ℝ)) := by
        rw [hV]
        push_cast
        rw [hm2cast]
        field_simp [hmR, hnR, hTR, hdR]
        ring
  have hm3R : (3 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 3 ≤ m by omega)
  have hprodkey : 0 ≤ ((m : ℝ) - 3) * (d : ℝ) := by
    have hm3nonneg : 0 ≤ (m : ℝ) - 3 := by linarith
    exact mul_nonneg hm3nonneg (by positivity)
  have hd1R : 0 < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hd1)
  have hd1cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hkeyReal :
      (m : ℝ) * ((d - 1 : ℕ) : ℝ) ≤
        3 * ((m : ℝ) - 2) * (d : ℝ) := by
    rw [hd1cast]
    nlinarith [hprodkey]
  have hdenpos : 0 < 3 * ((m : ℝ) - 2) * (d : ℝ) := by
    positivity
  have hmulkey := mul_le_mul_of_nonneg_right hkeyReal
    (mul_nonneg hm1Rpos.le hd1R.le)
  have hratio_bound :
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) *
          ((d - 1 : ℕ) : ℝ) ^ 2 /
            (3 * ((m : ℝ) - 2) * (d : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hdenpos).2
    convert hmulkey using 1 <;> ring
  have hEbound :
      2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m - 2) * d : ℕ) : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) :=
    hEaux.trans hratio_bound
  have htarget_cast :
      ((m * (n - d) + d + 1 : ℕ) : ℝ) =
        (m : ℝ) * ((n : ℝ) - (d : ℝ)) + (d : ℝ) + 1 := by
    push_cast
    rw [Nat.cast_sub hdn]
  have hdiff :
      ((m * (n - d) + d + 1 : ℕ) : ℝ) ≤
        (Fintype.card (PlaneVertex m n) : ℝ) -
          ((m - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    rw [hV, htarget_cast]
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hm1cast, hd1cast]
    push_cast
    nlinarith [hm2cast]
  linarith

/-- Pairwise-consistent selected planes form a word in the projected tensor
code.  This is the independent-set extension step in Lemma 3.2.
-/
theorem partialPlaneWord_mem_restrictedTensorCode
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F) (a b : Fin m) (hab : a ≠ b)
    (I₁ I₂ : Finset (Fin n))
    (hM : Function.Injective M.vecMulLinear)
    (hI₁ : Set.InjOn (Projection.restrictWord I₁) (Tensor.generatorCode M))
    (hI₂ : Set.InjOn (Projection.restrictWord I₂) (Tensor.generatorCode M))
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hcons : ∀ i₁, i₁ ∈ I₁ → ∀ i₂, i₂ ∈ I₂ →
      planeConsistent c a b i₁ i₂) :
    partialPlaneWord a b I₁ I₂ c ∈
      NTensor.tensorCode
        (NTensor.restrictGeneratorMatrix
          (twoAxisCoordinates a b I₁ I₂) (fun _ : Fin m => M)) := by
  classical
  let J := twoAxisCoordinates a b I₁ I₂
  let Mrest := NTensor.restrictGeneratorMatrix J (fun _ : Fin m => M)
  have hMrest : ∀ j, Function.Injective (Mrest j).vecMulLinear := by
    intro j u v huv
    by_cases hja : j = a
    · subst j
      apply hM
      apply hI₁
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
      funext i
      have hi := congrFun huv ⟨i, by simp [J, twoAxisCoordinates]⟩
      change (∑ k : K, u k * M k i.1) =
        ∑ k : K, v k * M k i.1 at hi
      exact hi
    · by_cases hjb : j = b
      · subst j
        apply hM
        apply hI₂
        · exact ⟨u, rfl⟩
        · exact ⟨v, rfl⟩
        funext i
        have hi := congrFun huv
          ⟨i, by simp [J, twoAxisCoordinates, hja]⟩
        change (∑ k : K, u k * M k i.1) =
          ∑ k : K, v k * M k i.1 at hi
        exact hi
      · apply hM
        funext i
        have hi := congrFun huv
          ⟨i, by simp [J, twoAxisCoordinates, hja, hjb]⟩
        change (∑ k : K, u k * M k i) =
          ∑ k : K, v k * M k i at hi
        exact hi
  apply (NTensor.tensorCode_iff_axisSlices Mrest hMrest).2
  intro j z
  by_cases hja : j = a
  · subst j
    let hba : b ≠ a := Ne.symm hab
    let jb : {j // j ≠ b} := ⟨a, hab⟩
    let zB : (∀ l : {l // l ≠ jb}, Fin n) := fun l =>
      (z ⟨l.1.1, by
        intro h
        apply l.2
        apply Subtype.ext
        exact h⟩).1
    let i₂ : Fin n := (z ⟨b, hba⟩).1
    have hi₂ : i₂ ∈ I₂ := by
      dsimp [i₂]
      have hz := (z ⟨b, hba⟩).2
      simpa [J, twoAxisCoordinates, hba] using hz
    have hline : axisSlice jb zB (c b i₂) ∈ Tensor.generatorCode M := by
      apply axisSlice_mem_generatorCode jb zB
        (fun _ : {j // j ≠ b} => M)
      exact hc b i₂
    have hline' :
        (fun i : J a => axisSlice jb zB (c b i₂) i.1) ∈
          Tensor.generatorCode (fun k i => M k i.1) :=
      restricted_generatorCode_mem M (J a) hline
    have hline'' :
        (fun i : J a => axisSlice jb zB (c b i₂) i.1) ∈
          Tensor.generatorCode (Mrest a) := by
      change (fun i : J a => axisSlice jb zB (c b i₂) i.1) ∈
        Tensor.generatorCode (fun (k : K) (i : J a) => M k i.1)
      exact hline'
    have hline_eq :
        axisSlice a z (partialPlaneWord a b I₁ I₂ c) =
          (fun i : J a => axisSlice jb zB (c b i₂) i.1) := by
      funext i
      let P : Fin m → Fin n :=
        fun k => ((Equiv.piSplitAt a (fun k => J k)).symm (i, z) k).1
      have hpa : P a = i.1 := by
        simp [P, Equiv.piSplitAt_symm_apply]
      have hpb : P b = i₂ := by
        simp [P, i₂, Equiv.piSplitAt_symm_apply, hba]
      have hi₁ : i.1 ∈ I₁ := by
        simpa [J, twoAxisCoordinates] using i.2
      have hconsEq := hcons i.1 hi₁ i₂ hi₂ P hpa hpb
      have hpB :
          (Equiv.piSplitAt jb (fun _ : {j // j ≠ b} => Fin n)).symm
              (i.1, zB) =
            (fun l : {l // l ≠ b} => P l) := by
        funext l
        by_cases hl : l = jb
        · subst l
          simp [jb, Equiv.piSplitAt_symm_apply, P]
        · have hla : l.1 ≠ a := by
            intro h
            apply hl
            apply Subtype.ext
            exact h
          simp [Equiv.piSplitAt_symm_apply, hl, hla, zB, P]
      change
        c a (P a) (fun l : {l // l ≠ a} => P l) =
          c b i₂
            ((Equiv.piSplitAt jb (fun _ : {j // j ≠ b} => Fin n)).symm
              (i.1, zB))
      rw [hpa, hpB]
      exact hconsEq
    rw [hline_eq]
    exact hline''
  · let ja : {j // j ≠ a} := ⟨j, hja⟩
    let zA : (∀ l : {l // l ≠ ja}, Fin n) := fun l =>
      (z ⟨l.1.1, by
        intro h
        apply l.2
        apply Subtype.ext
        exact h⟩).1
    let ia : Fin n := (z ⟨a, Ne.symm hja⟩).1
    have hline : axisSlice ja zA (c a ia) ∈ Tensor.generatorCode M := by
      apply axisSlice_mem_generatorCode ja zA
        (fun _ : {j // j ≠ a} => M)
      exact hc a ia
    have hline' :
        (fun i : J j => axisSlice ja zA (c a ia) i.1) ∈
          Tensor.generatorCode (fun k i => M k i.1) :=
      restricted_generatorCode_mem M (J j) hline
    have hline'' :
        (fun i : J j => axisSlice ja zA (c a ia) i.1) ∈
          Tensor.generatorCode (Mrest j) := by
      change (fun i : J j => axisSlice ja zA (c a ia) i.1) ∈
        Tensor.generatorCode (fun (k : K) (i : J j) => M k i.1)
      exact hline'
    have hline_eq :
        axisSlice j z (partialPlaneWord a b I₁ I₂ c) =
          (fun i : J j => axisSlice ja zA (c a ia) i.1) := by
      funext i
      have hpa :
          ((Equiv.piSplitAt j (fun k => J k)).symm (i, z) j).1 = i.1 := by
        simp [Equiv.piSplitAt_symm_apply]
      have hpa' :
          ((Equiv.piSplitAt j (fun k => J k)).symm (i, z) a).1 = ia := by
        have haj : a ≠ j := Ne.symm hja
        simp [ia, Equiv.piSplitAt_symm_apply, haj]
      have hp_rest :
          (fun l : {l // l ≠ a} =>
              ((Equiv.piSplitAt j (fun k => J k)).symm (i, z) l).1) =
            (Equiv.piSplitAt ja (fun _ : {l // l ≠ a} => Fin n)).symm
              (i.1, zA) := by
        funext l
        by_cases hl : l = ja
        · subst l
          simp [ja, Equiv.piSplitAt_symm_apply]
        · have hlj : l.1 ≠ j := by
            intro h
            apply hl
            apply Subtype.ext
            exact h
          simp [Equiv.piSplitAt_symm_apply, hl, hlj, zA]
      change
        c a (((Equiv.piSplitAt j (fun k => J k)).symm (i, z) a).1)
            (fun l : {l // l ≠ a} =>
              ((Equiv.piSplitAt j (fun k => J k)).symm (i, z) l).1) =
          c a ia
            ((Equiv.piSplitAt ja (fun _ : {l // l ≠ a} => Fin n)).symm
              (i.1, zA))
      rw [hpa', hp_rest]
    rw [hline_eq]
    exact hline''

/-- The consistent partial word extends to a full tensor codeword, as in the
independent-set part of Lemma 3.2. -/
theorem exists_tensorExtension_of_consistentPlanes
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F) (a b : Fin m) (hab : a ≠ b)
    (I₁ I₂ : Finset (Fin n))
    (hM : Function.Injective M.vecMulLinear)
    (hI₁ : Set.InjOn (Projection.restrictWord I₁) (Tensor.generatorCode M))
    (hI₂ : Set.InjOn (Projection.restrictWord I₂) (Tensor.generatorCode M))
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hcons : ∀ i₁, i₁ ∈ I₁ → ∀ i₂, i₂ ∈ I₂ →
      planeConsistent c a b i₁ i₂) :
    ∃ r : NTensor.AxisWord (fun _ : Fin m => Fin n) F,
      r ∈ NTensor.tensorCode (fun _ : Fin m => M) ∧
        NTensor.restrictAxisWord (twoAxisCoordinates a b I₁ I₂) r =
          partialPlaneWord a b I₁ I₂ c := by
  exact NTensor.exists_tensorExtension_of_projected
    (twoAxisCoordinates a b I₁ I₂) (fun _ : Fin m => M)
    (partialPlaneWord_mem_restrictedTensorCode M a b hab I₁ I₂ hM hI₁ hI₂
      c hc hcons)

/-- A tensor extension agrees with the selected first-plane codewords on all
selected first-plane fibers.  The rectangle equality is first restricted to
the second selected fiber, then tensor restriction injectivity identifies the
whole plane word. -/
theorem selectedPlaneView_eq_of_tensorExtension
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (a b : Fin m) (hab : a ≠ b)
    (I₁ I₂ : Finset (Fin n))
    (hI₂ : Set.InjOn (Projection.restrictWord I₂) (Tensor.generatorCode M))
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (s : NTensor.AxisWord (fun _ : Fin m => Fin n) F)
    (hs : s ∈ NTensor.tensorCode (fun _ : Fin m => M))
    (hrestrict :
      NTensor.restrictAxisWord (twoAxisCoordinates a b I₁ I₂) s =
        partialPlaneWord a b I₁ I₂ c)
    (i : Fin n) (hi : i ∈ I₁) :
    planeView a i s = c a i := by
  let J := twoAxisCoordinates a b I₁ I₂
  let K : ∀ j : {j // j ≠ a}, Finset (Fin n) :=
    fun j => J j.1
  have hKinj : ∀ j : {j // j ≠ a},
      Set.InjOn (Projection.restrictWord (K j)) (Tensor.generatorCode M) := by
    intro j
    by_cases hjb : j.1 = b
    · have hK : K j = I₂ := by
        simp [K, J, twoAxisCoordinates, hjb, Ne.symm hab]
      rw [hK]
      exact hI₂
    · have hK : K j = (Finset.univ : Finset (Fin n)) := by
        simp [K, J, twoAxisCoordinates, hjb, j.2]
      rw [hK]
      intro x hx y hy hxy
      funext k
      exact congrFun hxy ⟨k, by simp⟩
  have hsplane : planeView a i s ∈ planeCode M a := by
    change (fun z : (∀ j : {j // j ≠ a}, Fin n) =>
      s ((Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm (i, z))) ∈
        NTensor.tensorCode (fun _ : {j // j ≠ a} => M)
    exact pointSlice_mem_tensorCode (fun _ : Fin m => M) (fun _ => hM) hs a i
  have hrest :
      NTensor.restrictAxisWord K (planeView a i s) =
        NTensor.restrictAxisWord K (c a i) := by
    funext z
    dsimp [K] at z
    let x : (∀ j : Fin m, J j) :=
      (Equiv.piSplitAt a (fun _ : Fin m => J _)).symm
        (⟨⟨i, by simpa [J, twoAxisCoordinates] using hi⟩, z⟩)
    have hx := congrFun hrestrict x
    dsimp [NTensor.restrictAxisWord] at hx
    change s (fun j => (x j).1) =
      c a (x a).1 (fun j => (x j).1) at hx
    have hxa : (x a).1 = i := by
      simp [x, Equiv.piSplitAt_symm_apply]
    have hxj :
        (fun j : {j // j ≠ a} => (x j).1) =
          (fun j : {j // j ≠ a} => (z j).1) := by
      funext j
      by_cases hja : j.1 = a
      · exact (j.2 hja).elim
      · simp only [x, Equiv.piSplitAt_symm_apply, dite_eq_right hja]
    have hcoord :
        (fun j : Fin m => (x j).1) =
          (Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm
            (i, fun j => (z j).1) := by
      funext j
      by_cases hja : j = a
      · subst j
        simp [x, Equiv.piSplitAt_symm_apply]
      · simp [x, Equiv.piSplitAt_symm_apply, hja]
    rw [hcoord, hxa, hxj] at hx
    exact hx
  exact NTensor.restrictAxisWord_injectiveOn_tensorCode
    (fun _ : {j // j ≠ a} => M) K hKinj hsplane (hc a i) hrest

/-- Every plane view of a received word has a closest codeword in the plane tensor code. -/
theorem exists_closest_plane_assignment
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F) (r : (Fin m → Fin n) → F) :
    ∃ c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b,
      ∀ b i, c b i ∈ planeCode M b ∧
        distanceToCode (planeCode M b) (planeView b i r) =
          relativeDistance (planeView b i r) (c b i) := by
  have hnonempty : ∀ b : Fin m, (planeCode M b).Nonempty := by
    intro b
    exact ⟨0, zero_mem_planeCode M b⟩
  choose c hc hdist using
    fun b i => exists_closest_word (r := planeView b i r) (hnonempty b)
  exact ⟨c, fun b i => ⟨hc b i, hdist b i⟩⟩

/-! ### The upper threshold split -/

/-- Relative Hamming distance is at most one on a nonempty finite index type. -/
theorem relativeDistance_le_one_of_nonempty
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [DecidableEq Alphabet] [Nonempty Index]
    (x y : Word Index Alphabet) :
    relativeDistance x y ≤ 1 := by
  have hcard : 0 < (Fintype.card Index : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Index)
  apply (div_le_iff₀ hcard).2
  have hreal : (hammingDistance x y : ℝ) ≤ (Fintype.card Index : ℝ) := by
    unfold hammingDistance
    exact_mod_cast Finset.card_filter_le
      (s := (Finset.univ : Finset Index))
      (p := fun i => x i ≠ y i)
  simpa using hreal

/-- A nonbad closest plane contributes at most the threshold distance. -/
theorem planeRelativeDistance_le_tau_of_not_bad
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (hc : ∀ b i,
      distanceToCode (planeCode M b) (planeView b i r) =
        relativeDistance (planeView b i r) (c b i))
    (a : Fin m) (i : Fin n)
    (hbad : ¬ planeBad M r τ (a, i)) :
    relativeDistance (planeView a i r) (c a i) ≤ τ := by
  have hnot : ¬ τ < distanceToCode (planeCode M a) (planeView a i r) := by
    simpa [planeBad] using hbad
  have hdist : distanceToCode (planeCode M a) (planeView a i r) ≤ τ :=
    le_of_not_gt hnot
  rw [← hc a i]
  exact hdist

/-- An independent set `I` of the inconsistency graph with at least `m(n-d) + d + 1` planes
gives a tensor codeword `s` with `relativeDistance r s ≤ 1 - (#I / (mn)) (1 - τ)`. -/
theorem exists_tensorCodeword_close_of_independentSet
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hdn : d ≤ n)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hclosest : ∀ j i,
      distanceToCode (planeCode M j) (planeView j i r) =
        relativeDistance (planeView j i r) (c j i))
    (I : Finset (PlaneVertex m n))
    (hInd : ∀ v ∈ I, ∀ w ∈ I, ¬ planeGraphEdge M r τ c v w)
    (hm : 1 < m) (hn : 0 < n) (_hτ : 0 ≤ τ) (hτle : τ ≤ 1)
    (hI : m * (n - d) + d + 1 ≤ I.card) :
    ∃ s : NTensor.AxisWord (fun _ : Fin m => Fin n) F,
      s ∈ NTensor.tensorCode (fun _ : Fin m => M) ∧
        relativeDistance r s ≤
          1 - (I.card : ℝ) / ((m * n : ℕ) : ℝ) * (1 - τ) := by
  classical
  have hdn' : d ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using hdn
  rcases exists_two_planeFibers_large_with_max I hm hdn hI with
    ⟨a, b, hab, hIa, hIb, hcardmax⟩
  have hI₁ : Set.InjOn (Projection.restrictWord (planeFiber I a))
      (Tensor.generatorCode M) := by
    apply Projection.restrictWord_injectiveOn_of_hammingDistance
      (Index := Fin n) (Alphabet := F)
      (Tensor.generatorCode M) d hdn'
    · intro x y hx hy hxy
      exact hd hx hy hxy
    · simpa [Fintype.card_fin] using hIa
  have hI₂ : Set.InjOn (Projection.restrictWord (planeFiber I b))
      (Tensor.generatorCode M) := by
    apply Projection.restrictWord_injectiveOn_of_hammingDistance
      (Index := Fin n) (Alphabet := F)
      (Tensor.generatorCode M) d hdn'
    · intro x y hx hy hxy
      exact hd hx hy hxy
    · simpa [Fintype.card_fin] using hIb
  have hI₂_nonempty : (planeFiber I b).Nonempty := by
    apply Finset.card_pos.mp
    exact lt_of_le_of_lt (Nat.zero_le (n - d)) hIb
  have hnotbad : ∀ i, i ∈ planeFiber I a →
      ¬ planeBad M r τ (a, i) := by
    intro i hi hbad
    obtain ⟨i₂, hi₂⟩ := hI₂_nonempty
    have hv : (a, i) ∈ I := by
      simpa [planeFiber] using hi
    have hw : (b, i₂) ∈ I := by
      simpa [planeFiber] using hi₂
    have hEdge : planeGraphEdge M r τ c (a, i) (b, i₂) := by
      exact ⟨hab, Or.inr (Or.inl hbad)⟩
    exact hInd (a, i) hv (b, i₂) hw hEdge
  have hcons : ∀ i₁, i₁ ∈ planeFiber I a →
      ∀ i₂, i₂ ∈ planeFiber I b →
        planeConsistent c a b i₁ i₂ := by
    intro i₁ hi₁ i₂ hi₂ p hp₁ hp₂
    by_contra hne
    have hv : (a, i₁) ∈ I := by
      simpa [planeFiber] using hi₁
    have hw : (b, i₂) ∈ I := by
      simpa [planeFiber] using hi₂
    have hEdge : planeGraphEdge M r τ c (a, i₁) (b, i₂) := by
      exact ⟨hab, Or.inl ⟨hab, ⟨p, hp₁, hp₂, hne⟩⟩⟩
    exact hInd (a, i₁) hv (b, i₂) hw hEdge
  obtain ⟨s, hs, hrestrict⟩ :=
    exists_tensorExtension_of_consistentPlanes M a b hab
      (planeFiber I a) (planeFiber I b) hM hI₁ hI₂ c hc hcons
  have hplane : ∀ i, i ∈ planeFiber I a →
      relativeDistance (planeView a i r) (planeView a i s) ≤ τ := by
    intro i hi
    have heq := selectedPlaneView_eq_of_tensorExtension M hM a b hab
      (planeFiber I a) (planeFiber I b) hI₂ c hc s hs hrestrict i hi
    have hclose := planeRelativeDistance_le_tau_of_not_bad
      M r τ c hclosest a i (hnotbad i hi)
    simpa [heq] using hclose
  have hrel := relativeDistance_planeView_le a hn r s (planeFiber I a) τ hplane
  have hcardmaxR : (I.card : ℝ) ≤
      (m : ℝ) * ((planeFiber I a).card : ℝ) := by
    exact_mod_cast hcardmax
  have hratio :
      (I.card : ℝ) / ((m * n : ℕ) : ℝ) ≤
        (planeFiber I a).card / (n : ℝ) := by
    calc
      (I.card : ℝ) / ((m * n : ℕ) : ℝ) ≤
          ((m : ℝ) * (planeFiber I a).card) /
            ((m * n : ℕ) : ℝ) := by
        exact div_le_div_of_nonneg_right hcardmaxR (by positivity)
      _ = (planeFiber I a).card / (n : ℝ) := by
        push_cast
        field_simp
  have hfactor : 0 ≤ (1 : ℝ) - τ := by linarith
  have hprod := mul_le_mul_of_nonneg_right hratio hfactor
  have hfinal :
      1 - ((planeFiber I a).card / (n : ℝ)) * (1 - τ) ≤
        1 - (I.card : ℝ) / ((m * n : ℕ) : ℝ) * (1 - τ) := by
    linarith
  exact ⟨s, hs, hrel.trans hfinal⟩

/-- The intermediate proximity estimate of Lemma 3.2: under its hypotheses there is a tensor
codeword `s` with `relativeDistance r s ≤ 1 - ((m(n-d) + d + 1) / (mn)) (1 - τ)`. -/
theorem exists_tensorCodeword_close_of_thresholdError_le
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ ε : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hclosest : ∀ j i,
      distanceToCode (planeCode M j) (planeView j i r) =
        relativeDistance (planeView j i r) (c j i))
    (hm2 : 2 < m) (hn : 0 < n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hτ : 0 ≤ τ) (hτle : τ ≤ 1) (hε0 : 0 ≤ ε)
    (hε : thresholdError
      (fun v : PlaneVertex m n =>
        distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ ≤ ε)
    (hsmall :
      τ + 2 * ε ≤
        (1 / 12 : ℝ) *
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) :
    ∃ s : NTensor.AxisWord (fun _ : Fin m => Fin n) F,
      s ∈ NTensor.tensorCode (fun _ : Fin m => M) ∧
        relativeDistance r s ≤
          1 - ((m * (n - d) + d + 1 : ℕ) : ℝ) /
            ((m * n : ℕ) : ℝ) * (1 - τ) := by
  have hm : 1 < m := by omega
  have hdpos : 0 < d := by omega
  have hcond :=
    planeGraph_lowDegree_condition_of_thresholdError_le
      M d hM hd r τ ε c hc hclosest hm2 hn hd1 hdn hτ hε0 hε hsmall
  have hIcard :=
    planeGraph_lowDegree_card_ge_of_density_condition
      M d hm2 hdpos r τ c hcond
  have hInd :=
    planeGraph_lowDegreeSet_isIndependent M d hM hd hdn r τ c hc
  obtain ⟨s, hs, hprox⟩ :=
    exists_tensorCodeword_close_of_independentSet M d hM hd hdn r τ c hc
      hclosest (planeGraphLowDegreeSet M r τ d c) hInd hm hn hτ hτle hIcard
  have hVpos : 0 < ((m * n : ℕ) : ℝ) := by positivity
  have hIreal :
      ((m * (n - d) + d + 1 : ℕ) : ℝ) ≤
        ((planeGraphLowDegreeSet M r τ d c).card : ℝ) := by
    exact_mod_cast hIcard
  have hfrac :
      ((m * (n - d) + d + 1 : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) ≤
        (planeGraphLowDegreeSet M r τ d c).card /
          ((m * n : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_right hIreal hVpos.le
  have hfactor : 0 ≤ (1 : ℝ) - τ := by linarith
  have hprod := mul_le_mul_of_nonneg_right hfrac hfactor
  have hfinal :
      1 - (planeGraphLowDegreeSet M r τ d c).card /
          ((m * n : ℕ) : ℝ) * (1 - τ) ≤
        1 - ((m * (n - d) + d + 1 : ℕ) : ℝ) /
          ((m * n : ℕ) : ℝ) * (1 - τ) := by
    linarith
  exact ⟨s, hs, hprox.trans hfinal⟩

/-- **Lemma 3.2 of Ben-Sasson–Sudan.** Let `M` have full row rank and minimum distance at least
`d`, with `1 < d ≤ n` and `m > 2`, and let `c` assign to each plane a closest codeword of the plane
code. If `0 ≤ τ ≤ 1`, `0 ≤ ε`, the `τ`-threshold error of the plane views of `r` is at most `ε`, and
`τ + 2ε ≤ ((d-1)/n)^m / 12`, then some codeword `s` of the `m`-fold tensor code satisfies
`relativeDistance r s ≤ 16 (n/d)^(m-1) (τ + ε)`. -/
theorem exists_tensorCodeword_close_of_thresholdError_le_final
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {m n : ℕ} (M : Matrix K (Fin n) F) (d : ℕ)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M →
      y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (r : (Fin m → Fin n) → F) (τ ε : ℝ)
    (c : ∀ j : Fin m, Fin n → PlaneWord (F := F) m n j)
    (hc : ∀ j i, c j i ∈ planeCode M j)
    (hclosest : ∀ j i,
      distanceToCode (planeCode M j) (planeView j i r) =
        relativeDistance (planeView j i r) (c j i))
    (hm2 : 2 < m) (hn : 0 < n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hτ : 0 ≤ τ) (hτle : τ ≤ 1) (hε0 : 0 ≤ ε)
    (hε : thresholdError
      (fun v : PlaneVertex m n =>
        distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ ≤ ε)
    (hsmall :
      τ + 2 * ε ≤
        (1 / 12 : ℝ) *
          (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) :
    ∃ s : NTensor.AxisWord (fun _ : Fin m => Fin n) F,
      s ∈ NTensor.tensorCode (fun _ : Fin m => M) ∧
        relativeDistance r s ≤
          16 * ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + ε) := by
  have hm : 1 < m := by omega
  have hdpos : 0 < d := by omega
  have hcond :=
    planeGraph_lowDegree_condition_of_thresholdError_le
      M d hM hd r τ ε c hc hclosest hm2 hn hd1 hdn hτ hε0 hε hsmall
  have hIcard :=
    planeGraph_lowDegree_card_ge_of_density_condition
      M d hm2 hdpos r τ c hcond
  have hInd :=
    planeGraph_lowDegreeSet_isIndependent M d hM hd hdn r τ c hc
  obtain ⟨s, hs, hinter⟩ :=
    exists_tensorCodeword_close_of_independentSet M d hM hd hdn r τ c hc
      hclosest (planeGraphLowDegreeSet M r τ d c) hInd hm hn hτ hτle hIcard
  have hV : Fintype.card (PlaneVertex m n) = m * n := by
    simp [PlaneVertex]
  have hVpos : 0 < (Fintype.card (PlaneVertex m n) : ℝ) := by
    rw [hV]
    positivity
  have hVR : (Fintype.card (PlaneVertex m n) : ℝ) ≠ 0 := ne_of_gt hVpos
  have hmnpos : 0 < ((m * n : ℕ) : ℝ) := by positivity
  have hmnR : ((m * n : ℕ) : ℝ) ≠ 0 := ne_of_gt hmnpos
  have hm2le : 2 ≤ m := by omega
  have hm2cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm2le]
    norm_num
  have hm2Rpos : 0 < (m : ℝ) - 2 := by
    have : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm2R : (m : ℝ) - 2 ≠ 0 := ne_of_gt hm2Rpos
  have hmRpos : 0 < (m : ℝ) := by positivity
  have hmR : (m : ℝ) ≠ 0 := ne_of_gt hmRpos
  have hm1R : ((m - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
  have hnRpos : 0 < (n : ℝ) := by positivity
  have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
  have hdRpos : 0 < (d : ℝ) := by positivity
  have hdR : (d : ℝ) ≠ 0 := ne_of_gt hdRpos
  have hTpos : 0 < (((m - 2) * d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hm2) hdpos)
  have hTR : (((m - 2) * d : ℕ) : ℝ) ≠ 0 := ne_of_gt hTpos
  have hLcard :
      (planeGraphLowDegreeSet M r τ d c).card ≤
        Fintype.card (PlaneVertex m n) := by
    exact Finset.card_le_card (Finset.subset_univ _)
  have hboundary := planeGraph_lowDegree_card_boundary M r τ d c
  have hboundR :
      (((m - 2) * d : ℕ) : ℝ) *
          ((Fintype.card (PlaneVertex m n) -
            (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) ≤
        2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) := by
    exact_mod_cast hboundary
  have hVminus :
      ((Fintype.card (PlaneVertex m n) -
        (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) =
        (Fintype.card (PlaneVertex m n) : ℝ) -
          (planeGraphLowDegreeSet M r τ d c).card := by
    rw [Nat.cast_sub hLcard]
  have hLdiff :
      ((Fintype.card (PlaneVertex m n) -
        (planeGraphLowDegreeSet M r τ d c).card : ℕ) : ℝ) ≤
        2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m - 2) * d : ℕ) : ℝ) := by
    apply (le_div_iff₀ hTpos).2
    simpa [mul_comm] using hboundR
  have hLreal :
      (Fintype.card (PlaneVertex m n) : ℝ) -
          ((2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ)) /
            (((m - 2) * d : ℕ) : ℝ)) ≤
        (planeGraphLowDegreeSet M r τ d c).card := by
    have hLdiff' := hLdiff
    rw [hVminus] at hLdiff'
    linarith
  have hLreal' := hLreal
  rw [hV] at hLreal'
  have hLfrac :
      1 - 2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m * n : ℕ) : ℝ) * (((m - 2) * d : ℕ) : ℝ)) ≤
        (planeGraphLowDegreeSet M r τ d c).card /
          ((m * n : ℕ) : ℝ) := by
    calc
      1 - 2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m * n : ℕ) : ℝ) * (((m - 2) * d : ℕ) : ℝ)) =
          (((m * n : ℕ) : ℝ) -
              2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
                (((m - 2) * d : ℕ) : ℝ)) /
            ((m * n : ℕ) : ℝ) := by
        field_simp [hmnR, hTR]
      _ ≤ (planeGraphLowDegreeSet M r τ d c).card /
          ((m * n : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hLreal' hmnpos.le
  have hfactor : 0 ≤ (1 : ℝ) - τ := by linarith
  have hcarrier :
      relativeDistance r s ≤
        τ + (1 - τ) *
          (2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m * n : ℕ) : ℝ) *
              (((m - 2) * d : ℕ) : ℝ))) := by
    have hprod := mul_le_mul_of_nonneg_right hLfrac hfactor
    calc
      relativeDistance r s ≤
          1 - (planeGraphLowDegreeSet M r τ d c).card /
            ((m * n : ℕ) : ℝ) * (1 - τ) := hinter
      _ ≤ 1 -
          (1 - 2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m * n : ℕ) : ℝ) * (((m - 2) * d : ℕ) : ℝ))) *
              (1 - τ) := by linarith
      _ = τ + (1 - τ) *
          (2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m * n : ℕ) : ℝ) *
              (((m - 2) * d : ℕ) : ℝ))) := by
        ring
  have hgamma :=
    planeGraphDensity_upper_bound_of_thresholdError_le
      M d hM hd hdpos r τ ε c hc hclosest hm hn hτ hε
  have hterm :=
    planeGraphDensity_term_le_two_ratio
      m n d τ ε hm2 hn hdpos hdn hτ hε0
  have hgamma_term :
      ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 ≤
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          (2 * ((n : ℝ) / (d : ℝ)) ^ (m - 2) *
            (τ + 2 * ε)) := by
    calc
      ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (Fintype.card (PlaneVertex m n) : ℝ) ^ 2 ≤
          ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
            (2 * ε +
              2 * ((n ^ (m - 2) : ℕ) : ℝ) /
                ((d ^ (m - 2) : ℕ) : ℝ) * (τ + ε)) := hgamma
      _ ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          (2 * ((n : ℝ) / (d : ℝ)) ^ (m - 2) *
            (τ + 2 * ε)) := by
        exact mul_le_mul_of_nonneg_left hterm (by positivity)
  have hcoef :
      0 ≤ 2 * ((m * n : ℕ) : ℝ) /
        (((m - 2) * d : ℕ) : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hgamma_term hcoef
  have hpow :
      ((n : ℝ) / (d : ℝ)) ^ (m - 2) * ((n : ℝ) / (d : ℝ)) =
        ((n : ℝ) / (d : ℝ)) ^ (m - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have hpow' :
      (n : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 2) =
        (d : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 1) := by
    calc
      (n : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 2) =
          (d : ℝ) * (((n : ℝ) / (d : ℝ)) ^ (m - 2) *
            ((n : ℝ) / (d : ℝ))) := by
              field_simp [hdR]
      _ = (d : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 1) := by rw [hpow]
  have hQ :
      2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m * n : ℕ) : ℝ) *
            (((m - 2) * d : ℕ) : ℝ)) ≤
        4 * (((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) *
          ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε) := by
    calc
      2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
            (((m * n : ℕ) : ℝ) *
              (((m - 2) * d : ℕ) : ℝ)) =
          (2 * ((m * n : ℕ) : ℝ) /
            (((m - 2) * d : ℕ) : ℝ)) *
            (((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
              (Fintype.card (PlaneVertex m n) : ℝ) ^ 2) := by
        rw [hV]
        field_simp [hVR, hTR]
      _ ≤ (2 * ((m * n : ℕ) : ℝ) /
            (((m - 2) * d : ℕ) : ℝ)) *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ) *
            (2 * ((n : ℝ) / (d : ℝ)) ^ (m - 2) *
              (τ + 2 * ε))) := hscaled
      _ = 4 * (((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) *
          ((n : ℝ) / (d : ℝ)) ^ (m - 1) * (τ + 2 * ε) := by
        push_cast
        rw [hm2cast]
        field_simp [hmR, hm1R, hnR, hdR, hm2R]
        calc
          2 ^ 2 * (n : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 2) *
                (τ + 2 * ε) =
              4 * ((n : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 2)) *
                (τ + 2 * ε) := by ring
          _ = 4 * ((d : ℝ) * ((n : ℝ) / (d : ℝ)) ^ (m - 1)) *
                (τ + 2 * ε) := by rw [hpow']
          _ = (d : ℝ) * (τ + 2 * ε) * 4 *
                ((n : ℝ) / (d : ℝ)) ^ (m - 1) := by ring
  have hQ0 :
      0 ≤ 2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
          (((m * n : ℕ) : ℝ) *
            (((m - 2) * d : ℕ) : ℝ)) := by positivity
  have hscalar :=
    planeGraph_gamma_term_le_final_bound m n d τ ε
      (2 * ((relationPairSet (planeGraphEdge M r τ c)).card : ℝ) /
        (((m * n : ℕ) : ℝ) *
          (((m - 2) * d : ℕ) : ℝ)))
      hm2 hn hdpos hdn hτ hτle hε0 hQ hQ0
  exact ⟨s, hs, hcarrier.trans hscalar⟩

/-- The paper's upper threshold split before tester normalization: a closest
plane has relative distance at most `τ` unless it is bad, and averaging the
split gives `τ + ε`. -/
theorem planeRelativeDistance_avg_le_tau_add_thresholdError
    {F K : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    {m n : ℕ} (M : Matrix K (Fin n) F)
    (r : (Fin m → Fin n) → F) (τ : ℝ)
    (c : ∀ b : Fin m, Fin n → PlaneWord (F := F) m n b)
    (hc : ∀ b i,
      distanceToCode (planeCode M b) (planeView b i r) =
        relativeDistance (planeView b i r) (c b i))
    (hm : 0 < m) (hn : 0 < n) (hτ : 0 ≤ τ) :
    Probability.avg (fun v : PlaneVertex m n =>
      relativeDistance (planeView v.1 v.2 r) (c v.1 v.2)) ≤
      τ + thresholdError
        (fun v : PlaneVertex m n =>
          distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ := by
  classical
  let : Nonempty (PlaneVertex m n) :=
    ⟨⟨⟨0, hm⟩, ⟨0, hn⟩⟩⟩
  calc
    Probability.avg (fun v : PlaneVertex m n =>
        relativeDistance (planeView v.1 v.2 r) (c v.1 v.2)) ≤
        Probability.avg (fun v : PlaneVertex m n =>
          τ + if planeBad M r τ v then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro v
      by_cases hbad : planeBad M r τ v
      · let : Nonempty (∀ j : {j // j ≠ v.1}, Fin n) :=
          ⟨fun _ => ⟨0, hn⟩⟩
        have hle : relativeDistance (planeView v.1 v.2 r) (c v.1 v.2) ≤ 1 := by
          exact relativeDistance_le_one_of_nonempty _ _
        have hupper : (1 : ℝ) ≤ τ + 1 := by
          linarith
        simpa [hbad] using le_trans hle hupper
      · have hle : relativeDistance (planeView v.1 v.2 r) (c v.1 v.2) ≤ τ := by
          exact planeRelativeDistance_le_tau_of_not_bad
            M r τ c hc v.1 v.2 hbad
        simpa [hbad] using hle
    _ = τ + thresholdError
        (fun v : PlaneVertex m n =>
          distanceToCode (planeCode M v.1) (planeView v.1 v.2 r)) τ := by
      rw [Probability.avg_const_add]
      rfl

end
end Proximity
end
end PCP.RobustLTC
